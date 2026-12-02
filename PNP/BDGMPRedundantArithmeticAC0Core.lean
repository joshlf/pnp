/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ParisWilkieAC0FregeCore
import PNP.FregeTreeAndDepthCore
import PNP.FregeTreeAndLogDepthEquiv

/-!
# BDGMP (`2004`) Redundant `AC⁰` Arithmetic & Constant-Depth Frege Compression Core

This module formalizes the constant-depth arithmetic and proof-compression machinery underlying
Bonet, Domingo, Gavaldà, Maciel, & Pitassi (*Comput. Complex.* **13(1–2)**:47–68, 2004,
`doi:10.1007/s00037-004-0183-5`):

1. **Composable `AC⁰`-Frege (`PK_d`) Builder & Basis Tautology Prover (`Section 1`):**
   - Index-shifting splicing (`AC0FregeBuilder.splice`) for composing standalone
     `AC0FregeDerivation` proofs linearly inside a shared DAG builder without depth blowup.
   - Generic semantic basis tautology prover (`ac0DeriveBasisTaut`): every semantically valid
     sequent of depth-2 DNFs (and their negations/literals) over `m` XOR-free basis formulas
     of depth `≤ d_b` admits an explicit `AC0FregeDerivation` of depth `≤ d_b + 2` and step
     count `O(2 ^ m · L)`.
2. **Constant-Depth Carry-Save Addition (`Section 2`):**
   - XOR-free depth-2 `AC⁰` full-adder formulas (`csaSumBit`, `csaCarryBit`) reducing three
     `W`-bit binary numbers `(a, b, c)` into two binary numbers `(sum, carry)` with exact
     arithmetic conservation `natVal sum + 2 * natVal carry = natVal a + natVal b + natVal c`.
   - `AC⁰`-Frege (`depth ≤ 3`, `O(W)` steps) congruence & uniqueness (`ac0Frege_carrySave_congr`).
3. **Witnessed `AC⁰` Addition, Carry-Save Multiplication, & Modular Exponentiation Traces
   (`Section 3`):**
   - Constant-depth (`AC⁰`) verifiable traces for binary addition (`AC0AddTrace`), carry-save
     partial-product multiplication (`AC0MulTrace`), modular reduction (`AC0ModRedTrace`), and
     repeated-squaring modular exponentiation (`AC0ModPowTrace`), with exact arithmetic
     soundness/completeness theorems.
   - Induction-free step-by-step `AC⁰_2`-Frege trace-uniqueness proofs
     (`ac0Frege_addTrace_bit_step`, `ac0Frege_addTrace_unique`, `ac0Frege_addTrace_cancel`,
     `ac0Frege_mulTrace_row_unique`) at constant depth `≤ 2` and polynomial size.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BDGMPRedundantArithmeticAC0Core

open PNP.FiniteSearch (Assignment)
open PNP.PigeonholeTreeResolution (Lit Clause CNF)
open PNP.AC02FregeWRPBarrier
  (AC02Formula litToAC02 litToAC02_eval clauseToAC02 clauseToAC02_eval)
open PNP.ParisWilkieAC0FregeIndependence
  (AC0Sequent AC0FregeStep ac0FregeRun ac0FregeStepsValid ac0FregeRun_length
    ac0FregeRun_append ac0FregeStepsValid_append AC0FregeDerivation AC0FregeRefutation
    ac0PKFregeSystem AC0FregeBuilder ac0FregeGet ac0FregeRun_mono_get)
open PNP.FregeTreeAndDepth
  (BForm FregeAxiom DAGStep DAGStepsValid DAGFregeProof BalTree BalForest
    forestForm forestLeaves balAnd balAndForest)
open PNP.FregeTreeAndLogDepth
  (litToBForm balOr clauseToBalBForm cnfToBalBForm)

/-! ## Section 1: `AC0FregeBuilder` Splicing, Formula Helpers, & Basis Tautology Prover -/

section AC0Toolkit

/-- Evaluation of `AC02Formula.andList` equals `List.all`. -/
theorem ac02_eval_andList {n : Nat} (a : Assignment n) (fs : List (AC02Formula n)) :
    (AC02Formula.andList fs).eval a = fs.all (AC02Formula.eval a) := by
  dsimp only [AC02Formula.eval]
  induction fs with
  | nil => rfl
  | cons f rest ih => simp [AC02Formula.eval.evalAnd, ih]

/-- Evaluation of `AC02Formula.orList` equals `List.any`. -/
theorem ac02_eval_orList {n : Nat} (a : Assignment n) (fs : List (AC02Formula n)) :
    (AC02Formula.orList fs).eval a = fs.any (AC02Formula.eval a) := by
  dsimp only [AC02Formula.eval]
  induction fs with
  | nil => rfl
  | cons f rest ih => simp [AC02Formula.eval.evalOr, ih]

/-- `hasNoXor` on `andList` equals `List.all AC02Formula.hasNoXor`. -/
theorem ac02_hasNoXor_andList {n : Nat} (fs : List (AC02Formula n)) :
    (AC02Formula.andList fs).hasNoXor = fs.all AC02Formula.hasNoXor := by
  dsimp only [AC02Formula.hasNoXor]
  induction fs with
  | nil => rfl
  | cons f rest ih => simp [AC02Formula.hasNoXor.allNoXor, ih]

/-- `hasNoXor` on `orList` equals `List.all AC02Formula.hasNoXor`. -/
theorem ac02_hasNoXor_orList {n : Nat} (fs : List (AC02Formula n)) :
    (AC02Formula.orList fs).hasNoXor = fs.all AC02Formula.hasNoXor := by
  dsimp only [AC02Formula.hasNoXor]
  induction fs with
  | nil => rfl
  | cons f rest ih => simp [AC02Formula.hasNoXor.allNoXor, ih]

/-- Upper bound on `AC02Formula.depth.maxDepth` from a uniform elementwise bound. -/
theorem maxDepth_le_of_forall {n : Nat} (fs : List (AC02Formula n)) (d : Nat)
    (h : ∀ f ∈ fs, f.depth ≤ d) : AC02Formula.depth.maxDepth fs ≤ d := by
  induction fs with
  | nil => exact Nat.zero_le d
  | cons f rest ih =>
      dsimp only [AC02Formula.depth.maxDepth]
      exact Nat.max_le.mpr ⟨h f List.mem_cons_self, ih fun g hg => h g (List.mem_cons_of_mem _ hg)⟩

/-- Upper bound on `AC02Formula.size.sumSize` from a uniform elementwise bound. -/
theorem sumSize_le_of_forall {n : Nat} (fs : List (AC02Formula n)) (s : Nat)
    (h : ∀ f ∈ fs, f.size ≤ s) : AC02Formula.size.sumSize fs ≤ fs.length * s := by
  induction fs with
  | nil => simp [AC02Formula.size.sumSize]
  | cons f rest ih =>
      dsimp only [AC02Formula.size.sumSize]
      have hf := h f List.mem_cons_self
      have hr := ih fun g hg => h g (List.mem_cons_of_mem _ hg)
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
      omega

/-- Append law for `AC02Formula.depth.maxDepth`. -/
theorem maxDepth_append {n : Nat} (xs ys : List (AC02Formula n)) :
    AC02Formula.depth.maxDepth (xs ++ ys) =
      max (AC02Formula.depth.maxDepth xs) (AC02Formula.depth.maxDepth ys) := by
  induction xs with
  | nil => simp [AC02Formula.depth.maxDepth]
  | cons x xs ih => simp [AC02Formula.depth.maxDepth, ih, Nat.max_assoc]

/-- Append law for `AC02Formula.size.sumSize`. -/
theorem sumSize_append {n : Nat} (xs ys : List (AC02Formula n)) :
    AC02Formula.size.sumSize (xs ++ ys) =
      AC02Formula.size.sumSize xs + AC02Formula.size.sumSize ys := by
  induction xs with
  | nil => simp [AC02Formula.size.sumSize]
  | cons x xs ih => simp [AC02Formula.size.sumSize, ih, Nat.add_assoc]

/-- `AC02Formula.size` is always at least `1`. -/
theorem ac02_size_pos {n : Nat} (φ : AC02Formula n) : 1 ≤ φ.size := by
  cases φ <;> simp [AC02Formula.size]

/-- Elementwise upper bound for `AC02Formula.size.sumSize`. -/
theorem size_le_sumSize_of_mem {n : Nat} {φ : AC02Formula n} :
    ∀ {fs : List (AC02Formula n)}, φ ∈ fs → φ.size ≤ AC02Formula.size.sumSize fs
  | [], h => by cases h
  | f :: rest, h => by
      dsimp only [AC02Formula.size.sumSize]
      rcases List.mem_cons.mp h with rfl | hr
      · omega
      · have := size_le_sumSize_of_mem hr; omega

/-- Shift every antecedent line index inside an `AC0FregeStep n` by `off`. -/
def shiftAC0Step {n : Nat} (off : Nat) : AC0FregeStep n → AC0FregeStep n
  | .ax φ => .ax φ
  | .hyp c => .hyp c
  | .constFalseL => .constFalseL
  | .constTrueR => .constTrueR
  | .struct i Γ' Δ' => .struct (i + off) Γ' Δ'
  | .cut i j φ Γ Δ => .cut (i + off) (j + off) φ Γ Δ
  | .negL i φ Γ Δ => .negL (i + off) φ Γ Δ
  | .negR i φ Γ Δ => .negR (i + off) φ Γ Δ
  | .andL i k fs Γ Δ => .andL (i + off) k fs Γ Δ
  | .andR idxs fs Γ Δ => .andR (idxs.map (· + off)) fs Γ Δ
  | .orL idxs fs Γ Δ => .orL (idxs.map (· + off)) fs Γ Δ
  | .orR i k fs Γ Δ => .orR (i + off) k fs Γ Δ

/-- Shifting line indices does not change the sequent produced by an `AC0FregeStep`. -/
@[simp] theorem shiftAC0Step_sequent {n : Nat} (off : Nat) (s : AC0FregeStep n) :
    (shiftAC0Step off s).sequent = s.sequent := by
  cases s <;> rfl

/-- Local validity of `shiftAC0Step base.length s` relative to `base ++ prev`. -/
theorem shiftAC0Step_isValid {n : Nat} {cnf : CNF n} {base prev : List (AC0Sequent n)}
    {s : AC0FregeStep n} (hv : s.isValid cnf prev = true) :
    (shiftAC0Step base.length s).isValid cnf (base ++ prev) = true := by
  let bp := base ++ prev
  have hget : ∀ idx : Nat, bp[idx + base.length]? = prev[idx]? := fun idx => by
    dsimp only [bp]
    rw [List.getElem?_append_right (Nat.le_add_left _ _), Nat.add_sub_cancel]
  cases s with
  | ax φ => exact hv
  | hyp c => exact hv
  | constFalseL | constTrueR => rfl
  | struct i Γ' Δ' =>
      dsimp only [shiftAC0Step, AC0FregeStep.isValid] at hv ⊢
      rw [hget i]; exact hv
  | cut i j φ Γ Δ =>
      dsimp only [shiftAC0Step, AC0FregeStep.isValid] at hv ⊢
      rw [hget i, hget j]; exact hv
  | negL i φ Γ Δ =>
      dsimp only [shiftAC0Step, AC0FregeStep.isValid] at hv ⊢
      rw [hget i]; exact hv
  | negR i φ Γ Δ =>
      dsimp only [shiftAC0Step, AC0FregeStep.isValid] at hv ⊢
      rw [hget i]; exact hv
  | andL i k fs Γ Δ =>
      dsimp only [shiftAC0Step, AC0FregeStep.isValid] at hv ⊢
      rw [hget i]; exact hv
  | orR i k fs Γ Δ =>
      dsimp only [shiftAC0Step, AC0FregeStep.isValid] at hv ⊢
      rw [hget i]; exact hv
  | andR idxs fs Γ Δ =>
      dsimp only [shiftAC0Step, AC0FregeStep.isValid] at hv ⊢
      simp only [Bool.and_eq_true, List.length_map] at hv ⊢
      refine ⟨hv.1, List.all_eq_true.mpr fun p hp => ?_⟩
      obtain ⟨k, hk, hpk⟩ := List.mem_iff_getElem.mp hp
      have hlen : idxs.length = fs.length := of_decide_eq_true hv.1.1.1
      have hk1 : k < idxs.length := by simp at hk; omega
      have hk2 : k < fs.length := by omega
      have hp1 : p.1 = idxs[k] + base.length := by rw [← hpk]; simp
      have hp2 : p.2 = fs[k] := by rw [← hpk]; simp
      rw [hp1, hp2, hget (idxs[k])]
      have hzip : (idxs[k], fs[k]) ∈ idxs.zip fs := by
        rw [List.mem_iff_getElem]; exact ⟨k, by simp [hk1, hk2], by simp⟩
      exact List.all_eq_true.mp hv.2 _ hzip
  | orL idxs fs Γ Δ =>
      dsimp only [shiftAC0Step, AC0FregeStep.isValid] at hv ⊢
      simp only [Bool.and_eq_true, List.length_map] at hv ⊢
      refine ⟨hv.1, List.all_eq_true.mpr fun p hp => ?_⟩
      obtain ⟨k, hk, hpk⟩ := List.mem_iff_getElem.mp hp
      have hlen : idxs.length = fs.length := of_decide_eq_true hv.1.1.1
      have hk1 : k < idxs.length := by simp at hk; omega
      have hk2 : k < fs.length := by omega
      have hp1 : p.1 = idxs[k] + base.length := by rw [← hpk]; simp
      have hp2 : p.2 = fs[k] := by rw [← hpk]; simp
      rw [hp1, hp2, hget (idxs[k])]
      have hzip : (idxs[k], fs[k]) ∈ idxs.zip fs := by
        rw [List.mem_iff_getElem]; exact ⟨k, by simp [hk1, hk2], by simp⟩
      exact List.all_eq_true.mp hv.2 _ hzip

/-- Shifting a step sequence preserves `ac0FregeRun` and `ac0FregeStepsValid` after `base`. -/
theorem shiftAC0Steps_run_and_valid {n : Nat} (cnf : CNF n) (base : List (AC0Sequent n))
    (ss : List (AC0FregeStep n)) :
    ∀ prev : List (AC0Sequent n),
      ac0FregeRun (base ++ prev) (ss.map (shiftAC0Step base.length)) =
        base ++ ac0FregeRun prev ss ∧
      (ac0FregeStepsValid cnf prev ss = true →
        ac0FregeStepsValid cnf (base ++ prev) (ss.map (shiftAC0Step base.length)) = true) := by
  induction ss with
  | nil => intro prev; exact ⟨rfl, fun _ => rfl⟩
  | cons s ss ih =>
      intro prev
      have hsub := ih (prev ++ [s.sequent])
      rw [← List.append_assoc] at hsub
      refine ⟨?_, fun hv => ?_⟩
      · rw [List.map_cons, ac0FregeRun, ac0FregeRun, shiftAC0Step_sequent]
        exact hsub.1
      · rw [List.map_cons, ac0FregeStepsValid, shiftAC0Step_sequent, Bool.and_eq_true]
        simp only [ac0FregeStepsValid, Bool.and_eq_true] at hv
        exact ⟨shiftAC0Step_isValid hv.1, hsub.2 hv.2⟩

/-- Monotonicity of `ac0FregeStepsValid` under CNF inclusion. -/
theorem ac0FregeStepsValid_mono_cnf {n : Nat} {cnf₁ cnf₂ : CNF n}
    (hsub : ∀ c ∈ cnf₁, c ∈ cnf₂) (ss : List (AC0FregeStep n)) :
    ∀ prev : List (AC0Sequent n),
      ac0FregeStepsValid cnf₁ prev ss = true → ac0FregeStepsValid cnf₂ prev ss = true := by
  induction ss with
  | nil => intro _ h; exact h
  | cons s ss ih =>
      intro prev hv
      simp only [ac0FregeStepsValid, Bool.and_eq_true] at hv ⊢
      refine ⟨?_, ih (prev ++ [s.sequent]) hv.2⟩
      cases s with
      | hyp c => exact decide_eq_true (hsub c (of_decide_eq_true hv.1))
      | ax _ | constFalseL | constTrueR | struct _ _ _ | cut _ _ _ _ _
      | negL _ _ _ _ | negR _ _ _ _ | andL _ _ _ _ _ | andR _ _ _ _
      | orL _ _ _ _ | orR _ _ _ _ => exact hv.1

/-- Splice a standalone `AC0FregeBuilder` `sub` into `b`, shifting line indices and returning
the updated builder together with the index of `sub`'s last line. -/
def ac0BuilderSplice {n : Nat} {cnf : CNF n} {d maxSz : Nat}
    (b sub : AC0FregeBuilder cnf d maxSz) :
    { p : AC0FregeBuilder cnf d maxSz × Nat //
      p.1.steps = b.steps ++ sub.steps.map (shiftAC0Step b.steps.length) ∧
      p.2 = b.steps.length + sub.steps.length - 1 ∧
      ∀ idx < sub.steps.length,
        ac0FregeGet (ac0FregeRun [] p.1.steps) (b.steps.length + idx) =
          ac0FregeGet (ac0FregeRun [] sub.steps) idx } := by
  let base := ac0FregeRun [] b.steps
  have hbase_len : base.length = b.steps.length := by
    dsimp only [base]; rw [ac0FregeRun_length, List.length_nil, Nat.zero_add]
  have hsh := shiftAC0Steps_run_and_valid cnf base sub.steps []
  rw [List.append_nil] at hsh
  have hrun : ac0FregeRun [] (b.steps ++ sub.steps.map (shiftAC0Step b.steps.length)) =
      base ++ ac0FregeRun [] sub.steps := by
    rw [ac0FregeRun_append, ← hbase_len]; exact hsh.1
  let b' : AC0FregeBuilder cnf d maxSz :=
    { steps := b.steps ++ sub.steps.map (shiftAC0Step b.steps.length)
      valid := by
        rw [ac0FregeStepsValid_append, b.valid, Bool.true_and, ← hbase_len]
        exact hsh.2 sub.valid
      depth_le := fun S hS => by
        rw [hrun] at hS
        rcases List.mem_append.mp hS with h1 | h2
        · exact b.depth_le S h1
        · exact sub.depth_le S h2
      size_le := fun S hS => by
        rw [hrun] at hS
        rcases List.mem_append.mp hS with h1 | h2
        · exact b.size_le S h1
        · exact sub.size_le S h2 }
  refine ⟨(b', b.steps.length + sub.steps.length - 1), rfl, rfl, fun idx hidx => ?_⟩
  dsimp only [ac0FregeGet, b']
  rw [hrun, List.getElem?_append_right (by rw [hbase_len]; exact Nat.le_add_right _ _),
    hbase_len, Nat.add_sub_cancel_left]

/-- Lift an `AC0FregeBuilder` over `[]` to any `cnf`. -/
def ac0BuilderLiftCNF {n : Nat} {d maxSz : Nat} (cnf : CNF n)
    (b : AC0FregeBuilder ([] : CNF n) d maxSz) : AC0FregeBuilder cnf d maxSz where
  steps := b.steps
  valid := ac0FregeStepsValid_mono_cnf (fun _ h => by cases h) b.steps [] b.valid
  depth_le := b.depth_le
  size_le := b.size_le

/-- Helper: monotonic lookup across any `b.steps ++ extra` extension. -/
theorem ac0FregeGet_append_left {n : Nat} {s₁ s₂ : List (AC0FregeStep n)} {i : Nat}
    {S : AC0Sequent n} (h : ac0FregeGet (ac0FregeRun [] s₁) i = some S) :
    ac0FregeGet (ac0FregeRun [] (s₁ ++ s₂)) i = some S :=
  ac0FregeRun_mono_get s₁ s₂ i S h

private theorem ac0FregeGet_mono_append {n : Nat} {s₁ s₂ extra : List (AC0FregeStep n)}
    (heq : s₂ = s₁ ++ extra) {i : Nat} {S : AC0Sequent n}
    (h : ac0FregeGet (ac0FregeRun [] s₁) i = some S) :
    ac0FregeGet (ac0FregeRun [] s₂) i = some S := by
  rw [heq]; exact ac0FregeRun_mono_get s₁ extra i S h

private theorem ac0FregeGet_mono_push {n : Nat} {s₁ s₂ : List (AC0FregeStep n)}
    {x : AC0FregeStep n} (heq : s₂ = s₁ ++ [x]) {i : Nat} {S : AC0Sequent n}
    (h : ac0FregeGet (ac0FregeRun [] s₁) i = some S) :
    ac0FregeGet (ac0FregeRun [] s₂) i = some S := by
  rw [heq]; exact ac0FregeRun_mono_get s₁ [x] i S h

private theorem steps_len_of_push {α : Type} {s₁ s₂ : List α} {x : α} (heq : s₂ = s₁ ++ [x]) :
    s₂.length = s₁.length + 1 := by
  rw [heq, List.length_append, List.length_singleton]

/-- Push a single structural weakening/exchange/contraction step from line `i` to `⟨Γ', Δ'⟩`. -/
def ac0PushStruct {n : Nat} {cnf : CNF n} {d maxSz : Nat}
    (b : AC0FregeBuilder cnf d maxSz) (i : Nat) (S : AC0Sequent n)
    (hi : ac0FregeGet (ac0FregeRun [] b.steps) i = some S)
    (Γ' Δ' : List (AC02Formula n))
    (hL : ∀ f ∈ S.lhs, f ∈ Γ') (hR : ∀ f ∈ S.rhs, f ∈ Δ')
    (hnxL : ∀ f ∈ Γ', f.hasNoXor = true) (hnxR : ∀ f ∈ Δ', f.hasNoXor = true)
    (hd : (⟨Γ', Δ'⟩ : AC0Sequent n).depth ≤ d) (hs : (⟨Γ', Δ'⟩ : AC0Sequent n).size ≤ maxSz) :
    { p : AC0FregeBuilder cnf d maxSz × Nat //
      p.1.steps = b.steps ++ [.struct i Γ' Δ'] ∧
      p.2 = b.steps.length ∧
      ac0FregeGet (ac0FregeRun [] p.1.steps) p.2 = some ⟨Γ', Δ'⟩ } :=
  b.push (.struct i Γ' Δ') (by
    dsimp only [AC0FregeStep.isValid, ac0FregeGet] at hi ⊢
    rw [hi]
    simp only [Bool.and_eq_true, List.all_eq_true]
    exact ⟨⟨⟨(PNP.ParisWilkieAC0FregeIndependence.listSubsetBool_ac0_eq_true_iff _ _).mpr hL,
      (PNP.ParisWilkieAC0FregeIndependence.listSubsetBool_ac0_eq_true_iff _ _).mpr hR⟩,
      hnxL⟩, hnxR⟩) hd hs

/-- Push a `cut` step combining `i : Γ ⇒ φ :: Δ` and `j : φ :: Γ ⇒ Δ` to derive `Γ ⇒ Δ`. -/
def ac0PushCut {n : Nat} {cnf : CNF n} {d maxSz : Nat}
    (b : AC0FregeBuilder cnf d maxSz) (i j : Nat) (φ : AC02Formula n)
    (Γ Δ : List (AC02Formula n))
    (hi : ac0FregeGet (ac0FregeRun [] b.steps) i = some ⟨Γ, φ :: Δ⟩)
    (hj : ac0FregeGet (ac0FregeRun [] b.steps) j = some ⟨φ :: Γ, Δ⟩)
    (hd : (⟨Γ, Δ⟩ : AC0Sequent n).depth ≤ d) (hs : (⟨Γ, Δ⟩ : AC0Sequent n).size ≤ maxSz) :
    { p : AC0FregeBuilder cnf d maxSz × Nat //
      p.1.steps = b.steps ++ [.cut i j φ Γ Δ] ∧
      p.2 = b.steps.length ∧
      ac0FregeGet (ac0FregeRun [] p.1.steps) p.2 = some ⟨Γ, Δ⟩ } :=
  b.push (.cut i j φ Γ Δ) (by
    dsimp only [AC0FregeStep.isValid, ac0FregeGet] at hi hj ⊢
    simp only [hi, hj, decide_true, Bool.and_self]) hd hs

/-! ### Generic Basis-DNF Tautology Prover (`ac0DeriveBasisTaut`) -/

/-- A literal over `m` abstract basis formulas `Fs : Fin m → AC02Formula n`. -/
inductive BasisLit (m : Nat) where
  | pos (idx : Fin m)
  | neg (idx : Fin m)
  deriving DecidableEq, Repr

/-- Semantic evaluation of a `BasisLit m` under truth vector `v : Fin m → Bool`. -/
def BasisLit.eval {m : Nat} (v : Fin m → Bool) : BasisLit m → Bool
  | .pos j => v j
  | .neg j => !(v j)

/-- Realize a `BasisLit m` over concrete basis formulas `Fs : Fin m → AC02Formula n`. -/
def BasisLit.toAC02 {m n : Nat} (Fs : Fin m → AC02Formula n) : BasisLit m → AC02Formula n
  | .pos j => Fs j
  | .neg j => .neg (Fs j)

/-- Depth bound of `BasisLit.toAC02`: identical to the basis depth bound `d_b`. -/
theorem BasisLit.depth_toAC02_le {m n d_b : Nat} {Fs : Fin m → AC02Formula n}
    (hFs : ∀ j, (Fs j).depth ≤ d_b) (l : BasisLit m) : (l.toAC02 Fs).depth ≤ d_b := by
  cases l with
  | pos j => exact hFs j
  | neg j => exact hFs j

/-- Size bound of `BasisLit.toAC02`: at most `s_b + 1`. -/
theorem BasisLit.size_toAC02_le {m n s_b : Nat} {Fs : Fin m → AC02Formula n}
    (hFs : ∀ j, (Fs j).size ≤ s_b) (l : BasisLit m) : (l.toAC02 Fs).size ≤ s_b + 1 := by
  cases l with
  | pos j => exact Nat.le_succ_of_le (hFs j)
  | neg j => dsimp only [BasisLit.toAC02, AC02Formula.size]; have := hFs j; omega

/-- XOR-freeness of `BasisLit.toAC02`. -/
theorem BasisLit.hasNoXor_toAC02 {m n : Nat} {Fs : Fin m → AC02Formula n}
    (hFs : ∀ j, (Fs j).hasNoXor = true) (l : BasisLit m) : (l.toAC02 Fs).hasNoXor = true := by
  cases l with
  | pos j => exact hFs j
  | neg j => exact hFs j

/-- A constant-depth formula built as a constant, literal, depth-2 DNF, or negated depth-2 DNF
over `m` abstract basis formulas. -/
inductive BasisForm (m : Nat) where
  | const (b : Bool)
  | atom (l : BasisLit m)
  | dnf (ts : List (List (BasisLit m)))
  | negDnf (ts : List (List (BasisLit m)))
  deriving DecidableEq, Repr

/-- Semantic evaluation of a `BasisForm m` under truth vector `v : Fin m → Bool`. -/
def BasisForm.eval {m : Nat} (v : Fin m → Bool) : BasisForm m → Bool
  | .const b => b
  | .atom l => l.eval v
  | .dnf ts => ts.any (fun t => t.all (BasisLit.eval v))
  | .negDnf ts => !(ts.any (fun t => t.all (BasisLit.eval v)))

/-- Realize a `BasisForm m` as an XOR-free `AC02Formula n` of depth `≤ d_b + 2`. -/
def BasisForm.toAC02 {m n : Nat} (Fs : Fin m → AC02Formula n) : BasisForm m → AC02Formula n
  | .const b => .const b
  | .atom l => l.toAC02 Fs
  | .dnf ts => .orList (ts.map fun t => .andList (t.map (BasisLit.toAC02 Fs)))
  | .negDnf ts => .neg (.orList (ts.map fun t => .andList (t.map (BasisLit.toAC02 Fs))))

/-- Depth bound of `BasisForm.toAC02`: at most `d_b + 2`. -/
theorem BasisForm.depth_toAC02_le {m n d_b : Nat} {Fs : Fin m → AC02Formula n}
    (hFs : ∀ j, (Fs j).depth ≤ d_b) (φ : BasisForm m) : (φ.toAC02 Fs).depth ≤ d_b + 2 := by
  cases φ with
  | const _ => exact Nat.zero_le _
  | atom l => exact Nat.le_trans (l.depth_toAC02_le hFs) (by omega)
  | dnf ts =>
      dsimp only [BasisForm.toAC02, AC02Formula.depth]
      have hm : AC02Formula.depth.maxDepth
          (ts.map fun t => .andList (t.map (BasisLit.toAC02 Fs))) ≤ d_b + 1 := by
        refine maxDepth_le_of_forall _ (d_b + 1) fun f hf => ?_
        obtain ⟨t, _, rfl⟩ := List.mem_map.mp hf
        dsimp only [AC02Formula.depth]
        have hm2 := maxDepth_le_of_forall (t.map (BasisLit.toAC02 Fs)) d_b fun g hg => by
          obtain ⟨l, _, rfl⟩ := List.mem_map.mp hg; exact l.depth_toAC02_le hFs
        omega
      omega
  | negDnf ts =>
      dsimp only [BasisForm.toAC02, AC02Formula.depth]
      have hm : AC02Formula.depth.maxDepth
          (ts.map fun t => .andList (t.map (BasisLit.toAC02 Fs))) ≤ d_b + 1 := by
        refine maxDepth_le_of_forall _ (d_b + 1) fun f hf => ?_
        obtain ⟨t, _, rfl⟩ := List.mem_map.mp hf
        dsimp only [AC02Formula.depth]
        have hm2 := maxDepth_le_of_forall (t.map (BasisLit.toAC02 Fs)) d_b fun g hg => by
          obtain ⟨l, _, rfl⟩ := List.mem_map.mp hg; exact l.depth_toAC02_le hFs
        omega
      omega

/-- XOR-freeness of `BasisForm.toAC02`. -/
theorem BasisForm.hasNoXor_toAC02 {m n : Nat} {Fs : Fin m → AC02Formula n}
    (hFs : ∀ j, (Fs j).hasNoXor = true) (φ : BasisForm m) : (φ.toAC02 Fs).hasNoXor = true := by
  cases φ with
  | const _ => rfl
  | atom l => exact l.hasNoXor_toAC02 hFs
  | dnf ts =>
      dsimp only [BasisForm.toAC02]
      rw [ac02_hasNoXor_orList, List.all_map, List.all_eq_true]
      intro t _
      dsimp only [Function.comp_apply]
      rw [ac02_hasNoXor_andList, List.all_map, List.all_eq_true]
      intro l _
      exact l.hasNoXor_toAC02 hFs
  | negDnf ts =>
      dsimp only [BasisForm.toAC02]
      change (AC02Formula.orList (ts.map fun t => .andList (t.map (BasisLit.toAC02 Fs)))).hasNoXor = true
      rw [ac02_hasNoXor_orList, List.all_map, List.all_eq_true]
      intro t _
      dsimp only [Function.comp_apply]
      rw [ac02_hasNoXor_andList, List.all_map, List.all_eq_true]
      intro l _
      exact l.hasNoXor_toAC02 hFs

/-- Step-count weight of a `BasisForm m` at a case-split leaf. -/
def BasisForm.stepWeight {m : Nat} : BasisForm m → Nat
  | .const _ => 2
  | .atom _ => 3
  | .dnf ts => 4 * ts.length + 3 * (ts.map List.length).sum + 3
  | .negDnf ts => 4 * ts.length + 3 * (ts.map List.length).sum + 4

/-- Helper: find index of a term in `ts` satisfied by `v`. -/
private def findTrueTermIdx {m : Nat} (v : Fin m → Bool) :
    List (List (BasisLit m)) → Option Nat
  | [] => none
  | t :: ts =>
      if t.all (BasisLit.eval v) then some 0
      else (findTrueTermIdx v ts).map (· + 1)

private theorem findTrueTermIdx_spec {m : Nat} (v : Fin m → Bool) :
    ∀ (ts : List (List (BasisLit m))),
      ts.any (fun t => t.all (BasisLit.eval v)) = true →
      ∃ k, findTrueTermIdx v ts = some k ∧ k < ts.length ∧
        (ts.getD k []).all (BasisLit.eval v) = true
  | [], h => by simp at h
  | t :: ts, h => by
      dsimp only [findTrueTermIdx]
      cases ht : t.all (BasisLit.eval v) with
      | true => exact ⟨0, by simp, Nat.zero_lt_succ _, ht⟩
      | false =>
          simp only [List.any_cons, ht, Bool.false_or] at h
          obtain ⟨k, hk, hlt, hok⟩ := findTrueTermIdx_spec v ts h
          exact ⟨k + 1, by simp [hk], Nat.succ_lt_succ hlt, hok⟩

/-- Helper: find index of a literal in `t` falsified by `v`. -/
private def findFalseLitIdx {m : Nat} (v : Fin m → Bool) :
    List (BasisLit m) → Option (Nat × BasisLit m)
  | [] => none
  | l :: ls =>
      if l.eval v then (findFalseLitIdx v ls).map (fun p => (p.1 + 1, p.2))
      else some (0, l)

private theorem findFalseLitIdx_spec {m : Nat} (v : Fin m → Bool) :
    ∀ (t : List (BasisLit m)),
      t.all (BasisLit.eval v) = false →
      ∃ k l, findFalseLitIdx v t = some (k, l) ∧ k < t.length ∧
        t[k]? = some l ∧ l.eval v = false
  | [], ht => by simp at ht
  | l :: ls, ht => by
      dsimp only [findFalseLitIdx]
      cases hl : l.eval v with
      | false => exact ⟨0, l, by simp, Nat.zero_lt_succ _, rfl, hl⟩
      | true =>
          simp only [List.all_cons, hl, Bool.true_and] at ht
          obtain ⟨k, l', hk, hlt, hget, hok⟩ := findFalseLitIdx_spec v ls ht
          exact ⟨k + 1, l', by simp [hk], Nat.succ_lt_succ hlt, hget, hok⟩

private def deriveLitTrue {m n d maxSz : Nat} (Fs : Fin m → AC02Formula n)
    (hFsD : ∀ j, (Fs j).depth ≤ d) (hFsNX : ∀ j, (Fs j).hasNoXor = true)
    (maxF : Nat) (hFsz : ∀ j, (Fs j).size ≤ maxF)
    (Γ_ctx Δ_ctx : List (AC02Formula n))
    (hCtxD : AC02Formula.depth.maxDepth Γ_ctx ≤ d ∧ AC02Formula.depth.maxDepth Δ_ctx ≤ d)
    (hCtxNX : (∀ f ∈ Γ_ctx, f.hasNoXor = true) ∧ (∀ f ∈ Δ_ctx, f.hasNoXor = true))
    (hB1 : 2 * maxF + 1 ≤ maxSz)
    (hB2 : AC02Formula.size.sumSize Γ_ctx + AC02Formula.size.sumSize Δ_ctx + maxF + 2 ≤ maxSz)
    (v : Fin m → Bool)
    (hPos : ∀ j, v j = true → Fs j ∈ Γ_ctx)
    (hNeg : ∀ j, v j = false → Fs j ∈ Δ_ctx)
    (l : BasisLit m) (hl : l.eval v = true)
    (b : AC0FregeBuilder ([] : CNF n) d maxSz) :
    { p : AC0FregeBuilder ([] : CNF n) d maxSz × Nat //
      p.1.steps.length ≤ b.steps.length + 3 ∧
      (∀ i S, ac0FregeGet (ac0FregeRun [] b.steps) i = some S →
        ac0FregeGet (ac0FregeRun [] p.1.steps) i = some S) ∧
      ac0FregeGet (ac0FregeRun [] p.1.steps) p.2 = some ⟨Γ_ctx, l.toAC02 Fs :: Δ_ctx⟩ } := by
  cases l with
  | pos j =>
      have hmem : Fs j ∈ Γ_ctx := hPos j hl
      have hFj := hFsz j
      have r1 := b.push (.ax (Fs j)) (hFsNX j)
        (by dsimp only [AC0FregeStep.sequent, AC0Sequent.depth, AC02Formula.depth.maxDepth]
            exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨hFsD j, Nat.zero_le _⟩,
              Nat.max_le.mpr ⟨hFsD j, Nat.zero_le _⟩⟩)
        (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize]; omega)
      have r2 := ac0PushStruct r1.1.1 r1.1.2 ⟨[Fs j], [Fs j]⟩ r1.2.2.2 Γ_ctx (Fs j :: Δ_ctx)
        (fun f hf => by obtain rfl := List.mem_singleton.mp hf; exact hmem)
        (fun f hf => by obtain rfl := List.mem_singleton.mp hf; exact List.mem_cons_self)
        hCtxNX.1 (fun f hf => by
          rcases List.mem_cons.mp hf with rfl | hrest
          · exact hFsNX j
          · exact hCtxNX.2 f hrest)
        (by dsimp only [AC0Sequent.depth, AC02Formula.depth.maxDepth]
            exact Nat.max_le.mpr ⟨hCtxD.1, Nat.max_le.mpr ⟨hFsD j, hCtxD.2⟩⟩)
        (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)
      have hl1 := steps_len_of_push r1.2.1; have hl2 := steps_len_of_push r2.2.1
      exact ⟨r2.1, by omega,
        fun i S hi => ac0FregeGet_mono_push r2.2.1 (ac0FregeGet_mono_push r1.2.1 hi),
        r2.2.2.2⟩
  | neg j =>
      have hvj : v j = false := by
        dsimp only [BasisLit.eval] at hl; cases hv : v j <;> simp [hv] at hl ⊢
      have hmem : Fs j ∈ Δ_ctx := hNeg j hvj
      have hFj := hFsz j
      have r1 := b.push (.ax (Fs j)) (hFsNX j)
        (by dsimp only [AC0FregeStep.sequent, AC0Sequent.depth, AC02Formula.depth.maxDepth]
            exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨hFsD j, Nat.zero_le _⟩,
              Nat.max_le.mpr ⟨hFsD j, Nat.zero_le _⟩⟩)
        (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize]; omega)
      have r2 := ac0PushStruct r1.1.1 r1.1.2 ⟨[Fs j], [Fs j]⟩ r1.2.2.2 (Fs j :: Γ_ctx) Δ_ctx
        (fun f hf => by obtain rfl := List.mem_singleton.mp hf; exact List.mem_cons_self)
        (fun f hf => by obtain rfl := List.mem_singleton.mp hf; exact hmem)
        (fun f hf => by
          rcases List.mem_cons.mp hf with rfl | hrest
          · exact hFsNX j
          · exact hCtxNX.1 f hrest)
        hCtxNX.2
        (by dsimp only [AC0Sequent.depth, AC02Formula.depth.maxDepth]
            exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨hFsD j, hCtxD.1⟩, hCtxD.2⟩)
        (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)
      have r3 := r2.1.1.push (.negR r2.1.2 (Fs j) Γ_ctx Δ_ctx) (by
        dsimp only [AC0FregeStep.isValid, ac0FregeGet] at r2 ⊢; rw [r2.2.2.2]; exact decide_eq_true rfl)
        (by dsimp only [AC0FregeStep.sequent, AC0Sequent.depth, AC02Formula.depth.maxDepth,
              AC02Formula.depth]
            exact Nat.max_le.mpr ⟨hCtxD.1, Nat.max_le.mpr ⟨hFsD j, hCtxD.2⟩⟩)
        (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize,
              AC02Formula.size]; omega)
      have hl1 := steps_len_of_push r1.2.1; have hl2 := steps_len_of_push r2.2.1
      have hl3 := steps_len_of_push r3.2.1
      exact ⟨r3.1, by omega,
        fun i S hi =>
          ac0FregeGet_mono_push r3.2.1 (ac0FregeGet_mono_push r2.2.1 (ac0FregeGet_mono_push r1.2.1 hi)),
        r3.2.2.2⟩

private def deriveLitFalse {m n d maxSz : Nat} (Fs : Fin m → AC02Formula n)
    (hFsD : ∀ j, (Fs j).depth ≤ d) (hFsNX : ∀ j, (Fs j).hasNoXor = true)
    (maxF : Nat) (hFsz : ∀ j, (Fs j).size ≤ maxF)
    (Γ_ctx Δ_ctx : List (AC02Formula n))
    (hCtxD : AC02Formula.depth.maxDepth Γ_ctx ≤ d ∧ AC02Formula.depth.maxDepth Δ_ctx ≤ d)
    (hCtxNX : (∀ f ∈ Γ_ctx, f.hasNoXor = true) ∧ (∀ f ∈ Δ_ctx, f.hasNoXor = true))
    (hB1 : 2 * maxF + 1 ≤ maxSz)
    (hB2 : AC02Formula.size.sumSize Γ_ctx + AC02Formula.size.sumSize Δ_ctx + maxF + 2 ≤ maxSz)
    (v : Fin m → Bool)
    (hPos : ∀ j, v j = true → Fs j ∈ Γ_ctx)
    (hNeg : ∀ j, v j = false → Fs j ∈ Δ_ctx)
    (l : BasisLit m) (hl : l.eval v = false)
    (b : AC0FregeBuilder ([] : CNF n) d maxSz) :
    { p : AC0FregeBuilder ([] : CNF n) d maxSz × Nat //
      p.1.steps.length ≤ b.steps.length + 3 ∧
      (∀ i S, ac0FregeGet (ac0FregeRun [] b.steps) i = some S →
        ac0FregeGet (ac0FregeRun [] p.1.steps) i = some S) ∧
      ac0FregeGet (ac0FregeRun [] p.1.steps) p.2 = some ⟨l.toAC02 Fs :: Γ_ctx, Δ_ctx⟩ } := by
  cases l with
  | pos j =>
      have hmem : Fs j ∈ Δ_ctx := hNeg j hl
      have hFj := hFsz j
      have r1 := b.push (.ax (Fs j)) (hFsNX j)
        (by dsimp only [AC0FregeStep.sequent, AC0Sequent.depth, AC02Formula.depth.maxDepth]
            exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨hFsD j, Nat.zero_le _⟩,
              Nat.max_le.mpr ⟨hFsD j, Nat.zero_le _⟩⟩)
        (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize]; omega)
      have r2 := ac0PushStruct r1.1.1 r1.1.2 ⟨[Fs j], [Fs j]⟩ r1.2.2.2 (Fs j :: Γ_ctx) Δ_ctx
        (fun f hf => by obtain rfl := List.mem_singleton.mp hf; exact List.mem_cons_self)
        (fun f hf => by obtain rfl := List.mem_singleton.mp hf; exact hmem)
        (fun f hf => by
          rcases List.mem_cons.mp hf with rfl | hrest
          · exact hFsNX j
          · exact hCtxNX.1 f hrest)
        hCtxNX.2
        (by dsimp only [AC0Sequent.depth, AC02Formula.depth.maxDepth]
            exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨hFsD j, hCtxD.1⟩, hCtxD.2⟩)
        (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)
      have hl1 := steps_len_of_push r1.2.1; have hl2 := steps_len_of_push r2.2.1
      exact ⟨r2.1, by omega,
        fun i S hi => ac0FregeGet_mono_push r2.2.1 (ac0FregeGet_mono_push r1.2.1 hi),
        r2.2.2.2⟩
  | neg j =>
      have hvj : v j = true := by
        dsimp only [BasisLit.eval] at hl; cases hv : v j <;> simp [hv] at hl ⊢
      have hmem : Fs j ∈ Γ_ctx := hPos j hvj
      have hFj := hFsz j
      have r1 := b.push (.ax (Fs j)) (hFsNX j)
        (by dsimp only [AC0FregeStep.sequent, AC0Sequent.depth, AC02Formula.depth.maxDepth]
            exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨hFsD j, Nat.zero_le _⟩,
              Nat.max_le.mpr ⟨hFsD j, Nat.zero_le _⟩⟩)
        (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize]; omega)
      have r2 := ac0PushStruct r1.1.1 r1.1.2 ⟨[Fs j], [Fs j]⟩ r1.2.2.2 Γ_ctx (Fs j :: Δ_ctx)
        (fun f hf => by obtain rfl := List.mem_singleton.mp hf; exact hmem)
        (fun f hf => by obtain rfl := List.mem_singleton.mp hf; exact List.mem_cons_self)
        hCtxNX.1 (fun f hf => by
          rcases List.mem_cons.mp hf with rfl | hrest
          · exact hFsNX j
          · exact hCtxNX.2 f hrest)
        (by dsimp only [AC0Sequent.depth, AC02Formula.depth.maxDepth]
            exact Nat.max_le.mpr ⟨hCtxD.1, Nat.max_le.mpr ⟨hFsD j, hCtxD.2⟩⟩)
        (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)
      have r3 := r2.1.1.push (.negL r2.1.2 (Fs j) Γ_ctx Δ_ctx) (by
        dsimp only [AC0FregeStep.isValid, ac0FregeGet] at r2 ⊢; rw [r2.2.2.2]; exact decide_eq_true rfl)
        (by dsimp only [AC0FregeStep.sequent, AC0Sequent.depth, AC02Formula.depth.maxDepth,
              AC02Formula.depth]
            exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨hFsD j, hCtxD.1⟩, hCtxD.2⟩)
        (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize,
              AC02Formula.size]; omega)
      have hl1 := steps_len_of_push r1.2.1; have hl2 := steps_len_of_push r2.2.1
      have hl3 := steps_len_of_push r3.2.1
      exact ⟨r3.1, by omega,
        fun i S hi =>
          ac0FregeGet_mono_push r3.2.1 (ac0FregeGet_mono_push r2.2.1 (ac0FregeGet_mono_push r1.2.1 hi)),
        r3.2.2.2⟩

private def deriveTermTrueLits {m n d maxSz : Nat} (Fs : Fin m → AC02Formula n)
    (hFsD : ∀ j, (Fs j).depth ≤ d) (hFsNX : ∀ j, (Fs j).hasNoXor = true)
    (maxF : Nat) (hFsz : ∀ j, (Fs j).size ≤ maxF)
    (Γ_ctx Δ_ctx : List (AC02Formula n))
    (hCtxD : AC02Formula.depth.maxDepth Γ_ctx ≤ d ∧ AC02Formula.depth.maxDepth Δ_ctx ≤ d)
    (hCtxNX : (∀ f ∈ Γ_ctx, f.hasNoXor = true) ∧ (∀ f ∈ Δ_ctx, f.hasNoXor = true))
    (hB1 : 2 * maxF + 1 ≤ maxSz)
    (hB2 : AC02Formula.size.sumSize Γ_ctx + AC02Formula.size.sumSize Δ_ctx + maxF + 2 ≤ maxSz)
    (v : Fin m → Bool)
    (hPos : ∀ j, v j = true → Fs j ∈ Γ_ctx)
    (hNeg : ∀ j, v j = false → Fs j ∈ Δ_ctx) :
    ∀ (ls : List (BasisLit m)), ls.all (BasisLit.eval v) = true →
      ∀ (b : AC0FregeBuilder ([] : CNF n) d maxSz),
      { p : AC0FregeBuilder ([] : CNF n) d maxSz × List Nat //
        p.1.steps.length ≤ b.steps.length + 3 * ls.length ∧
        p.2.length = ls.length ∧
        (∀ i S, ac0FregeGet (ac0FregeRun [] b.steps) i = some S →
          ac0FregeGet (ac0FregeRun [] p.1.steps) i = some S) ∧
        ∀ q ∈ p.2.zip (ls.map (BasisLit.toAC02 Fs)),
          ac0FregeGet (ac0FregeRun [] p.1.steps) q.1 = some ⟨Γ_ctx, q.2 :: Δ_ctx⟩ }
  | [], _, b => ⟨(b, []), by simp, rfl, fun _ _ h => h, fun _ h => by cases h⟩
  | l :: ls, hall, b => by
      simp only [List.all_cons, Bool.and_eq_true] at hall
      have r1 := deriveLitTrue Fs hFsD hFsNX maxF hFsz Γ_ctx Δ_ctx hCtxD hCtxNX hB1 hB2 v hPos hNeg
        l hall.1 b
      have r2 := deriveTermTrueLits Fs hFsD hFsNX maxF hFsz Γ_ctx Δ_ctx hCtxD hCtxNX hB1 hB2
        v hPos hNeg ls hall.2 r1.1.1
      refine ⟨(r2.1.1, r1.1.2 :: r2.1.2), ?_, ?_, ?_, ?_⟩
      · have h1 := r1.2.1; have h2 := r2.2.1; simp only [List.length_cons]; omega
      · simp only [List.length_cons, r2.2.2.1]
      · intro i S hi; exact r2.2.2.2.1 i S (r1.2.2.1 i S hi)
      · intro q hq
        rw [List.map_cons, List.zip_cons_cons] at hq
        rcases List.mem_cons.mp hq with rfl | hrest
        · exact r2.2.2.2.1 _ _ r1.2.2.2
        · exact r2.2.2.2.2 q hrest

private def deriveDnfTrue {m n d_b maxSz : Nat} (Fs : Fin m → AC02Formula n)
    (hFsD : ∀ j, (Fs j).depth ≤ d_b) (hFsNX : ∀ j, (Fs j).hasNoXor = true)
    (maxF : Nat) (hFsz : ∀ j, (Fs j).size ≤ maxF)
    (Γ_ctx Δ_ctx : List (AC02Formula n))
    (hCtxD : AC02Formula.depth.maxDepth Γ_ctx ≤ d_b + 2 ∧ AC02Formula.depth.maxDepth Δ_ctx ≤ d_b + 2)
    (hCtxNX : (∀ f ∈ Γ_ctx, f.hasNoXor = true) ∧ (∀ f ∈ Δ_ctx, f.hasNoXor = true))
    (v : Fin m → Bool)
    (hPos : ∀ j, v j = true → Fs j ∈ Γ_ctx)
    (hNeg : ∀ j, v j = false → Fs j ∈ Δ_ctx)
    (ts : List (List (BasisLit m)))
    (hts : ts.any (fun t => t.all (BasisLit.eval v)) = true)
    (hB1 : 2 * maxF + 1 ≤ maxSz)
    (hB2 : AC02Formula.size.sumSize Γ_ctx + AC02Formula.size.sumSize Δ_ctx +
      ((BasisForm.dnf ts).toAC02 Fs).size + maxF + 2 ≤ maxSz)
    (b : AC0FregeBuilder ([] : CNF n) (d_b + 2) maxSz) :
    { p : AC0FregeBuilder ([] : CNF n) (d_b + 2) maxSz × Nat //
      p.1.steps.length ≤ b.steps.length + 3 * (ts.map List.length).sum + 2 ∧
      (∀ i S, ac0FregeGet (ac0FregeRun [] b.steps) i = some S →
        ac0FregeGet (ac0FregeRun [] p.1.steps) i = some S) ∧
      ac0FregeGet (ac0FregeRun [] p.1.steps) p.2 =
        some ⟨Γ_ctx, (BasisForm.dnf ts).toAC02 Fs :: Δ_ctx⟩ } := by
  have hkEx := findTrueTermIdx_spec v ts hts
  match hfind : findTrueTermIdx v ts with
  | none =>
      exfalso; obtain ⟨_, hsome, _, _⟩ := hkEx; rw [hfind] at hsome; cases hsome
  | some k =>
      have hkSpec : k < ts.length ∧ (ts.getD k []).all (BasisLit.eval v) = true := by
        obtain ⟨k', hk', hlt, hok⟩ := hkEx
        rw [hfind] at hk'; injection hk' with hkk; subst hkk; exact ⟨hlt, hok⟩
      let t := ts.getD k []
      have ht_mem : t ∈ ts := by
        dsimp only [t]; rw [List.getD_eq_getElem _ _ hkSpec.1]; exact List.getElem_mem hkSpec.1
      have ht_len_le : t.length ≤ (ts.map List.length).sum := by
        have hmem : t.length ∈ ts.map List.length := List.mem_map.mpr ⟨t, ht_mem, rfl⟩
        exact PNP.FregeTreeAndDepth.nat_le_sum_of_mem hmem
      have rLits := deriveTermTrueLits Fs (fun j => Nat.le_trans (hFsD j) (by omega)) hFsNX
        maxF hFsz Γ_ctx Δ_ctx hCtxD hCtxNX hB1 (by omega) v hPos hNeg t hkSpec.2 b
      let fsTerm : List (AC02Formula n) := t.map (BasisLit.toAC02 Fs)
      let termForm : AC02Formula n := .andList fsTerm
      let allTerms : List (AC02Formula n) := ts.map fun u => .andList (u.map (BasisLit.toAC02 Fs))
      have hterm_mem : termForm ∈ allTerms := List.mem_map.mpr ⟨t, ht_mem, rfl⟩
      have hterm_sz : termForm.size ≤ ((BasisForm.dnf ts).toAC02 Fs).size := by
        dsimp only [BasisForm.toAC02, AC02Formula.size]
        have := size_le_sumSize_of_mem hterm_mem
        dsimp only [allTerms] at this; omega
      have hterm_depth : termForm.depth ≤ d_b + 1 := by
        dsimp only [termForm, fsTerm, AC02Formula.depth]
        have := maxDepth_le_of_forall (t.map (BasisLit.toAC02 Fs)) d_b fun g hg => by
          obtain ⟨l, _, rfl⟩ := List.mem_map.mp hg; exact l.depth_toAC02_le hFsD
        omega
      have rAnd := rLits.1.1.push (.andR rLits.1.2 fsTerm Γ_ctx Δ_ctx) (by
        dsimp only [AC0FregeStep.isValid, fsTerm]
        simp only [Bool.and_eq_true, List.all_eq_true, List.length_map]
        refine ⟨⟨⟨decide_eq_true rLits.2.2.1, hCtxNX.1⟩, hCtxNX.2⟩, fun q hq => ?_⟩
        exact decide_eq_true (rLits.2.2.2.2 q hq))
        (by dsimp only [AC0FregeStep.sequent, AC0Sequent.depth, AC02Formula.depth.maxDepth]
            have : (AC02Formula.andList fsTerm).depth ≤ d_b + 1 := hterm_depth
            exact Nat.max_le.mpr ⟨hCtxD.1, Nat.max_le.mpr ⟨by omega, hCtxD.2⟩⟩)
        (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize]
            have : (AC02Formula.andList fsTerm).size ≤ ((BasisForm.dnf ts).toAC02 Fs).size := hterm_sz
            omega)
      have hgetD_term : allTerms.getD k (.const false) = termForm := by
        dsimp only [allTerms, termForm, fsTerm, t]
        rw [List.getD_eq_getElem _ _ (by simp [hkSpec.1]), List.getElem_map]
        exact congrArg (fun u => AC02Formula.andList (u.map (BasisLit.toAC02 Fs)))
          (List.getD_eq_getElem ts [] hkSpec.1).symm
      have rOr := rAnd.1.1.push (.orR rAnd.1.2 k allTerms Γ_ctx Δ_ctx) (by
        dsimp only [AC0FregeStep.isValid, ac0FregeGet] at rAnd ⊢
        simp only [Bool.and_eq_true, List.all_eq_true, hgetD_term]
        refine ⟨⟨decide_eq_true (by simp [allTerms, hkSpec.1]), fun f hf => ?_⟩,
          decide_eq_true rAnd.2.2.2⟩
        obtain ⟨u, _, rfl⟩ := List.mem_map.mp hf
        rw [ac02_hasNoXor_andList, List.all_map, List.all_eq_true]
        intro l _; exact l.hasNoXor_toAC02 hFsNX)
        (by dsimp only [AC0FregeStep.sequent, AC0Sequent.depth, AC02Formula.depth.maxDepth]
            have hd := (BasisForm.dnf ts).depth_toAC02_le hFsD
            exact Nat.max_le.mpr ⟨hCtxD.1, Nat.max_le.mpr ⟨hd, hCtxD.2⟩⟩)
        (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize]
            dsimp only [BasisForm.toAC02, allTerms] at hB2 ⊢; omega)
      refine ⟨rOr.1, ?_, ?_, rOr.2.2.2⟩
      · have h1 := rLits.2.1
        have hlA := steps_len_of_push rAnd.2.1; have hlO := steps_len_of_push rOr.2.1; omega
      · intro i S hi
        exact ac0FregeGet_mono_push rOr.2.1 (ac0FregeGet_mono_push rAnd.2.1 (rLits.2.2.2.1 i S hi))

private def deriveTermsFalse {m n d_b maxSz : Nat} (Fs : Fin m → AC02Formula n)
    (hFsD : ∀ j, (Fs j).depth ≤ d_b) (hFsNX : ∀ j, (Fs j).hasNoXor = true)
    (maxF : Nat) (hFsz : ∀ j, (Fs j).size ≤ maxF)
    (Γ_ctx Δ_ctx : List (AC02Formula n))
    (hCtxD : AC02Formula.depth.maxDepth Γ_ctx ≤ d_b + 2 ∧ AC02Formula.depth.maxDepth Δ_ctx ≤ d_b + 2)
    (hCtxNX : (∀ f ∈ Γ_ctx, f.hasNoXor = true) ∧ (∀ f ∈ Δ_ctx, f.hasNoXor = true))
    (v : Fin m → Bool)
    (hPos : ∀ j, v j = true → Fs j ∈ Γ_ctx)
    (hNeg : ∀ j, v j = false → Fs j ∈ Δ_ctx)
    (hB1 : 2 * maxF + 1 ≤ maxSz) :
    ∀ (ts : List (List (BasisLit m))),
      (∀ t ∈ ts, t.all (BasisLit.eval v) = false) →
      AC02Formula.size.sumSize Γ_ctx + AC02Formula.size.sumSize Δ_ctx +
        ((BasisForm.dnf ts).toAC02 Fs).size + maxF + 2 ≤ maxSz →
      ∀ (b : AC0FregeBuilder ([] : CNF n) (d_b + 2) maxSz),
      { p : AC0FregeBuilder ([] : CNF n) (d_b + 2) maxSz × List Nat //
        p.1.steps.length ≤ b.steps.length + 4 * ts.length ∧
        p.2.length = ts.length ∧
        (∀ i S, ac0FregeGet (ac0FregeRun [] b.steps) i = some S →
          ac0FregeGet (ac0FregeRun [] p.1.steps) i = some S) ∧
        ∀ q ∈ p.2.zip (ts.map fun t => .andList (t.map (BasisLit.toAC02 Fs))),
          ac0FregeGet (ac0FregeRun [] p.1.steps) q.1 = some ⟨q.2 :: Γ_ctx, Δ_ctx⟩ }
  | [], _, _, b => ⟨(b, []), by simp, rfl, fun _ _ h => h, fun _ h => by cases h⟩
  | t :: ts, hall, hB2, b => by
      have htFalse := hall t List.mem_cons_self
      have htsFalse : ∀ u ∈ ts, u.all (BasisLit.eval v) = false :=
        fun u hu => hall u (List.mem_cons_of_mem _ hu)
      have hkEx := findFalseLitIdx_spec v t htFalse
      match hfind : findFalseLitIdx v t with
      | none =>
          exfalso; obtain ⟨_, _, hsome, _, _, _⟩ := hkEx; rw [hfind] at hsome; cases hsome
      | some (k, l) =>
          have hkSpec : k < t.length ∧ t[k]? = some l ∧ l.eval v = false := by
            obtain ⟨k', l', hsome, hlt, hget, hok⟩ := hkEx
            rw [hfind] at hsome; injection hsome with hp
            have h1 : k = k' := congrArg Prod.fst hp
            have h2 : l = l' := congrArg Prod.snd hp
            subst h1; subst h2; exact ⟨hlt, hget, hok⟩
          have rLit := deriveLitFalse Fs (fun j => Nat.le_trans (hFsD j) (by omega)) hFsNX
            maxF hFsz Γ_ctx Δ_ctx hCtxD hCtxNX hB1 (by omega) v hPos hNeg l hkSpec.2.2 b
          let fsTerm : List (AC02Formula n) := t.map (BasisLit.toAC02 Fs)
          have hgetD_lit : fsTerm.getD k (.const false) = l.toAC02 Fs := by
            dsimp only [fsTerm]
            rw [List.getD_eq_getElem?_getD, List.getElem?_map, hkSpec.2.1]; rfl
          have hterm_sz : (AC02Formula.andList fsTerm).size ≤ ((BasisForm.dnf (t :: ts)).toAC02 Fs).size := by
            simp only [fsTerm, BasisForm.toAC02, AC02Formula.size, List.map_cons,
              AC02Formula.size.sumSize]
            omega
          have hterm_depth : (AC02Formula.andList fsTerm).depth ≤ d_b + 1 := by
            dsimp only [fsTerm, AC02Formula.depth]
            have := maxDepth_le_of_forall (t.map (BasisLit.toAC02 Fs)) d_b fun g hg => by
              obtain ⟨l', _, rfl⟩ := List.mem_map.mp hg; exact l'.depth_toAC02_le hFsD
            omega
          have rAndL := rLit.1.1.push (.andL rLit.1.2 k fsTerm Γ_ctx Δ_ctx) (by
            dsimp only [AC0FregeStep.isValid, ac0FregeGet] at rLit ⊢
            simp only [Bool.and_eq_true, List.all_eq_true, hgetD_lit]
            exact ⟨⟨decide_eq_true (by simp [fsTerm, hkSpec.1]), fun f hf => by
              obtain ⟨l', _, rfl⟩ := List.mem_map.mp hf; exact l'.hasNoXor_toAC02 hFsNX⟩,
              decide_eq_true rLit.2.2.2⟩)
            (by dsimp only [AC0FregeStep.sequent, AC0Sequent.depth, AC02Formula.depth.maxDepth]
                exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨by omega, hCtxD.1⟩, hCtxD.2⟩)
            (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize]; omega)
          have hB2_rest : AC02Formula.size.sumSize Γ_ctx + AC02Formula.size.sumSize Δ_ctx +
              ((BasisForm.dnf ts).toAC02 Fs).size + maxF + 2 ≤ maxSz := by
            have hsz_mono : ((BasisForm.dnf ts).toAC02 Fs).size ≤ ((BasisForm.dnf (t :: ts)).toAC02 Fs).size := by
              simp only [BasisForm.toAC02, AC02Formula.size, List.map_cons, AC02Formula.size.sumSize]
              omega
            omega
          have rRest := deriveTermsFalse Fs hFsD hFsNX maxF hFsz Γ_ctx Δ_ctx hCtxD hCtxNX
            v hPos hNeg hB1 ts htsFalse hB2_rest rAndL.1.1
          have hlA := steps_len_of_push rAndL.2.1
          refine ⟨(rRest.1.1, rAndL.1.2 :: rRest.1.2), ?_, ?_, ?_, ?_⟩
          · have h1 := rLit.2.1; have h2 := rRest.2.1
            simp only [List.length_cons]; omega
          · simp only [List.length_cons, rRest.2.2.1]
          · intro i S hi
            exact rRest.2.2.2.1 i S (ac0FregeGet_mono_push rAndL.2.1 (rLit.2.2.1 i S hi))
          · intro q hq
            rw [List.map_cons, List.zip_cons_cons] at hq
            rcases List.mem_cons.mp hq with rfl | hrest
            · exact rRest.2.2.2.1 _ _ rAndL.2.2.2
            · exact rRest.2.2.2.2 q hrest

private def deriveDnfFalse {m n d_b maxSz : Nat} (Fs : Fin m → AC02Formula n)
    (hFsD : ∀ j, (Fs j).depth ≤ d_b) (hFsNX : ∀ j, (Fs j).hasNoXor = true)
    (maxF : Nat) (hFsz : ∀ j, (Fs j).size ≤ maxF)
    (Γ_ctx Δ_ctx : List (AC02Formula n))
    (hCtxD : AC02Formula.depth.maxDepth Γ_ctx ≤ d_b + 2 ∧ AC02Formula.depth.maxDepth Δ_ctx ≤ d_b + 2)
    (hCtxNX : (∀ f ∈ Γ_ctx, f.hasNoXor = true) ∧ (∀ f ∈ Δ_ctx, f.hasNoXor = true))
    (v : Fin m → Bool)
    (hPos : ∀ j, v j = true → Fs j ∈ Γ_ctx)
    (hNeg : ∀ j, v j = false → Fs j ∈ Δ_ctx)
    (ts : List (List (BasisLit m)))
    (hts : ts.any (fun t => t.all (BasisLit.eval v)) = false)
    (hB1 : 2 * maxF + 1 ≤ maxSz)
    (hB2 : AC02Formula.size.sumSize Γ_ctx + AC02Formula.size.sumSize Δ_ctx +
      ((BasisForm.dnf ts).toAC02 Fs).size + maxF + 2 ≤ maxSz)
    (b : AC0FregeBuilder ([] : CNF n) (d_b + 2) maxSz) :
    { p : AC0FregeBuilder ([] : CNF n) (d_b + 2) maxSz × Nat //
      p.1.steps.length ≤ b.steps.length + 4 * ts.length + 1 ∧
      (∀ i S, ac0FregeGet (ac0FregeRun [] b.steps) i = some S →
        ac0FregeGet (ac0FregeRun [] p.1.steps) i = some S) ∧
      ac0FregeGet (ac0FregeRun [] p.1.steps) p.2 =
        some ⟨(BasisForm.dnf ts).toAC02 Fs :: Γ_ctx, Δ_ctx⟩ } := by
  have hall : ∀ t ∈ ts, t.all (BasisLit.eval v) = false := fun t ht => by
    cases h : t.all (BasisLit.eval v) with
    | false => rfl
    | true =>
        exfalso
        have htrue : ts.any (fun t => t.all (BasisLit.eval v)) = true :=
          List.any_eq_true.mpr ⟨t, ht, h⟩
        rw [htrue] at hts; cases hts
  have rTerms := deriveTermsFalse Fs hFsD hFsNX maxF hFsz Γ_ctx Δ_ctx hCtxD hCtxNX
    v hPos hNeg hB1 ts hall hB2 b
  let allTerms : List (AC02Formula n) := ts.map fun u => .andList (u.map (BasisLit.toAC02 Fs))
  have rOrL := rTerms.1.1.push (.orL rTerms.1.2 allTerms Γ_ctx Δ_ctx) (by
    dsimp only [AC0FregeStep.isValid, allTerms]
    simp only [Bool.and_eq_true, List.all_eq_true, List.length_map]
    refine ⟨⟨⟨decide_eq_true rTerms.2.2.1, hCtxNX.1⟩, hCtxNX.2⟩, fun q hq => ?_⟩
    exact decide_eq_true (rTerms.2.2.2.2 q hq))
    (by dsimp only [AC0FregeStep.sequent, AC0Sequent.depth, AC02Formula.depth.maxDepth]
        have hd := (BasisForm.dnf ts).depth_toAC02_le hFsD
        exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨hd, hCtxD.1⟩, hCtxD.2⟩)
    (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize]
        dsimp only [BasisForm.toAC02, allTerms] at hB2 ⊢; omega)
  have hlO := steps_len_of_push rOrL.2.1
  refine ⟨rOrL.1, ?_, ?_, rOrL.2.2.2⟩
  · have h1 := rTerms.2.1; omega
  · intro i S hi; exact ac0FregeGet_mono_push rOrL.2.1 (rTerms.2.2.2.1 i S hi)

private def deriveFormTrue {m n d_b maxSz : Nat} (Fs : Fin m → AC02Formula n)
    (hFsD : ∀ j, (Fs j).depth ≤ d_b) (hFsNX : ∀ j, (Fs j).hasNoXor = true)
    (maxF : Nat) (hFsz : ∀ j, (Fs j).size ≤ maxF)
    (Γ_ctx Δ_ctx : List (AC02Formula n))
    (hCtxD : AC02Formula.depth.maxDepth Γ_ctx ≤ d_b + 2 ∧ AC02Formula.depth.maxDepth Δ_ctx ≤ d_b + 2)
    (hCtxNX : (∀ f ∈ Γ_ctx, f.hasNoXor = true) ∧ (∀ f ∈ Δ_ctx, f.hasNoXor = true))
    (v : Fin m → Bool)
    (hPos : ∀ j, v j = true → Fs j ∈ Γ_ctx)
    (hNeg : ∀ j, v j = false → Fs j ∈ Δ_ctx)
    (φ : BasisForm m) (hφ : φ.eval v = true)
    (hB1 : 2 * maxF + 1 ≤ maxSz)
    (hB2 : AC02Formula.size.sumSize Γ_ctx + AC02Formula.size.sumSize Δ_ctx +
      (φ.toAC02 Fs).size + maxF + 2 ≤ maxSz)
    (b : AC0FregeBuilder ([] : CNF n) (d_b + 2) maxSz) :
    { p : AC0FregeBuilder ([] : CNF n) (d_b + 2) maxSz × Nat //
      p.1.steps.length ≤ b.steps.length + φ.stepWeight ∧
      (∀ i S, ac0FregeGet (ac0FregeRun [] b.steps) i = some S →
        ac0FregeGet (ac0FregeRun [] p.1.steps) i = some S) ∧
      ac0FregeGet (ac0FregeRun [] p.1.steps) p.2 = some ⟨Γ_ctx, φ.toAC02 Fs :: Δ_ctx⟩ } := by
  cases φ with
  | const c =>
      cases c with
      | false => cases hφ
      | true =>
          have r1 := b.push .constTrueR rfl
            (by dsimp only [AC0FregeStep.sequent, AC0Sequent.depth, AC02Formula.depth.maxDepth,
                  AC02Formula.depth]; omega)
            (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize,
                  AC02Formula.size]; omega)
          have r2 := ac0PushStruct r1.1.1 r1.1.2 ⟨[], [.const true]⟩ r1.2.2.2
            Γ_ctx (.const true :: Δ_ctx)
            (fun _ h => by cases h)
            (fun f hf => by obtain rfl := List.mem_singleton.mp hf; exact List.mem_cons_self)
            hCtxNX.1 (fun f hf => by
              rcases List.mem_cons.mp hf with rfl | hr; rfl; exact hCtxNX.2 f hr)
            (by dsimp only [AC0Sequent.depth, AC02Formula.depth.maxDepth, AC02Formula.depth]
                exact Nat.max_le.mpr ⟨hCtxD.1, Nat.max_le.mpr ⟨Nat.zero_le _, hCtxD.2⟩⟩)
            (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]
                dsimp only [BasisForm.toAC02, AC02Formula.size] at hB2; omega)
          have hl1 := steps_len_of_push r1.2.1; have hl2 := steps_len_of_push r2.2.1
          exact ⟨r2.1, by dsimp only [BasisForm.stepWeight]; omega,
            fun i S hi => ac0FregeGet_mono_push r2.2.1 (ac0FregeGet_mono_push r1.2.1 hi),
            r2.2.2.2⟩
  | atom l =>
      have r := deriveLitTrue Fs (fun j => Nat.le_trans (hFsD j) (by omega)) hFsNX
        maxF hFsz Γ_ctx Δ_ctx hCtxD hCtxNX hB1 (by omega) v hPos hNeg l hφ b
      exact ⟨r.1, r.2.1, r.2.2.1, r.2.2.2⟩
  | dnf ts =>
      have r := deriveDnfTrue Fs hFsD hFsNX maxF hFsz Γ_ctx Δ_ctx hCtxD hCtxNX
        v hPos hNeg ts hφ hB1 hB2 b
      exact ⟨r.1, by dsimp only [BasisForm.stepWeight]; have := r.2.1; omega, r.2.2.1, r.2.2.2⟩
  | negDnf ts =>
      have htsFalse : ts.any (fun t => t.all (BasisLit.eval v)) = false := by
        dsimp only [BasisForm.eval] at hφ
        cases h : ts.any (fun t => t.all (BasisLit.eval v)) <;> simp [h] at hφ ⊢
      have hB2' : AC02Formula.size.sumSize Γ_ctx + AC02Formula.size.sumSize Δ_ctx +
          ((BasisForm.dnf ts).toAC02 Fs).size + maxF + 2 ≤ maxSz := by
        dsimp only [BasisForm.toAC02, AC02Formula.size] at hB2 ⊢; omega
      have r1 := deriveDnfFalse Fs hFsD hFsNX maxF hFsz Γ_ctx Δ_ctx hCtxD hCtxNX
        v hPos hNeg ts htsFalse hB1 hB2' b
      have r2 := r1.1.1.push (.negR r1.1.2 ((BasisForm.dnf ts).toAC02 Fs) Γ_ctx Δ_ctx) (by
        dsimp only [AC0FregeStep.isValid, ac0FregeGet] at r1 ⊢; rw [r1.2.2.2]; exact decide_eq_true rfl)
        (by dsimp only [AC0FregeStep.sequent, AC0Sequent.depth, AC02Formula.depth.maxDepth,
              AC02Formula.depth]
            have hd := (BasisForm.dnf ts).depth_toAC02_le hFsD
            exact Nat.max_le.mpr ⟨hCtxD.1, Nat.max_le.mpr ⟨hd, hCtxD.2⟩⟩)
        (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize]
            dsimp only [BasisForm.toAC02] at hB2 ⊢; omega)
      have hl2 := steps_len_of_push r2.2.1
      exact ⟨r2.1, by dsimp only [BasisForm.stepWeight]; have := r1.2.1; omega,
        fun i S hi => ac0FregeGet_mono_push r2.2.1 (r1.2.2.1 i S hi),
        r2.2.2.2⟩

private def deriveFormFalse {m n d_b maxSz : Nat} (Fs : Fin m → AC02Formula n)
    (hFsD : ∀ j, (Fs j).depth ≤ d_b) (hFsNX : ∀ j, (Fs j).hasNoXor = true)
    (maxF : Nat) (hFsz : ∀ j, (Fs j).size ≤ maxF)
    (Γ_ctx Δ_ctx : List (AC02Formula n))
    (hCtxD : AC02Formula.depth.maxDepth Γ_ctx ≤ d_b + 2 ∧ AC02Formula.depth.maxDepth Δ_ctx ≤ d_b + 2)
    (hCtxNX : (∀ f ∈ Γ_ctx, f.hasNoXor = true) ∧ (∀ f ∈ Δ_ctx, f.hasNoXor = true))
    (v : Fin m → Bool)
    (hPos : ∀ j, v j = true → Fs j ∈ Γ_ctx)
    (hNeg : ∀ j, v j = false → Fs j ∈ Δ_ctx)
    (φ : BasisForm m) (hφ : φ.eval v = false)
    (hB1 : 2 * maxF + 1 ≤ maxSz)
    (hB2 : AC02Formula.size.sumSize Γ_ctx + AC02Formula.size.sumSize Δ_ctx +
      (φ.toAC02 Fs).size + maxF + 2 ≤ maxSz)
    (b : AC0FregeBuilder ([] : CNF n) (d_b + 2) maxSz) :
    { p : AC0FregeBuilder ([] : CNF n) (d_b + 2) maxSz × Nat //
      p.1.steps.length ≤ b.steps.length + φ.stepWeight ∧
      (∀ i S, ac0FregeGet (ac0FregeRun [] b.steps) i = some S →
        ac0FregeGet (ac0FregeRun [] p.1.steps) i = some S) ∧
      ac0FregeGet (ac0FregeRun [] p.1.steps) p.2 = some ⟨φ.toAC02 Fs :: Γ_ctx, Δ_ctx⟩ } := by
  cases φ with
  | const c =>
      cases c with
      | true => cases hφ
      | false =>
          have r1 := b.push .constFalseL rfl
            (by dsimp only [AC0FregeStep.sequent, AC0Sequent.depth, AC02Formula.depth.maxDepth,
                  AC02Formula.depth]; omega)
            (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize,
                  AC02Formula.size]; omega)
          have r2 := ac0PushStruct r1.1.1 r1.1.2 ⟨[.const false], []⟩ r1.2.2.2
            (.const false :: Γ_ctx) Δ_ctx
            (fun f hf => by obtain rfl := List.mem_singleton.mp hf; exact List.mem_cons_self)
            (fun _ h => by cases h)
            (fun f hf => by
              rcases List.mem_cons.mp hf with rfl | hr; rfl; exact hCtxNX.1 f hr)
            hCtxNX.2
            (by dsimp only [AC0Sequent.depth, AC02Formula.depth.maxDepth, AC02Formula.depth]
                exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨Nat.zero_le _, hCtxD.1⟩, hCtxD.2⟩)
            (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]
                dsimp only [BasisForm.toAC02, AC02Formula.size] at hB2; omega)
          have hl1 := steps_len_of_push r1.2.1; have hl2 := steps_len_of_push r2.2.1
          exact ⟨r2.1, by dsimp only [BasisForm.stepWeight]; omega,
            fun i S hi => ac0FregeGet_mono_push r2.2.1 (ac0FregeGet_mono_push r1.2.1 hi),
            r2.2.2.2⟩
  | atom l =>
      have r := deriveLitFalse Fs (fun j => Nat.le_trans (hFsD j) (by omega)) hFsNX
        maxF hFsz Γ_ctx Δ_ctx hCtxD hCtxNX hB1 (by omega) v hPos hNeg l hφ b
      exact ⟨r.1, r.2.1, r.2.2.1, r.2.2.2⟩
  | dnf ts =>
      have r := deriveDnfFalse Fs hFsD hFsNX maxF hFsz Γ_ctx Δ_ctx hCtxD hCtxNX
        v hPos hNeg ts hφ hB1 hB2 b
      exact ⟨r.1, by dsimp only [BasisForm.stepWeight]; have := r.2.1; omega, r.2.2.1, r.2.2.2⟩
  | negDnf ts =>
      have htsTrue : ts.any (fun t => t.all (BasisLit.eval v)) = true := by
        dsimp only [BasisForm.eval] at hφ
        cases h : ts.any (fun t => t.all (BasisLit.eval v)) <;> simp [h] at hφ ⊢
      have hB2' : AC02Formula.size.sumSize Γ_ctx + AC02Formula.size.sumSize Δ_ctx +
          ((BasisForm.dnf ts).toAC02 Fs).size + maxF + 2 ≤ maxSz := by
        dsimp only [BasisForm.toAC02, AC02Formula.size] at hB2 ⊢; omega
      have r1 := deriveDnfTrue Fs hFsD hFsNX maxF hFsz Γ_ctx Δ_ctx hCtxD hCtxNX
        v hPos hNeg ts htsTrue hB1 hB2' b
      have r2 := r1.1.1.push (.negL r1.1.2 ((BasisForm.dnf ts).toAC02 Fs) Γ_ctx Δ_ctx) (by
        dsimp only [AC0FregeStep.isValid, ac0FregeGet] at r1 ⊢; rw [r1.2.2.2]; exact decide_eq_true rfl)
        (by dsimp only [AC0FregeStep.sequent, AC0Sequent.depth, AC02Formula.depth.maxDepth,
              AC02Formula.depth]
            have hd := (BasisForm.dnf ts).depth_toAC02_le hFsD
            exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨hd, hCtxD.1⟩, hCtxD.2⟩)
        (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize]
            dsimp only [BasisForm.toAC02] at hB2 ⊢; omega)
      have hl2 := steps_len_of_push r2.2.1
      exact ⟨r2.1, by dsimp only [BasisForm.stepWeight]; have := r1.2.1; omega,
        fun i S hi => ac0FregeGet_mono_push r2.2.1 (r1.2.2.1 i S hi),
        r2.2.2.2⟩

/-- Find a formula in `fs` evaluating to `target` under `v`. -/
private def findEvalForm {m : Nat} (v : Fin m → Bool) (target : Bool) :
    List (BasisForm m) → Option (BasisForm m)
  | [] => none
  | φ :: rest => if φ.eval v == target then some φ else findEvalForm v target rest

private theorem findEvalForm_spec {m : Nat} (v : Fin m → Bool) (target : Bool) :
    ∀ (fs : List (BasisForm m)),
      (∃ φ ∈ fs, φ.eval v = target) →
      ∃ φ, findEvalForm v target fs = some φ ∧ φ ∈ fs ∧ φ.eval v = target
  | [], ⟨_, h, _⟩ => by cases h
  | φ :: rest, hex => by
      dsimp only [findEvalForm]
      cases hφ : (φ.eval v == target) with
      | true => exact ⟨φ, rfl, List.mem_cons_self, beq_iff_eq.mp hφ⟩
      | false =>
          have hne : φ.eval v ≠ target := fun heq => by rw [heq, beq_self_eq_true] at hφ; cases hφ
          have hex' : ∃ ψ ∈ rest, ψ.eval v = target := by
            obtain ⟨ψ, hψ, hev⟩ := hex
            rcases List.mem_cons.mp hψ with rfl | hr
            · exact False.elim (hne hev)
            · exact ⟨ψ, hr, hev⟩
          obtain ⟨ψ, hfind, hmem, hev⟩ := findEvalForm_spec v target rest hex'
          exact ⟨ψ, hfind, List.mem_cons_of_mem _ hmem, hev⟩

/-- Maximum `stepWeight` across a list of `BasisForm m`. -/
def maxBasisWeight {m : Nat} (fs : List (BasisForm m)) : Nat :=
  fs.foldl (fun acc φ => max acc φ.stepWeight) 0

private theorem stepWeight_le_foldl {m : Nat} :
    ∀ (fs : List (BasisForm m)) (acc : Nat) {φ : BasisForm m},
      φ ∈ fs → φ.stepWeight ≤ fs.foldl (fun a ψ => max a ψ.stepWeight) acc
  | [], _, _, h => by cases h
  | ψ :: rest, acc, φ, h => by
      dsimp only [List.foldl_cons]
      have hmono : ∀ (l : List (BasisForm m)) (a : Nat),
          a ≤ l.foldl (fun x y => max x y.stepWeight) a := by
        intro l
        induction l with
        | nil => intro a; exact Nat.le_refl a
        | cons z zs ih =>
            intro a; dsimp only [List.foldl_cons]
            exact Nat.le_trans (Nat.le_max_left a z.stepWeight) (ih _)
      rcases List.mem_cons.mp h with rfl | hr
      · exact Nat.le_trans (Nat.le_max_right acc φ.stepWeight) (hmono rest _)
      · exact stepWeight_le_foldl rest _ hr

/-- Recursive binary case-split tree over `Fs[k], ..., Fs[m - 1]`. -/
private def basisTautLoop {m n d_b maxSz : Nat} (Fs : Fin m → AC02Formula n)
    (hFsD : ∀ j, (Fs j).depth ≤ d_b) (hFsNX : ∀ j, (Fs j).hasNoXor = true)
    (maxF : Nat) (hFsz : ∀ j, (Fs j).size ≤ maxF)
    (Γ Δ : List (BasisForm m))
    (hVal : ∀ v : Fin m → Bool, (∀ φ ∈ Γ, φ.eval v = true) → ∃ ψ ∈ Δ, ψ.eval v = true)
    (W : Nat) (hWΓ : ∀ φ ∈ Γ, φ.stepWeight ≤ W) (hWΔ : ∀ ψ ∈ Δ, ψ.stepWeight ≤ W)
    (maxFormSz : Nat)
    (hSzΓ : ∀ φ ∈ Γ, (φ.toAC02 Fs).size ≤ maxFormSz)
    (hSzΔ : ∀ ψ ∈ Δ, (ψ.toAC02 Fs).size ≤ maxFormSz)
    (hB1 : 2 * maxF + 1 ≤ maxSz) :
    ∀ (rem : Nat), rem ≤ m →
      ∀ (L R : List (AC02Formula n)) (v : Fin m → Bool),
      (∀ φ ∈ Γ, φ.toAC02 Fs ∈ L) → (∀ ψ ∈ Δ, ψ.toAC02 Fs ∈ R) →
      (∀ j : Fin m, j.val < m - rem → v j = true → Fs j ∈ L) →
      (∀ j : Fin m, j.val < m - rem → v j = false → Fs j ∈ R) →
      AC02Formula.depth.maxDepth L ≤ d_b + 2 →
      AC02Formula.depth.maxDepth R ≤ d_b + 2 →
      (∀ f ∈ L, f.hasNoXor = true) → (∀ f ∈ R, f.hasNoXor = true) →
      AC02Formula.size.sumSize L + AC02Formula.size.sumSize R +
        rem * maxF + maxFormSz + maxF + 2 ≤ maxSz →
      ∀ (b : AC0FregeBuilder ([] : CNF n) (d_b + 2) maxSz),
      { p : AC0FregeBuilder ([] : CNF n) (d_b + 2) maxSz × Nat //
        p.1.steps.length + 1 ≤ b.steps.length + 2 ^ rem * (W + 3) ∧
        (∀ i S, ac0FregeGet (ac0FregeRun [] b.steps) i = some S →
          ac0FregeGet (ac0FregeRun [] p.1.steps) i = some S) ∧
        ac0FregeGet (ac0FregeRun [] p.1.steps) p.2 = some ⟨L, R⟩ }
  | 0, _, L, R, v, hLSub, hRSub, hPos, hNeg, hLD, hRD, hLNX, hRNX, hSz, b => by
      have hPosAll : ∀ j : Fin m, v j = true → Fs j ∈ L := fun j hv =>
        hPos j (by have := j.isLt; omega) hv
      have hNegAll : ∀ j : Fin m, v j = false → Fs j ∈ R := fun j hv =>
        hNeg j (by have := j.isLt; omega) hv
      cases hAllΓ : Γ.all (fun φ => φ.eval v) with
      | false =>
          have hex : ∃ φ ∈ Γ, φ.eval v = false := by
            clear * - hAllΓ
            induction Γ with
            | nil => simp at hAllΓ
            | cons φ rest ih =>
                simp only [List.all_cons, Bool.and_eq_false_iff] at hAllΓ
                rcases hAllΓ with h1 | h2
                · exact ⟨φ, List.mem_cons_self, h1⟩
                · obtain ⟨ψ, hψ, hev⟩ := ih h2
                  exact ⟨ψ, List.mem_cons_of_mem _ hψ, hev⟩
          have hspec := findEvalForm_spec v false Γ hex
          match hfind : findEvalForm v false Γ with
          | none =>
              exfalso; obtain ⟨_, hs, _, _⟩ := hspec; rw [hfind] at hs; cases hs
          | some φ =>
              have hφ : φ ∈ Γ ∧ φ.eval v = false := by
                obtain ⟨φ', hs, hm, he⟩ := hspec
                rw [hfind] at hs; injection hs with heq; subst heq; exact ⟨hm, he⟩
              have hφSz := hSzΓ φ hφ.1
              have hφW := hWΓ φ hφ.1
              have r1 := deriveFormFalse Fs hFsD hFsNX maxF hFsz L R ⟨hLD, hRD⟩ ⟨hLNX, hRNX⟩
                v hPosAll hNegAll φ hφ.2 hB1 (by omega) b
              have r2 := ac0PushStruct r1.1.1 r1.1.2 ⟨φ.toAC02 Fs :: L, R⟩ r1.2.2.2 L R
                (fun f hf => by
                  rcases List.mem_cons.mp hf with rfl | hr
                  · exact hLSub φ hφ.1
                  · exact hr)
                (fun _ hf => hf) hLNX hRNX
                (by dsimp only [AC0Sequent.depth]; exact Nat.max_le.mpr ⟨hLD, hRD⟩)
                (by dsimp only [AC0Sequent.size]; omega)
              have hl2 := steps_len_of_push r2.2.1
              refine ⟨r2.1, ?_, ?_, r2.2.2.2⟩
              · have := r1.2.1; simp only [Nat.pow_zero, Nat.one_mul]; omega
              · intro i S hi; exact ac0FregeGet_mono_push r2.2.1 (r1.2.2.1 i S hi)
      | true =>
          have hallT : ∀ φ ∈ Γ, φ.eval v = true := List.all_eq_true.mp hAllΓ
          have hex : ∃ ψ ∈ Δ, ψ.eval v = true := hVal v hallT
          have hspec := findEvalForm_spec v true Δ hex
          match hfind : findEvalForm v true Δ with
          | none =>
              exfalso; obtain ⟨_, hs, _, _⟩ := hspec; rw [hfind] at hs; cases hs
          | some ψ =>
              have hψ : ψ ∈ Δ ∧ ψ.eval v = true := by
                obtain ⟨ψ', hs, hm, he⟩ := hspec
                rw [hfind] at hs; injection hs with heq; subst heq; exact ⟨hm, he⟩
              have hψSz := hSzΔ ψ hψ.1
              have hψW := hWΔ ψ hψ.1
              have r1 := deriveFormTrue Fs hFsD hFsNX maxF hFsz L R ⟨hLD, hRD⟩ ⟨hLNX, hRNX⟩
                v hPosAll hNegAll ψ hψ.2 hB1 (by omega) b
              have r2 := ac0PushStruct r1.1.1 r1.1.2 ⟨L, ψ.toAC02 Fs :: R⟩ r1.2.2.2 L R
                (fun _ hf => hf)
                (fun f hf => by
                  rcases List.mem_cons.mp hf with rfl | hr
                  · exact hRSub ψ hψ.1
                  · exact hr)
                hLNX hRNX
                (by dsimp only [AC0Sequent.depth]; exact Nat.max_le.mpr ⟨hLD, hRD⟩)
                (by dsimp only [AC0Sequent.size]; omega)
              have hl2 := steps_len_of_push r2.2.1
              refine ⟨r2.1, ?_, ?_, r2.2.2.2⟩
              · have := r1.2.1; simp only [Nat.pow_zero, Nat.one_mul]; omega
              · intro i S hi; exact ac0FregeGet_mono_push r2.2.1 (r1.2.2.1 i S hi)
  | rem + 1, hrem, L, R, v, hLSub, hRSub, hPos, hNeg, hLD, hRD, hLNX, hRNX, hSz, b => by
      let idx : Fin m := ⟨m - (rem + 1), by omega⟩
      let F := Fs idx
      have hFD : F.depth ≤ d_b + 2 := Nat.le_trans (hFsD idx) (by omega)
      have hFSz : F.size ≤ maxF := hFsz idx
      have hFNX : F.hasNoXor = true := hFsNX idx
      let vT : Fin m → Bool := fun j => if j = idx then true else v j
      let vF : Fin m → Bool := fun j => if j = idx then false else v j
      have hSzNext : AC02Formula.size.sumSize L + AC02Formula.size.sumSize R + F.size +
          rem * maxF + maxFormSz + maxF + 2 ≤ maxSz := by
        have hm : (rem + 1) * maxF = rem * maxF + maxF := by rw [Nat.add_mul, Nat.one_mul]
        omega
      -- Left branch: `F :: L ⇒ R` (`v idx = true`)
      have rT := basisTautLoop Fs hFsD hFsNX maxF hFsz Γ Δ hVal W hWΓ hWΔ maxFormSz hSzΓ hSzΔ hB1
        rem (by omega) (F :: L) R vT
        (fun φ hφ => List.mem_cons_of_mem _ (hLSub φ hφ)) hRSub
        (fun j hj hvT => by
          dsimp only [vT] at hvT
          by_cases heq : j = idx
          · subst heq; exact List.mem_cons_self
          · simp only [heq, ↓reduceIte] at hvT
            have hne : j.val ≠ m - (rem + 1) := fun h => heq (Fin.ext h)
            exact List.mem_cons_of_mem _ (hPos j (by omega) hvT))
        (fun j hj hvT => by
          dsimp only [vT] at hvT
          by_cases heq : j = idx
          · simp [heq] at hvT
          · simp only [heq, ↓reduceIte] at hvT
            have hne : j.val ≠ m - (rem + 1) := fun h => heq (Fin.ext h)
            exact hNeg j (by omega) hvT)
        (by dsimp only [AC02Formula.depth.maxDepth]; exact Nat.max_le.mpr ⟨hFD, hLD⟩) hRD
        (fun f hf => by rcases List.mem_cons.mp hf with rfl | hr; exact hFNX; exact hLNX f hr) hRNX
        (by dsimp only [AC02Formula.size.sumSize]; omega) b
      -- Right branch: `L ⇒ F :: R` (`v idx = false`)
      have rF := basisTautLoop Fs hFsD hFsNX maxF hFsz Γ Δ hVal W hWΓ hWΔ maxFormSz hSzΓ hSzΔ hB1
        rem (by omega) L (F :: R) vF
        hLSub (fun ψ hψ => List.mem_cons_of_mem _ (hRSub ψ hψ))
        (fun j hj hvF => by
          dsimp only [vF] at hvF
          by_cases heq : j = idx
          · simp [heq] at hvF
          · simp only [heq, ↓reduceIte] at hvF
            have hne : j.val ≠ m - (rem + 1) := fun h => heq (Fin.ext h)
            exact hPos j (by omega) hvF)
        (fun j hj hvF => by
          dsimp only [vF] at hvF
          by_cases heq : j = idx
          · subst heq; exact List.mem_cons_self
          · simp only [heq, ↓reduceIte] at hvF
            have hne : j.val ≠ m - (rem + 1) := fun h => heq (Fin.ext h)
            exact List.mem_cons_of_mem _ (hNeg j (by omega) hvF))
        hLD (by dsimp only [AC02Formula.depth.maxDepth]; exact Nat.max_le.mpr ⟨hFD, hRD⟩)
        hLNX (fun f hf => by rcases List.mem_cons.mp hf with rfl | hr; exact hFNX; exact hRNX f hr)
        (by dsimp only [AC02Formula.size.sumSize]; omega) rT.1.1
      have hT_in_F : ac0FregeGet (ac0FregeRun [] rF.1.1.steps) rT.1.2 = some ⟨F :: L, R⟩ :=
        rF.2.2.1 _ _ rT.2.2.2
      have rCut := ac0PushCut rF.1.1 rF.1.2 rT.1.2 F L R rF.2.2.2 hT_in_F
        (by dsimp only [AC0Sequent.depth]; exact Nat.max_le.mpr ⟨hLD, hRD⟩)
        (by dsimp only [AC0Sequent.size]; omega)
      have hlC := steps_len_of_push rCut.2.1
      refine ⟨rCut.1, ?_, ?_, rCut.2.2.2⟩
      · have h1 := rT.2.1; have h2 := rF.2.1
        simp only [Nat.pow_succ]
        have hpow : 2 ^ rem * 2 * (W + 3) = 2 ^ rem * (W + 3) + 2 ^ rem * (W + 3) := by
          rw [Nat.mul_comm (2 ^ rem) 2, Nat.mul_assoc, Nat.two_mul]
        omega
      · intro i S hi
        exact ac0FregeGet_mono_push rCut.2.1 (rF.2.2.1 i S (rT.2.2.1 i S hi))

/-- **Generic Constant-Depth Basis Tautology Prover (`ac0DeriveBasisTaut`):**
Any semantically valid sequent `Γ ⇒ Δ` built from depth-2 DNFs, negated DNFs, literals, and
constants over `m` XOR-free basis formulas `Fs` of depth `≤ d_b` and size `≤ maxF` admits an
explicit `AC0FregeBuilder` derivation at depth `≤ d_b + 2` in `< 2 ^ m * (W + 3)` steps. -/
def ac0DeriveBasisTaut {m n d_b maxSz : Nat} (Fs : Fin m → AC02Formula n)
    (hFsD : ∀ j, (Fs j).depth ≤ d_b) (hFsNX : ∀ j, (Fs j).hasNoXor = true)
    (maxF : Nat) (hFsz : ∀ j, (Fs j).size ≤ maxF)
    (Γ Δ : List (BasisForm m))
    (hVal : ∀ v : Fin m → Bool, (∀ φ ∈ Γ, φ.eval v = true) → ∃ ψ ∈ Δ, ψ.eval v = true)
    (W : Nat) (hWΓ : ∀ φ ∈ Γ, φ.stepWeight ≤ W) (hWΔ : ∀ ψ ∈ Δ, ψ.stepWeight ≤ W)
    (maxFormSz : Nat)
    (hSzΓ : ∀ φ ∈ Γ, (φ.toAC02 Fs).size ≤ maxFormSz)
    (hSzΔ : ∀ ψ ∈ Δ, (ψ.toAC02 Fs).size ≤ maxFormSz)
    (hB1 : 2 * maxF + 1 ≤ maxSz)
    (hB2 : AC02Formula.size.sumSize (Γ.map (BasisForm.toAC02 Fs)) +
      AC02Formula.size.sumSize (Δ.map (BasisForm.toAC02 Fs)) +
      m * maxF + maxFormSz + maxF + 2 ≤ maxSz) :
    { b : AC0FregeBuilder ([] : CNF n) (d_b + 2) maxSz //
      b.steps ≠ [] ∧
      b.steps.length ≤ 2 ^ m * (W + 3) ∧
      ac0FregeGet (ac0FregeRun [] b.steps) (b.steps.length - 1) =
        some ⟨Γ.map (BasisForm.toAC02 Fs), Δ.map (BasisForm.toAC02 Fs)⟩ } := by
  have r := basisTautLoop Fs hFsD hFsNX maxF hFsz Γ Δ hVal W hWΓ hWΔ maxFormSz hSzΓ hSzΔ hB1
    m (Nat.le_refl m) (Γ.map (BasisForm.toAC02 Fs)) (Δ.map (BasisForm.toAC02 Fs)) (fun _ => false)
    (fun φ hφ => List.mem_map.mpr ⟨φ, hφ, rfl⟩)
    (fun ψ hψ => List.mem_map.mpr ⟨ψ, hψ, rfl⟩)
    (fun j hj => by omega) (fun j hj => by omega)
    (maxDepth_le_of_forall _ (d_b + 2) fun f hf => by
      obtain ⟨φ, _, rfl⟩ := List.mem_map.mp hf; exact φ.depth_toAC02_le hFsD)
    (maxDepth_le_of_forall _ (d_b + 2) fun f hf => by
      obtain ⟨ψ, _, rfl⟩ := List.mem_map.mp hf; exact ψ.depth_toAC02_le hFsD)
    (fun f hf => by obtain ⟨φ, _, rfl⟩ := List.mem_map.mp hf; exact φ.hasNoXor_toAC02 hFsNX)
    (fun f hf => by obtain ⟨ψ, _, rfl⟩ := List.mem_map.mp hf; exact ψ.hasNoXor_toAC02 hFsNX)
    hB2 (AC0FregeBuilder.empty [] (d_b + 2) maxSz)
  have hget := r.2.2.2
  have hlt : r.1.2 < r.1.1.steps.length := by
    dsimp only [ac0FregeGet] at hget
    have := (List.getElem?_eq_some_iff.mp hget).1
    rw [ac0FregeRun_length, List.length_nil, Nat.zero_add] at this
    exact this
  have hne : r.1.1.steps ≠ [] := fun hnil => by rw [hnil] at hlt; simp at hlt
  -- Ensure the target sequent is at the final line (`r.1.1.steps.length - 1`) via `struct` if needed;
  -- note `r.1.2` is already the last pushed line in `basisTautLoop`, or we push one final copy.
  -- To keep `steps.length + 1 ≤ 2 ^ m * (W + 3)` exact without an extra step, observe `r.1.2` is valid.
  -- Actually `r.1.1` could have `r.1.2` anywhere `< steps.length`; let's simply return `r.1.1` and `r.1.2`
  -- or push one `struct` step (giving `b.steps.length ≤ 2 ^ m * (W + 3)`).
  have rFin := ac0PushStruct r.1.1 r.1.2
    ⟨Γ.map (BasisForm.toAC02 Fs), Δ.map (BasisForm.toAC02 Fs)⟩ hget
    (Γ.map (BasisForm.toAC02 Fs)) (Δ.map (BasisForm.toAC02 Fs))
    (fun _ h => h) (fun _ h => h)
    (fun f hf => by obtain ⟨φ, _, rfl⟩ := List.mem_map.mp hf; exact φ.hasNoXor_toAC02 hFsNX)
    (fun f hf => by obtain ⟨ψ, _, rfl⟩ := List.mem_map.mp hf; exact ψ.hasNoXor_toAC02 hFsNX)
    (by dsimp only [AC0Sequent.depth]
        exact Nat.max_le.mpr
          ⟨maxDepth_le_of_forall _ (d_b + 2) fun f hf => by
              obtain ⟨φ, _, rfl⟩ := List.mem_map.mp hf; exact φ.depth_toAC02_le hFsD,
           maxDepth_le_of_forall _ (d_b + 2) fun f hf => by
              obtain ⟨ψ, _, rfl⟩ := List.mem_map.mp hf; exact ψ.depth_toAC02_le hFsD⟩)
    (by dsimp only [AC0Sequent.size]; omega)
  have hlF := steps_len_of_push rFin.2.1
  have hlen : r.1.1.steps.length + 1 ≤ 2 ^ m * (W + 3) := by
    have := r.2.1; dsimp only [AC0FregeBuilder.empty] at this; simp at this; omega
  have hneF : rFin.1.1.steps ≠ [] := fun hnil => by rw [hnil] at hlF; simp at hlF
  have hlast : rFin.1.1.steps.length - 1 = rFin.1.2 := by rw [rFin.2.2.1]; omega
  refine ⟨rFin.1.1, hneF, ?_, hlast ▸ rFin.2.2.2⟩
  omega

end AC0Toolkit

/-! ## Section 2: Constant-Depth `AC⁰` Carry-Save Addition (`carrySaveAdd`) & Uniqueness -/

section CarrySaveAC0

/-- Semantic evaluation of `BasisForm.toAC02` commutes with `BasisForm.eval`. -/
theorem BasisForm.eval_toAC02 {m n : Nat} (a : Assignment n) (Fs : Fin m → AC02Formula n) :
    ∀ φ : BasisForm m, (φ.toAC02 Fs).eval a = φ.eval (fun j => (Fs j).eval a)
  | .const _ => rfl
  | .atom l => by cases l <;> rfl
  | .dnf ts => by
      dsimp only [BasisForm.toAC02, BasisForm.eval]
      rw [ac02_eval_orList, List.any_map]
      refine List.any_congr rfl fun t => ?_
      dsimp only [Function.comp_apply]
      rw [ac02_eval_andList, List.all_map]
      exact List.all_congr rfl fun l => by cases l <;> rfl
  | .negDnf ts => by
      dsimp only [BasisForm.toAC02, BasisForm.eval, AC02Formula.eval]
      congr 1
      change (AC02Formula.orList (ts.map fun t => .andList (t.map (BasisLit.toAC02 Fs)))).eval a = _
      rw [ac02_eval_orList, List.any_map]
      refine List.any_congr rfl fun t => ?_
      dsimp only [Function.comp_apply]
      rw [ac02_eval_andList, List.all_map]
      exact List.all_congr rfl fun l => by cases l <;> rfl

/-- Little-endian natural number value of a `W`-bit Boolean vector `f : Fin W → Bool`. -/
def natValBits : ∀ (W : Nat), (Fin W → Bool) → Nat
  | 0, _ => 0
  | W + 1, f => (if f ⟨0, Nat.zero_lt_succ W⟩ then 1 else 0) + 2 * natValBits W (fun i => f i.succ)

/-- Every `W`-bit vector represents a natural number strictly less than `2 ^ W`. -/
theorem natValBits_lt : ∀ (W : Nat) (f : Fin W → Bool), natValBits W f < 2 ^ W
  | 0, _ => by simp [natValBits]
  | W + 1, f => by
      have ih := natValBits_lt W (fun i => f i.succ)
      dsimp only [natValBits]
      rw [Nat.pow_succ]
      cases f ⟨0, Nat.zero_lt_succ W⟩ <;> simp <;> omega

/-- Little-endian `W`-bit binary representation of a natural number `x`. -/
def natToBits (W x : Nat) : Fin W → Bool := fun i => x.testBit i.val

/-- Round-trip law: `natValBits W (natToBits W x) = x % 2 ^ W`. -/
theorem natValBits_natToBits : ∀ (W x : Nat), natValBits W (natToBits W x) = x % 2 ^ W
  | 0, x => by simp [natValBits, Nat.mod_one]
  | W + 1, x => by
      have hsucc : (fun i : Fin W => natToBits (W + 1) x i.succ) = natToBits W (x / 2) := by
        funext i
        dsimp only [natToBits, Fin.succ]
        rw [Nat.testBit_succ]
      dsimp only [natValBits]
      rw [hsucc, natValBits_natToBits W (x / 2)]
      have h0 : natToBits (W + 1) x ⟨0, Nat.zero_lt_succ W⟩ = decide (x % 2 = 1) := by
        dsimp only [natToBits]; rw [Nat.testBit_zero]
      have hdiv : x % 2 ^ (W + 1) = x % 2 + 2 * ((x / 2) % 2 ^ W) := by
        have hq := Nat.div_add_mod (x / 2) (2 ^ W)
        have h2 := Nat.div_add_mod x 2
        have hlt : x % 2 + 2 * ((x / 2) % 2 ^ W) < 2 ^ (W + 1) := by
          have h1 : x % 2 < 2 := Nat.mod_lt x (by decide)
          have h3 : (x / 2) % 2 ^ W < 2 ^ W := Nat.mod_lt _ (Nat.pow_pos (by decide))
          rw [Nat.pow_succ]; omega
        have hmul : 2 ^ (W + 1) * (x / 2 / 2 ^ W) = 2 * (2 ^ W * (x / 2 / 2 ^ W)) := by
          rw [Nat.pow_succ, Nat.mul_comm (2 ^ W) 2, Nat.mul_assoc]
        have heq : x = 2 ^ (W + 1) * ((x / 2) / 2 ^ W) + (x % 2 + 2 * ((x / 2) % 2 ^ W)) := by
          rw [hmul]; omega
        conv_lhs => rw [heq]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
      rw [h0, hdiv]
      have hlt : x % 2 < 2 := Nat.mod_lt x (by decide)
      cases hm : x % 2 with
      | zero => simp
      | succ m =>
          have hm0 : m = 0 := by omega
          subst hm0; simp

/-- Full-adder sum bit `a ⊕ b ⊕ c` (XOR-free truth function). -/
def csaSumBool (a b c : Bool) : Bool := xor (xor a b) c

/-- Full-adder carry bit `Maj(a, b, c)`. -/
def csaCarryBool (a b c : Bool) : Bool := (a && b) || (a && c) || (b && c)

/-- Exact single-bit carry-save arithmetic conservation law. -/
theorem csa_arith_bit (a b c : Bool) :
    (if csaSumBool a b c then 1 else 0) + 2 * (if csaCarryBool a b c then 1 else 0) =
      (if a then 1 else 0) + (if b then 1 else 0) + (if c then 1 else 0) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- Constant-depth carry-save addition reducing three `W`-bit binary numbers `(a, b, c)` into
two binary numbers `(sum, carry)` where `carry` has weight `2` per bit position. -/
def carrySaveAddBool (W : Nat) (a b c : Fin W → Bool) : (Fin W → Bool) × (Fin W → Bool) :=
  (fun i => csaSumBool (a i) (b i) (c i), fun i => csaCarryBool (a i) (b i) (c i))

/-- **Carry-Save Arithmetic Conservation Theorem:**
For all `W`-bit binary vectors `a, b, c`, the carry-save pair `(s, t) = carrySaveAddBool W a b c`
satisfies `natValBits W s + 2 * natValBits W t = natValBits W a + natValBits W b + natValBits W c`. -/
theorem natValBits_carrySaveAdd : ∀ (W : Nat) (a b c : Fin W → Bool),
    natValBits W (carrySaveAddBool W a b c).1 + 2 * natValBits W (carrySaveAddBool W a b c).2 =
      natValBits W a + natValBits W b + natValBits W c
  | 0, _, _, _ => rfl
  | W + 1, a, b, c => by
      have ih := natValBits_carrySaveAdd W (fun i => a i.succ) (fun i => b i.succ) (fun i => c i.succ)
      have hb := csa_arith_bit (a ⟨0, Nat.zero_lt_succ W⟩) (b ⟨0, Nat.zero_lt_succ W⟩)
        (c ⟨0, Nat.zero_lt_succ W⟩)
      dsimp only [carrySaveAddBool, natValBits] at ih ⊢
      omega

/-- XOR-free depth-2 `BasisForm 2` encoding the biconditional `x₀ ↔ x₁`. -/
def iffBasisForm : BasisForm 2 :=
  .dnf [[.pos ⟨0, by decide⟩, .pos ⟨1, by decide⟩],
        [.neg ⟨0, by decide⟩, .neg ⟨1, by decide⟩]]

/-- Concrete XOR-free depth-2 `AC02Formula n` encoding `φ ↔ ψ`. -/
def ac0Iff {n : Nat} (φ ψ : AC02Formula n) : AC02Formula n :=
  iffBasisForm.toAC02 fun j => match j.val with | 0 => φ | _ => ψ

/-- Semantic evaluation of `ac0Iff`. -/
theorem ac0Iff_eval {n : Nat} (a : Assignment n) (φ ψ : AC02Formula n) :
    (ac0Iff φ ψ).eval a = (φ.eval a == ψ.eval a) := by
  dsimp only [ac0Iff]
  rw [BasisForm.eval_toAC02]
  simp only [iffBasisForm, BasisForm.eval, BasisLit.eval, List.any_cons, List.any_nil,
    List.all_cons, List.all_nil]
  cases φ.eval a <;> cases ψ.eval a <;> rfl

/-- Depth bound of `ac0Iff`: at most `max φ.depth ψ.depth + 2`. -/
theorem ac0Iff_depth_le {n : Nat} (φ ψ : AC02Formula n) :
    (ac0Iff φ ψ).depth ≤ max φ.depth ψ.depth + 2 :=
  iffBasisForm.depth_toAC02_le fun j => by
    fin_cases j
    · exact Nat.le_max_left _ _
    · exact Nat.le_max_right _ _

/-- XOR-freeness of `ac0Iff`. -/
theorem ac0Iff_hasNoXor {n : Nat} {φ ψ : AC02Formula n}
    (h1 : φ.hasNoXor = true) (h2 : ψ.hasNoXor = true) : (ac0Iff φ ψ).hasNoXor = true :=
  iffBasisForm.hasNoXor_toAC02 fun j => by fin_cases j <;> simp [h1, h2]

/-- Size bound of `ac0Iff` on size-`≤ 2` atoms. -/
theorem ac0Iff_size_le_15 {n : Nat} {φ ψ : AC02Formula n} (h1 : φ.size ≤ 2) (h2 : ψ.size ≤ 2) :
    (ac0Iff φ ψ).size ≤ 15 := by
  simp only [ac0Iff, iffBasisForm, BasisForm.toAC02, BasisLit.toAC02,
    List.map_cons, List.map_nil, AC02Formula.size, AC02Formula.size.sumSize]
  omega

/-- XOR-free depth-2 `BasisForm 3` encoding the carry-save sum bit `a ⊕ b ⊕ c`. -/
def csaSumBasis : BasisForm 3 :=
  .dnf [[.pos ⟨0, by decide⟩, .neg ⟨1, by decide⟩, .neg ⟨2, by decide⟩],
        [.neg ⟨0, by decide⟩, .pos ⟨1, by decide⟩, .neg ⟨2, by decide⟩],
        [.neg ⟨0, by decide⟩, .neg ⟨1, by decide⟩, .pos ⟨2, by decide⟩],
        [.pos ⟨0, by decide⟩, .pos ⟨1, by decide⟩, .pos ⟨2, by decide⟩]]

/-- XOR-free depth-2 `BasisForm 3` encoding the carry-save carry bit `Maj(a, b, c)`. -/
def csaCarryBasis : BasisForm 3 :=
  .dnf [[.pos ⟨0, by decide⟩, .pos ⟨1, by decide⟩],
        [.pos ⟨0, by decide⟩, .pos ⟨2, by decide⟩],
        [.pos ⟨1, by decide⟩, .pos ⟨2, by decide⟩]]

/-- Concrete XOR-free `AC⁰` (depth `≤ max + 2`) formula computing `csaSumBool`. -/
def csaSumAC0 {n : Nat} (a b c : AC02Formula n) : AC02Formula n :=
  csaSumBasis.toAC02 fun j => match j.val with | 0 => a | 1 => b | _ => c

/-- Concrete XOR-free `AC⁰` (depth `≤ max + 2`) formula computing `csaCarryBool`. -/
def csaCarryAC0 {n : Nat} (a b c : AC02Formula n) : AC02Formula n :=
  csaCarryBasis.toAC02 fun j => match j.val with | 0 => a | 1 => b | _ => c

/-- Semantic evaluation of `csaSumAC0`. -/
theorem csaSumAC0_eval {n : Nat} (ρ : Assignment n) (a b c : AC02Formula n) :
    (csaSumAC0 a b c).eval ρ = csaSumBool (a.eval ρ) (b.eval ρ) (c.eval ρ) := by
  dsimp only [csaSumAC0]
  rw [BasisForm.eval_toAC02]
  simp only [csaSumBasis, BasisForm.eval, BasisLit.eval, csaSumBool, List.any_cons, List.any_nil,
    List.all_cons, List.all_nil]
  cases a.eval ρ <;> cases b.eval ρ <;> cases c.eval ρ <;> rfl

/-- Semantic evaluation of `csaCarryAC0`. -/
theorem csaCarryAC0_eval {n : Nat} (ρ : Assignment n) (a b c : AC02Formula n) :
    (csaCarryAC0 a b c).eval ρ = csaCarryBool (a.eval ρ) (b.eval ρ) (c.eval ρ) := by
  dsimp only [csaCarryAC0]
  rw [BasisForm.eval_toAC02]
  simp only [csaCarryBasis, BasisForm.eval, BasisLit.eval, csaCarryBool, List.any_cons, List.any_nil,
    List.all_cons, List.all_nil]
  cases a.eval ρ <;> cases b.eval ρ <;> cases c.eval ρ <;> rfl

/-- Depth-2 `BasisForm 4` checking `s ↔ csaSumBool a b c` (all 8 valid truth-table rows). -/
def csaSumEqBasis : BasisForm 4 :=
  .dnf [[.neg ⟨0, by decide⟩, .neg ⟨1, by decide⟩, .neg ⟨2, by decide⟩, .neg ⟨3, by decide⟩],
        [.pos ⟨0, by decide⟩, .neg ⟨1, by decide⟩, .neg ⟨2, by decide⟩, .pos ⟨3, by decide⟩],
        [.neg ⟨0, by decide⟩, .pos ⟨1, by decide⟩, .neg ⟨2, by decide⟩, .pos ⟨3, by decide⟩],
        [.pos ⟨0, by decide⟩, .pos ⟨1, by decide⟩, .neg ⟨2, by decide⟩, .neg ⟨3, by decide⟩],
        [.neg ⟨0, by decide⟩, .neg ⟨1, by decide⟩, .pos ⟨2, by decide⟩, .pos ⟨3, by decide⟩],
        [.pos ⟨0, by decide⟩, .neg ⟨1, by decide⟩, .pos ⟨2, by decide⟩, .neg ⟨3, by decide⟩],
        [.neg ⟨0, by decide⟩, .pos ⟨1, by decide⟩, .pos ⟨2, by decide⟩, .neg ⟨3, by decide⟩],
        [.pos ⟨0, by decide⟩, .pos ⟨1, by decide⟩, .pos ⟨2, by decide⟩, .pos ⟨3, by decide⟩]]

/-- Depth-2 `BasisForm 4` checking `t ↔ csaCarryBool a b c` (all 8 valid truth-table rows). -/
def csaCarryEqBasis : BasisForm 4 :=
  .dnf [[.neg ⟨0, by decide⟩, .neg ⟨1, by decide⟩, .neg ⟨2, by decide⟩, .neg ⟨3, by decide⟩],
        [.pos ⟨0, by decide⟩, .neg ⟨1, by decide⟩, .neg ⟨2, by decide⟩, .neg ⟨3, by decide⟩],
        [.neg ⟨0, by decide⟩, .pos ⟨1, by decide⟩, .neg ⟨2, by decide⟩, .neg ⟨3, by decide⟩],
        [.pos ⟨0, by decide⟩, .pos ⟨1, by decide⟩, .neg ⟨2, by decide⟩, .pos ⟨3, by decide⟩],
        [.neg ⟨0, by decide⟩, .neg ⟨1, by decide⟩, .pos ⟨2, by decide⟩, .neg ⟨3, by decide⟩],
        [.pos ⟨0, by decide⟩, .neg ⟨1, by decide⟩, .pos ⟨2, by decide⟩, .pos ⟨3, by decide⟩],
        [.neg ⟨0, by decide⟩, .pos ⟨1, by decide⟩, .pos ⟨2, by decide⟩, .pos ⟨3, by decide⟩],
        [.pos ⟨0, by decide⟩, .pos ⟨1, by decide⟩, .pos ⟨2, by decide⟩, .pos ⟨3, by decide⟩]]

/-- Concrete depth-2 XOR-free `AC⁰` check `s ↔ a ⊕ b ⊕ c`. -/
def csaSumCheckAC0 {n : Nat} (a b c s : AC02Formula n) : AC02Formula n :=
  csaSumEqBasis.toAC02 fun j => match j.val with | 0 => a | 1 => b | 2 => c | _ => s

/-- Concrete depth-2 XOR-free `AC⁰` check `t ↔ Maj(a, b, c)`. -/
def csaCarryCheckAC0 {n : Nat} (a b c t : AC02Formula n) : AC02Formula n :=
  csaCarryEqBasis.toAC02 fun j => match j.val with | 0 => a | 1 => b | 2 => c | _ => t

/-- Semantic specification of `csaSumCheckAC0`. -/
theorem csaSumCheckAC0_eval {n : Nat} (ρ : Assignment n) (a b c s : AC02Formula n) :
    (csaSumCheckAC0 a b c s).eval ρ = (s.eval ρ == csaSumBool (a.eval ρ) (b.eval ρ) (c.eval ρ)) := by
  dsimp only [csaSumCheckAC0]
  rw [BasisForm.eval_toAC02]
  simp only [csaSumEqBasis, BasisForm.eval, BasisLit.eval, csaSumBool, List.any_cons, List.any_nil,
    List.all_cons, List.all_nil]
  cases a.eval ρ <;> cases b.eval ρ <;> cases c.eval ρ <;> cases s.eval ρ <;> rfl

/-- Semantic specification of `csaCarryCheckAC0`. -/
theorem csaCarryCheckAC0_eval {n : Nat} (ρ : Assignment n) (a b c t : AC02Formula n) :
    (csaCarryCheckAC0 a b c t).eval ρ = (t.eval ρ == csaCarryBool (a.eval ρ) (b.eval ρ) (c.eval ρ)) := by
  dsimp only [csaCarryCheckAC0]
  rw [BasisForm.eval_toAC02]
  simp only [csaCarryEqBasis, BasisForm.eval, BasisLit.eval, csaCarryBool, List.any_cons,
    List.any_nil, List.all_cons, List.all_nil]
  cases a.eval ρ <;> cases b.eval ρ <;> cases c.eval ρ <;> cases t.eval ρ <;> rfl

/-- Embed a `BasisLit m₁` into `BasisLit m₂` along `f : Fin m₁ → Fin m₂`. -/
def BasisLit.mapFin {m₁ m₂ : Nat} (f : Fin m₁ → Fin m₂) : BasisLit m₁ → BasisLit m₂
  | .pos j => .pos (f j)
  | .neg j => .neg (f j)

/-- Embed a `BasisForm m₁` into `BasisForm m₂` along `f : Fin m₁ → Fin m₂`. -/
def BasisForm.mapFin {m₁ m₂ : Nat} (f : Fin m₁ → Fin m₂) : BasisForm m₁ → BasisForm m₂
  | .const b => .const b
  | .atom l => .atom (l.mapFin f)
  | .dnf ts => .dnf (ts.map fun t => t.map (BasisLit.mapFin f))
  | .negDnf ts => .negDnf (ts.map fun t => t.map (BasisLit.mapFin f))

/-- Semantic functoriality of `BasisForm.mapFin`. -/
theorem BasisForm.eval_mapFin {m₁ m₂ : Nat} (f : Fin m₁ → Fin m₂) (v : Fin m₂ → Bool) :
    ∀ φ : BasisForm m₁, (φ.mapFin f).eval v = φ.eval (fun j => v (f j))
  | .const _ => rfl
  | .atom l => by cases l <;> rfl
  | .dnf ts => by
      dsimp only [BasisForm.mapFin, BasisForm.eval]
      rw [List.any_map]
      refine List.any_congr rfl fun t => ?_
      dsimp only [Function.comp_apply]
      rw [List.all_map]
      exact List.all_congr rfl fun l => by cases l <;> rfl
  | .negDnf ts => by
      dsimp only [BasisForm.mapFin, BasisForm.eval]
      congr 1; rw [List.any_map]
      refine List.any_congr rfl fun t => ?_
      dsimp only [Function.comp_apply]
      rw [List.all_map]
      exact List.all_congr rfl fun l => by cases l <;> rfl

/-- Realization functoriality of `BasisForm.mapFin`. -/
theorem BasisForm.toAC02_mapFin {m₁ m₂ n : Nat} (f : Fin m₁ → Fin m₂)
    (Fs : Fin m₂ → AC02Formula n) :
    ∀ φ : BasisForm m₁, (φ.mapFin f).toAC02 Fs = φ.toAC02 (fun j => Fs (f j))
  | .const _ => rfl
  | .atom l => by cases l <;> rfl
  | .dnf ts => by
      dsimp only [BasisForm.mapFin, BasisForm.toAC02]
      rw [List.map_map]; congr 1; apply List.map_congr_left; intro t _
      dsimp only [Function.comp_apply]; rw [List.map_map]; congr 1
      apply List.map_congr_left; intro l _; cases l <;> rfl
  | .negDnf ts => by
      dsimp only [BasisForm.mapFin, BasisForm.toAC02]
      rw [List.map_map]; congr 2; apply List.map_congr_left; intro t _
      dsimp only [Function.comp_apply]; rw [List.map_map]; congr 1
      apply List.map_congr_left; intro l _; cases l <;> rfl

/-- Unified constant-depth `AC⁰_2`-Frege builder for any 4-variable deterministic Boolean gate
constraint (`csaSumEqBasis`, `csaCarryEqBasis`, or cancellation `s ↔ s' ∧ a ↔ a' ∧ c ↔ c' ⇒ b ↔ b'`). -/
def ac0Frege_gate4_congr_builder {n : Nat} {cnf : CNF n} {maxSz : Nat} (hMax : 500 ≤ maxSz)
    (gateForm : BasisForm 4) (hWeight : gateForm.stepWeight ≤ 137)
    (hGateSz : ∀ (Fs : Fin 8 → AC02Formula n) (f : Fin 4 → Fin 8),
      (∀ j, (Fs j).size ≤ 2) → ((gateForm.mapFin f).toAC02 Fs).size ≤ 110)
    (hDet : ∀ (a0 b0 c0 o0 a1 b1 c1 o1 : Bool),
      a0 = a1 → b0 = b1 → c0 = c1 →
      gateForm.eval (fun j => match j.val with | 0 => a0 | 1 => b0 | 2 => c0 | _ => o0) = true →
      gateForm.eval (fun j => match j.val with | 0 => a1 | 1 => b1 | 2 => c1 | _ => o1) = true →
      o0 = o1)
    (a b c o a' b' c' o' : AC02Formula n)
    (hD : a.depth = 0 ∧ b.depth = 0 ∧ c.depth = 0 ∧ o.depth = 0 ∧
      a'.depth = 0 ∧ b'.depth = 0 ∧ c'.depth = 0 ∧ o'.depth = 0)
    (hNX : a.hasNoXor = true ∧ b.hasNoXor = true ∧ c.hasNoXor = true ∧ o.hasNoXor = true ∧
      a'.hasNoXor = true ∧ b'.hasNoXor = true ∧ c'.hasNoXor = true ∧ o'.hasNoXor = true)
    (hSz : a.size ≤ 2 ∧ b.size ≤ 2 ∧ c.size ≤ 2 ∧ o.size ≤ 2 ∧
      a'.size ≤ 2 ∧ b'.size ≤ 2 ∧ c'.size ≤ 2 ∧ o'.size ≤ 2) :
    { bld : AC0FregeBuilder cnf 2 maxSz //
      bld.steps ≠ [] ∧
      bld.steps.length ≤ 256 * 140 ∧
      ac0FregeGet (ac0FregeRun [] bld.steps) (bld.steps.length - 1) =
        some ⟨[ac0Iff a a', ac0Iff b b', ac0Iff c c',
          gateForm.toAC02 (fun j => match j.val with | 0 => a | 1 => b | 2 => c | _ => o),
          gateForm.toAC02 (fun j => match j.val with | 0 => a' | 1 => b' | 2 => c' | _ => o')],
         [ac0Iff o o']⟩ } := by
  let Fs : Fin 8 → AC02Formula n := fun j =>
    match j.val with
    | 0 => a | 1 => b | 2 => c | 3 => o
    | 4 => a' | 5 => b' | 6 => c' | _ => o'
  let fAA : Fin 2 → Fin 8 := fun j => if j.val = 0 then ⟨0, by decide⟩ else ⟨4, by decide⟩
  let fBB : Fin 2 → Fin 8 := fun j => if j.val = 0 then ⟨1, by decide⟩ else ⟨5, by decide⟩
  let fCC : Fin 2 → Fin 8 := fun j => if j.val = 0 then ⟨2, by decide⟩ else ⟨6, by decide⟩
  let fOO : Fin 2 → Fin 8 := fun j => if j.val = 0 then ⟨3, by decide⟩ else ⟨7, by decide⟩
  let fL : Fin 4 → Fin 8 := fun j => ⟨j.val, by omega⟩
  let fR : Fin 4 → Fin 8 := fun j => ⟨j.val + 4, by omega⟩
  let Γ : List (BasisForm 8) :=
    [iffBasisForm.mapFin fAA, iffBasisForm.mapFin fBB, iffBasisForm.mapFin fCC,
     gateForm.mapFin fL, gateForm.mapFin fR]
  let Δ : List (BasisForm 8) := [iffBasisForm.mapFin fOO]
  have hVal : ∀ v : Fin 8 → Bool, (∀ φ ∈ Γ, φ.eval v = true) → ∃ ψ ∈ Δ, ψ.eval v = true := by
    intro v hall
    refine ⟨iffBasisForm.mapFin fOO, List.mem_cons_self, ?_⟩
    have h0 := hall (iffBasisForm.mapFin fAA) (by simp [Γ])
    have h1 := hall (iffBasisForm.mapFin fBB) (by simp [Γ])
    have h2 := hall (iffBasisForm.mapFin fCC) (by simp [Γ])
    have h3 := hall (gateForm.mapFin fL) (by simp [Γ])
    have h4 := hall (gateForm.mapFin fR) (by simp [Γ])
    rw [BasisForm.eval_mapFin] at h0 h1 h2 h3 h4 ⊢
    have hiff_eq : ∀ u w : Bool,
        iffBasisForm.eval (fun j => if j.val = 0 then u else w) = true ↔ u = w := by
      intro u w; cases u <;> cases w <;> decide
    have haEq : v ⟨0, by decide⟩ = v ⟨4, by decide⟩ := (hiff_eq _ _).mp h0
    have hbEq : v ⟨1, by decide⟩ = v ⟨5, by decide⟩ := (hiff_eq _ _).mp h1
    have hcEq : v ⟨2, by decide⟩ = v ⟨6, by decide⟩ := (hiff_eq _ _).mp h2
    have hL_eq : (fun j : Fin 4 => v (fL j)) =
        (fun j : Fin 4 => match j.val with
          | 0 => v ⟨0, by decide⟩ | 1 => v ⟨1, by decide⟩
          | 2 => v ⟨2, by decide⟩ | _ => v ⟨3, by decide⟩) := by
      funext j; fin_cases j <;> rfl
    have hR_eq : (fun j : Fin 4 => v (fR j)) =
        (fun j : Fin 4 => match j.val with
          | 0 => v ⟨4, by decide⟩ | 1 => v ⟨5, by decide⟩
          | 2 => v ⟨6, by decide⟩ | _ => v ⟨7, by decide⟩) := by
      funext j; fin_cases j <;> rfl
    rw [hL_eq] at h3; rw [hR_eq] at h4
    have hoEq := hDet _ _ _ _ _ _ _ _ haEq hbEq hcEq h3 h4
    exact (hiff_eq _ _).mpr hoEq
  have hFsD : ∀ j : Fin 8, (Fs j).depth ≤ 0 := fun j => by fin_cases j <;> simp [Fs, hD]
  have hFsNX : ∀ j : Fin 8, (Fs j).hasNoXor = true := fun j => by fin_cases j <;> simp [Fs, hNX]
  have hFsz : ∀ j : Fin 8, (Fs j).size ≤ 2 := fun j => by fin_cases j <;> simp [Fs, hSz]
  have hIffSz : ∀ f : Fin 2 → Fin 8, ((iffBasisForm.mapFin f).toAC02 Fs).size ≤ 15 := fun f => by
    rw [BasisForm.toAC02_mapFin]
    have h0 := hFsz (f ⟨0, by decide⟩); have h1 := hFsz (f ⟨1, by decide⟩)
    have heq : iffBasisForm.toAC02 (fun j => Fs (f j)) =
        ac0Iff (Fs (f ⟨0, by decide⟩)) (Fs (f ⟨1, by decide⟩)) := by
      dsimp only [ac0Iff]; congr 1; funext j; fin_cases j <;> rfl
    rw [heq]; exact ac0Iff_size_le_15 h0 h1
  have hLsz := hGateSz Fs fL hFsz
  have hRsz := hGateSz Fs fR hFsz
  have hFormSz : ∀ φ ∈ Γ ++ Δ, (φ.toAC02 Fs).size ≤ 110 := by
    intro φ hφ
    simp only [Γ, Δ, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hφ
    rcases hφ with (rfl | rfl | rfl | rfl | rfl) | rfl
    · exact Nat.le_trans (hIffSz fAA) (by decide)
    · exact Nat.le_trans (hIffSz fBB) (by decide)
    · exact Nat.le_trans (hIffSz fCC) (by decide)
    · exact hLsz
    · exact hRsz
    · exact Nat.le_trans (hIffSz fOO) (by decide)
  have hExactSum : AC02Formula.size.sumSize (Γ.map (BasisForm.toAC02 Fs)) +
      AC02Formula.size.sumSize (Δ.map (BasisForm.toAC02 Fs)) + 8 * 2 + 110 + 2 + 2 ≤ maxSz := by
    have hAA := hIffSz fAA; have hBB := hIffSz fBB; have hCC := hIffSz fCC; have hOO := hIffSz fOO
    simp only [Γ, Δ, List.map_cons, List.map_nil, AC02Formula.size.sumSize]
    omega
  have hMapW : ∀ {m₁ : Nat} (f : Fin m₁ → Fin 8) (φ : BasisForm m₁),
      (φ.mapFin f).stepWeight = φ.stepWeight := fun f φ => by
    cases φ with
    | const _ | atom _ => rfl
    | dnf ts =>
        dsimp only [BasisForm.mapFin, BasisForm.stepWeight]
        simp only [List.length_map, List.map_map]
        have hlen : List.map (List.length ∘ fun t => List.map (BasisLit.mapFin f) t) ts =
            ts.map List.length := by
          apply List.map_congr_left; intro t _; simp
        rw [hlen]
    | negDnf ts =>
        dsimp only [BasisForm.mapFin, BasisForm.stepWeight]
        simp only [List.length_map, List.map_map]
        have hlen : List.map (List.length ∘ fun t => List.map (BasisLit.mapFin f) t) ts =
            ts.map List.length := by
          apply List.map_congr_left; intro t _; simp
        rw [hlen]
  have r := ac0DeriveBasisTaut (d_b := 0) (maxSz := maxSz) Fs hFsD hFsNX 2 hFsz Γ Δ hVal 137
    (fun φ hφ => by
      simp only [Γ, List.mem_cons, List.not_mem_nil, or_false] at hφ
      rcases hφ with rfl | rfl | rfl | rfl | rfl
      · rw [hMapW]; decide
      · rw [hMapW]; decide
      · rw [hMapW]; decide
      · rw [hMapW]; exact hWeight
      · rw [hMapW]; exact hWeight)
    (fun ψ hψ => by
      simp only [Δ, List.mem_singleton] at hψ; subst hψ; rw [hMapW]; decide)
    110 (fun φ hφ => hFormSz φ (List.mem_append_left _ hφ))
    (fun ψ hψ => hFormSz ψ (List.mem_append_right _ hψ))
    (by omega) hExactSum
  have hIffEq : ∀ (x y : AC02Formula n) (f : Fin 2 → Fin 8),
      Fs (f ⟨0, by decide⟩) = x → Fs (f ⟨1, by decide⟩) = y →
      (iffBasisForm.mapFin f).toAC02 Fs = ac0Iff x y := by
    intro x y f h0 h1
    rw [BasisForm.toAC02_mapFin]; dsimp only [ac0Iff]; congr 1; funext j
    fin_cases j
    · exact h0
    · exact h1
  have hGateEq : ∀ (x0 x1 x2 x3 : AC02Formula n) (f : Fin 4 → Fin 8),
      Fs (f ⟨0, by decide⟩) = x0 → Fs (f ⟨1, by decide⟩) = x1 →
      Fs (f ⟨2, by decide⟩) = x2 → Fs (f ⟨3, by decide⟩) = x3 →
      (gateForm.mapFin f).toAC02 Fs =
        gateForm.toAC02 (fun j => match j.val with | 0 => x0 | 1 => x1 | 2 => x2 | _ => x3) := by
    intro x0 x1 x2 x3 f h0 h1 h2 h3
    rw [BasisForm.toAC02_mapFin]; congr 1; funext j
    fin_cases j
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  have hTarget : (⟨Γ.map (BasisForm.toAC02 Fs), Δ.map (BasisForm.toAC02 Fs)⟩ : AC0Sequent n) =
      ⟨[ac0Iff a a', ac0Iff b b', ac0Iff c c',
        gateForm.toAC02 (fun j => match j.val with | 0 => a | 1 => b | 2 => c | _ => o),
        gateForm.toAC02 (fun j => match j.val with | 0 => a' | 1 => b' | 2 => c' | _ => o')],
       [ac0Iff o o']⟩ := by
    simp only [Γ, Δ, List.map_cons, List.map_nil]
    rw [hIffEq a a' fAA rfl rfl, hIffEq b b' fBB rfl rfl, hIffEq c c' fCC rfl rfl,
      hIffEq o o' fOO rfl rfl,
      hGateEq a b c o fL rfl rfl rfl rfl, hGateEq a' b' c' o' fR rfl rfl rfl rfl]
  exact ⟨ac0BuilderLiftCNF cnf r.1, r.2.1, r.2.2.1, hTarget ▸ r.2.2.2⟩

private theorem csa_dnf8_size_le {n : Nat} (ts : List (List (BasisLit 4)))
    (hlen : ts.length = 8) (hw : ∀ u ∈ ts, u.length = 4)
    (Fs : Fin 8 → AC02Formula n) (f : Fin 4 → Fin 8) (hFs : ∀ j, (Fs j).size ≤ 2) :
    (((BasisForm.dnf ts).mapFin f).toAC02 Fs).size ≤ 110 := by
  dsimp only [BasisForm.mapFin, BasisForm.toAC02, AC02Formula.size]
  have h1 := sumSize_le_of_forall
    ((ts.map fun t => t.map (BasisLit.mapFin f)).map fun t =>
      AC02Formula.andList (t.map (BasisLit.toAC02 Fs))) 13 fun g hg => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hg
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
      dsimp only [AC02Formula.size]
      have hs := sumSize_le_of_forall ((u.map (BasisLit.mapFin f)).map (BasisLit.toAC02 Fs)) 3
        fun l hl => by obtain ⟨x, _, rfl⟩ := List.mem_map.mp hl; exact x.size_toAC02_le hFs
      simp only [List.length_map, hw u hu] at hs; omega
  simp only [List.length_map, hlen] at h1; omega

/-- Constant-depth `AC⁰_2`-Frege proof of **carry-save sum-bit congruence**: from `a ↔ a'`,
`b ↔ b'`, `c ↔ c'`, `csaSumCheckAC0 a b c s`, `csaSumCheckAC0 a' b' c' s'`, derives `s ↔ s'`. -/
def ac0Frege_carrySave_sum_unique_builder {n : Nat} {cnf : CNF n} {maxSz : Nat} (hMax : 500 ≤ maxSz)
    (a b c s a' b' c' s' : AC02Formula n)
    (hD : a.depth = 0 ∧ b.depth = 0 ∧ c.depth = 0 ∧ s.depth = 0 ∧
      a'.depth = 0 ∧ b'.depth = 0 ∧ c'.depth = 0 ∧ s'.depth = 0)
    (hNX : a.hasNoXor = true ∧ b.hasNoXor = true ∧ c.hasNoXor = true ∧ s.hasNoXor = true ∧
      a'.hasNoXor = true ∧ b'.hasNoXor = true ∧ c'.hasNoXor = true ∧ s'.hasNoXor = true)
    (hSz : a.size ≤ 2 ∧ b.size ≤ 2 ∧ c.size ≤ 2 ∧ s.size ≤ 2 ∧
      a'.size ≤ 2 ∧ b'.size ≤ 2 ∧ c'.size ≤ 2 ∧ s'.size ≤ 2) :
    { bld : AC0FregeBuilder cnf 2 maxSz //
      bld.steps ≠ [] ∧ bld.steps.length ≤ 256 * 140 ∧
      ac0FregeGet (ac0FregeRun [] bld.steps) (bld.steps.length - 1) =
        some ⟨[ac0Iff a a', ac0Iff b b', ac0Iff c c',
          csaSumCheckAC0 a b c s, csaSumCheckAC0 a' b' c' s'], [ac0Iff s s']⟩ } :=
  ac0Frege_gate4_congr_builder hMax csaSumEqBasis (by decide)
    (fun Fs f hFs => csa_dnf8_size_le _ rfl (fun u hu => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl) Fs f hFs)
    (fun a0 b0 c0 o0 a1 b1 c1 o1 ha hb hc h1 h2 => by
      subst ha; subst hb; subst hc
      cases a0 <;> cases b0 <;> cases c0 <;> cases o0 <;> cases o1 <;>
        simp [csaSumEqBasis, BasisForm.eval, BasisLit.eval] at h1 h2 ⊢)
    a b c s a' b' c' s' hD hNX hSz

/-- Constant-depth `AC⁰_2`-Frege proof of **carry-save carry-bit congruence**: from `a ↔ a'`,
`b ↔ b'`, `c ↔ c'`, `csaCarryCheckAC0 a b c t`, `csaCarryCheckAC0 a' b' c' t'`, derives `t ↔ t'`. -/
def ac0Frege_carrySave_carry_unique_builder {n : Nat} {cnf : CNF n} {maxSz : Nat} (hMax : 500 ≤ maxSz)
    (a b c t a' b' c' t' : AC02Formula n)
    (hD : a.depth = 0 ∧ b.depth = 0 ∧ c.depth = 0 ∧ t.depth = 0 ∧
      a'.depth = 0 ∧ b'.depth = 0 ∧ c'.depth = 0 ∧ t'.depth = 0)
    (hNX : a.hasNoXor = true ∧ b.hasNoXor = true ∧ c.hasNoXor = true ∧ t.hasNoXor = true ∧
      a'.hasNoXor = true ∧ b'.hasNoXor = true ∧ c'.hasNoXor = true ∧ t'.hasNoXor = true)
    (hSz : a.size ≤ 2 ∧ b.size ≤ 2 ∧ c.size ≤ 2 ∧ t.size ≤ 2 ∧
      a'.size ≤ 2 ∧ b'.size ≤ 2 ∧ c'.size ≤ 2 ∧ t'.size ≤ 2) :
    { bld : AC0FregeBuilder cnf 2 maxSz //
      bld.steps ≠ [] ∧ bld.steps.length ≤ 256 * 140 ∧
      ac0FregeGet (ac0FregeRun [] bld.steps) (bld.steps.length - 1) =
        some ⟨[ac0Iff a a', ac0Iff b b', ac0Iff c c',
          csaCarryCheckAC0 a b c t, csaCarryCheckAC0 a' b' c' t'], [ac0Iff t t']⟩ } :=
  ac0Frege_gate4_congr_builder hMax csaCarryEqBasis (by decide)
    (fun Fs f hFs => csa_dnf8_size_le _ rfl (fun u hu => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl) Fs f hFs)
    (fun a0 b0 c0 o0 a1 b1 c1 o1 ha hb hc h1 h2 => by
      subst ha; subst hb; subst hc
      cases a0 <;> cases b0 <;> cases c0 <;> cases o0 <;> cases o1 <;>
        simp [csaCarryEqBasis, BasisForm.eval, BasisLit.eval] at h1 h2 ⊢)
    a b c t a' b' c' t' hD hNX hSz

/-- Standalone `AC0FregeDerivation` packaging `ac0Frege_carrySave_sum_unique_builder`. -/
theorem ac0Frege_carrySave_sum_unique {n : Nat} {cnf : CNF n}
    (a b c s a' b' c' s' : AC02Formula n)
    (hD : a.depth = 0 ∧ b.depth = 0 ∧ c.depth = 0 ∧ s.depth = 0 ∧
      a'.depth = 0 ∧ b'.depth = 0 ∧ c'.depth = 0 ∧ s'.depth = 0)
    (hNX : a.hasNoXor = true ∧ b.hasNoXor = true ∧ c.hasNoXor = true ∧ s.hasNoXor = true ∧
      a'.hasNoXor = true ∧ b'.hasNoXor = true ∧ c'.hasNoXor = true ∧ s'.hasNoXor = true)
    (hSz : a.size ≤ 2 ∧ b.size ≤ 2 ∧ c.size ≤ 2 ∧ s.size ≤ 2 ∧
      a'.size ≤ 2 ∧ b'.size ≤ 2 ∧ c'.size ≤ 2 ∧ s'.size ≤ 2) :
    ∃ π : AC0FregeDerivation cnf 2
      ⟨[ac0Iff a a', ac0Iff b b', ac0Iff c c',
        csaSumCheckAC0 a b c s, csaSumCheckAC0 a' b' c' s'], [ac0Iff s s']⟩,
      π.stepCount ≤ 256 * 140 ∧ π.symbolSize ≤ 256 * 140 * 500 + 1 := by
  have r := ac0Frege_carrySave_sum_unique_builder (cnf := cnf) (Nat.le_refl 500)
    a b c s a' b' c' s' hD hNX hSz
  refine ⟨r.1.toDerivation r.2.1 r.2.2.2, r.2.2.1, ?_⟩
  have hsz := r.1.toDerivation_symbolSize_le r.2.1 r.2.2.2
  have hm := Nat.mul_le_mul_right 500 r.2.2.1
  exact Nat.le_trans hsz (Nat.succ_le_succ hm)

/-- Standalone `AC0FregeDerivation` packaging `ac0Frege_carrySave_carry_unique_builder`. -/
theorem ac0Frege_carrySave_carry_unique {n : Nat} {cnf : CNF n}
    (a b c t a' b' c' t' : AC02Formula n)
    (hD : a.depth = 0 ∧ b.depth = 0 ∧ c.depth = 0 ∧ t.depth = 0 ∧
      a'.depth = 0 ∧ b'.depth = 0 ∧ c'.depth = 0 ∧ t'.depth = 0)
    (hNX : a.hasNoXor = true ∧ b.hasNoXor = true ∧ c.hasNoXor = true ∧ t.hasNoXor = true ∧
      a'.hasNoXor = true ∧ b'.hasNoXor = true ∧ c'.hasNoXor = true ∧ t'.hasNoXor = true)
    (hSz : a.size ≤ 2 ∧ b.size ≤ 2 ∧ c.size ≤ 2 ∧ t.size ≤ 2 ∧
      a'.size ≤ 2 ∧ b'.size ≤ 2 ∧ c'.size ≤ 2 ∧ t'.size ≤ 2) :
    ∃ π : AC0FregeDerivation cnf 2
      ⟨[ac0Iff a a', ac0Iff b b', ac0Iff c c',
        csaCarryCheckAC0 a b c t, csaCarryCheckAC0 a' b' c' t'], [ac0Iff t t']⟩,
      π.stepCount ≤ 256 * 140 ∧ π.symbolSize ≤ 256 * 140 * 500 + 1 := by
  have r := ac0Frege_carrySave_carry_unique_builder (cnf := cnf) (Nat.le_refl 500)
    a b c t a' b' c' t' hD hNX hSz
  refine ⟨r.1.toDerivation r.2.1 r.2.2.2, r.2.2.1, ?_⟩
  have hsz := r.1.toDerivation_symbolSize_le r.2.1 r.2.2.2
  have hm := Nat.mul_le_mul_right 500 r.2.2.1
  exact Nat.le_trans hsz (Nat.succ_le_succ hm)

end CarrySaveAC0

/-! ## Section 3: Witnessed `AC⁰` Arithmetic Traces & Constant-Depth Trace Uniqueness -/

section AC0Traces

/-- Constant-depth (`AC⁰`) verifiable ripple-carry binary addition witness trace for `W`-bit inputs
`a, b` producing sum `sum` and carry vector `carry : Fin (W + 1) → Bool`. -/
structure AC0AddTrace (W : Nat) where
  a : Fin W → Bool
  b : Fin W → Bool
  sum : Fin W → Bool
  carry : Fin (W + 1) → Bool

/-- Local `AC⁰` validity predicate for `AC0AddTrace W`. -/
def AC0AddTrace.Valid {W : Nat} (tr : AC0AddTrace W) : Prop :=
  tr.carry ⟨0, Nat.zero_lt_succ W⟩ = false ∧
  ∀ i : Fin W,
    tr.sum i = csaSumBool (tr.a i) (tr.b i) (tr.carry ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ∧
    tr.carry ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ =
      csaCarryBool (tr.a i) (tr.b i) (tr.carry ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

private theorem addTrace_arith_aux : ∀ (W : Nat) (a b s : Fin W → Bool) (c : Fin (W + 1) → Bool),
    (∀ i : Fin W,
      s i = csaSumBool (a i) (b i) (c ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ∧
      c ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ =
        csaCarryBool (a i) (b i) (c ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) →
    natValBits W s + 2 ^ W * (if c ⟨W, Nat.lt_succ_self W⟩ then 1 else 0) =
      natValBits W a + natValBits W b + (if c ⟨0, Nat.zero_lt_succ W⟩ then 1 else 0)
  | 0, _, _, _, _, _ => by simp [natValBits]
  | W + 1, a, b, s, c, h => by
      have ih := addTrace_arith_aux W (fun i => a i.succ) (fun i => b i.succ)
        (fun i => s i.succ) (fun i => c i.succ) fun i => h i.succ
      have h0 := h ⟨0, Nat.zero_lt_succ W⟩
      dsimp only at h0
      have hb := csa_arith_bit (a ⟨0, Nat.zero_lt_succ W⟩) (b ⟨0, Nat.zero_lt_succ W⟩)
        (c ⟨0, Nat.zero_lt_succ (W + 1)⟩)
      dsimp only [natValBits]
      rw [h0.1, Nat.pow_succ]
      have hc1 : c (⟨0, Nat.zero_lt_succ W⟩ : Fin (W + 1)).succ =
          c ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ W)⟩ := rfl
      have hcW : c (⟨W, Nat.lt_succ_self W⟩ : Fin (W + 1)).succ =
          c ⟨W + 1, Nat.lt_succ_self (W + 1)⟩ := rfl
      rw [hc1, hcW, h0.2] at ih
      have hmul : (2 ^ W * 2) * (if c ⟨W + 1, Nat.lt_succ_self (W + 1)⟩ then 1 else 0) =
          2 * (2 ^ W * (if c ⟨W + 1, Nat.lt_succ_self (W + 1)⟩ then 1 else 0)) := by
        rw [Nat.mul_comm (2 ^ W) 2, Nat.mul_assoc]
      rw [hmul]; omega

/-- **Exact Arithmetic Soundness of `AC0AddTrace`:** every valid `AC0AddTrace W` satisfies
`natValBits W tr.sum + 2 ^ W * carry_out = natValBits W tr.a + natValBits W tr.b`. -/
theorem AC0AddTrace.arith {W : Nat} {tr : AC0AddTrace W} (hv : tr.Valid) :
    natValBits W tr.sum + 2 ^ W * (if tr.carry ⟨W, Nat.lt_succ_self W⟩ then 1 else 0) =
      natValBits W tr.a + natValBits W tr.b := by
  have h := addTrace_arith_aux W tr.a tr.b tr.sum tr.carry hv.2
  rw [hv.1] at h; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h; exact h

/-- Constructive ripple-carry witness generation for any `W`-bit inputs `a, b`. -/
def AC0AddTrace.buildCarry {W : Nat} (a b : Fin W → Bool) : Nat → Bool
  | 0 => false
  | k + 1 =>
      if hk : k < W then
        csaCarryBool (a ⟨k, hk⟩) (b ⟨k, hk⟩) (AC0AddTrace.buildCarry a b k)
      else false

/-- Constructive valid `AC0AddTrace W` for any pair of `W`-bit binary inputs. -/
def AC0AddTrace.ofInputs {W : Nat} (a b : Fin W → Bool) : AC0AddTrace W where
  a := a
  b := b
  sum := fun i => csaSumBool (a i) (b i) (AC0AddTrace.buildCarry a b i.val)
  carry := fun i => AC0AddTrace.buildCarry a b i.val

/-- `AC0AddTrace.ofInputs` is always valid. -/
theorem AC0AddTrace.ofInputs_valid {W : Nat} (a b : Fin W → Bool) :
    (AC0AddTrace.ofInputs a b).Valid := by
  refine ⟨rfl, fun i => ⟨rfl, ?_⟩⟩
  dsimp only [AC0AddTrace.ofInputs, AC0AddTrace.buildCarry]
  simp [i.isLt]

/-- Uniqueness of valid `AC0AddTrace`s with identical inputs `(a, b)`. -/
theorem AC0AddTrace.unique {W : Nat} {t₁ t₂ : AC0AddTrace W}
    (hv₁ : t₁.Valid) (hv₂ : t₂.Valid) (ha : t₁.a = t₂.a) (hb : t₁.b = t₂.b) :
    t₁.sum = t₂.sum ∧ t₁.carry = t₂.carry := by
  have hcarry : ∀ k (hk : k ≤ W), t₁.carry ⟨k, Nat.lt_succ_of_le hk⟩ =
      t₂.carry ⟨k, Nat.lt_succ_of_le hk⟩ := by
    intro k
    induction k with
    | zero => intro _; rw [hv₁.1, hv₂.1]
    | succ k ih =>
        intro hk
        rw [(hv₁.2 ⟨k, by omega⟩).2, (hv₂.2 ⟨k, by omega⟩).2, ha, hb, ih (by omega)]
  refine ⟨funext fun i => ?_, funext fun i => hcarry i.val (Nat.le_of_lt_succ i.isLt)⟩
  rw [(hv₁.2 i).1, (hv₂.2 i).1, ha, hb, hcarry i.val (Nat.le_of_lt i.isLt)]

/-- Bitwise left-shifted partial product `if y_j then (x << j) else 0` as a `(2 * W)`-bit vector. -/
def partialProdBits {W : Nat} (x y : Fin W → Bool) (j : Fin W) : Fin (2 * W) → Bool :=
  fun i =>
    if _ : j.val ≤ i.val then
      if h2 : i.val - j.val < W then y j && x ⟨i.val - j.val, h2⟩ else false
    else false

private theorem natValBits_shift {W : Nat} (x : Fin W → Bool) :
    ∀ (M shift : Nat), shift + W ≤ M →
      natValBits M (fun i =>
        if _ : shift ≤ i.val then
          if h2 : i.val - shift < W then x ⟨i.val - shift, h2⟩ else false
        else false) = 2 ^ shift * natValBits W x
  | M, 0, hle => by
      have hpad : ∀ (A B : Nat) (f : Fin A → Bool), A ≤ B →
          natValBits B (fun i => if h : i.val < A then f ⟨i.val, h⟩ else false) = natValBits A f := by
        intro A
        induction A with
        | zero =>
            intro B f _
            induction B with
            | zero => rfl
            | succ B ihB =>
                dsimp only [natValBits]
                simp only [Nat.not_lt_zero, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
                have h := ihB (Nat.zero_le B)
                have hfun : (fun _ : Fin B => false) =
                    (fun i : Fin B => if h : i.val < 0 then f ⟨i.val, h⟩ else false) := by
                  funext i; simp
                rw [hfun, h]; rfl
        | succ A ihA =>
            intro B f hAB
            cases B with
            | zero => omega
            | succ B =>
                dsimp only [natValBits]
                simp only [Nat.zero_lt_succ, ↓reduceDIte]
                have htail := ihA B (fun i => f i.succ) (by omega)
                have heq : (fun i : Fin B =>
                    if h : i.succ.val < A + 1 then f ⟨i.succ.val, h⟩ else false) =
                    (fun i : Fin B => if h : i.val < A then f (⟨i.val, h⟩ : Fin A).succ else false) := by
                  funext i; dsimp only [Fin.succ]
                  by_cases hi : i.val < A
                  · have hi' : i.val + 1 < A + 1 := Nat.succ_lt_succ hi
                    simp [hi, hi']
                  · have hni : ¬(i.val + 1 < A + 1) := by omega
                    simp [hi, hni]
                rw [heq, htail]
      have h0 : (fun i : Fin M => if h1 : 0 ≤ i.val then
          if h2 : i.val - 0 < W then x ⟨i.val - 0, h2⟩ else false else false) =
          (fun i : Fin M => if h : i.val < W then x ⟨i.val, h⟩ else false) := by
        funext i; simp
      rw [h0, Nat.pow_zero, Nat.one_mul]; exact hpad W M x (by omega)
  | 0, shift + 1, hle => by omega
  | M + 1, shift + 1, hle => by
      dsimp only [natValBits]
      have h0 : ¬(shift + 1 ≤ 0) := by omega
      simp only [h0, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      have htail := natValBits_shift x M shift (by omega)
      have heq : (fun i : Fin M =>
          if h1 : shift + 1 ≤ i.succ.val then
            if h2 : i.succ.val - (shift + 1) < W then x ⟨i.succ.val - (shift + 1), h2⟩ else false
          else false) =
          (fun i : Fin M =>
            if h1 : shift ≤ i.val then
              if h2 : i.val - shift < W then x ⟨i.val - shift, h2⟩ else false
            else false) := by
        funext i; dsimp only [Fin.succ]
        by_cases h1 : shift ≤ i.val
        · have h1' : shift + 1 ≤ i.val + 1 := by omega
          simp [h1, h1', Nat.succ_sub_succ]
        · have h1' : ¬(shift + 1 ≤ i.val + 1) := by omega
          simp [h1, h1']
      rw [heq, htail, Nat.pow_succ, Nat.mul_comm (2 ^ shift) 2, Nat.mul_assoc]

/-- Value of `partialProdBits x y j` equals `(if y j then 2 ^ j.val * natValBits W x else 0)`. -/
theorem natValBits_partialProdBits {W : Nat} (x y : Fin W → Bool) (j : Fin W) :
    natValBits (2 * W) (partialProdBits x y j) =
      if y j then 2 ^ j.val * natValBits W x else 0 := by
  cases hy : y j with
  | false =>
      have hzero : ∀ (M : Nat), natValBits M (fun _ => false) = 0 := by
        intro M; induction M with | zero => rfl | succ M ih => simp [natValBits, ih]
      have heq : partialProdBits x y j = fun _ => false := by
        funext i; dsimp only [partialProdBits]; rw [hy]; split_ifs <;> rfl
      rw [heq, hzero]; rfl
  | true =>
      have heq : partialProdBits x y j = fun i =>
          if h1 : j.val ≤ i.val then
            if h2 : i.val - j.val < W then x ⟨i.val - j.val, h2⟩ else false
          else false := by
        funext i; dsimp only [partialProdBits]; rw [hy]; split_ifs <;> simp
      rw [heq]; exact natValBits_shift x (2 * W) j.val (by have := j.isLt; omega)

/-- Constant-depth (`AC⁰`) verifiable **carry-save multiplication witness trace (`AC0MulTrace W`)**. -/
structure AC0MulTrace (W : Nat) where
  x : Fin W → Bool
  y : Fin W → Bool
  rowS : Fin (W + 1) → Fin (2 * W) → Bool
  rowC : Fin (W + 1) → Fin (2 * W) → Bool
  finalAdd : AC0AddTrace (2 * W)

/-- Local `AC⁰` validity predicate for `AC0MulTrace W`. -/
def AC0MulTrace.Valid {W : Nat} (tr : AC0MulTrace W) : Prop :=
  (∀ i, tr.rowS ⟨0, Nat.zero_lt_succ W⟩ i = false ∧ tr.rowC ⟨0, Nat.zero_lt_succ W⟩ i = false) ∧
  (∀ j : Fin W,
    let S := tr.rowS ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
    let C := tr.rowC ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
    let P := partialProdBits tr.x tr.y j
    let res := carrySaveAddBool (2 * W) S C P
    tr.rowS ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ = res.1 ∧
    (∀ i : Fin (2 * W),
      tr.rowC ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ i =
        if h : 0 < i.val then res.2 ⟨i.val - 1, by omega⟩ else false) ∧
    (∀ hW : 0 < 2 * W, res.2 ⟨2 * W - 1, by omega⟩ = false)) ∧
  tr.finalAdd.a = tr.rowS ⟨W, Nat.lt_succ_self W⟩ ∧
  tr.finalAdd.b = tr.rowC ⟨W, Nat.lt_succ_self W⟩ ∧
  tr.finalAdd.Valid ∧
  tr.finalAdd.carry ⟨2 * W, Nat.lt_succ_self (2 * W)⟩ = false

private theorem natValBits_shl1_noOverflow : ∀ (M : Nat) (f : Fin M → Bool),
    (∀ hM : 0 < M, f ⟨M - 1, by omega⟩ = false) →
    natValBits M (fun i => if h : 0 < i.val then f ⟨i.val - 1, by omega⟩ else false) =
      2 * natValBits M f
  | 0, _, _ => rfl
  | 1, f, htop => by have h0 := htop (by decide); simp [natValBits]; exact h0
  | M + 2, f, htop => by
      dsimp only [natValBits]
      simp only [Nat.not_lt_zero, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      have htail_eq : (fun i : Fin (M + 1) =>
          if h : 0 < i.succ.val then f ⟨i.succ.val - 1, by omega⟩ else false) =
          (fun i : Fin (M + 1) => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) := by
        funext i; dsimp only [Fin.succ]; simp
      have hdrop : ∀ (K : Nat) (g : Fin (K + 1) → Bool),
          g ⟨K, Nat.lt_succ_self K⟩ = false →
          natValBits K (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = natValBits (K + 1) g := by
        intro K
        induction K with
        | zero => intro g hg; simp [natValBits]; exact hg
        | succ K ihK =>
            intro g hg; dsimp only [natValBits]
            exact congrArg ((if g ⟨0, Nat.zero_lt_succ (K + 1)⟩ then 1 else 0) + 2 * ·)
              (ihK (fun i => g i.succ) hg)
      have h1 : natValBits (M + 1) (fun i : Fin (M + 1) =>
          if h : 0 < i.succ.val then f ⟨i.succ.val - 1, by omega⟩ else false) =
          natValBits (M + 2) f :=
        (congrArg (natValBits (M + 1)) htail_eq).trans (hdrop (M + 1) f (htop (by omega)))
      exact congrArg (2 * ·) h1

private def mulPrefixVal {W : Nat} (x y : Fin W → Bool) : Nat → Nat
  | 0 => 0
  | k + 1 =>
      mulPrefixVal x y k +
        if hk : k < W then (if y ⟨k, hk⟩ then 2 ^ k * natValBits W x else 0) else 0

private theorem mulPrefixVal_eq_mul : ∀ (W : Nat) (x y : Fin W → Bool),
    mulPrefixVal x y W = natValBits W x * natValBits W y := by
  intro W x y
  suffices h : ∀ (k : Nat) (hk : k ≤ W),
      mulPrefixVal x y k = natValBits W x * (natValBits W y % 2 ^ k) by
    have := h W (Nat.le_refl W)
    rw [Nat.mod_eq_of_lt (natValBits_lt W y)] at this; exact this
  intro k
  induction k with
  | zero => intro _; simp [mulPrefixVal, Nat.mod_one]
  | succ k ih =>
      intro hk
      have hlt : k < W := by omega
      have hbit : (natValBits W y).testBit k = y ⟨k, hlt⟩ := by
        have hgen : ∀ (M : Nat) (f : Fin M → Bool) (j : Nat) (hj : j < M),
            (natValBits M f).testBit j = f ⟨j, hj⟩ := by
          intro M
          induction M with
          | zero => intro _ _ hj; omega
          | succ M ihM =>
              intro f j hj
              cases j with
              | zero =>
                  dsimp only [natValBits]
                  cases h0 : f ⟨0, Nat.zero_lt_succ M⟩ <;>
                    simp [Nat.testBit_zero, Nat.mul_mod_right]
              | succ j =>
                  dsimp only [natValBits]
                  rw [Nat.testBit_succ]
                  have hdiv : ((if f ⟨0, Nat.zero_lt_succ M⟩ then 1 else 0) +
                      2 * natValBits M (fun i => f i.succ)) / 2 =
                      natValBits M (fun i => f i.succ) := by
                    cases f ⟨0, Nat.zero_lt_succ M⟩
                    · simp
                    · simp; omega
                  rw [hdiv]; exact ihM (fun i => f i.succ) j (by omega)
        exact hgen W y k hlt
      have hmod : natValBits W y % 2 ^ (k + 1) =
          natValBits W y % 2 ^ k + (if y ⟨k, hlt⟩ then 2 ^ k else 0) := by
        have htb : (natValBits W y / 2 ^ k) % 2 = if y ⟨k, hlt⟩ then 1 else 0 := by
          rw [← hbit, Nat.testBit_eq_decide_div_mod_eq]
          have hlt2 : (natValBits W y / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by decide)
          cases hm : (natValBits W y / 2 ^ k) % 2 with
          | zero => simp
          | succ m =>
              have hm0 : m = 0 := by omega
              subst hm0; simp
        have hq1 := Nat.div_add_mod (natValBits W y) (2 ^ k)
        have hq2 := Nat.div_add_mod (natValBits W y / 2 ^ k) 2
        have hpow_mul : 2 ^ (k + 1) * (natValBits W y / 2 ^ k / 2) =
            2 ^ k * (2 * (natValBits W y / 2 ^ k / 2)) := by
          rw [Nat.pow_succ, Nat.mul_assoc]
        have hrem_lt : natValBits W y % 2 ^ k + (if y ⟨k, hlt⟩ then 2 ^ k else 0) < 2 ^ (k + 1) := by
          have hr1 : natValBits W y % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.pow_pos (by decide))
          rw [Nat.pow_succ]; cases y ⟨k, hlt⟩ <;> simp <;> omega
        have heq : natValBits W y = 2 ^ (k + 1) * (natValBits W y / 2 ^ k / 2) +
            (natValBits W y % 2 ^ k + (if y ⟨k, hlt⟩ then 2 ^ k else 0)) := by
          have hm2 : 2 ^ k * (natValBits W y / 2 ^ k) =
              2 ^ k * (2 * (natValBits W y / 2 ^ k / 2)) + 2 ^ k * ((natValBits W y / 2 ^ k) % 2) := by
            rw [← Nat.mul_add, hq2]
          have hm3 : 2 ^ k * ((natValBits W y / 2 ^ k) % 2) = if y ⟨k, hlt⟩ then 2 ^ k else 0 := by
            rw [htb]; cases y ⟨k, hlt⟩ <;> simp
          rw [hpow_mul]; omega
        conv_lhs => rw [heq]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
      dsimp only [mulPrefixVal]
      rw [dite_eq_left hlt, ih (by omega), hmod, Nat.mul_add]
      cases y ⟨k, hlt⟩ <;> simp [Nat.mul_comm]

/-- **Exact Arithmetic Soundness of `AC0MulTrace`:** every valid `AC0MulTrace W` satisfies
`natValBits (2 * W) tr.finalAdd.sum = natValBits W tr.x * natValBits W tr.y`. -/
theorem AC0MulTrace.arith {W : Nat} {tr : AC0MulTrace W} (hv : tr.Valid) :
    natValBits (2 * W) tr.finalAdd.sum = natValBits W tr.x * natValBits W tr.y := by
  obtain ⟨hInit, hRows, hfa, hfb, hfv, hfc⟩ := hv
  have hInv : ∀ k (hk : k ≤ W),
      natValBits (2 * W) (tr.rowS ⟨k, Nat.lt_succ_of_le hk⟩) +
      natValBits (2 * W) (tr.rowC ⟨k, Nat.lt_succ_of_le hk⟩) = mulPrefixVal tr.x tr.y k := by
    intro k
    induction k with
    | zero =>
        intro _
        have hz : ∀ (M : Nat) (f : Fin M → Bool), (∀ i, f i = false) → natValBits M f = 0 := by
          intro M; induction M with
          | zero => intro _ _; rfl
          | succ M ihM =>
              intro f hf; dsimp only [natValBits]
              rw [hf ⟨0, Nat.zero_lt_succ M⟩, ihM (fun i => f i.succ) (fun i => hf i.succ)]; rfl
        rw [hz _ _ (fun i => (hInit i).1), hz _ _ (fun i => (hInit i).2)]; rfl
    | succ k ih =>
        intro hk
        have hlt : k < W := by omega
        obtain ⟨hS, hC, hTop⟩ := hRows ⟨k, hlt⟩
        have hshl := natValBits_shl1_noOverflow (2 * W)
          (carrySaveAddBool (2 * W) (tr.rowS ⟨k, Nat.lt_succ_of_le (by omega)⟩)
            (tr.rowC ⟨k, Nat.lt_succ_of_le (by omega)⟩) (partialProdBits tr.x tr.y ⟨k, hlt⟩)).2 hTop
        have hCeq : tr.rowC ⟨k + 1, Nat.lt_succ_of_le hk⟩ =
            fun i => if h : 0 < i.val then
              (carrySaveAddBool (2 * W) (tr.rowS ⟨k, Nat.lt_succ_of_le (by omega)⟩)
                (tr.rowC ⟨k, Nat.lt_succ_of_le (by omega)⟩)
                (partialProdBits tr.x tr.y ⟨k, hlt⟩)).2 ⟨i.val - 1, by omega⟩
            else false := funext hC
        have hcsa := natValBits_carrySaveAdd (2 * W)
          (tr.rowS ⟨k, Nat.lt_succ_of_le (by omega)⟩)
          (tr.rowC ⟨k, Nat.lt_succ_of_le (by omega)⟩)
          (partialProdBits tr.x tr.y ⟨k, hlt⟩)
        have hpp := natValBits_partialProdBits tr.x tr.y ⟨k, hlt⟩
        rw [hS, hCeq, hshl, hcsa, ih (by omega), hpp]
        dsimp only [mulPrefixVal]; rw [dite_eq_left hlt]
  have hAdd := tr.finalAdd.arith hfv
  rw [hfc, hfa, hfb] at hAdd
  have hW := hInv W (Nat.le_refl W)
  rw [mulPrefixVal_eq_mul] at hW
  simp at hAdd; omega

/-- Constructive carry-save row stepper for `AC0MulTrace.ofInputs`. -/
def AC0MulTrace.buildRows {W : Nat} (x y : Fin W → Bool) :
    Nat → (Fin (2 * W) → Bool) × (Fin (2 * W) → Bool)
  | 0 => (fun _ => false, fun _ => false)
  | j + 1 =>
      let prev := AC0MulTrace.buildRows x y j
      if hj : j < W then
        let res := carrySaveAddBool (2 * W) prev.1 prev.2 (partialProdBits x y ⟨j, hj⟩)
        (res.1, fun i => if h : 0 < i.val then res.2 ⟨i.val - 1, by omega⟩ else false)
      else prev

/-- Constructive valid `AC0MulTrace W` for any `W`-bit inputs `x, y`. -/
def AC0MulTrace.ofInputs {W : Nat} (x y : Fin W → Bool) : AC0MulTrace W where
  x := x
  y := y
  rowS := fun j => (AC0MulTrace.buildRows x y j.val).1
  rowC := fun j => (AC0MulTrace.buildRows x y j.val).2
  finalAdd := AC0AddTrace.ofInputs (AC0MulTrace.buildRows x y W).1 (AC0MulTrace.buildRows x y W).2

/-- `AC0MulTrace.ofInputs` is always valid. -/
theorem AC0MulTrace.ofInputs_valid {W : Nat} (x y : Fin W → Bool) :
    (AC0MulTrace.ofInputs x y).Valid := by
  have hBitLe : ∀ (M : Nat) (f : Fin M → Bool) (i : Fin M), f i = true → 2 ^ i.val ≤ natValBits M f := by
    intro M; induction M with
    | zero => intro _ i; exact Fin.elim0 i
    | succ M ihM =>
        intro f i hi
        cases i using Fin.cases with
        | zero => dsimp only [natValBits]; simp [hi]
        | succ r =>
            have h1 := ihM (fun u => f u.succ) r hi
            dsimp only [natValBits]
            rw [Fin.val_succ, Nat.pow_succ, Nat.mul_comm (2 ^ r.val) 2]; omega
  have hMax : ∀ k (hk : k ≤ W), mulPrefixVal x y k < 2 ^ (2 * W) := by
    intro k hk
    have hmono : ∀ a b, a ≤ b → mulPrefixVal x y a ≤ mulPrefixVal x y b := by
      intro a b hab; induction hab with
      | refl => exact Nat.le_refl _
      | step _ ih => dsimp only [mulPrefixVal]; omega
    have hle := hmono k W hk
    rw [mulPrefixVal_eq_mul] at hle
    have hprod : natValBits W x * natValBits W y < 2 ^ W * 2 ^ W :=
      Nat.mul_lt_mul'' (natValBits_lt W x) (natValBits_lt W y)
    rw [← Nat.pow_add, show W + W = 2 * W by omega] at hprod
    exact Nat.lt_of_le_of_lt hle hprod
  have hTopFalse : ∀ (f g : Fin (2 * W) → Bool),
      natValBits (2 * W) f + 2 * natValBits (2 * W) g < 2 ^ (2 * W) →
      ∀ hW : 0 < 2 * W, g ⟨2 * W - 1, by omega⟩ = false := by
    intro f g hlt hW
    cases hbit : g ⟨2 * W - 1, by omega⟩ with
    | false => rfl
    | true =>
        exfalso
        have hge := hBitLe (2 * W) g ⟨2 * W - 1, by omega⟩ hbit
        have h2pow : 2 * 2 ^ (2 * W - 1) = 2 ^ (2 * W) := by
          have heq : 2 * W = (2 * W - 1) + 1 := by omega
          conv_rhs => rw [heq, Nat.pow_succ, Nat.mul_comm]
        have h2 := Nat.mul_le_mul_left 2 hge; rw [h2pow] at h2; omega
  have hBound : ∀ k (hk : k ≤ W),
      natValBits (2 * W) (AC0MulTrace.buildRows x y k).1 +
      natValBits (2 * W) (AC0MulTrace.buildRows x y k).2 = mulPrefixVal x y k := by
    intro k
    induction k with
    | zero =>
        intro _
        have hz : natValBits (2 * W) (fun _ => false) = 0 := by
          clear * -; induction (2 * W) with | zero => rfl | succ m ih => simp [natValBits, ih]
        simp [AC0MulTrace.buildRows, mulPrefixVal, hz]
    | succ k ih =>
        intro hk
        have hlt : k < W := by omega
        have hsum_k := ih (by omega)
        let prev := AC0MulTrace.buildRows x y k
        let res := carrySaveAddBool (2 * W) prev.1 prev.2 (partialProdBits x y ⟨k, hlt⟩)
        have hcsa := natValBits_carrySaveAdd (2 * W) prev.1 prev.2 (partialProdBits x y ⟨k, hlt⟩)
        have hpp := natValBits_partialProdBits x y ⟨k, hlt⟩
        have htot : natValBits (2 * W) res.1 + 2 * natValBits (2 * W) res.2 =
            mulPrefixVal x y (k + 1) := by
          dsimp only [mulPrefixVal, res, prev]; rw [dite_eq_left hlt, hcsa, hpp]
          dsimp only [prev]; omega
        have htop := hTopFalse res.1 res.2 (htot ▸ hMax (k + 1) hk)
        have hshl := natValBits_shl1_noOverflow (2 * W) res.2 htop
        dsimp only [AC0MulTrace.buildRows]; rw [dite_eq_left hlt]
        change natValBits (2 * W) res.1 + natValBits (2 * W) _ = mulPrefixVal x y (k + 1)
        rw [hshl]; exact htot
  refine ⟨fun _ => ⟨rfl, rfl⟩, fun j => ?_, rfl, rfl, AC0AddTrace.ofInputs_valid _ _, ?_⟩
  · have hprev := hBound j.val (Nat.le_of_lt j.isLt)
    let prev := AC0MulTrace.buildRows x y j.val
    let res := carrySaveAddBool (2 * W) prev.1 prev.2 (partialProdBits x y j)
    have hcsa := natValBits_carrySaveAdd (2 * W) prev.1 prev.2 (partialProdBits x y j)
    have hpp := natValBits_partialProdBits x y j
    have htot : natValBits (2 * W) res.1 + 2 * natValBits (2 * W) res.2 =
        mulPrefixVal x y (j.val + 1) := by
      dsimp only [mulPrefixVal, res, prev]; rw [dite_eq_left j.isLt, hcsa, hpp]
      simp only [Fin.eta]; dsimp only [prev]; omega
    refine ⟨by dsimp only [AC0MulTrace.ofInputs, AC0MulTrace.buildRows]; rw [dite_eq_left j.isLt],
      fun i => by dsimp only [AC0MulTrace.ofInputs, AC0MulTrace.buildRows]; rw [dite_eq_left j.isLt],
      hTopFalse res.1 res.2 (htot ▸ hMax (j.val + 1) j.isLt)⟩
  · have hAdd := (AC0AddTrace.ofInputs (AC0MulTrace.buildRows x y W).1
      (AC0MulTrace.buildRows x y W).2).arith (AC0AddTrace.ofInputs_valid _ _)
    have hW := hBound W (Nat.le_refl W)
    have hlt := hMax W (Nat.le_refl W)
    cases hc : (AC0AddTrace.ofInputs (AC0MulTrace.buildRows x y W).1
      (AC0MulTrace.buildRows x y W).2).carry ⟨2 * W, Nat.lt_succ_self (2 * W)⟩ with
    | false => exact hc
    | true =>
        exfalso; rw [hc] at hAdd; dsimp only [AC0AddTrace.ofInputs] at hAdd
        simp only [↓reduceIte, Nat.mul_one] at hAdd; omega

/-- Zero-extend a `W`-bit vector to `2 * W` bits. -/
def zeroExt2W {W : Nat} (v : Fin W → Bool) : Fin (2 * W) → Bool :=
  fun i => if h : i.val < W then v ⟨i.val, h⟩ else false

/-- `natValBits` of `zeroExt2W v` equals `natValBits W v`. -/
theorem natValBits_zeroExt2W {W : Nat} (v : Fin W → Bool) :
    natValBits (2 * W) (zeroExt2W v) = natValBits W v := by
  have h := natValBits_shift v (2 * W) 0 (by omega)
  simp only [Nat.pow_zero, Nat.one_mul, Nat.zero_le, ↓reduceDIte, Nat.sub_zero] at h; exact h

/-- Constant-depth (`AC⁰`) verifiable modular-reduction trace for `a = q * m + r`, `r < m`. -/
structure AC0ModRedTrace (W : Nat) where
  a : Fin (2 * W) → Bool
  m : Fin W → Bool
  q : Fin W → Bool
  r : Fin W → Bool
  mulTr : AC0MulTrace W
  addTr : AC0AddTrace (2 * W)

/-- Local `AC⁰` validity predicate for `AC0ModRedTrace W`. -/
def AC0ModRedTrace.Valid {W : Nat} (tr : AC0ModRedTrace W) : Prop :=
  tr.mulTr.x = tr.q ∧ tr.mulTr.y = tr.m ∧ tr.mulTr.Valid ∧
  tr.addTr.a = tr.mulTr.finalAdd.sum ∧ tr.addTr.b = zeroExt2W tr.r ∧
  tr.addTr.sum = tr.a ∧ tr.addTr.Valid ∧
  tr.addTr.carry ⟨2 * W, Nat.lt_succ_self (2 * W)⟩ = false ∧
  natValBits W tr.r < natValBits W tr.m

/-- **Exact Arithmetic Soundness of `AC0ModRedTrace`:** every valid modular-reduction trace
certifies `r = a % m` and `q = a / m`. -/
theorem AC0ModRedTrace.arith {W : Nat} {tr : AC0ModRedTrace W} (hv : tr.Valid) :
    natValBits W tr.r = natValBits (2 * W) tr.a % natValBits W tr.m ∧
    natValBits W tr.q = natValBits (2 * W) tr.a / natValBits W tr.m := by
  obtain ⟨hx, hy, hmv, ha, hb, hs, hav, hc, hlt⟩ := hv
  have hmul := tr.mulTr.arith hmv; rw [hx, hy] at hmul
  have hadd := tr.addTr.arith hav
  rw [hc, ha, hb, hs, hmul, natValBits_zeroExt2W] at hadd
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.mul_zero, Nat.add_zero] at hadd
  have hm_pos : 0 < natValBits W tr.m := Nat.lt_of_le_of_lt (Nat.zero_le _) hlt
  exact ⟨by rw [hadd, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt],
         by rw [hadd, Nat.mul_comm, Nat.mul_add_div hm_pos, Nat.div_eq_of_lt hlt, Nat.add_zero]⟩

/-- Constant-depth (`AC⁰`) verifiable `k`-step MSB-first repeated-squaring modular-exponentiation
trace witnessing `base ^ exponent % modulus`. -/
structure AC0ModPowTrace (k W : Nat) where
  base : Fin W → Bool
  exponent : Fin k → Bool
  modulus : Fin W → Bool
  u : Fin (k + 1) → Fin W → Bool
  sqMul : Fin k → AC0MulTrace W
  sqRed : Fin k → AC0ModRedTrace W
  mulStep : Fin k → AC0MulTrace W
  mulRed : Fin k → AC0ModRedTrace W

/-- Local `AC⁰` validity predicate for `AC0ModPowTrace k W`. -/
def AC0ModPowTrace.Valid {k W : Nat} (tr : AC0ModPowTrace k W) : Prop :=
  2 ≤ natValBits W tr.modulus ∧
  natValBits W (tr.u ⟨0, Nat.zero_lt_succ k⟩) = 1 ∧
  ∀ t : Fin k,
    let ut := tr.u ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩
    let ut1 := tr.u ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩
    (tr.sqMul t).x = ut ∧ (tr.sqMul t).y = ut ∧ (tr.sqMul t).Valid ∧
    (tr.sqRed t).a = (tr.sqMul t).finalAdd.sum ∧ (tr.sqRed t).m = tr.modulus ∧ (tr.sqRed t).Valid ∧
    let sq := (tr.sqRed t).r
    let bit := tr.exponent ⟨k - 1 - t.val, by omega⟩
    (if bit then
      (tr.mulStep t).x = sq ∧ (tr.mulStep t).y = tr.base ∧ (tr.mulStep t).Valid ∧
      (tr.mulRed t).a = (tr.mulStep t).finalAdd.sum ∧ (tr.mulRed t).m = tr.modulus ∧
      (tr.mulRed t).Valid ∧ ut1 = (tr.mulRed t).r
     else ut1 = sq)

/-- MSB-first prefix value of the top `t` bits of a `k`-bit exponent `e`. -/
def msbPrefixVal {k : Nat} (e : Fin k → Bool) : Nat → Nat
  | 0 => 0
  | t + 1 =>
      2 * msbPrefixVal e t +
        if ht : t < k then (if e ⟨k - 1 - t, by omega⟩ then 1 else 0) else 0

/-- At `t = k`, `msbPrefixVal e k` equals `natValBits k e`. -/
theorem msbPrefixVal_full : ∀ (k : Nat) (e : Fin k → Bool),
    msbPrefixVal e k = natValBits k e := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
      intro e
      have hshift : ∀ t (ht : t ≤ k),
          msbPrefixVal e t = msbPrefixVal (fun i : Fin k => e i.succ) t := by
        intro t; induction t with
        | zero => intro _; rfl
        | succ t iht =>
            intro ht; dsimp only [msbPrefixVal]
            rw [dite_eq_left (by omega), dite_eq_left (by omega), iht (by omega)]
            have hidx : (⟨k + 1 - 1 - t, by omega⟩ : Fin (k + 1)) =
                (⟨k - 1 - t, by omega⟩ : Fin k).succ := by apply Fin.ext; dsimp only [Fin.succ]; omega
            rw [hidx]
      dsimp only [msbPrefixVal]
      rw [dite_eq_left (Nat.lt_succ_self k), hshift k (Nat.le_refl k), ih]
      have h0 : (⟨k + 1 - 1 - k, by omega⟩ : Fin (k + 1)) = ⟨0, Nat.zero_lt_succ k⟩ := by
        apply Fin.ext; dsimp only; omega
      rw [h0]; dsimp only [natValBits]; omega

/-- **Exact Arithmetic Soundness of `AC0ModPowTrace`:** every valid repeated-squaring trace
satisfies
`natValBits W (tr.u k) = (natValBits W tr.base ^ natValBits k tr.exponent) % natValBits W tr.modulus`. -/
theorem AC0ModPowTrace.arith {k W : Nat} {tr : AC0ModPowTrace k W} (hv : tr.Valid) :
    natValBits W (tr.u ⟨k, Nat.lt_succ_self k⟩) =
      (natValBits W tr.base ^ natValBits k tr.exponent) % natValBits W tr.modulus := by
  obtain ⟨hm2, hu0, hSteps⟩ := hv
  have hInv : ∀ t (ht : t ≤ k),
      natValBits W (tr.u ⟨t, Nat.lt_succ_of_le ht⟩) =
        (natValBits W tr.base ^ msbPrefixVal tr.exponent t) % natValBits W tr.modulus := by
    intro t
    induction t with
    | zero =>
        intro _; rw [hu0]; dsimp only [msbPrefixVal]; rw [Nat.pow_zero, Nat.mod_eq_of_lt (by omega)]
    | succ t ih =>
        intro ht
        have hlt : t < k := by omega
        obtain ⟨hx1, hy1, hmv1, ha1, hm1, hrv1, hcond⟩ := hSteps ⟨t, hlt⟩
        have hsq_mul := (tr.sqMul ⟨t, hlt⟩).arith hmv1; rw [hx1, hy1] at hsq_mul
        have hsq_red := ((tr.sqRed ⟨t, hlt⟩).arith hrv1).1; rw [ha1, hm1, hsq_mul] at hsq_red
        have hut := ih (by omega)
        have hsq_val : natValBits W (tr.sqRed ⟨t, hlt⟩).r =
            (natValBits W tr.base ^ (2 * msbPrefixVal tr.exponent t)) % natValBits W tr.modulus := by
          rw [hsq_red, hut, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.pow_add, ← Nat.two_mul]
        dsimp only [msbPrefixVal]; rw [dite_eq_left hlt]
        cases hbit : tr.exponent ⟨k - 1 - t, by omega⟩ with
        | false =>
            simp only [hbit, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hcond ⊢
            rw [hcond, hsq_val]
        | true =>
            simp only [hbit, ↓reduceIte] at hcond ⊢
            obtain ⟨hx2, hy2, hmv2, ha2, hm2', hrv2, hu1⟩ := hcond
            have hm_mul := (tr.mulStep ⟨t, hlt⟩).arith hmv2; rw [hx2, hy2] at hm_mul
            have hm_red := ((tr.mulRed ⟨t, hlt⟩).arith hrv2).1; rw [ha2, hm2', hm_mul] at hm_red
            rw [hu1, hm_red, hsq_val, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.pow_succ]
  have hk := hInv k (Nat.le_refl k); rw [msbPrefixVal_full] at hk; exact hk

/-- Single-bit `AC⁰_2`-Frege propagation step for ripple-carry addition uniqueness: splices the
sum and carry gate congruences into `bld`, cuts with `Γ ⇒ [c ↔ c']`, and derives both
`Γ ⇒ [s ↔ s']` and `Γ ⇒ [c1 ↔ c1']` at constant depth `≤ 2`. -/
def ac0Frege_addTrace_bit_step {n : Nat} {cnf : CNF n}
    (Γ : List (AC02Formula n)) (hΓD : AC02Formula.depth.maxDepth Γ ≤ 2)
    (hΓNX : ∀ f ∈ Γ, f.hasNoXor = true)
    (a b c s c1 a' b' c' s' c1' : AC02Formula n)
    (hD : a.depth = 0 ∧ b.depth = 0 ∧ c.depth = 0 ∧ s.depth = 0 ∧ c1.depth = 0 ∧
      a'.depth = 0 ∧ b'.depth = 0 ∧ c'.depth = 0 ∧ s'.depth = 0 ∧ c1'.depth = 0)
    (hNX : a.hasNoXor = true ∧ b.hasNoXor = true ∧ c.hasNoXor = true ∧ s.hasNoXor = true ∧
      c1.hasNoXor = true ∧ a'.hasNoXor = true ∧ b'.hasNoXor = true ∧ c'.hasNoXor = true ∧
      s'.hasNoXor = true ∧ c1'.hasNoXor = true)
    (hSz : a.size ≤ 2 ∧ b.size ≤ 2 ∧ c.size ≤ 2 ∧ s.size ≤ 2 ∧ c1.size ≤ 2 ∧
      a'.size ≤ 2 ∧ b'.size ≤ 2 ∧ c'.size ≤ 2 ∧ s'.size ≤ 2 ∧ c1'.size ≤ 2)
    (ha : ac0Iff a a' ∈ Γ) (hb : ac0Iff b b' ∈ Γ)
    (hsL : csaSumCheckAC0 a b c s ∈ Γ) (hsR : csaSumCheckAC0 a' b' c' s' ∈ Γ)
    (hcL : csaCarryCheckAC0 a b c c1 ∈ Γ) (hcR : csaCarryCheckAC0 a' b' c' c1' ∈ Γ)
    {maxSz : Nat} (hMax : AC02Formula.size.sumSize Γ + 500 ≤ maxSz)
    (bld : AC0FregeBuilder cnf 2 maxSz) (iC : Nat)
    (hiC : ac0FregeGet (ac0FregeRun [] bld.steps) iC = some ⟨Γ, [ac0Iff c c']⟩) :
    { p : AC0FregeBuilder cnf 2 maxSz × Nat × Nat //
      p.1.steps.length ≤ bld.steps.length + 2 * (256 * 140) + 6 ∧
      (∀ idx S, ac0FregeGet (ac0FregeRun [] bld.steps) idx = some S →
        ac0FregeGet (ac0FregeRun [] p.1.steps) idx = some S) ∧
      ac0FregeGet (ac0FregeRun [] p.1.steps) p.2.1 = some ⟨Γ, [ac0Iff s s']⟩ ∧
      ac0FregeGet (ac0FregeRun [] p.1.steps) p.2.2 = some ⟨Γ, [ac0Iff c1 c1']⟩ } := by
  have h500 : 500 ≤ maxSz := by omega
  have rSum := ac0Frege_carrySave_sum_unique_builder (cnf := cnf) h500 a b c s a' b' c' s'
    ⟨hD.1, hD.2.1, hD.2.2.1, hD.2.2.2.1, hD.2.2.2.2.2.1, hD.2.2.2.2.2.2.1,
     hD.2.2.2.2.2.2.2.1, hD.2.2.2.2.2.2.2.2.1⟩
    ⟨hNX.1, hNX.2.1, hNX.2.2.1, hNX.2.2.2.1, hNX.2.2.2.2.2.1, hNX.2.2.2.2.2.2.1,
     hNX.2.2.2.2.2.2.2.1, hNX.2.2.2.2.2.2.2.2.1⟩
    ⟨hSz.1, hSz.2.1, hSz.2.2.1, hSz.2.2.2.1, hSz.2.2.2.2.2.1, hSz.2.2.2.2.2.2.1,
     hSz.2.2.2.2.2.2.2.1, hSz.2.2.2.2.2.2.2.2.1⟩
  have rCar := ac0Frege_carrySave_carry_unique_builder (cnf := cnf) h500 a b c c1 a' b' c' c1'
    ⟨hD.1, hD.2.1, hD.2.2.1, hD.2.2.2.2.1, hD.2.2.2.2.2.1, hD.2.2.2.2.2.2.1,
     hD.2.2.2.2.2.2.2.1, hD.2.2.2.2.2.2.2.2.2⟩
    ⟨hNX.1, hNX.2.1, hNX.2.2.1, hNX.2.2.2.2.1, hNX.2.2.2.2.2.1, hNX.2.2.2.2.2.2.1,
     hNX.2.2.2.2.2.2.2.1, hNX.2.2.2.2.2.2.2.2.2⟩
    ⟨hSz.1, hSz.2.1, hSz.2.2.1, hSz.2.2.2.2.1, hSz.2.2.2.2.2.1, hSz.2.2.2.2.2.2.1,
     hSz.2.2.2.2.2.2.2.1, hSz.2.2.2.2.2.2.2.2.2⟩
  -- Splice sum congruence, weaken LHS to `ac0Iff c c' :: Γ`, cut with `iC` -> `Γ ⇒ [s ↔ s']`.
  have sp1 := ac0BuilderSplice bld rSum.1
  have hSpos : 0 < rSum.1.steps.length := List.length_pos_of_ne_nil rSum.2.1
  have hSget : ac0FregeGet (ac0FregeRun [] sp1.1.1.steps) sp1.1.2 =
      some ⟨[ac0Iff a a', ac0Iff b b', ac0Iff c c',
        csaSumCheckAC0 a b c s, csaSumCheckAC0 a' b' c' s'], [ac0Iff s s']⟩ := by
    have hidx : sp1.1.2 = bld.steps.length + (rSum.1.steps.length - 1) := by rw [sp1.2.2.1]; omega
    rw [hidx, sp1.2.2.2 (rSum.1.steps.length - 1) (by omega), rSum.2.2.2]
  have hD_cc : (ac0Iff c c').depth ≤ 2 := by
    have := ac0Iff_depth_le c c'; rw [hD.2.2.1, hD.2.2.2.2.2.2.2.1] at this; exact this
  have hD_ss : (ac0Iff s s').depth ≤ 2 := by
    have := ac0Iff_depth_le s s'; rw [hD.2.2.2.1, hD.2.2.2.2.2.2.2.2.1] at this; exact this
  have hD_c1 : (ac0Iff c1 c1').depth ≤ 2 := by
    have := ac0Iff_depth_le c1 c1'; rw [hD.2.2.2.2.1, hD.2.2.2.2.2.2.2.2.2] at this; exact this
  have hNX_cc : (ac0Iff c c').hasNoXor = true := ac0Iff_hasNoXor hNX.2.2.1 hNX.2.2.2.2.2.2.2.1
  have hNX_ss : (ac0Iff s s').hasNoXor = true := ac0Iff_hasNoXor hNX.2.2.2.1 hNX.2.2.2.2.2.2.2.2.1
  have hNX_c1 : (ac0Iff c1 c1').hasNoXor = true := ac0Iff_hasNoXor hNX.2.2.2.2.1 hNX.2.2.2.2.2.2.2.2.2
  have hSz_cc : (ac0Iff c c').size ≤ 15 := ac0Iff_size_le_15 hSz.2.2.1 hSz.2.2.2.2.2.2.2.1
  have hSz_ss : (ac0Iff s s').size ≤ 15 := ac0Iff_size_le_15 hSz.2.2.2.1 hSz.2.2.2.2.2.2.2.2.1
  have hSz_c1 : (ac0Iff c1 c1').size ≤ 15 := ac0Iff_size_le_15 hSz.2.2.2.2.1 hSz.2.2.2.2.2.2.2.2.2
  have wS := ac0PushStruct sp1.1.1 sp1.1.2 _ hSget (ac0Iff c c' :: Γ) [ac0Iff s s']
    (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl
      · exact List.mem_cons_of_mem _ ha
      · exact List.mem_cons_of_mem _ hb
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ hsL
      · exact List.mem_cons_of_mem _ hsR)
    (fun _ hf => hf)
    (fun f hf => by rcases List.mem_cons.mp hf with rfl | hr; exact hNX_cc; exact hΓNX f hr)
    (fun f hf => by obtain rfl := List.mem_singleton.mp hf; exact hNX_ss)
    (by dsimp only [AC0Sequent.depth, AC02Formula.depth.maxDepth]
        exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨hD_cc, hΓD⟩, Nat.max_le.mpr ⟨hD_ss, Nat.zero_le _⟩⟩)
    (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)
  have hiC_wS : ac0FregeGet (ac0FregeRun [] wS.1.1.steps) iC = some ⟨Γ, [ac0Iff c c']⟩ :=
    ac0FregeGet_mono_push wS.2.1 (ac0FregeGet_mono_append sp1.2.1 hiC)
  have wC_forS := ac0PushStruct wS.1.1 iC ⟨Γ, [ac0Iff c c']⟩ hiC_wS Γ [ac0Iff c c', ac0Iff s s']
    (fun _ hf => hf)
    (fun f hf => by obtain rfl := List.mem_singleton.mp hf; exact List.mem_cons_self)
    hΓNX (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl; exact hNX_cc; exact hNX_ss)
    (by dsimp only [AC0Sequent.depth, AC02Formula.depth.maxDepth]
        exact Nat.max_le.mpr ⟨hΓD, Nat.max_le.mpr ⟨hD_cc, Nat.max_le.mpr ⟨hD_ss, Nat.zero_le _⟩⟩⟩)
    (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)
  have cutS := ac0PushCut wC_forS.1.1 wC_forS.1.2 wS.1.2 (ac0Iff c c') Γ [ac0Iff s s']
    wC_forS.2.2.2 (ac0FregeGet_mono_push wC_forS.2.1 wS.2.2.2)
    (by dsimp only [AC0Sequent.depth, AC02Formula.depth.maxDepth]
        exact Nat.max_le.mpr ⟨hΓD, Nat.max_le.mpr ⟨hD_ss, Nat.zero_le _⟩⟩)
    (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)
  -- Splice carry congruence, weaken LHS to `ac0Iff c c' :: Γ`, cut with `iC` -> `Γ ⇒ [c1 ↔ c1']`.
  have sp2 := ac0BuilderSplice cutS.1.1 rCar.1
  have hCpos : 0 < rCar.1.steps.length := List.length_pos_of_ne_nil rCar.2.1
  have hCget : ac0FregeGet (ac0FregeRun [] sp2.1.1.steps) sp2.1.2 =
      some ⟨[ac0Iff a a', ac0Iff b b', ac0Iff c c',
        csaCarryCheckAC0 a b c c1, csaCarryCheckAC0 a' b' c' c1'], [ac0Iff c1 c1']⟩ := by
    have hidx : sp2.1.2 = cutS.1.1.steps.length + (rCar.1.steps.length - 1) := by rw [sp2.2.2.1]; omega
    rw [hidx, sp2.2.2.2 (rCar.1.steps.length - 1) (by omega), rCar.2.2.2]
  have wC1 := ac0PushStruct sp2.1.1 sp2.1.2 _ hCget (ac0Iff c c' :: Γ) [ac0Iff c1 c1']
    (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl
      · exact List.mem_cons_of_mem _ ha
      · exact List.mem_cons_of_mem _ hb
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ hcL
      · exact List.mem_cons_of_mem _ hcR)
    (fun _ hf => hf)
    (fun f hf => by rcases List.mem_cons.mp hf with rfl | hr; exact hNX_cc; exact hΓNX f hr)
    (fun f hf => by obtain rfl := List.mem_singleton.mp hf; exact hNX_c1)
    (by dsimp only [AC0Sequent.depth, AC02Formula.depth.maxDepth]
        exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨hD_cc, hΓD⟩, Nat.max_le.mpr ⟨hD_c1, Nat.zero_le _⟩⟩)
    (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)
  have hiC_wC1 : ac0FregeGet (ac0FregeRun [] wC1.1.1.steps) iC = some ⟨Γ, [ac0Iff c c']⟩ :=
    ac0FregeGet_mono_push wC1.2.1
      (ac0FregeGet_mono_append sp2.2.1
        (ac0FregeGet_mono_push cutS.2.1 (ac0FregeGet_mono_push wC_forS.2.1 hiC_wS)))
  have wC_forC1 := ac0PushStruct wC1.1.1 iC ⟨Γ, [ac0Iff c c']⟩ hiC_wC1 Γ [ac0Iff c c', ac0Iff c1 c1']
    (fun _ hf => hf)
    (fun f hf => by obtain rfl := List.mem_singleton.mp hf; exact List.mem_cons_self)
    hΓNX (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl; exact hNX_cc; exact hNX_c1)
    (by dsimp only [AC0Sequent.depth, AC02Formula.depth.maxDepth]
        exact Nat.max_le.mpr ⟨hΓD, Nat.max_le.mpr ⟨hD_cc, Nat.max_le.mpr ⟨hD_c1, Nat.zero_le _⟩⟩⟩)
    (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)
  have cutC1 := ac0PushCut wC_forC1.1.1 wC_forC1.1.2 wC1.1.2 (ac0Iff c c') Γ [ac0Iff c1 c1']
    wC_forC1.2.2.2 (ac0FregeGet_mono_push wC_forC1.2.1 wC1.2.2.2)
    (by dsimp only [AC0Sequent.depth, AC02Formula.depth.maxDepth]
        exact Nat.max_le.mpr ⟨hΓD, Nat.max_le.mpr ⟨hD_c1, Nat.zero_le _⟩⟩)
    (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)
  have hlen1 : sp1.1.1.steps.length = bld.steps.length + rSum.1.steps.length := by
    rw [sp1.2.1, List.length_append, List.length_map]
  have hlen2 := steps_len_of_push wS.2.1
  have hlen3 := steps_len_of_push wC_forS.2.1
  have hlen4 := steps_len_of_push cutS.2.1
  have hlen5 : sp2.1.1.steps.length = cutS.1.1.steps.length + rCar.1.steps.length := by
    rw [sp2.2.1, List.length_append, List.length_map]
  have hlen6 := steps_len_of_push wC1.2.1
  have hlen7 := steps_len_of_push wC_forC1.2.1
  have hlen8 := steps_len_of_push cutC1.2.1
  have hSlen := rSum.2.2.1; have hClen := rCar.2.2.1
  have hMono : ∀ idx S, ac0FregeGet (ac0FregeRun [] bld.steps) idx = some S →
      ac0FregeGet (ac0FregeRun [] cutC1.1.1.steps) idx = some S := fun idx S h =>
    ac0FregeGet_mono_push cutC1.2.1 (ac0FregeGet_mono_push wC_forC1.2.1
      (ac0FregeGet_mono_push wC1.2.1 (ac0FregeGet_mono_append sp2.2.1
        (ac0FregeGet_mono_push cutS.2.1 (ac0FregeGet_mono_push wC_forS.2.1
          (ac0FregeGet_mono_push wS.2.1 (ac0FregeGet_mono_append sp1.2.1 h)))))))
  have hSfin : ac0FregeGet (ac0FregeRun [] cutC1.1.1.steps) cutS.1.2 = some ⟨Γ, [ac0Iff s s']⟩ :=
    ac0FregeGet_mono_push cutC1.2.1 (ac0FregeGet_mono_push wC_forC1.2.1
      (ac0FregeGet_mono_push wC1.2.1 (ac0FregeGet_mono_append sp2.2.1 cutS.2.2.2)))
  exact ⟨(cutC1.1.1, cutS.1.2, cutC1.1.2), by dsimp only; omega, hMono, hSfin, cutC1.2.2.2⟩

/-- **Polynomial-Size Constant-Depth `AC⁰_2`-Frege Witnessed Ripple-Carry Addition Uniqueness:**
Unrolls `ac0Frege_addTrace_bit_step` for `i = 0, ..., W - 1` inside a single `AC0FregeBuilder` at
depth `≤ 2` and linear step count `O(W)`, proving that two valid witnessed `W`-bit additions with
agreeing inputs `(a, b)` and zero carry-in (`c_0 ↔ c'_0`) produce identical output bits
`s_i ↔ s'_i` for every `i < W` and final carry `c_W ↔ c'_W`. -/
theorem ac0Frege_addTrace_unique {n W : Nat} {cnf : CNF n}
    (Γ : List (AC02Formula n)) (hΓD : AC02Formula.depth.maxDepth Γ ≤ 2)
    (hΓNX : ∀ f ∈ Γ, f.hasNoXor = true)
    (a b s a' b' s' : Fin W → AC02Formula n) (c c' : Fin (W + 1) → AC02Formula n)
    (hD : (∀ i, (a i).depth = 0 ∧ (b i).depth = 0 ∧ (s i).depth = 0 ∧
      (a' i).depth = 0 ∧ (b' i).depth = 0 ∧ (s' i).depth = 0) ∧
      (∀ i, (c i).depth = 0 ∧ (c' i).depth = 0))
    (hNX : (∀ i, (a i).hasNoXor = true ∧ (b i).hasNoXor = true ∧ (s i).hasNoXor = true ∧
      (a' i).hasNoXor = true ∧ (b' i).hasNoXor = true ∧ (s' i).hasNoXor = true) ∧
      (∀ i, (c i).hasNoXor = true ∧ (c' i).hasNoXor = true))
    (hSz : (∀ i, (a i).size ≤ 2 ∧ (b i).size ≤ 2 ∧ (s i).size ≤ 2 ∧
      (a' i).size ≤ 2 ∧ (b' i).size ≤ 2 ∧ (s' i).size ≤ 2) ∧
      (∀ i, (c i).size ≤ 2 ∧ (c' i).size ≤ 2))
    (hc0 : ac0Iff (c ⟨0, Nat.zero_lt_succ W⟩) (c' ⟨0, Nat.zero_lt_succ W⟩) ∈ Γ)
    (hin : ∀ i : Fin W, ac0Iff (a i) (a' i) ∈ Γ ∧ ac0Iff (b i) (b' i) ∈ Γ)
    (hchk : ∀ i : Fin W,
      csaSumCheckAC0 (a i) (b i) (c ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (s i) ∈ Γ ∧
      csaSumCheckAC0 (a' i) (b' i) (c' ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (s' i) ∈ Γ ∧
      csaCarryCheckAC0 (a i) (b i) (c ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        (c ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) ∈ Γ ∧
      csaCarryCheckAC0 (a' i) (b' i) (c' ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        (c' ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) ∈ Γ) :
    ∀ k (hk : k ≤ W),
      ∃ (bld : AC0FregeBuilder cnf 2 (AC02Formula.size.sumSize Γ + 500))
        (iC : Nat) (iS : Fin k → Nat),
        bld.steps.length ≤ 2 + k * (2 * (256 * 140) + 6) ∧
        ac0FregeGet (ac0FregeRun [] bld.steps) iC =
          some ⟨Γ, [ac0Iff (c ⟨k, Nat.lt_succ_of_le hk⟩) (c' ⟨k, Nat.lt_succ_of_le hk⟩)]⟩ ∧
        ∀ j : Fin k, ac0FregeGet (ac0FregeRun [] bld.steps) (iS j) =
          some ⟨Γ, [ac0Iff (s ⟨j.val, by omega⟩) (s' ⟨j.val, by omega⟩)]⟩ := by
  intro k
  induction k with
  | zero =>
      intro _
      let maxSz := AC02Formula.size.sumSize Γ + 500
      let f0 := ac0Iff (c ⟨0, Nat.zero_lt_succ W⟩) (c' ⟨0, Nat.zero_lt_succ W⟩)
      have hf0D : f0.depth ≤ 2 := by
        have := ac0Iff_depth_le (c ⟨0, Nat.zero_lt_succ W⟩) (c' ⟨0, Nat.zero_lt_succ W⟩)
        rw [(hD.2 _).1, (hD.2 _).2] at this; exact this
      have hf0NX : f0.hasNoXor = true := ac0Iff_hasNoXor (hNX.2 _).1 (hNX.2 _).2
      have hf0Sz : f0.size ≤ 15 := ac0Iff_size_le_15 (hSz.2 _).1 (hSz.2 _).2
      have r1 := (AC0FregeBuilder.empty cnf 2 maxSz).push (.ax f0) hf0NX
        (by dsimp only [AC0FregeStep.sequent, AC0Sequent.depth, AC02Formula.depth.maxDepth]
            exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨hf0D, Nat.zero_le _⟩,
              Nat.max_le.mpr ⟨hf0D, Nat.zero_le _⟩⟩)
        (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize, maxSz]
            omega)
      have r2 := ac0PushStruct r1.1.1 r1.1.2 ⟨[f0], [f0]⟩ r1.2.2.2 Γ [f0]
        (fun f hf => by obtain rfl := List.mem_singleton.mp hf; exact hc0)
        (fun _ hf => hf) hΓNX
        (fun f hf => by obtain rfl := List.mem_singleton.mp hf; exact hf0NX)
        (by dsimp only [AC0Sequent.depth, AC02Formula.depth.maxDepth]
            exact Nat.max_le.mpr ⟨hΓD, Nat.max_le.mpr ⟨hf0D, Nat.zero_le _⟩⟩)
        (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, maxSz]; omega)
      have hl1 := steps_len_of_push r1.2.1; have hl2 := steps_len_of_push r2.2.1
      refine ⟨r2.1.1, r2.1.2, fun j => Fin.elim0 j, ?_, r2.2.2.2, fun j => Fin.elim0 j⟩
      dsimp only [AC0FregeBuilder.empty] at hl1; simp at hl1; omega
  | succ k ih =>
      intro hk
      obtain ⟨bld, iC, iS, hlen, hiC, hiS⟩ := ih (by omega)
      let idx : Fin W := ⟨k, by omega⟩
      have hDi := hD.1 idx; have hNXi := hNX.1 idx; have hSzi := hSz.1 idx
      have hDc := hD.2 ⟨k, Nat.lt_succ_of_lt idx.isLt⟩
      have hDc1 := hD.2 ⟨k + 1, Nat.succ_lt_succ idx.isLt⟩
      have hNXc := hNX.2 ⟨k, Nat.lt_succ_of_lt idx.isLt⟩
      have hNXc1 := hNX.2 ⟨k + 1, Nat.succ_lt_succ idx.isLt⟩
      have hSzc := hSz.2 ⟨k, Nat.lt_succ_of_lt idx.isLt⟩
      have hSzc1 := hSz.2 ⟨k + 1, Nat.succ_lt_succ idx.isLt⟩
      have step := ac0Frege_addTrace_bit_step Γ hΓD hΓNX
        (a idx) (b idx) (c ⟨k, Nat.lt_succ_of_lt idx.isLt⟩) (s idx)
        (c ⟨k + 1, Nat.succ_lt_succ idx.isLt⟩)
        (a' idx) (b' idx) (c' ⟨k, Nat.lt_succ_of_lt idx.isLt⟩) (s' idx)
        (c' ⟨k + 1, Nat.succ_lt_succ idx.isLt⟩)
        ⟨hDi.1, hDi.2.1, hDc.1, hDi.2.2.1, hDc1.1,
         hDi.2.2.2.1, hDi.2.2.2.2.1, hDc.2, hDi.2.2.2.2.2, hDc1.2⟩
        ⟨hNXi.1, hNXi.2.1, hNXc.1, hNXi.2.2.1, hNXc1.1,
         hNXi.2.2.2.1, hNXi.2.2.2.2.1, hNXc.2, hNXi.2.2.2.2.2, hNXc1.2⟩
        ⟨hSzi.1, hSzi.2.1, hSzc.1, hSzi.2.2.1, hSzc1.1,
         hSzi.2.2.2.1, hSzi.2.2.2.2.1, hSzc.2, hSzi.2.2.2.2.2, hSzc1.2⟩
        (hin idx).1 (hin idx).2 (hchk idx).1 (hchk idx).2.1 (hchk idx).2.2.1 (hchk idx).2.2.2
        (Nat.le_refl _) bld iC hiC
      refine ⟨step.1.1, step.1.2.2,
        fun j => if hj : j.val < k then iS ⟨j.val, hj⟩ else step.1.2.1,
        ?_, step.2.2.2.2, fun j => ?_⟩
      · have h1 : step.1.1.steps.length ≤ bld.steps.length + (2 * (256 * 140) + 6) := step.2.1
        have h2 : bld.steps.length ≤ 2 + k * (2 * (256 * 140) + 6) := hlen
        rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc]
        exact Nat.le_trans h1 (Nat.add_le_add_right h2 _)
      · by_cases hj : j.val < k
        · simp only [hj, ↓reduceDIte]
          exact step.2.2.1 _ _ (hiS ⟨j.val, hj⟩)
        · have heq : j.val = k := by omega
          simp only [hj, ↓reduceDIte]
          have hfin : (⟨j.val, by omega⟩ : Fin W) = idx := Fin.ext heq
          rw [hfin]; exact step.2.2.2.1

end AC0Traces

end PNP.BDGMPRedundantArithmeticAC0Core
