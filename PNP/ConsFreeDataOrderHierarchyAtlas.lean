/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.ConsFreeHigherOrderExpTimeEquiv
import PNP.BellantoniCookFPCharacterization
import PNP.SubstructuralICCGrandAtlas
import PNP.WilliamsBinaryInstantiationDiag

/-!
# Jones `CONS`-Free Data-Order Hierarchy and Implicit Complexity Grand Atlas

This module establishes the strict hierarchy of Neil D. Jones
(*J. Funct. Programming* 11(1):55–94, January 2001) across `CONS`-free data
orders and unifies it with the classical and implicit complexity atlases in the
repository:

1. **Concrete `BinaryMachine` Separation `P ⊊ EXPTIME` (`Section 1`):**
   - Defines `diagExpLang w := !(decide (BinaryMachine.evalCode (leadingZeros w) w (2 ^ |w|) = some true))`.
   - Builds an explicit `BinaryMachine.Program` `diagExpProg` compiling a
     16-register `LStackBlock` input encoder into `paddedBaselineEvalBlock`
     over `ExternalInitializerCandidate.baselineProgram`, proving
     `diagExpLang ∈ InBM_EXPTIME`.
   - Diagonalizes every clocked `ClockedAlternationCore.InBM_P` decider against
     `diagExpLang` (`diagExpLang_not_in_bm_P`), obtaining
     `inBM_p_strictly_below_exptime`.
2. **Strict Data-Order Separation `CF₁ ⊊ CF₂` (`Section 2`):**
   - Transfers `inBM_p_strictly_below_exptime` across `consFreeFO_iff_inBM_P`
     and `consFreeSO_iff_inBM_EXPTIME` to prove
     `consFreeFO_strictly_below_consFreeSO`.
3. **Jones Data-Order & ICC Grand Atlas (`Section 3`):**
   - Unifies `CF₀ (TailRec) = L`, `CF₁ = P = FP` (`BC`, `RamifiedRec`,
     `PV₁`, `IS¹₂`, `S¹₂`, `DLAL`, `LLL₂`, `SLL₂`, `BLL₂`, `LFPL₁`),
     `CF₂ = EXPTIME`, and `CF₀ ⊆ CF₁ ⊊ CF₂` in
     `jones_consfree_hierarchy_grand_atlas`.
-/

namespace PNP.ConsFreePrograms

open PNP.BinaryMachine
open PNP.BinaryBlock
open PNP.ClockedSearch

/-! ## Section 1: Concrete `BinaryMachine` Separation `P ⊊ EXPTIME` -/

section ExpDiag

open PNP.WilliamsBinaryInstantiation

/-- Number of leading `false` bits before the first `true` bit (or `w.length` if none). -/
def leadingZeros : Word → Nat
  | [] => 0
  | false :: xs => leadingZeros xs + 1
  | true :: _ => 0

/-- `leadingZeros w` never exceeds `w.length`. -/
theorem leadingZeros_le (w : Word) : leadingZeros w ≤ w.length := by
  induction w with
  | nil => simp [leadingZeros]
  | cons b bs ih => cases b <;> (simp [leadingZeros]; try omega)

-- Longest all-`false` prefix of a word.
private def zeroPrefix : Word → Word
  | [] => []
  | false :: xs => false :: zeroPrefix xs
  | true :: _ => []

-- Remaining suffix starting at the first `true` bit (if any).
private def afterZeroPrefix : Word → Word
  | [] => []
  | false :: xs => afterZeroPrefix xs
  | true :: xs => true :: xs

-- Splitting `w` at its first `true` bit recovers `zeroPrefix w ++ afterZeroPrefix w = w`.
private theorem zeroPrefix_append_after (w : Word) : zeroPrefix w ++ afterZeroPrefix w = w := by
  induction w with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [zeroPrefix, afterZeroPrefix, ih]

-- `(zeroPrefix w).length` equals `leadingZeros w`.
private theorem zeroPrefix_length (w : Word) : (zeroPrefix w).length = leadingZeros w := by
  induction w with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [zeroPrefix, leadingZeros, ih]

/-- Explicit `EXPTIME \ P` diagonal language over `BinaryMachine.evalCode`. -/
def diagExpLang (w : Word) : Bool :=
  !(decide (BinaryMachine.evalCode (leadingZeros w) w (2 ^ w.length) = some true))

-- Value of `diagExpLang []` (`evalCode 0 [] 1 = none`, so `diagExpLang [] = true`).
private theorem diagExpLang_nil : diagExpLang [] = true := by
  have h0 : BinaryMachine.decodeProgram 0 = [] := by
    simp [BinaryMachine.decodeProgram, Denumerable.decode_eq_ofNat]
  have h1 : BinaryMachine.evalCode 0 [] 1 = none := by
    simp [BinaryMachine.evalCode, h0, BinaryMachine.evaluate, BinaryMachine.boundedRun,
      BinaryMachine.tick, BinaryMachine.step, BinaryMachine.haltOutput, BinaryMachine.lookup]
  simp [diagExpLang, leadingZeros, h1]

-- Register aliases in the 16-register `LStackBlock` arena.
private abbrev dr0 : Fin 16 := ⟨0, by decide⟩
private abbrev dr1 : Fin 16 := ⟨1, by decide⟩
private abbrev dr2 : Fin 16 := ⟨2, by decide⟩
private abbrev dr3 : Fin 16 := ⟨3, by decide⟩
private abbrev dr4 : Fin 16 := ⟨4, by decide⟩
private abbrev dr5 : Fin 16 := ⟨5, by decide⟩
private abbrev dr6 : Fin 16 := ⟨6, by decide⟩
private abbrev dr7 : Fin 16 := ⟨7, by decide⟩

-- Generic drain-loop block over `LStackBlock 16 1`.
private def lbDrainWhile (r : Fin 16) (onFalse onTrue : LStackBlock 16 1) : LStackBlock 16 1 :=
  .loop (.seq3 (.pop r) (.jump 0) (.seq onFalse (.jump 1)) (.seq onTrue (.jump 1)))

-- Execution helper for sequential composition of `LStackBlock 16`.
private theorem lbSeq_left {m : Nat} {B : LStackBlock 16 1} {C : LStackBlock 16 m}
    {p : Program} {base : Nat} {exits : Fin m → Nat}
    (hinst : Installed (compileLStackBlock (.seq B C)) p base exits) :
    Installed (compileLStackBlock B) p base (exits1 (base + (compileLStackBlock B).len)) := by
  have h := hinst.seq_left (Or.inr (compileLStackBlock_pos C))
  rwa [entry_of_pos (compileLStackBlock_pos C)] at h

-- Execution specification for `lbDrainWhile` via `lstack_loop_exec`.
private theorem lbDrainWhile_exec (r : Fin 16) (onFalse onTrue : LStackBlock 16 1)
    (P : Word → List Word → List Symbol → Prop) (T bodyCost : Nat)
    (hinv_wf : ∀ w regs R, P w regs R → regs.length = 16 ∧ regs[r.val]? = some w ∧ regsTotalLen regs ≤ T)
    (hstepB : ∀ (b : Bool) ws regs M R p' base' exits', regs.length = 16 → 2 ≤ M → P (b :: ws) regs R →
      Installed (compileLStackBlock (if b then onTrue else onFalse)) p' base' exits' →
      ∃ t ≤ bodyCost, ∃ regs' M' R', Executes (step p') (base', stLeftTape (regs.set r.val ws) M R) t
        (exits' 0, stLeftTape regs' M' R') ∧ 2 ≤ M' ∧ P ws regs' R') :
    ∀ {p : Program} {base : Nat} {exits : Fin 1 → Nat} (w : Word) (regs : List Word)
      (M : Nat) (R : List Symbol), Installed (compileLStackBlock (lbDrainWhile r onFalse onTrue)) p base exits →
      2 ≤ M → P w regs R → ∃ t ≤ w.length * (4 * T + 256 + bodyCost + 26) + (4 * T + 256 + 26),
        ∃ regs' M' R', Executes (step p) (base, stLeftTape regs M R) t (exits 0, stLeftTape regs' M' R') ∧
          2 ≤ M' ∧ P [] regs' R' := by
  intro p base exits w regs M R hinst hM hP
  let stepB := 4 * T + 256 + bodyCost + 26
  let bound : Nat → Nat := fun n => n * stepB + (4 * T + 256 + 26)
  let inv : Nat → TapeData → Prop := fun n td =>
    ∃ w' regs' M' R', td = stLeftTape regs' M' R' ∧ 2 ≤ M' ∧ w'.length = n ∧ P w' regs' R'
  let post : TapeData → Prop := fun td => ∃ regs' M' R', td = stLeftTape regs' M' R' ∧ 2 ≤ M' ∧ P [] regs' R'
  obtain ⟨tot, htot, td_end, he, regs', M', R', htd, hM', hP'⟩ :=
    lstack_loop_exec _ hinst inv post bound
      (fun n td hB ⟨w', regs', M', R', htd1, hM1, hwlen, hP1⟩ => by
        subst htd1; cases w' with
        | nil => simp at hwlen
        | cons b ws =>
            simp only [List.length_cons, Nat.succ.injEq] at hwlen
            obtain ⟨hlen', hr_opt, hT'⟩ := hinv_wf (b :: ws) regs' R' hP1
            have hr_lt : r.val < regs'.length := hlen'.symm ▸ r.isLt
            have hr_eq : regs'[r.val]'hr_lt = b :: ws := by
              rw [List.getElem?_eq_getElem hr_lt] at hr_opt; exact Option.some.inj hr_opt
            obtain ⟨hp, _, hF, hT⟩ := lstack_seq3_parts Nat.zero_lt_two hB
            obtain ⟨t₀, ht₀, M₁, hM₁, s₀⟩ := lstack_pop_exec r hp regs' hlen' M' hM1 R'; rw [hr_eq] at s₀
            have hsub_eq : bound (n + 1) - bound n = stepB := by
              dsimp only [bound]; rw [Nat.add_mul, Nat.one_mul]; omega
            cases b <;> dsimp only at s₀
            · rw [exits3_one] at s₀
              have hF_b := hF.seq_left (Or.inr (compileLStackBlock_pos (.jump 1)))
              rw [entry_of_pos (compileLStackBlock_pos (.jump 1))] at hF_b
              obtain ⟨t₁, ht₁, regs₂, M₂, R₂, s₁, hM₂, hP₂⟩ := hstepB false ws regs' M₁ R' p _ _ hlen' hM₁ hP1 hF_b
              have s₂ := lstack_jump_exec (1 : Fin 2) hF.seq_right (stLeftTape regs₂ M₂ R₂); rw [exits2_one] at s₂
              refine ⟨t₀ + (t₁ + 1), by rw [hsub_eq]; dsimp only [stepB]; omega, stLeftTape regs₂ M₂ R₂,
                execComp s₀ (execComp s₁ s₂), ⟨ws, regs₂, M₂, R₂, rfl, hM₂, hwlen, hP₂⟩,
                by dsimp only [bound]; rw [Nat.add_mul, Nat.one_mul]; omega⟩
            · rw [exits3_two] at s₀
              have hT_b := hT.seq_left (Or.inr (compileLStackBlock_pos (.jump 1)))
              rw [entry_of_pos (compileLStackBlock_pos (.jump 1))] at hT_b
              obtain ⟨t₁, ht₁, regs₂, M₂, R₂, s₁, hM₂, hP₂⟩ := hstepB true ws regs' M₁ R' p _ _ hlen' hM₁ hP1 hT_b
              have s₂ := lstack_jump_exec (1 : Fin 2) hT.seq_right (stLeftTape regs₂ M₂ R₂); rw [exits2_one] at s₂
              refine ⟨t₀ + (t₁ + 1), by rw [hsub_eq]; dsimp only [stepB]; omega, stLeftTape regs₂ M₂ R₂,
                execComp s₀ (execComp s₁ s₂), ⟨ws, regs₂, M₂, R₂, rfl, hM₂, hwlen, hP₂⟩,
                by dsimp only [bound]; rw [Nat.add_mul, Nat.one_mul]; omega⟩)
      (fun td hB ⟨w', regs', M', R', htd1, hM1, hwlen, hP1⟩ => by
        subst htd1; obtain rfl : w' = [] := List.length_eq_zero_iff.mp hwlen
        obtain ⟨hlen', hr_opt, hT'⟩ := hinv_wf [] regs' R' hP1
        have hr_lt : r.val < regs'.length := hlen'.symm ▸ r.isLt
        have hr_eq : regs'[r.val]'hr_lt = [] := by
          rw [List.getElem?_eq_getElem hr_lt] at hr_opt; exact Option.some.inj hr_opt
        obtain ⟨hp, hj, _, _⟩ := lstack_seq3_parts Nat.zero_lt_two hB
        obtain ⟨t₀, ht₀, M₁, hM₁, s₀⟩ := lstack_pop_exec r hp regs' hlen' M' hM1 R'
        rw [hr_eq] at s₀; dsimp only at s₀; rw [exits3_zero, List.tail_nil] at s₀
        have hnoop : regs'.set r.val [] = regs' := by
          refine List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_
          by_cases heq : i = r.val
          · subst heq; simp [hr_eq]
          · simp [List.getElem_set_of_ne (Ne.symm heq)]
        rw [hnoop] at s₀
        have s₁ := lstack_jump_exec (0 : Fin 2) hj (stLeftTape regs' M₁ R'); rw [exits2_zero] at s₁
        exact ⟨t₀ + 1, by dsimp only [bound]; omega, stLeftTape regs' M₁ R',
          execComp s₀ s₁, regs', M₁, R', rfl, hM₁, hP1⟩)
      w.length (stLeftTape regs M R) ⟨w, regs, M, R, rfl, hM, rfl, hP⟩
  subst htd; exact ⟨tot, htot, regs', M', R', he, hM', hP'⟩

-- Push marked input pair `[some b, some false]` onto right tape `R`.
private def diagPair (b : Bool) : LStackBlock 16 1 :=
  .seq (.pushRight false) (.pushRight b)

-- Execute `diagPair b` on `stLeftTape regs M R`.
private theorem diagPair_exec (b : Bool) {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (hinst : Installed (compileLStackBlock (diagPair b)) p base exits)
    (regs : List Word) (hlen : regs.length = 16) (M : Nat) (hM : 2 ≤ M) (R : List Symbol) :
    ∃ t ≤ 14 * regsTotalLen regs + 600, ∃ M' ≥ 2,
      Executes (step p) (base, stLeftTape regs M R) t
        (exits 0, stLeftTape regs M' ([some b, some false] ++ R)) := by
  obtain ⟨t₁, ht₁, M₁, hM₁, s₁⟩ := lstack_pushRight_exec (k := 16) false (lbSeq_left hinst) regs hlen M hM R
  obtain ⟨t₂, ht₂, M₂, hM₂, s₂⟩ :=
    lstack_pushRight_exec (k := 16) b hinst.seq_right regs hlen M₁ hM₁ (some false :: R)
  rw [exits1_app] at s₁
  exact ⟨t₁ + t₂, by clear * - ht₁ ht₂; omega, M₂, hM₂, execComp s₁ s₂⟩

-- Push 5 `false` bits onto `dr0`.
private def lbPush5False : LStackBlock 16 1 :=
  .seq (.push dr0 false) (.seq (.push dr0 false) (.seq (.push dr0 false) (.seq (.push dr0 false) (.push dr0 false))))

-- Execute `lbPush5False` on `stLeftTape (v0 :: tail) M R`.
private theorem lbPush5False_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (hinst : Installed (compileLStackBlock lbPush5False) p base exits)
    (v0 : Word) (tail : List Word) (hlen : tail.length = 15) (M : Nat) (hM : 2 ≤ M) (R : List Symbol) :
    let T := regsTotalLen (v0 :: tail) + 5
    ∃ t ≤ 25 * T + 1000, ∃ M' ≥ 2,
      Executes (step p) (base, stLeftTape (v0 :: tail) M R) t
        (exits 0, stLeftTape ((List.replicate 5 false ++ v0) :: tail) M' R) := by
  have hl : (v0 :: tail).length = 16 := by simp [hlen]
  have step1 : ∀ (r : Fin 16), r = dr0 → ∀ (p' : Program) (b' : Nat) (ex' : Fin 1 → Nat),
      Installed (compileLStackBlock (.push r false)) p' b' ex' →
      ∀ (w : Word) (M' : Nat), 2 ≤ M' →
      ∃ t ≤ 5 * (regsTotalLen (w :: tail)) + 200, ∃ M'' ≥ 2,
        Executes (step p') (b', stLeftTape (w :: tail) M' R) t
          (ex' 0, stLeftTape ((false :: w) :: tail) M'' R) := by
    intro r hr p' b' ex' hi w M' hM'
    subst hr; obtain ⟨t, ht, M'', hM'', s⟩ := lstack_push_exec dr0 false hi (w :: tail) hl M' hM' R
    exact ⟨t, by clear * - ht; omega, M'', hM'', s⟩
  have h0 := hinst.seq_left (Or.inr (compileLStackBlock_pos _))
  rw [entry_of_pos (compileLStackBlock_pos _)] at h0
  obtain ⟨t₁, ht₁, M₁, hM₁, s₁⟩ := step1 dr0 rfl p base _ h0 v0 M hM
  have h1 := hinst.seq_right.seq_left (Or.inr (compileLStackBlock_pos _))
  rw [entry_of_pos (compileLStackBlock_pos _)] at h1
  obtain ⟨t₂, ht₂, M₂, hM₂, s₂⟩ := step1 dr0 rfl p _ _ h1 (false :: v0) M₁ hM₁
  have h2 := hinst.seq_right.seq_right.seq_left (Or.inr (compileLStackBlock_pos _))
  rw [entry_of_pos (compileLStackBlock_pos _)] at h2
  obtain ⟨t₃, ht₃, M₃, hM₃, s₃⟩ := step1 dr0 rfl p _ _ h2 (false :: false :: v0) M₂ hM₂
  have h3 := hinst.seq_right.seq_right.seq_right.seq_left (Or.inr (compileLStackBlock_pos _))
  rw [entry_of_pos (compileLStackBlock_pos _)] at h3
  obtain ⟨t₄, ht₄, M₄, hM₄, s₄⟩ := step1 dr0 rfl p _ _ h3 (false :: false :: false :: v0) M₃ hM₃
  obtain ⟨t₅, ht₅, M₅, hM₅, s₅⟩ := step1 dr0 rfl p _ exits hinst.seq_right.seq_right.seq_right.seq_right
    (false :: false :: false :: false :: v0) M₄ hM₄
  rw [exits1_app] at s₁ s₂ s₃ s₄
  have hcomb := execComp (execComp (execComp (execComp s₁ s₂) s₃) s₄) s₅
  simp only [List.replicate_succ, List.replicate_zero, List.nil_append, List.cons_append] at hcomb ⊢
  refine ⟨t₁ + t₂ + t₃ + t₄ + t₅, ?_, M₅, hM₅, hcomb⟩
  simp only [regsTotalLen, List.length_cons] at ht₁ ht₂ ht₃ ht₄ ht₅ ⊢
  clear * - ht₁ ht₂ ht₃ ht₄ ht₅; omega

-- Push 22 `false` bits onto `dr0`.
private def lbPush22False : LStackBlock 16 1 :=
  .seq lbPush5False (.seq lbPush5False (.seq lbPush5False (.seq lbPush5False
    (.seq (.push dr0 false) (.push dr0 false)))))

-- Execute `lbPush22False` on empty `dr0`.
private theorem lbPush22False_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (hinst : Installed (compileLStackBlock lbPush22False) p base exits)
    (tail : List Word) (hlen : tail.length = 15) (M : Nat) (hM : 2 ≤ M) (R : List Symbol) :
    let T := regsTotalLen ([] :: tail) + 22
    ∃ t ≤ 150 * T + 5000, ∃ M' ≥ 2,
      Executes (step p) (base, stLeftTape ([] :: tail) M R) t
        (exits 0, stLeftTape (List.replicate 22 false :: tail) M' R) := by
  have hl : ([] :: tail).length = 16 := by simp [hlen]
  obtain ⟨t₁, ht₁, M₁, hM₁, s₁⟩ := lbPush5False_exec (lbSeq_left hinst) [] tail hlen M hM R
  rw [show List.replicate 5 false ++ ([] : Word) = List.replicate 5 false by decide] at s₁
  obtain ⟨t₂, ht₂, M₂, hM₂, s₂⟩ :=
    lbPush5False_exec (lbSeq_left hinst.seq_right) (List.replicate 5 false) tail hlen M₁ hM₁ R
  rw [show List.replicate 5 false ++ List.replicate 5 false = List.replicate 10 false by decide] at s₂
  obtain ⟨t₃, ht₃, M₃, hM₃, s₃⟩ :=
    lbPush5False_exec (lbSeq_left hinst.seq_right.seq_right) (List.replicate 10 false) tail hlen M₂ hM₂ R
  rw [show List.replicate 5 false ++ List.replicate 10 false = List.replicate 15 false by decide] at s₃
  obtain ⟨t₄, ht₄, M₄, hM₄, s₄⟩ :=
    lbPush5False_exec (lbSeq_left hinst.seq_right.seq_right.seq_right) (List.replicate 15 false) tail hlen M₃ hM₃ R
  rw [show List.replicate 5 false ++ List.replicate 15 false = List.replicate 20 false by decide] at s₄
  obtain ⟨t₅, ht₅, M₅, hM₅, s₅⟩ := lstack_push_exec dr0 false
    (lbSeq_left hinst.seq_right.seq_right.seq_right.seq_right)
    (List.replicate 20 false :: tail) (by simp [List.length_cons, hlen]) M₄ hM₄ R
  rw [show ((List.replicate 20 false :: tail).set dr0.val (false :: _)) = List.replicate 21 false :: tail by
    simp [List.replicate_succ]] at s₅
  obtain ⟨t₆, ht₆, M₆, hM₆, s₆⟩ := lstack_push_exec dr0 false
    hinst.seq_right.seq_right.seq_right.seq_right.seq_right
    (List.replicate 21 false :: tail) (by simp [List.length_cons, hlen]) M₅ hM₅ R
  rw [show ((List.replicate 21 false :: tail).set dr0.val (false :: _)) = List.replicate 22 false :: tail by
    simp [List.replicate_succ]] at s₆
  rw [exits1_app] at s₁ s₂ s₃ s₄ s₅
  have hcomb := execComp (execComp (execComp (execComp (execComp s₁ s₂) s₃) s₄) s₅) s₆
  refine ⟨t₁ + t₂ + t₃ + t₄ + t₅ + t₆, ?_, M₆, hM₆, hcomb⟩
  simp only [regsTotalLen, List.length_replicate, List.length_nil] at ht₁ ht₂ ht₃ ht₄ ht₅ ht₆ ⊢
  clear * - ht₁ ht₂ ht₃ ht₄ ht₅ ht₆; omega

-- Scan leading `false` bits from `R` into `dr1` (unary) while recording prefix bits in `dr2`.
private def diagExpReadZeros : LStackBlock 16 1 :=
  .loop (.seq3 (.popInput dr2) (.jump 0) (.seq (.push dr1 true) (.jump 1)) (.jump 0))

-- Scan any remaining bits of `R` into `dr2`.
private def diagExpReadRest : LStackBlock 16 1 :=
  .loop (.seq3 (.popInput dr2) (.jump 0) (.jump 1) (.jump 1))

-- Execute `diagExpReadZeros` on `stLeftTape (mkRegs16 [] [] [] ...) M (w.map some)`.
private theorem diagExpReadZeros_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (hinst : Installed (compileLStackBlock diagExpReadZeros) p base exits)
    (w : Word) (M : Nat) (hM : 2 ≤ M) :
    let zp := zeroPrefix w; let rest := afterZeroPrefix w
    let taken := zp ++ match rest with | [] => [] | b :: _ => [b]
    let rem := match rest with | [] => [] | _ :: xs => xs
    ∃ t ≤ (w.length + 1) * (25 * w.length + 700), ∃ M' ≥ 2,
      Executes (step p) (base, stLeftTape (mkRegs16 [] [] [] [] [] [] [] [] [] [] [] [] [] [] [] []) M (w.map some)) t
        (exits 0, stLeftTape (mkRegs16 [] (List.replicate zp.length true) taken.reverse
          [] [] [] [] [] [] [] [] [] [] [] [] []) M' (rem.map some)) := by
  let stepB := 25 * w.length + 700
  let bound : Nat → Nat := fun n => n * stepB + stepB
  let inv : Nat → TapeData → Prop := fun n td =>
    ∃ (acc suf : Word) (Mj : Nat), 2 ≤ Mj ∧ (zeroPrefix suf).length = n ∧
      acc.length + suf.length ≤ w.length ∧
      (∀ x ∈ acc, x = false) ∧
      (zeroPrefix w).length = acc.length + (zeroPrefix suf).length ∧
      afterZeroPrefix w = afterZeroPrefix suf ∧
      w = acc ++ suf ∧
      td = stLeftTape (mkRegs16 [] (List.replicate acc.length true) acc.reverse
        [] [] [] [] [] [] [] [] [] [] [] [] []) Mj (suf.map some)
  let zp := zeroPrefix w; let rest := afterZeroPrefix w
  let taken := zp ++ match rest with | [] => [] | b :: _ => [b]
  let rem := match rest with | [] => [] | _ :: xs => xs
  let post : TapeData → Prop := fun td => ∃ M' ≥ 2,
    td = stLeftTape (mkRegs16 [] (List.replicate zp.length true) taken.reverse
      [] [] [] [] [] [] [] [] [] [] [] [] []) M' (rem.map some)
  obtain ⟨tot, htot, td_end, he, M', hM', htd⟩ :=
    lstack_loop_exec _ hinst inv post bound
      (fun n td hB ⟨acc, suf, Mj, hMj, hzpS, hsum, haccF, hzpLen, hafter, hw_eq, htd⟩ => by
        subst htd; cases suf with
        | nil => simp [zeroPrefix] at hzpS
        | cons b bs =>
            cases b
            · simp only [zeroPrefix, List.length_cons, Nat.succ.injEq] at hzpS
              let regs := mkRegs16 [] (List.replicate acc.length true) acc.reverse
                [] [] [] [] [] [] [] [] [] [] [] [] []
              have htotLen : regsTotalLen regs ≤ 2 * w.length := by
                rw [mkRegs16_totalLen]; simp only [List.length_replicate, List.length_reverse, List.length_nil]
                clear * - hsum; simp only [List.length_cons] at hsum; omega
              obtain ⟨hp, _, hF, _⟩ := lstack_seq3_parts Nat.zero_lt_two hB
              obtain ⟨_, hpop⟩ := lstack_popInput_exec dr2 hp regs rfl Mj hMj (false :: bs)
              obtain ⟨t₀, ht₀, M₁, hM₁, s₀⟩ := hpop false bs rfl
              have hsub : bound (n + 1) - bound n = stepB := by
                dsimp only [bound]; rw [Nat.add_mul, Nat.one_mul]; omega
              simp only [Bool.false_eq_true, ↓reduceIte] at s₀
              rw [exits3_one] at s₀
              have hF_p := hF.seq_left (Or.inr (compileLStackBlock_pos (.jump 1)))
              rw [entry_of_pos (compileLStackBlock_pos (.jump 1))] at hF_p
              let regs1 := regs.set dr2.val (false :: acc.reverse)
              obtain ⟨t₁, ht₁, M₂, hM₂, s₁⟩ := lstack_push_exec dr1 true hF_p
                regs1 (by simp [regs1, regs]) M₁ hM₁ (bs.map some)
              have hg1 : regs1[dr1.val]'(by simp [regs1, regs]) = List.replicate acc.length true := rfl
              have hset : (regs1.set dr1.val (true :: List.replicate acc.length true)) =
                  mkRegs16 [] (List.replicate (acc ++ [false]).length true) (acc ++ [false]).reverse
                    [] [] [] [] [] [] [] [] [] [] [] [] [] := by
                simp [regs1, regs, List.replicate_succ, List.reverse_append]
              rw [hg1, hset] at s₁
              have s₂ := lstack_jump_exec (1 : Fin 2) hF.seq_right
                (stLeftTape (mkRegs16 [] (List.replicate (acc ++ [false]).length true) (acc ++ [false]).reverse
                  [] [] [] [] [] [] [] [] [] [] [] [] []) M₂ (bs.map some))
              rw [exits2_one] at s₂
              have hrt1 : regsTotalLen regs1 ≤ 2 * w.length + 1 := by
                simp only [regs1, regs, regsTotalLen, List.set, List.length_cons, List.length_replicate,
                  List.length_reverse, List.length_nil] at hsum ⊢
                clear * - hsum; omega
              refine ⟨t₀ + (t₁ + 1), by rw [hsub]; dsimp only [stepB]; clear * - ht₀ ht₁ htotLen hrt1; omega, _,
                execComp s₀ (execComp s₁ s₂),
                ⟨acc ++ [false], bs, M₂, hM₂, hzpS,
                  (by simp only [List.length_append, List.length_cons, List.length_nil]
                      clear * - hsum; simp only [List.length_cons] at hsum; omega),
                  fun x hx => by simp at hx; rcases hx with hx | rfl; exact haccF x hx; rfl,
                  (by simp only [List.length_append, List.length_cons, List.length_nil, zeroPrefix] at hzpLen ⊢
                      omega),
                  by simpa [afterZeroPrefix] using hafter,
                  by simpa [List.append_assoc] using hw_eq, rfl⟩,
                by dsimp only [bound]; rw [Nat.add_mul, Nat.one_mul]; omega⟩
            · simp [zeroPrefix] at hzpS)
      (fun td hB ⟨acc, suf, Mj, hMj, hzpS, hsum, _, hzpLen, hafter, hw_eq, htd⟩ => by
        subst htd
        let regs := mkRegs16 [] (List.replicate acc.length true) acc.reverse
          [] [] [] [] [] [] [] [] [] [] [] [] []
        have htotLen : regsTotalLen regs ≤ 2 * w.length := by
          rw [mkRegs16_totalLen]; simp only [List.length_replicate, List.length_reverse, List.length_nil]
          clear * - hsum; omega
        obtain ⟨hp, hj0, _, hj2⟩ := lstack_seq3_parts Nat.zero_lt_two hB
        cases suf with
        | nil =>
            obtain ⟨hpop0, _⟩ := lstack_popInput_exec dr2 hp regs rfl Mj hMj []
            obtain ⟨t₀, ht₀, M₁, hM₁, s₀⟩ := hpop0 rfl
            rw [exits3_zero] at s₀
            have s₁ := lstack_jump_exec (0 : Fin 2) hj0 (stLeftTape regs M₁ []); rw [exits2_zero] at s₁
            have hafter0 : afterZeroPrefix [] = [] := rfl
            have hzp0 : zeroPrefix [] = [] := rfl
            rw [hafter0] at hafter; rw [hzp0, List.length_nil, Nat.add_zero] at hzpLen
            have hacc_zp : acc = zp := by
              rw [← zeroPrefix_append_after w, hafter, List.append_nil, List.append_nil] at hw_eq
              exact hw_eq.symm
            have htk : taken = acc := by dsimp only [taken, rest]; rw [hafter, hacc_zp, List.append_nil]
            have hrm : rem = [] := by dsimp only [rem, rest]; rw [hafter]
            have heq_r : regs = mkRegs16 [] (List.replicate zp.length true) taken.reverse
                [] [] [] [] [] [] [] [] [] [] [] [] [] := by rw [hzpLen, htk]
            have hmap : ([] : List Symbol) = rem.map some := by simp [hrm]
            have hcomb : Executes (step p) (base, stLeftTape regs Mj []) (t₀ + 1)
                (exits 0, stLeftTape (mkRegs16 [] (List.replicate zp.length true) taken.reverse
                  [] [] [] [] [] [] [] [] [] [] [] [] []) M₁ (rem.map some)) := by
              rw [← heq_r, ← hmap]; exact execComp s₀ s₁
            exact ⟨t₀ + 1, by dsimp only [bound]; clear * - ht₀ htotLen; omega, _, hcomb, M₁, hM₁, rfl⟩
        | cons b bs =>
            cases b
            · simp [zeroPrefix] at hzpS
            · obtain ⟨_, hpop⟩ := lstack_popInput_exec dr2 hp regs rfl Mj hMj (true :: bs)
              obtain ⟨t₀, ht₀, M₁, hM₁, s₀⟩ := hpop true bs rfl
              simp only [↓reduceIte] at s₀
              rw [exits3_two] at s₀
              have s₁ := lstack_jump_exec (0 : Fin 2) hj2
                (stLeftTape (regs.set dr2.val (true :: acc.reverse)) M₁ (bs.map some))
              rw [exits2_zero] at s₁
              have hzp0 : zeroPrefix (true :: bs) = [] := rfl
              have hafter0 : afterZeroPrefix (true :: bs) = true :: bs := rfl
              rw [hzp0, List.length_nil, Nat.add_zero] at hzpLen
              rw [hafter0] at hafter
              have hacc_zp : acc = zp := by
                have hw' := hw_eq
                rw [← zeroPrefix_append_after w, hafter] at hw'
                have hlen_eq : zp.length = acc.length := hzpLen
                have htk_eq := congrArg (List.take acc.length) hw'
                rw [← hlen_eq] at htk_eq
                have hzp_self : (zeroPrefix w).length = zp.length := rfl
                rw [List.take_left' hzp_self, List.take_left' hlen_eq.symm] at htk_eq
                exact htk_eq.symm
              have htk : taken = acc ++ [true] := by dsimp only [taken, rest]; rw [hafter, hacc_zp]
              have hrm : rem = bs := by dsimp only [rem, rest]; rw [hafter]
              have hset : regs.set dr2.val (true :: acc.reverse) =
                  mkRegs16 [] (List.replicate zp.length true) taken.reverse
                    [] [] [] [] [] [] [] [] [] [] [] [] [] := by
                rw [hzpLen, htk, List.reverse_append]; rfl
              have hmap : bs.map some = rem.map some := by rw [hrm]
              have hcomb := execComp s₀ s₁
              rw [hset, hmap] at hcomb
              exact ⟨t₀ + 1, by dsimp only [bound]; clear * - ht₀ htotLen; omega, _,
                hcomb, M₁, hM₁, rfl⟩)
      (zeroPrefix w).length
      (stLeftTape (mkRegs16 [] [] [] [] [] [] [] [] [] [] [] [] [] [] [] []) M (w.map some))
      ⟨[], w, M, hM, rfl, (by simp), fun _ hx => by simp at hx, by simp, rfl, rfl, rfl⟩
  subst htd
  have hle_b : (zeroPrefix w).length * stepB + stepB ≤ (w.length + 1) * stepB := by
    have hzp_le : (zeroPrefix w).length ≤ w.length := by rw [zeroPrefix_length]; exact leadingZeros_le w
    rw [Nat.succ_mul]; exact Nat.add_le_add_right (Nat.mul_le_mul_right stepB hzp_le) stepB
  exact ⟨tot, le_trans htot hle_b, M', hM', he⟩

-- Execute `diagExpReadRest` draining `rem.map some` onto `taken.reverse = w.reverse`.
private theorem diagExpReadRest_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (hinst : Installed (compileLStackBlock diagExpReadRest) p base exits)
    (w : Word) (M : Nat) (hM : 2 ≤ M) :
    let zp := zeroPrefix w; let rest := afterZeroPrefix w
    let taken := zp ++ match rest with | [] => [] | b :: _ => [b]
    let rem := match rest with | [] => [] | _ :: xs => xs
    ∃ t ≤ (w.length + 1) * (25 * w.length + 700), ∃ M' ≥ 2,
      Executes (step p) (base, stLeftTape (mkRegs16 [] (List.replicate zp.length true) taken.reverse
        [] [] [] [] [] [] [] [] [] [] [] [] []) M (rem.map some)) t
        (exits 0, stLeftTape (mkRegs16 [] (List.replicate zp.length true) w.reverse
          [] [] [] [] [] [] [] [] [] [] [] [] []) M' []) := by
  let zp := zeroPrefix w; let rest := afterZeroPrefix w
  let taken := zp ++ match rest with | [] => [] | b :: _ => [b]
  let rem := match rest with | [] => [] | _ :: xs => xs
  have htr : taken ++ rem = w := by
    have hsplit : (match rest with | [] => [] | b :: _ => [b]) ++ rem = rest := by
      dsimp only [rem]; cases rest <;> simp
    rw [← zeroPrefix_append_after w]; dsimp only [taken, zp, rest]; rw [List.append_assoc, hsplit]
  let stepB := 25 * w.length + 700
  let bound : Nat → Nat := fun n => n * stepB + stepB
  let inv : Nat → TapeData → Prop := fun n td =>
    ∃ (acc suf : Word) (Mj : Nat), 2 ≤ Mj ∧ suf.length = n ∧ acc ++ suf = w ∧
      td = stLeftTape (mkRegs16 [] (List.replicate zp.length true) acc.reverse
        [] [] [] [] [] [] [] [] [] [] [] [] []) Mj (suf.map some)
  let post : TapeData → Prop := fun td => ∃ M' ≥ 2,
    td = stLeftTape (mkRegs16 [] (List.replicate zp.length true) w.reverse
      [] [] [] [] [] [] [] [] [] [] [] [] []) M' []
  obtain ⟨tot, htot, td_end, he, M', hM', htd⟩ :=
    lstack_loop_exec _ hinst inv post bound
      (fun n td hB ⟨acc, suf, Mj, hMj, hlenS, hacc, htd⟩ => by
        subst htd; cases suf with
        | nil => simp at hlenS
        | cons b bs =>
            simp only [List.length_cons, Nat.succ.injEq] at hlenS
            let regs := mkRegs16 [] (List.replicate zp.length true) acc.reverse
              [] [] [] [] [] [] [] [] [] [] [] [] []
            have htotLen : regsTotalLen regs ≤ 2 * w.length := by
              have h1 := congrArg List.length hacc; simp only [List.length_append] at h1
              have hzp_le : zp.length ≤ w.length := by dsimp only [zp]; rw [zeroPrefix_length]; exact leadingZeros_le w
              rw [mkRegs16_totalLen]; simp only [List.length_replicate, List.length_reverse, List.length_nil]; omega
            obtain ⟨hp, _, hj1, hj2⟩ := lstack_seq3_parts Nat.zero_lt_two hB
            obtain ⟨_, hpop⟩ := lstack_popInput_exec dr2 hp regs rfl Mj hMj (b :: bs)
            obtain ⟨t₀, ht₀, M₁, hM₁, s₀⟩ := hpop b bs rfl
            have hsub : bound (n + 1) - bound n = stepB := by
              dsimp only [bound]; rw [Nat.add_mul, Nat.one_mul]; omega
            have hacc' : (acc ++ [b]) ++ bs = w := by simpa [List.append_assoc] using hacc
            have hset : regs.set dr2.val (b :: acc.reverse) =
                mkRegs16 [] (List.replicate zp.length true) (acc ++ [b]).reverse
                  [] [] [] [] [] [] [] [] [] [] [] [] [] := by
              simp [regs, List.reverse_append]
            have hg2 : regs[dr2.val]'(by simp [regs]) = acc.reverse := rfl
            rw [hg2] at s₀
            cases b <;> dsimp only at s₀
            · simp only [Bool.false_eq_true, ↓reduceIte] at s₀
              rw [exits3_one] at s₀
              have s₁ := lstack_jump_exec (1 : Fin 2) hj1
                (stLeftTape (regs.set dr2.val (false :: acc.reverse)) M₁ (bs.map some))
              rw [exits2_one] at s₁
              have hcomb := execComp s₀ s₁
              rw [hset] at hcomb
              exact ⟨t₀ + 1, by rw [hsub]; dsimp only [stepB]; clear * - ht₀ htotLen; omega, _,
                hcomb, ⟨acc ++ [false], bs, M₁, hM₁, hlenS, hacc', rfl⟩,
                by dsimp only [bound]; rw [Nat.add_mul, Nat.one_mul]; omega⟩
            · simp only [↓reduceIte] at s₀
              rw [exits3_two] at s₀
              have s₁ := lstack_jump_exec (1 : Fin 2) hj2
                (stLeftTape (regs.set dr2.val (true :: acc.reverse)) M₁ (bs.map some))
              rw [exits2_one] at s₁
              have hcomb := execComp s₀ s₁
              rw [hset] at hcomb
              exact ⟨t₀ + 1, by rw [hsub]; dsimp only [stepB]; clear * - ht₀ htotLen; omega, _,
                hcomb, ⟨acc ++ [true], bs, M₁, hM₁, hlenS, hacc', rfl⟩,
                by dsimp only [bound]; rw [Nat.add_mul, Nat.one_mul]; omega⟩)
      (fun td hB ⟨acc, suf, Mj, hMj, hlenS, hacc, htd⟩ => by
        subst htd; obtain rfl : suf = [] := List.length_eq_zero_iff.mp hlenS
        simp only [List.append_nil] at hacc; subst hacc
        let regs := mkRegs16 [] (List.replicate zp.length true) acc.reverse
          [] [] [] [] [] [] [] [] [] [] [] [] []
        have htotLen : regsTotalLen regs ≤ 2 * acc.length := by
          have hzp_le : zp.length ≤ acc.length := by dsimp only [zp]; rw [zeroPrefix_length]; exact leadingZeros_le acc
          rw [mkRegs16_totalLen]; simp only [List.length_replicate, List.length_reverse, List.length_nil]; omega
        obtain ⟨hp, hj0, _, _⟩ := lstack_seq3_parts Nat.zero_lt_two hB
        obtain ⟨hpop0, _⟩ := lstack_popInput_exec dr2 hp regs rfl Mj hMj []
        obtain ⟨t₀, ht₀, M₁, hM₁, s₀⟩ := hpop0 rfl; rw [exits3_zero] at s₀
        have s₁ := lstack_jump_exec (0 : Fin 2) hj0 (stLeftTape regs M₁ []); rw [exits2_zero] at s₁
        exact ⟨t₀ + 1, by dsimp only [bound]; clear * - ht₀ htotLen; omega, _, execComp s₀ s₁, M₁, hM₁, rfl⟩)
      rem.length (stLeftTape (mkRegs16 [] (List.replicate zp.length true) taken.reverse
        [] [] [] [] [] [] [] [] [] [] [] [] []) M (rem.map some))
      ⟨taken, rem, M, hM, rfl, htr, rfl⟩
  subst htd
  have hrem_le : rem.length ≤ w.length := by
    have h1 := congrArg List.length htr; simp only [List.length_append] at h1; omega
  have htot' : tot ≤ (w.length + 1) * (25 * w.length + 700) := by
    have h1 : bound rem.length ≤ (w.length + 1) * stepB := by
      dsimp only [bound, stepB]; rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
    exact le_trans htot h1
  exact ⟨tot, htot', M', hM', he⟩

-- Push `true` onto `dr3`, `dr4`, and `dr5` in one step of counting `|w|`.
private def lbCountBit : LStackBlock 16 1 :=
  .seq (.push dr3 true) (.seq (.push dr4 true) (.push dr5 true))

-- Left half of `diagExpPrep`: read `w`, count its length into `dr3..dr5`, and initialize `dr0` to `5 * |w| + 22`.
private def diagExpPrepLeft : LStackBlock 16 1 :=
  .seq diagExpReadZeros (.seq diagExpReadRest (.seq (sbCopy dr2 dr7 dr6)
    (.seq (lbDrainWhile dr7 lbCountBit lbCountBit)
      (.seq lbPush22False (lbDrainWhile dr4 lbPush5False lbPush5False)))))

-- Right half of `diagExpPrep`: serialize `(e, w, |w|)` into `BoundedAcceptance.encode` on `R`.
private def diagExpPrepRight : LStackBlock 16 1 :=
  .seq (diagPair false) (.seq (lbDrainWhile dr3 (diagPair true) (diagPair true))
    (.seq (lbDrainWhile dr2 (diagPair false) (diagPair true))
      (.seq (diagPair false) (.seq (lbDrainWhile dr5 (diagPair true) (diagPair true))
        (.seq (diagPair false) (.seq (lbDrainWhile dr1 (diagPair true) (diagPair true))
          (diagPair false)))))))

-- Complete `LStackBlock` preparing `mPad = 5 * |w| + 22` in `dr0` and
-- `FramedCallCandidate.markedInput (BoundedAcceptance.encode (leadingZeros w) w |w|)` on `R`.
private def diagExpPrep : LStackBlock 16 1 :=
  .seq diagExpPrepLeft diagExpPrepRight

-- Execution lemma for `diagExpPrepLeft`.
private theorem diagExpPrepLeft_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (hinst : Installed (compileLStackBlock diagExpPrepLeft) p base exits)
    (w : Word) (M : Nat) (hM : 2 ≤ M) :
    let n := w.length
    let e := leadingZeros w
    let mPad := 5 * n + 22
    ∃ t ≤ 20000 * (n + 2) ^ 2, ∃ M' ≥ 2,
      Executes (step p) (base, stLeftTape (mkRegs16 [] [] [] [] [] [] [] [] [] [] [] [] [] [] [] []) M (w.map some)) t
        (exits 0, stLeftTape (mkRegs16 (List.replicate mPad false) (List.replicate e true) w.reverse
          (List.replicate n true) [] (List.replicate n true) [] [] [] [] [] [] [] [] [] []) M' []) := by
  let n := w.length; let e := leadingZeros w
  have he_le : e ≤ n := leadingZeros_le w
  have hzp_eq : (zeroPrefix w).length = e := zeroPrefix_length w
  have hr1 := hinst.seq_right; have hr2 := hr1.seq_right; have hr3 := hr2.seq_right
  have hr4 := hr3.seq_right
  obtain ⟨t₁, ht₁, M₁, hM₁, s₁⟩ := diagExpReadZeros_exec (lbSeq_left hinst) w M hM
  obtain ⟨t₂, ht₂, M₂, hM₂, s₂⟩ := diagExpReadRest_exec (lbSeq_left hr1) w M₁ hM₁
  rw [hzp_eq] at s₁ s₂
  let rg2 := mkRegs16 [] (List.replicate e true) w.reverse [] [] [] [] [] [] [] [] [] [] [] [] []
  obtain ⟨t₃, ht₃, M₃, hM₃, s₃⟩ := sbCopy_exec (r := dr2) (dst := dr7) (scr := dr6)
    (by decide) (by decide) (by decide) (lbSeq_left hr2) rg2 rfl rfl M₂ hM₂ []
  let rg3 := mkRegs16 [] (List.replicate e true) w.reverse [] [] [] [] w.reverse [] [] [] [] [] [] [] []
  have hrg3 : rg2.set dr7.val (rg2[dr2.val]'(by simp [rg2]) ++ rg2[dr7.val]'(by simp [rg2])) = rg3 := by
    simp [rg2, rg3]
  rw [hrg3] at s₃
  have hT_le_cnt : 8 * n + 100 ≥ regsTotalLen rg3 + 3 * n := by
    rw [mkRegs16_totalLen]; simp only [List.length_replicate, List.length_reverse, List.length_nil]; omega
  obtain ⟨t₄, ht₄, rg4, M₄, R₄, s₄, hM₄, hP4⟩ := lbDrainWhile_exec dr7 lbCountBit lbCountBit
    (fun rem rs R' => ∃ j, j + rem.length = n ∧ R' = [] ∧
      rs = mkRegs16 [] (List.replicate e true) w.reverse
        (List.replicate j true) (List.replicate j true) (List.replicate j true)
        [] rem [] [] [] [] [] [] [] [])
    (8 * n + 100) (15 * (8 * n + 100) + 1000)
    (fun rem rs R' ⟨j, hj, hR', hrs⟩ => by
      subst hrs hR'
      refine ⟨rfl, rfl, ?_⟩
      rw [mkRegs16_totalLen]; simp only [List.length_replicate, List.length_reverse, List.length_nil]; omega)
    (fun b ws rs M' R' p' b' ex' hlen' hM' ⟨j, hj, hR', hrs⟩ hi => by
      subst hrs hR'
      have hi' : Installed (compileLStackBlock lbCountBit) p' b' ex' := by cases b <;> exact hi
      let rs0 := mkRegs16 [] (List.replicate e true) w.reverse (List.replicate j true)
        (List.replicate j true) (List.replicate j true) [] (b :: ws) [] [] [] [] [] [] [] []
      let rs1 := rs0.set dr7.val ws
      have hi3 := hi'.seq_left (Or.inr (compileLStackBlock_pos _))
      rw [entry_of_pos (compileLStackBlock_pos _)] at hi3
      obtain ⟨ta, hta, Ma, hMa, sa⟩ := lstack_push_exec dr3 true hi3 rs1 (by simp [rs1, rs0]) M' hM' []
      have hi4 := hi'.seq_right.seq_left (Or.inr (compileLStackBlock_pos _))
      rw [entry_of_pos (compileLStackBlock_pos _)] at hi4
      let rs2 := rs1.set dr3.val (true :: rs1[dr3.val]'(by simp [rs1, rs0]))
      obtain ⟨tb, htb, Mb, hMb, sb⟩ := lstack_push_exec dr4 true hi4 rs2 (by simp [rs2, rs1, rs0]) Ma hMa []
      let rs3 := rs2.set dr4.val (true :: rs2[dr4.val]'(by simp [rs2, rs1, rs0]))
      obtain ⟨tc, htc, Mc, hMc, sc⟩ :=
        lstack_push_exec dr5 true hi'.seq_right.seq_right rs3 (by simp [rs3, rs2, rs1, rs0]) Mb hMb []
      rw [exits1_app] at sa sb
      have hcomb := execComp (execComp sa sb) sc
      have hset : (rs3.set dr5.val (true :: rs3[dr5.val]'(by simp [rs3, rs2, rs1, rs0]))) =
          mkRegs16 [] (List.replicate e true) w.reverse (List.replicate (j + 1) true)
            (List.replicate (j + 1) true) (List.replicate (j + 1) true) [] ws [] [] [] [] [] [] [] [] := by
        simp [rs3, rs2, rs1, rs0, List.replicate_succ]
      rw [hset] at hcomb
      have hset0 : rs0.set dr7.val ws = rs1 := rfl
      rw [hset0]
      simp only [rs3, rs2, rs1, rs0, List.set, List.getElem_cons_succ,
        List.getElem_cons_zero, regsTotalLen, List.length_cons, List.length_replicate,
        List.length_reverse, List.length_nil] at hta htb htc hj
      refine ⟨ta + tb + tc, by clear * - hta htb htc hj he_le; omega, _, Mc, [], hcomb, hMc,
        j + 1, by omega, rfl, rfl⟩)
    w.reverse rg3 M₃ [] (lbSeq_left hr3) hM₃ ⟨0, by simp [n], rfl, rfl⟩
  rcases hP4 with ⟨j4, hj4, rfl, rfl⟩
  simp only [List.length_nil, Nat.add_zero] at hj4; subst hj4
  let tail4 : List Word := [List.replicate e true, w.reverse, List.replicate n true, List.replicate n true,
    List.replicate n true, [], [], [], [], [], [], [], [], [], []]
  obtain ⟨t₅, ht₅, M₅, hM₅, s₅⟩ := lbPush22False_exec (lbSeq_left hr4) tail4 rfl M₄ hM₄ []
  have h5_len : regsTotalLen (List.replicate 22 false :: tail4) + 5 * n ≤ 12 * n + 100 := by
    simp only [tail4, regsTotalLen, List.length_replicate, List.length_reverse, List.length_nil]; omega
  obtain ⟨t₆, ht₆, rg6, M₆, R₆, s₆, hM₆, hP6⟩ := lbDrainWhile_exec dr4 lbPush5False lbPush5False
    (fun rem rs R' => ∃ j, j + rem.length = n ∧ R' = [] ∧
      rs = mkRegs16 (List.replicate (5 * j + 22) false) (List.replicate e true) w.reverse
        (List.replicate n true) rem (List.replicate n true) [] [] [] [] [] [] [] [] [] [])
    (12 * n + 100) (25 * (12 * n + 100) + 1000)
    (fun rem rs R' ⟨j, hj, hR', hrs⟩ => by
      subst hrs hR'
      refine ⟨rfl, rfl, ?_⟩
      rw [mkRegs16_totalLen]; simp only [List.length_replicate, List.length_reverse, List.length_nil]; omega)
    (fun b ws rs M' R' p' b' ex' hlen' hM' ⟨j, hj, hR', hrs⟩ hi => by
      subst hrs hR'
      have hi' : Installed (compileLStackBlock lbPush5False) p' b' ex' := by cases b <;> exact hi
      let tail_b : List Word := [List.replicate e true, w.reverse, List.replicate n true, ws,
        List.replicate n true, [], [], [], [], [], [], [], [], [], []]
      obtain ⟨ta, hta, Ma, hMa, sa⟩ := lbPush5False_exec hi' (List.replicate (5 * j + 22) false) tail_b rfl M' hM' []
      have hcat : List.replicate 5 false ++ List.replicate (5 * j + 22) false =
          List.replicate (5 * (j + 1) + 22) false := by
        rw [← List.replicate_add]; congr 1; omega
      rw [hcat] at sa
      have hset : (mkRegs16 (List.replicate (5 * j + 22) false) (List.replicate e true) w.reverse
          (List.replicate n true) (b :: ws) (List.replicate n true) [] [] [] [] [] [] [] [] [] []).set dr4.val ws =
          List.replicate (5 * j + 22) false :: tail_b := rfl
      rw [hset]
      simp only [tail_b, regsTotalLen, List.length_replicate, List.length_reverse, List.length_nil] at hta
      refine ⟨ta, by simp only [List.length_cons] at hj; clear * - hta hj he_le; omega, _, Ma, [], sa, hMa,
        j + 1, by simp only [List.length_cons] at hj; omega, rfl, rfl⟩)
    (List.replicate n true) (List.replicate 22 false :: tail4) M₅ [] hr4.seq_right hM₅ ⟨0, by simp, rfl, rfl⟩
  rcases hP6 with ⟨j6, hj6, rfl, rfl⟩
  simp only [List.length_nil, Nat.add_zero] at hj6; subst hj6
  rw [exits1_app] at s₁ s₂ s₃ s₄ s₅
  have hcomb := execComp (execComp (execComp (execComp (execComp s₁ s₂) s₃) s₄) s₅) s₆
  refine ⟨t₁ + t₂ + t₃ + t₄ + t₅ + t₆, ?_, M₆, hM₆, hcomb⟩
  dsimp only [rg2, tail4, mkRegs16, n] at ht₁ ht₂ ht₃ ht₄ ht₅ ht₆ he_le ⊢
  simp only [List.getElem_cons_succ, List.getElem_cons_zero, List.length_reverse,
    List.length_replicate, List.length_nil, regsTotalLen, Nat.zero_add, Nat.add_zero] at ht₁ ht₂ ht₃ ht₄ ht₅ ht₆
  clear * - ht₁ ht₂ ht₃ ht₄ ht₅ ht₆ he_le
  have hsq : (w.length + 2) ^ 2 = (w.length + 2) * (w.length + 2) := Nat.pow_two _
  have h4sq : 4 ≤ (w.length + 2) ^ 2 :=
    show 2 * 2 ≤ (w.length + 2) ^ 2 by rw [hsq]; exact Nat.mul_le_mul (by omega) (by omega)
  have hlsq : w.length ≤ (w.length + 2) ^ 2 := by
    rw [hsq]; exact le_trans (by omega : w.length ≤ w.length + 2) (Nat.le_mul_of_pos_right _ (by omega))
  have ht1' : t₁ ≤ 700 * (w.length + 2) ^ 2 := by
    calc t₁ ≤ (w.length + 1) * (25 * w.length + 700) := ht₁
      _ ≤ (w.length + 2) * (700 * (w.length + 2)) := Nat.mul_le_mul (by omega) (by omega)
      _ = 700 * (w.length + 2) ^ 2 := by rw [hsq, Nat.mul_left_comm]
  have ht2' : t₂ ≤ 700 * (w.length + 2) ^ 2 := by
    calc t₂ ≤ (w.length + 1) * (25 * w.length + 700) := ht₂
      _ ≤ (w.length + 2) * (700 * (w.length + 2)) := Nat.mul_le_mul (by omega) (by omega)
      _ = 700 * (w.length + 2) ^ 2 := by rw [hsq, Nat.mul_left_comm]
  have ht3' : t₃ ≤ 3000 * (w.length + 2) ^ 2 := by
    have hmul : w.length * (37 * (2 * (e + w.length)) + 98 * 16 + 153) ≤ 2000 * (w.length + 2) ^ 2 := by
      calc w.length * (37 * (2 * (e + w.length)) + 98 * 16 + 153)
          ≤ (w.length + 2) * (2000 * (w.length + 2)) := Nat.mul_le_mul (by omega) (by omega)
        _ = 2000 * (w.length + 2) ^ 2 := by rw [hsq, Nat.mul_left_comm]
    have hlin : 8 * (2 * (e + w.length)) + 32 * 16 + 52 ≤ 1000 * (w.length + 2) ^ 2 := by omega
    omega
  have ht4' : t₄ ≤ 3000 * (w.length + 2) ^ 2 := by
    have hmul : w.length * (4 * (8 * w.length + 100) + 256 + (15 * (8 * w.length + 100) + 1000) + 26)
        ≤ 2500 * (w.length + 2) ^ 2 := by
      calc w.length * (4 * (8 * w.length + 100) + 256 + (15 * (8 * w.length + 100) + 1000) + 26)
          ≤ (w.length + 2) * (2500 * (w.length + 2)) := Nat.mul_le_mul (by omega) (by omega)
        _ = 2500 * (w.length + 2) ^ 2 := by rw [hsq, Nat.mul_left_comm]
    have hlin : 4 * (8 * w.length + 100) + 256 + 26 ≤ 500 * (w.length + 2) ^ 2 := by omega
    omega
  have ht5' : t₅ ≤ 3000 * (w.length + 2) ^ 2 := by omega
  have ht6' : t₆ ≤ 4500 * (w.length + 2) ^ 2 := by
    have hmul : w.length * (4 * (12 * w.length + 100) + 256 + (25 * (12 * w.length + 100) + 1000) + 26)
        ≤ 3500 * (w.length + 2) ^ 2 := by
      calc w.length * (4 * (12 * w.length + 100) + 256 + (25 * (12 * w.length + 100) + 1000) + 26)
          ≤ (w.length + 2) * (3500 * (w.length + 2)) := Nat.mul_le_mul (by omega) (by omega)
        _ = 3500 * (w.length + 2) ^ 2 := by rw [hsq, Nat.mul_left_comm]
    have hlin : 4 * (12 * w.length + 100) + 256 + 26 ≤ 1000 * (w.length + 2) ^ 2 := by omega
    omega
  omega

-- Execution lemma for `diagExpPrepRight`.
private theorem diagExpPrepRight_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (hinst : Installed (compileLStackBlock diagExpPrepRight) p base exits)
    (w : Word) (M : Nat) (hM : 2 ≤ M) :
    let n := w.length
    let e := leadingZeros w
    let mPad := 5 * n + 22
    let enc := BoundedAcceptance.encode e w n
    ∃ t ≤ 400000 * (n + 1) ^ 2, ∃ M' ≥ 2,
      Executes (step p) (base, stLeftTape (mkRegs16 (List.replicate mPad false) (List.replicate e true) w.reverse
          (List.replicate n true) [] (List.replicate n true) [] [] [] [] [] [] [] [] [] []) M []) t
        (exits 0, stLeftTape (List.replicate mPad false :: List.replicate 15 []) M'
          (FramedCallCandidate.markedInput enc)) := by
  let n := w.length; let e := leadingZeros w; let mPad := 5 * n + 22
  have he_le : e ≤ n := leadingZeros_le w
  have hr7 := hinst.seq_right; have hr8 := hr7.seq_right; have hr9 := hr8.seq_right
  have hr10 := hr9.seq_right; have hr11 := hr10.seq_right; have hr12 := hr11.seq_right
  let rg6 := mkRegs16 (List.replicate mPad false) (List.replicate e true) w.reverse
    (List.replicate n true) [] (List.replicate n true) [] [] [] [] [] [] [] [] [] []
  obtain ⟨t₇, ht₇, M₇, hM₇, s₇⟩ := diagPair_exec false (lbSeq_left hinst) rg6 rfl M hM []
  simp only [List.append_nil] at s₇
  let R7 : List Symbol := [some false, some false]
  have hT_6 : regsTotalLen rg6 ≤ 10 * n + 30 := by
    simp only [rg6, mkRegs16_totalLen, List.length_replicate, List.length_reverse, List.length_nil]; omega
  obtain ⟨t₈, ht₈, rg8, M₈, R₈, s₈, hM₈, hP8⟩ := lbDrainWhile_exec dr3 (diagPair true) (diagPair true)
    (fun rem rs R' => ∃ j, j + rem.length = n ∧
      rs = mkRegs16 (List.replicate mPad false) (List.replicate e true) w.reverse
        rem [] (List.replicate n true) [] [] [] [] [] [] [] [] [] [] ∧
      R' = (List.replicate j true).flatMap (fun b => [some b, some false]) ++ R7)
    (10 * n + 30) (14 * (10 * n + 30) + 600)
    (fun rem rs R' ⟨j, hj, hrs, _⟩ => by
      subst hrs; refine ⟨rfl, rfl, ?_⟩
      rw [mkRegs16_totalLen]; simp only [List.length_replicate, List.length_reverse, List.length_nil]; omega)
    (fun b ws rs M' R' p' b' ex' hlen' hM' ⟨j, hj, hrs, hR'⟩ hi => by
      subst hrs hR'
      have hi' : Installed (compileLStackBlock (diagPair true)) p' b' ex' := by cases b <;> exact hi
      have hset : (mkRegs16 (List.replicate mPad false) (List.replicate e true) w.reverse
          (b :: ws) [] (List.replicate n true) [] [] [] [] [] [] [] [] [] []).set dr3.val ws =
          mkRegs16 (List.replicate mPad false) (List.replicate e true) w.reverse
            ws [] (List.replicate n true) [] [] [] [] [] [] [] [] [] [] := rfl
      rw [hset]
      obtain ⟨ta, hta, Ma, hMa, sa⟩ := diagPair_exec true hi'
        (mkRegs16 (List.replicate mPad false) (List.replicate e true) w.reverse
          ws [] (List.replicate n true) [] [] [] [] [] [] [] [] [] []) rfl M' hM' _
      simp only [regsTotalLen, List.length_replicate, List.length_reverse, List.length_nil] at hta
      have hRe : [some true, some false] ++
          ((List.replicate j true).flatMap (fun b => [some b, some false]) ++ R7) =
          (List.replicate (j + 1) true).flatMap (fun b => [some b, some false]) ++ R7 := by
        simp [List.replicate_succ]
      rw [hRe] at sa
      refine ⟨ta, by simp only [List.length_cons] at hj; clear * - hta hj he_le; omega, _, Ma, _, sa, hMa,
        j + 1, by simp only [List.length_cons] at hj; omega, rfl, rfl⟩)
    (List.replicate n true) rg6 M₇ R7 (lbSeq_left hr7) hM₇ ⟨0, by simp, rfl, rfl⟩
  rcases hP8 with ⟨j8, hj8, rfl, rfl⟩
  simp only [List.length_nil, Nat.add_zero] at hj8; subst hj8
  let R8 := (List.replicate n true).flatMap (fun b => [some b, some false]) ++ R7
  let rg8 := mkRegs16 (List.replicate mPad false) (List.replicate e true) w.reverse
    [] [] (List.replicate n true) [] [] [] [] [] [] [] [] [] []
  obtain ⟨t₉, ht₉, rg9, M₉, R₉, s₉, hM₉, hP9⟩ := lbDrainWhile_exec dr2 (diagPair false) (diagPair true)
    (fun rem rs R' => ∃ acc : Word, acc.reverse ++ rem = w.reverse ∧
      rs = mkRegs16 (List.replicate mPad false) (List.replicate e true) rem
        [] [] (List.replicate n true) [] [] [] [] [] [] [] [] [] [] ∧
      R' = acc.flatMap (fun b => [some b, some false]) ++ R8)
    (10 * n + 30) (14 * (10 * n + 30) + 600)
    (fun rem rs R' ⟨acc, hacc, hrs, _⟩ => by
      subst hrs; refine ⟨rfl, rfl, ?_⟩
      have hlen_rem : rem.length ≤ n := by
        have := congrArg List.length hacc; simp only [List.length_append, List.length_reverse] at this; omega
      rw [mkRegs16_totalLen]; simp only [List.length_replicate, List.length_nil]; omega)
    (fun b ws rs M' R' p' b' ex' hlen' hM' ⟨acc, hacc, hrs, hR'⟩ hi => by
      subst hrs hR'
      have hi' : Installed (compileLStackBlock (diagPair b)) p' b' ex' := by cases b <;> exact hi
      have hset : (mkRegs16 (List.replicate mPad false) (List.replicate e true) (b :: ws)
          [] [] (List.replicate n true) [] [] [] [] [] [] [] [] [] []).set dr2.val ws =
          mkRegs16 (List.replicate mPad false) (List.replicate e true) ws
            [] [] (List.replicate n true) [] [] [] [] [] [] [] [] [] [] := rfl
      rw [hset]
      obtain ⟨ta, hta, Ma, hMa, sa⟩ := diagPair_exec b hi'
        (mkRegs16 (List.replicate mPad false) (List.replicate e true) ws
          [] [] (List.replicate n true) [] [] [] [] [] [] [] [] [] []) rfl M' hM' _
      have hlen_ws : ws.length ≤ n := by
        have := congrArg List.length hacc
        simp only [List.length_append, List.length_reverse, List.length_cons] at this; omega
      simp only [regsTotalLen, List.length_replicate, List.length_nil] at hta
      have hRe : [some b, some false] ++ (acc.flatMap (fun c => [some c, some false]) ++ R8) =
          (b :: acc).flatMap (fun c => [some c, some false]) ++ R8 := by simp
      rw [hRe] at sa
      refine ⟨ta, by clear * - hta hlen_ws he_le; omega, _, Ma, _, sa, hMa, b :: acc,
        by simpa [List.reverse_cons, List.append_assoc] using hacc, rfl, rfl⟩)
    w.reverse rg8 M₈ R8 (lbSeq_left hr8) hM₈ ⟨[], rfl, rfl, rfl⟩
  rcases hP9 with ⟨acc9, hacc9, rfl, rfl⟩
  have hacc9_eq : acc9 = w := by simpa using congrArg List.reverse hacc9
  subst hacc9_eq
  let R9 := acc9.flatMap (fun b => [some b, some false]) ++ R8
  let rg9 := mkRegs16 (List.replicate mPad false) (List.replicate e true) []
    [] [] (List.replicate n true) [] [] [] [] [] [] [] [] [] []
  obtain ⟨t₁₀, ht₁₀, M₁₀, hM₁₀, s₁₀⟩ := diagPair_exec false (lbSeq_left hr9) rg9 rfl M₉ hM₉ R9
  let R10 := [some false, some false] ++ R9
  obtain ⟨t₁₁, ht₁₁, rg11, M₁₁, R₁₁, s₁₁, hM₁₁, hP11⟩ := lbDrainWhile_exec dr5 (diagPair true) (diagPair true)
    (fun rem rs R' => ∃ j, j + rem.length = acc9.length ∧
      rs = mkRegs16 (List.replicate mPad false) (List.replicate e true) []
        [] [] rem [] [] [] [] [] [] [] [] [] [] ∧
      R' = (List.replicate j true).flatMap (fun b => [some b, some false]) ++ R10)
    (10 * n + 30) (14 * (10 * n + 30) + 600)
    (fun rem rs R' ⟨j, hj, hrs, _⟩ => by
      subst hrs; refine ⟨rfl, rfl, ?_⟩
      rw [mkRegs16_totalLen]; simp only [List.length_replicate, List.length_nil]; omega)
    (fun b ws rs M' R' p' b' ex' hlen' hM' ⟨j, hj, hrs, hR'⟩ hi => by
      subst hrs hR'
      have hi' : Installed (compileLStackBlock (diagPair true)) p' b' ex' := by cases b <;> exact hi
      have hset : (mkRegs16 (List.replicate mPad false) (List.replicate e true) []
          [] [] (b :: ws) [] [] [] [] [] [] [] [] [] []).set dr5.val ws =
          mkRegs16 (List.replicate mPad false) (List.replicate e true) []
            [] [] ws [] [] [] [] [] [] [] [] [] [] := rfl
      rw [hset]
      obtain ⟨ta, hta, Ma, hMa, sa⟩ := diagPair_exec true hi'
        (mkRegs16 (List.replicate mPad false) (List.replicate e true) []
          [] [] ws [] [] [] [] [] [] [] [] [] []) rfl M' hM' _
      simp only [regsTotalLen, List.length_replicate, List.length_nil] at hta
      have hRe : [some true, some false] ++
          ((List.replicate j true).flatMap (fun b => [some b, some false]) ++ R10) =
          (List.replicate (j + 1) true).flatMap (fun b => [some b, some false]) ++ R10 := by
        simp [List.replicate_succ]
      rw [hRe] at sa
      refine ⟨ta, by simp only [List.length_cons] at hj; clear * - hta hj he_le; omega, _, Ma, _, sa, hMa,
        j + 1, by simp only [List.length_cons] at hj; omega, rfl, rfl⟩)
    (List.replicate n true) rg9 M₁₀ R10 (lbSeq_left hr10) hM₁₀ ⟨0, by simp [n], rfl, rfl⟩
  rcases hP11 with ⟨j11, hj11, rfl, rfl⟩
  simp only [List.length_nil, Nat.add_zero] at hj11; subst hj11
  let R11 := (List.replicate n true).flatMap (fun b => [some b, some false]) ++ R10
  let rg11 := mkRegs16 (List.replicate mPad false) (List.replicate e true) [] [] [] [] [] [] [] [] [] [] [] [] [] []
  obtain ⟨t₁₂, ht₁₂, M₁₂, hM₁₂, s₁₂⟩ := diagPair_exec false (lbSeq_left hr11) rg11 rfl M₁₁ hM₁₁ R11
  let R12 := [some false, some false] ++ R11
  obtain ⟨t₁₃, ht₁₃, rg13, M₁₃, R₁₃, s₁₃, hM₁₃, hP13⟩ := lbDrainWhile_exec dr1 (diagPair true) (diagPair true)
    (fun rem rs R' => ∃ j, j + rem.length = e ∧
      rs = mkRegs16 (List.replicate mPad false) rem [] [] [] [] [] [] [] [] [] [] [] [] [] [] ∧
      R' = (List.replicate j true).flatMap (fun b => [some b, some false]) ++ R12)
    (10 * n + 30) (14 * (10 * n + 30) + 600)
    (fun rem rs R' ⟨j, hj, hrs, _⟩ => by
      subst hrs; refine ⟨rfl, rfl, ?_⟩
      rw [mkRegs16_totalLen]; simp only [List.length_replicate, List.length_nil]; omega)
    (fun b ws rs M' R' p' b' ex' hlen' hM' ⟨j, hj, hrs, hR'⟩ hi => by
      subst hrs hR'
      have hi' : Installed (compileLStackBlock (diagPair true)) p' b' ex' := by cases b <;> exact hi
      have hset : (mkRegs16 (List.replicate mPad false) (b :: ws) [] [] [] [] [] [] [] [] [] [] [] [] [] []).set
          dr1.val ws =
          mkRegs16 (List.replicate mPad false) ws [] [] [] [] [] [] [] [] [] [] [] [] [] [] := rfl
      rw [hset]
      obtain ⟨ta, hta, Ma, hMa, sa⟩ := diagPair_exec true hi'
        (mkRegs16 (List.replicate mPad false) ws [] [] [] [] [] [] [] [] [] [] [] [] [] []) rfl M' hM' _
      simp only [regsTotalLen, List.length_replicate, List.length_nil] at hta
      have hRe : [some true, some false] ++
          ((List.replicate j true).flatMap (fun b => [some b, some false]) ++ R12) =
          (List.replicate (j + 1) true).flatMap (fun b => [some b, some false]) ++ R12 := by
        simp [List.replicate_succ]
      rw [hRe] at sa
      refine ⟨ta, by simp only [List.length_cons] at hj; clear * - hta hj he_le; omega, _, Ma, _, sa, hMa,
        j + 1, by simp only [List.length_cons] at hj; omega, rfl, rfl⟩)
    (List.replicate e true) rg11 M₁₂ R12 (lbSeq_left hr12) hM₁₂ ⟨0, by simp, rfl, rfl⟩
  rcases hP13 with ⟨j13, hj13, rfl, rfl⟩
  simp only [List.length_nil, Nat.add_zero] at hj13; subst hj13
  let R13 := (List.replicate e true).flatMap (fun b => [some b, some false]) ++ R12
  let rg13 := mkRegs16 (List.replicate mPad false) [] [] [] [] [] [] [] [] [] [] [] [] [] [] []
  obtain ⟨t₁₄, ht₁₄, M₁₄, hM₁₄, s₁₄⟩ := diagPair_exec false hr12.seq_right rg13 rfl M₁₃ hM₁₃ R13
  rw [exits1_app] at s₇ s₈ s₉ s₁₀ s₁₁ s₁₂ s₁₃
  have hcomb := execComp (execComp (execComp (execComp (execComp (execComp (execComp s₇ s₈) s₉) s₁₀)
    s₁₁) s₁₂) s₁₃) s₁₄
  have hR_eq : [some false, some false] ++ R13 =
      FramedCallCandidate.markedInput (BoundedAcceptance.encode e acc9 acc9.length) := by
    simp only [R13, R12, R11, R10, R9, R8, R7, n, BoundedAcceptance.encode,
      FramedCallCandidate.markedInput, PNP.OracleCircuit.unary, List.flatMap_cons, List.flatMap_nil,
      List.flatMap_append, List.append_assoc, List.cons_append, List.nil_append]
  have hrg_eq : rg13 = List.replicate mPad false :: List.replicate 15 [] := rfl
  rw [hR_eq, hrg_eq] at hcomb
  refine ⟨t₇ + t₈ + t₉ + t₁₀ + t₁₁ + t₁₂ + t₁₃ + t₁₄, ?_, M₁₄, hM₁₄, hcomb⟩
  simp only [rg6, rg9, rg11, rg13, mPad, List.length_reverse, List.length_replicate,
    List.length_nil, regsTotalLen] at ht₇ ht₈ ht₉ ht₁₀ ht₁₁ ht₁₂ ht₁₃ ht₁₄
  have hmul : n * n ≤ (n + 1) ^ 2 := by rw [← Nat.pow_two]; exact Nat.pow_le_pow_left (by omega) 2
  dsimp only [n] at *
  clear * - ht₇ ht₈ ht₉ ht₁₀ ht₁₁ ht₁₂ ht₁₃ ht₁₄ he_le hmul
  nlinarith

-- Polynomial execution proof for `diagExpPrep` on any word `w`.
private theorem diagExpPrep_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (hinst : Installed (compileLStackBlock diagExpPrep) p base exits)
    (w : Word) (M : Nat) (hM : 2 ≤ M) :
    let mPad := 5 * w.length + 22
    let enc := BoundedAcceptance.encode (leadingZeros w) w w.length
    ∃ t ≤ 10 ^ 6 * (w.length + 1) ^ 2, ∃ M' ≥ 2,
      Executes (step p) (base, stLeftTape (mkRegs16 [] [] [] [] [] [] [] [] [] [] [] [] [] [] [] []) M (w.map some)) t
        (exits 0, stLeftTape (List.replicate mPad false :: List.replicate 15 []) M'
          (FramedCallCandidate.markedInput enc)) := by
  obtain ⟨t₁, ht₁, M₁, hM₁, s₁⟩ := diagExpPrepLeft_exec (lbSeq_left hinst) w M hM
  obtain ⟨t₂, ht₂, M₂, hM₂, s₂⟩ := diagExpPrepRight_exec hinst.seq_right w M₁ hM₁
  rw [exits1_app] at s₁
  refine ⟨t₁ + t₂, ?_, M₂, hM₂, execComp s₁ s₂⟩
  have h21 : (w.length + 2) ^ 2 ≤ 4 * (w.length + 1) ^ 2 := by
    rw [Nat.pow_two, Nat.pow_two]; nlinarith
  have h1sq : 1 ≤ (w.length + 1) ^ 2 := by rw [Nat.pow_two]; nlinarith
  omega

-- Linear-to-exponential inequality `n + 2 ≤ 2 ^ (n + 1)`.
private theorem nat_add_two_le_two_pow (n : Nat) : n + 2 ≤ 2 ^ (n + 1) := by
  induction n with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ]; omega

-- Verify `baselineProgram` tight-clock threshold fits below `2 ^ (5 * |w| + 21)`.
private theorem diagExp_tight_clock {e : Nat} {w : Word} (he : e ≤ w.length) :
    256 * ((BoundedAcceptance.encode e w w.length).length + 1) ^ 2 +
      (2 ^ w.length + 1) * (256 * (2 * e + 4) ^ 4 + 35 * e + 9 * w.length + 96) + 2 ≤
      2 ^ (5 * w.length + 21) := by
  let n := w.length
  have henc : (BoundedAcceptance.encode e w n).length + 1 ≤ 4 * (n + 2) := by
    rw [BoundedAcceptance.encode_length]; omega
  have h1 : 256 * ((BoundedAcceptance.encode e w n).length + 1) ^ 2 ≤ 256 * (4 * (n + 2)) ^ 2 :=
    Nat.mul_le_mul_left 256 (Nat.pow_le_pow_left henc 2)
  have hnp2 : n + 2 ≤ 2 ^ (n + 1) := nat_add_two_le_two_pow n
  have h2pow : (n + 2) ^ 2 ≤ 2 ^ (2 * n + 2) := by
    have h := Nat.pow_le_pow_left hnp2 2
    rwa [← Nat.pow_mul, show (n + 1) * 2 = 2 * n + 2 by omega] at h
  have h4pow : (n + 2) ^ 4 ≤ 2 ^ (4 * n + 4) := by
    have h := Nat.pow_le_pow_left hnp2 4
    rwa [← Nat.pow_mul, show (n + 1) * 4 = 4 * n + 4 by omega] at h
  have hpart1 : 256 * (4 * (n + 2)) ^ 2 ≤ 2 ^ (2 * n + 14) := by
    rw [Nat.mul_pow]
    have h16 : 256 * 4 ^ 2 = 2 ^ 12 := by decide
    calc 256 * (4 ^ 2 * (n + 2) ^ 2) = (256 * 4 ^ 2) * (n + 2) ^ 2 := by ring
      _ = 2 ^ 12 * (n + 2) ^ 2 := by rw [h16]
      _ ≤ 2 ^ 12 * 2 ^ (2 * n + 2) := Nat.mul_le_mul_left _ h2pow
      _ = 2 ^ (2 * n + 14) := by rw [← Nat.pow_add]; congr 1; omega
  have hpoly : 256 * (2 * e + 4) ^ 4 + 35 * e + 9 * n + 96 ≤ 2 ^ 13 * (n + 2) ^ 4 := by
    have h2e : (2 * e + 4) ^ 4 ≤ 16 * (n + 2) ^ 4 := by
      have hle : 2 * e + 4 ≤ 2 * (n + 2) := by omega
      have h := Nat.pow_le_pow_left hle 4
      rwa [Nat.mul_pow] at h
    have hlin : 35 * e + 9 * n + 96 ≤ 100 * (n + 2) ^ 4 := by
      have hle1 : n + 2 ≤ (n + 2) ^ 4 := by
        calc n + 2 = (n + 2) ^ 1 := (Nat.pow_one _).symm
          _ ≤ (n + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
      omega
    calc 256 * (2 * e + 4) ^ 4 + 35 * e + 9 * n + 96
        ≤ 256 * (16 * (n + 2) ^ 4) + 100 * (n + 2) ^ 4 := by omega
      _ = 4196 * (n + 2) ^ 4 := by ring
      _ ≤ 2 ^ 13 * (n + 2) ^ 4 := Nat.mul_le_mul_right _ (by decide)
  have h2n1 : 2 ^ n + 1 ≤ 2 ^ (n + 1) := by rw [Nat.pow_succ]; have := @Nat.one_le_two_pow n; omega
  have hpart2 : (2 ^ n + 1) * (256 * (2 * e + 4) ^ 4 + 35 * e + 9 * n + 96) ≤ 2 ^ (5 * n + 18) := by
    calc (2 ^ n + 1) * _ ≤ 2 ^ (n + 1) * (2 ^ 13 * 2 ^ (4 * n + 4)) :=
          Nat.mul_le_mul h2n1 (le_trans hpoly (Nat.mul_le_mul_left _ h4pow))
      _ = 2 ^ (5 * n + 18) := by rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
  have hp1 : 2 ^ (2 * n + 14) ≤ 2 ^ (5 * n + 18) := Nat.pow_le_pow_right (by decide) (by omega)
  have h2le : 2 ≤ 2 ^ (5 * n + 18) :=
    le_trans (by decide : 2 ≤ 2 ^ 18) (Nat.pow_le_pow_right (by decide) (by omega))
  have h1' : 256 * ((BoundedAcceptance.encode e w n).length + 1) ^ 2 ≤ 2 ^ (2 * n + 14) := le_trans h1 hpart1
  have hsum : 2 ^ (5 * n + 18) + 2 ^ (5 * n + 18) + 2 ^ (5 * n + 18) ≤ 2 ^ (5 * n + 21) := by
    have hex : 2 ^ (5 * n + 21) = 8 * 2 ^ (5 * n + 18) := by
      rw [show 5 * n + 21 = 3 + (5 * n + 18) by omega, Nat.pow_add 2 3 (5 * n + 18)]
    omega
  dsimp only [n] at h1' hpart2 hp1 h2le hsum
  clear * - h1' hpart2 hp1 h2le hsum
  omega

attribute [irreducible] diagExpPrep

-- Concrete `BinaryMachine.Program` deciding `diagExpLang`.
private def diagExpMainBlock : Block 0 :=
  ((stInitLeftRegs 16).seq (compileLStackBlock diagExpPrep)).seq
    (paddedBaselineEvalBlock.seq2 (Block.haltBool true) (Block.haltBool false))

-- Full diagonalizing `BinaryMachine.Program` handling `w = []` and `w ≠ []`.
private def diagExpProg : Program :=
  ((Block.branch3 (k := 2) (0, 1) (1, 1) (1, 1)).seq2 (Block.haltBool true) diagExpMainBlock).toProgram

-- Positive row length of `paddedBaselineEvalBlock`.
private theorem paddedBaselineEvalBlock_len_pos : 0 < paddedBaselineEvalBlock.len := by
  dsimp only [paddedBaselineEvalBlock]; rw [Block.seq_len]; exact Nat.add_pos_left (by decide) _

-- Branch step on empty input for `diagExpProg`.
private theorem diagExpBranch_nil
    {p : Program} {base e0 e1 : Nat}
    (hBr : Installed (Block.branch3 (k := 2) (0, 1) (1, 1) (1, 1)) p base (exits2 e0 e1)) :
    Executes (step p) (base, (initial []).2) 1 (e0, ([], none, [none])) :=
  Block.branch3_exec hBr (t := (initial []).2) (t' := ([], none, [none])) rfl

-- Branch step on non-empty input for `diagExpProg`.
private theorem diagExpBranch_step (b : Bool) (bs : Word)
    {p : Program} {base e0 e1 : Nat}
    (hBr : Installed (Block.branch3 (k := 2) (0, 1) (1, 1) (1, 1)) p base (exits2 e0 e1)) :
    Executes (step p) (base, (initial (b :: bs)).2) 1 (e1, ([], none, (b :: bs).map some)) := by
  have s := Block.branch3_exec hBr (t := (initial (b :: bs)).2)
    (t' := ([], none, (b :: bs).map some)) (by cases b <;> simp [initial, action, left])
  cases b <;> exact s

-- Verify `diagExpProg` decides `diagExpLang` within exponential clock.
private theorem diagExpLang_in_bm_EXPTIME : InBM_EXPTIME diagExpLang := by
  refine ⟨diagExpProg, 32, 1, fun w => ?_⟩
  have hfull : Installed
      ((Block.branch3 (k := 2) (0, 1) (1, 1) (1, 1)).seq2 (Block.haltBool true) diagExpMainBlock)
      diagExpProg 0 Fin.elim0 := Installed.toProgram _
  have hMain_pos : 0 < diagExpMainBlock.len := by
    dsimp only [diagExpMainBlock]; rw [Block.seq_len, Block.seq_len]
    exact Nat.add_pos_left (Nat.add_pos_left (stInitLeftRegs_pos 16) _) _
  have hH1_pos : 0 < (Block.haltBool true).len := by rw [Block.haltBool_len]; decide
  have hH0_pos : 0 < (Block.haltBool false).len := by rw [Block.haltBool_len]; decide
  obtain ⟨hBr, hNilHalt, hMain⟩ := hfull.seq2_parts (Or.inr hH1_pos) (Or.inr hMain_pos)
  cases hw : w with
  | nil =>
      have s0 := diagExpBranch_nil hBr
      rw [entry_of_pos hH1_pos] at s0
      obtain ⟨s1, ho1⟩ := Block.haltBool_exec true hNilHalt ([], none, [none])
      have htot : 2 ≤ 32 * 2 ^ (32 * (([]: Word).length + 2) ^ 1) := by
        have hp : 1 ≤ 2 ^ (32 * (([]: Word).length + 2) ^ 1) := Nat.one_le_two_pow
        omega
      rw [diagExpLang_nil]
      exact (BinaryMachine.evaluate_spec diagExpProg [] _ true).mpr ⟨2, htot, _, execComp s0 s1, ho1⟩
  | cons b bs =>
      have s0 := diagExpBranch_step b bs hBr
      rw [entry_of_pos hMain_pos] at s0
      dsimp only [diagExpMainBlock] at hMain
      have hEval_pos : 0 < (paddedBaselineEvalBlock.seq2 (Block.haltBool true) (Block.haltBool false)).len := by
        rw [Block.seq2_len, Block.haltBool_len, Block.haltBool_len]; exact Nat.add_pos_right _ (by decide)
      have hPrep16 := hMain.seq_left (Or.inr hEval_pos)
      have hInit := hPrep16.seq_left (Or.inr (compileLStackBlock_pos diagExpPrep))
      have hPrep := hPrep16.seq_right
      have hEvalSeq := hMain.seq_right
      obtain ⟨hPadEval, hOutT, hOutF⟩ := hEvalSeq.seq2_parts (Or.inr hH1_pos) (Or.inr hH0_pos)
      obtain ⟨t₁, ht₁, s₁⟩ := stInitLeftRegs_exec 16 hInit ((b :: bs).map some)
      rw [entry_of_pos (stInitLeftRegs_pos 16), exits1_app,
        entry_of_pos (compileLStackBlock_pos diagExpPrep)] at s₁
      obtain ⟨t₂, ht₂, M₂, _, s₂⟩ := diagExpPrep_exec hPrep (b :: bs) 2 (le_refl 2)
      rw [exits1_app, entry_of_pos hEval_pos] at s₂
      let e := leadingZeros (b :: bs)
      let n := (b :: bs).length
      let mPad := 5 * n + 22
      have hm2 : 2 ≤ mPad := by omega
      have htight := diagExp_tight_clock (e := e) (w := b :: bs) (leadingZeros_le (b :: bs))
      obtain ⟨t₃, ht₃, td', s₃⟩ := paddedBaselineEvalBlock_exec hPadEval e n mPad M₂ (b :: bs) hm2 htight
      rw [entry_of_pos paddedBaselineEvalBlock_len_pos, entry_of_pos hH1_pos, entry_of_pos hH0_pos] at s₃
      have hstep : 1 + t₁ + t₂ + t₃ + 1 ≤ 32 * 2 ^ (32 * ((b :: bs).length + 2) ^ 1) := by
        change t₂ ≤ 10 ^ 6 * (n + 1) ^ 2 at ht₂
        have hnp2 : n + 2 ≤ 2 ^ (n + 1) := nat_add_two_le_two_pow n
        have h2p : (n + 1) ^ 2 ≤ 2 ^ (2 * n + 2) := by
          have h := Nat.pow_le_pow_left (by omega : n + 1 ≤ 2 ^ (n + 1)) 2
          rwa [← Nat.pow_mul, show (n + 1) * 2 = 2 * n + 2 by omega] at h
        have hm1 : 12 * mPad + 40 ≤ 2 ^ (n + 9) := by
          have h12 : 12 * mPad + 40 ≤ 2 ^ 8 * (n + 2) := by dsimp only [mPad]; omega
          calc 12 * mPad + 40 ≤ 2 ^ 8 * 2 ^ (n + 1) := le_trans h12 (Nat.mul_le_mul_left _ hnp2)
            _ = 2 ^ (n + 9) := by rw [← Nat.pow_add]; congr 1; omega
        have hm2p : (12 * mPad + 40) * 2 ^ mPad ≤ 2 ^ (6 * n + 31) := by
          calc (12 * mPad + 40) * 2 ^ mPad ≤ 2 ^ (n + 9) * 2 ^ (5 * n + 22) := Nat.mul_le_mul_right _ hm1
            _ = 2 ^ (6 * n + 31) := by rw [← Nat.pow_add]; congr 1; omega
        have henc : (BoundedAcceptance.encode e (b :: bs) n).length ≤ 4 * n + 4 := by
          rw [BoundedAcceptance.encode_length]; have := leadingZeros_le (b :: bs); dsimp only [e, n] at this ⊢; omega
        have hlin : 1 + t₁ + t₂ + 20 * (BoundedAcceptance.encode e (b :: bs) n).length + 150 + 1 ≤
            2 ^ (2 * n + 34) := by
          have h106 : 10 ^ 6 * (n + 1) ^ 2 ≤ 2 ^ 20 * 2 ^ (2 * n + 2) := Nat.mul_le_mul (by decide) h2p
          have h1p : 1 ≤ 2 ^ (2 * n + 2) := Nat.one_le_two_pow
          have hn2 : n ≤ 2 ^ (2 * n + 2) := le_trans (by rw [Nat.pow_two]; nlinarith) h2p
          have hc : 1 + t₁ + t₂ + 20 * (BoundedAcceptance.encode e (b :: bs) n).length + 150 + 1 ≤
              2 ^ 32 * 2 ^ (2 * n + 2) := by
            clear * - ht₁ ht₂ henc h106 h1p hn2; omega
          have hmul : 2 ^ 32 * 2 ^ (2 * n + 2) = 2 ^ (2 * n + 34) := by
            rw [← Nat.pow_add]; congr 1; omega
          clear * - hc hmul; omega
        have h2n34 : 2 ^ (2 * n + 34) ≤ 2 ^ (6 * n + 34) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        have hm2_34 : 2 ^ (6 * n + 31) ≤ 2 ^ (6 * n + 34) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        have hexp : 2 ^ (6 * n + 34) + 2 ^ (6 * n + 34) ≤ 32 * 2 ^ (32 * (n + 2) ^ 1) := by
          have h35 : 2 ^ (6 * n + 34) + 2 ^ (6 * n + 34) = 2 ^ (6 * n + 35) := by
            rw [show 6 * n + 35 = (6 * n + 34) + 1 by omega, Nat.pow_succ 2 (6 * n + 34)]; omega
          have hex : 6 * n + 35 ≤ 5 + 32 * (n + 2) ^ 1 := by simp only [Nat.pow_one]; omega
          have hpow := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hex
          have h32 : (2 : Nat) ^ 5 = 32 := by decide
          rw [Nat.pow_add 2 5 (32 * (n + 2) ^ 1), h32] at hpow
          exact le_trans (le_of_eq h35) hpow
        dsimp only [n] at ht₃ hm2p hlin h2n34 hm2_34 hexp
        clear * - ht₃ hm2p hlin h2n34 hm2_34 hexp
        omega
      by_cases hev : BinaryMachine.evalCode e (b :: bs) (2 ^ n) = some true
      · simp only [hev, ↓reduceIte, exits2_one] at s₃
        obtain ⟨s₄, ho4⟩ := Block.haltBool_exec false hOutF td'
        have hlang : diagExpLang (b :: bs) = false := by
          dsimp only [diagExpLang, e, n] at *; rw [hev]; rfl
        rw [hlang]
        exact (BinaryMachine.evaluate_spec diagExpProg (b :: bs) _ false).mpr
          ⟨_, hstep, _, execComp (execComp (execComp (execComp s0 s₁) s₂) s₃) s₄, ho4⟩
      · simp only [hev, ↓reduceIte, exits2_zero] at s₃
        obtain ⟨s₄, ho4⟩ := Block.haltBool_exec true hOutT td'
        have hlang : diagExpLang (b :: bs) = true := by
          dsimp only [diagExpLang]; rw [decide_eq_false (by exact hev)]; rfl
        rw [hlang]
        exact (BinaryMachine.evaluate_spec diagExpProg (b :: bs) _ true).mpr
          ⟨_, hstep, _, execComp (execComp (execComp (execComp s0 s₁) s₂) s₃) s₄, ho4⟩

-- Quadratic-to-exponential inequality `(m + 1) ^ 2 ≤ 2 ^ m` for `m ≥ 6`.
private theorem sq_succ_le_two_pow {m : Nat} (hm : 6 ≤ m) : (m + 1) ^ 2 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
      rw [Nat.pow_succ 2 k, Nat.mul_comm (2 ^ k) 2]
      have hdiff : (k + 2) ^ 2 ≤ 2 * (k + 1) ^ 2 := by
        have hk6 : 6 ≤ k := hk
        nlinarith
      exact le_trans hdiff (Nat.mul_le_mul_left 2 ih)

-- Leading zeros of `false^e ++ true^{m+1}` equal `e`.
private theorem leadingZeros_rep_false_true (e m : Nat) :
    leadingZeros (List.replicate e false ++ List.replicate (m + 1) true) = e := by
  induction e with
  | zero => rw [List.replicate_zero, List.nil_append, List.replicate_succ]; rfl
  | succ k ih => rw [List.replicate_succ, List.cons_append, leadingZeros, ih]

-- For any polynomial parameters `(ct, kt, e)`, there exists `N ≥ e` with `ct * (N + 3) ^ kt ≤ 2 ^ (N + 1)`.
private theorem exists_exp_beats_poly (ct kt e : Nat) :
    ∃ N ≥ e, ct * (N + 3) ^ kt ≤ 2 ^ (N + 1) := by
  let M := ct + kt + e + 10
  refine ⟨2 ^ M, le_trans (by omega : e ≤ M) Nat.lt_two_pow_self.le, ?_⟩
  have hM6 : 6 ≤ M := by omega
  have hsq : (M + 1) ^ 2 ≤ 2 ^ M := sq_succ_le_two_pow hM6
  have h3 : 2 ^ M + 3 ≤ 2 ^ (M + 1) := by
    have h6 : 2 ^ 6 ≤ 2 ^ M := Nat.pow_le_pow_right (by decide) hM6
    have hpow : 2 ^ (M + 1) = 2 * 2 ^ M := by rw [Nat.pow_succ, Nat.mul_comm]
    omega
  have hkt : (2 ^ M + 3) ^ kt ≤ 2 ^ (kt * (M + 1)) := by
    have h := Nat.pow_le_pow_left h3 kt
    rw [← Nat.pow_mul, Nat.mul_comm (M + 1) kt] at h
    exact h
  have hct : ct ≤ 2 ^ M := le_trans (by omega : ct ≤ M) Nat.lt_two_pow_self.le
  have hexp : M + kt * (M + 1) ≤ 2 ^ M + 1 := by
    have hmul : (kt + 1) * (M + 1) ≤ 2 ^ M := by
      calc (kt + 1) * (M + 1) ≤ (M + 1) * (M + 1) := Nat.mul_le_mul_right _ (by omega)
        _ = (M + 1) ^ 2 := (Nat.pow_two _).symm
        _ ≤ 2 ^ M := hsq
    have hsum : M + kt * (M + 1) ≤ (kt + 1) * (M + 1) := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    omega
  calc ct * (2 ^ M + 3) ^ kt ≤ 2 ^ M * 2 ^ (kt * (M + 1)) := Nat.mul_le_mul hct hkt
    _ = 2 ^ (M + kt * (M + 1)) := (Nat.pow_add 2 _ _).symm
    _ ≤ 2 ^ (2 ^ M + 1) := Nat.pow_le_pow_right (by decide) hexp

/-- Concrete `BinaryMachine` separation: `diagExpLang ∉ ClockedAlternationCore.InBM_P`. -/
theorem diagExpLang_not_in_bm_P : ¬ ClockedAlternationCore.InBM_P diagExpLang := by
  rintro ⟨p, ct, kt, hp⟩
  let e := Encodable.encode p
  obtain ⟨N, heN, hclock⟩ := exists_exp_beats_poly ct kt e
  let w : Word := List.replicate e false ++ List.replicate (N - e + 1) true
  have hwLen : w.length = N + 1 := by
    simp only [w, List.length_append, List.length_replicate]; omega
  have hwZeros : leadingZeros w = e := leadingZeros_rep_false_true e (N - e)
  have hcl : ct * (w.length + 2) ^ kt ≤ 2 ^ w.length := by
    rw [hwLen, show N + 1 + 2 = N + 3 by omega]; exact hclock
  have hp_w := ClockedAlternationCore.bmEvaluate_mono_fuel hcl (hp w)
  have hev : BinaryMachine.evalCode e w (2 ^ w.length) = some (diagExpLang w) := by
    rw [ClockedAlternationCore.bmEvaluate_eq_evaluate] at hp_w
    simpa only [BinaryMachine.evalCode, e, BinaryMachine.decodeProgram_encode] using hp_w
  have hdiag : diagExpLang w = !(decide (some (diagExpLang w) = some true)) := by
    conv_lhs => dsimp only [diagExpLang]
    rw [hwZeros, hev]
  cases hval : diagExpLang w <;> rw [hval] at hdiag <;> cases hdiag

/-- Concrete `BinaryMachine` Time-Hierarchy Separation (`P ⊊ EXPTIME`). -/
theorem inBM_p_strictly_below_exptime :
    (∀ L : Word → Bool, ClockedAlternationCore.InBM_P L → InBM_EXPTIME L) ∧
    ∃ L : Word → Bool, InBM_EXPTIME L ∧ ¬ ClockedAlternationCore.InBM_P L :=
  ⟨fun _ h => inBM_P_implies_inBM_EXPTIME h, ⟨diagExpLang, diagExpLang_in_bm_EXPTIME, diagExpLang_not_in_bm_P⟩⟩

end ExpDiag

/-! ## Section 2: Strict Separation of `CONS`-Free Data Orders (`CF₁ ⊊ CF₂`) -/

/-- Strict separation of first-order and second-order `CONS`-free languages
(Jones 2001, Theorems 4 & 6 + deterministic time hierarchy):
every first-order `CONS`-free language is second-order `CONS`-free, and there exists
a second-order `CONS`-free language outside `InConsFreeFO`. -/
theorem consFreeFO_strictly_below_consFreeSO :
    (∀ L : Word → Bool, InConsFreeFO L → InConsFreeSO L) ∧
    ∃ L : Word → Bool, InConsFreeSO L ∧ ¬ InConsFreeFO L := by
  refine ⟨fun _ h => consFreeFO_implies_consFreeSO h, ?_⟩
  obtain ⟨L, hexp, hnotP⟩ := inBM_p_strictly_below_exptime.2
  exact ⟨L, (consFreeSO_iff_inBM_EXPTIME L).mpr hexp,
    fun hfo => hnotP ((consFreeFO_iff_inBM_P L).mp hfo)⟩

/-! ## Section 3: Jones Data-Order & Implicit Complexity Grand Atlas -/

/-- Every tail-recursive `CONS`-free language is first-order `CONS`-free (`CF₀ ⊆ CF₁`). -/
theorem inConsFreeTailRec_implies_inConsFreeFO {L : Word → Bool}
    (h : InConsFreeTailRec L) : InConsFreeFO L :=
  (consFreeFO_iff_inBM_P L).mpr (inBM_L_implies_inBM_P ((tailCF_iff_inBM_L L).mp h))

/-- Every first-order `CONS`-free language `L` corresponds to a singleton polynomial-time
word function `x ↦ [L x]` (`BMPolyTimeFn`), and conversely. -/
theorem consFreeFO_iff_bmPolyTimeFn_singleton (L : Word → Bool) :
    InConsFreeFO L ↔ PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun x => [L x]) :=
  (consFreeFO_iff_secondOrderInBM_P L).trans
    ((PNP.PolyTimeTransducerBridge.inBM_P_iff_corePolyTimeFn_singleton L).trans
      (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _))

/-- **Jones `CONS`-Free Data-Order Hierarchy & ICC Grand Atlas:**
Unifies the three data-order classes of Neil D. Jones (*J. Funct. Programming* 11(1):55–94, 2001)
with classical `L ⊆ P ⊊ EXPTIME` and ten independent implicit complexity characterizations of `FP`:

1. **`CF₀ = L`**: `InConsFreeTailRec L ↔ InBM_L L`.
2. **`CF₁ = P`**: `InConsFreeFO L ↔ ClockedAlternationCore.InBM_P L ↔ SecondOrderBoundedArith.InBM_P L ↔`
   `BMPolyTimeFn (fun x => [L x])`.
3. **Ten-way `FP` Equivalence (`BC`, `RamifiedRec`, `PV₁`, `IS¹₂`, `S¹₂`, `DLAL`, `LLL₂`, `SLL₂`, `BLL₂`, `LFPL₁`)**.
4. **`CF₂ = EXPTIME`**: `InConsFreeSO L ↔ InBM_EXPTIME L`.
5. **Strict Data-Order & Classical Hierarchy**: `CF₀ ⊆ CF₁ ⊊ CF₂` and `L ⊆ P ⊊ EXPTIME`. -/
theorem jones_consfree_hierarchy_grand_atlas :
    (∀ L : Word → Bool, InConsFreeTailRec L ↔ InBM_L L) ∧
    (∀ L : Word → Bool,
      (InConsFreeFO L ↔ ClockedAlternationCore.InBM_P L) ∧
      (InConsFreeFO L ↔ SecondOrderBoundedArith.InBM_P L) ∧
      (InConsFreeFO L ↔ PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun x => [L x]))) ∧
    (∀ F : Word → Word,
      (PNP.HeytingFPBinaryBridge.BMPolyTimeFn F ↔
        PNP.BellantoniCookFPCharacterization.InBCFunc F) ∧
      (PNP.HeytingFPBinaryBridge.BMPolyTimeFn F ↔
        PNP.BellantoniCookFPCharacterization.InRamifiedRec F) ∧
      (PNP.HeytingFPBinaryBridge.BMPolyTimeFn F ↔
        PNP.BellantoniCookFPCharacterization.InPV1Func F) ∧
      (PNP.HeytingFPBinaryBridge.BMPolyTimeFn F ↔
        PNP.BellantoniCookFPCharacterization.IS12Sigma1bWitnessableFn F) ∧
      (PNP.HeytingFPBinaryBridge.BMPolyTimeFn F ↔
        PNP.BellantoniCookFPCharacterization.S12Sigma1bWitnessableFn F) ∧
      (PNP.HeytingFPBinaryBridge.BMPolyTimeFn F ↔
        PNP.DualLightAffineLogic.InDLALComputable F) ∧
      (PNP.HeytingFPBinaryBridge.BMPolyTimeFn F ↔
        PNP.LightLinearLogic.InLLLComputable F) ∧
      (PNP.HeytingFPBinaryBridge.BMPolyTimeFn F ↔
        PNP.SoftLinearLogic.InSLLComputable F) ∧
      (PNP.HeytingFPBinaryBridge.BMPolyTimeFn F ↔
        PNP.BoundedLinearLogic.InBLLComputable F) ∧
      (PNP.HeytingFPBinaryBridge.BMPolyTimeFn F ↔
        PNP.HofmannLFPLCharacterization.LFPL1WithPolyDiamonds F)) ∧
    (∀ L : Word → Bool, InConsFreeSO L ↔ InBM_EXPTIME L) ∧
    ((∀ L : Word → Bool, InConsFreeTailRec L → InConsFreeFO L) ∧
      (∀ L : Word → Bool, InConsFreeFO L → InConsFreeSO L) ∧
      (∃ L : Word → Bool, InConsFreeSO L ∧ ¬ InConsFreeFO L)) ∧
    ((∀ L : Word → Bool, InBM_L L → ClockedAlternationCore.InBM_P L) ∧
      (∀ L : Word → Bool, ClockedAlternationCore.InBM_P L → InBM_EXPTIME L) ∧
      (∃ L : Word → Bool, InBM_EXPTIME L ∧ ¬ ClockedAlternationCore.InBM_P L)) := by
  refine ⟨tailCF_iff_inBM_L, ?_, ?_, consFreeSO_iff_inBM_EXPTIME, ?_, ?_⟩
  · intro L
    exact ⟨consFreeFO_iff_inBM_P L, consFreeFO_iff_secondOrderInBM_P L,
      consFreeFO_iff_bmPolyTimeFn_singleton L⟩
  · intro F
    have hbc := PNP.BellantoniCookFPCharacterization.bellantoni_cook_leivant_grand_synthesis.2.1 F
    have hicc := PNP.DualLightAffineLogic.substructural_icc_grand_atlas.1 F
    exact ⟨hbc.2.2.2.2.symm, hbc.2.2.2.2.symm.trans hbc.1, hbc.2.2.2.2.symm.trans hbc.2.1,
      hbc.2.2.2.2.symm.trans hbc.2.2.1, hbc.2.2.2.2.symm.trans hbc.2.2.2.1,
      hicc.1.symm, hicc.2.1.symm, hicc.2.2.1.symm, hicc.2.2.2.1.symm, hicc.2.2.2.2.1.symm⟩
  · exact ⟨fun _ h => inConsFreeTailRec_implies_inConsFreeFO h,
      consFreeFO_strictly_below_consFreeSO.1, consFreeFO_strictly_below_consFreeSO.2⟩
  · exact ⟨fun _ h => inBM_L_implies_inBM_P h,
      inBM_p_strictly_below_exptime.1, inBM_p_strictly_below_exptime.2⟩

end PNP.ConsFreePrograms
