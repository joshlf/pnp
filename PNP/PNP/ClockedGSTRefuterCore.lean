import PNP.UniformSATRefuter
import PNP.SATUniversalSearch
import PNP.OptimalProofSystems
import PNP.WindowCollapseAndMetaComplexity

/-!
# Clocked `BinaryMachine` Local-Defect Recognizer and Cook–Levin Tableau Compiler

Core infrastructure for polynomial-time clocked Gutfreund–Shaltiel–Ta-Shma
refuters on `BinaryMachine`:

1. **Clocked Candidate Simulation and Local-Defect Recognition (`defectRecognizerProg w`):**
   Constructs `evalSingleCodeBlock`, `evalClockedPairBlock`, and the explicit
   polynomial-time `BinaryMachine.Program` `defectRecognizerProg w` recognizing
   `UniformSATRefuter.hasLocalDefect w` for any fixed solver code `w : Nat` using
   `headerBlock`, `verifyFormulaBlock`, `restrictQueryBlock`, `pushPolyUnaryBlock`,
   and `simCallBlock` (plus `invertHaltProgram` to separate `some false` from
   clock exhaustion `none`).
2. **Direct Flat-Window Cook–Levin Tableau Compiler (`clFormula p m T`):**
   Bridges `BinaryMachine.boundedRun` to `SATCertificate.windowStep` on flat
   `2 * T + m + 2`-cell windows (`clWindowStep_iterate_spec`) and compiles any
   `BinaryMachine.Program` `p`, input bit-length `m`, and step bound `T` into a
   stack-free propositional formula `clFormula p m T` over `conjStream` and
   `disjStream`, proving exact satisfiability equivalence
   (`clFormula_satisfiable_iff`) and `m`-bit witness extraction
   (`clFormula_eval_extract_take`).
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.ClockedGSTRefuter

open PNP.BinaryMachine PNP.BinarySubroutineComposition PNP.BinaryBlock
open PNP.ClockedSearch PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.SATUniversalSearch
open PNP.OptimalProofSystems
open PNP.UniformSATRefuter hiding Word
open PNP.WindowCollapseAndMetaComplexity hiding Word
open PNP.FramedCallLayout (blanks)

/-- Binary word alias (`List Bool`). -/
abbrev Word := List Bool

/-! ## Section 1: `BinaryMachine` Helpers, Transducer Programs, & Candidate Evaluation -/

private theorem sl {m : Nat} {B₁ : Block 1} {B₂ : Block (m + 1)} {p : Program}
    {base : Nat} {exits : Fin (m + 1) → Nat} (h : Installed (B₁.seq B₂) p base exits) :
    Installed B₁ p base (exits1 (entry B₂ (base + B₁.len) exits)) :=
  h.seq_left (Or.inl (Nat.succ_pos m))

private theorem s2p {m : Nat} {B : Block 2} {C₀ C₁ : Block (m + 1)} {p : Program}
    {base : Nat} {exits : Fin (m + 1) → Nat} (h : Installed (B.seq2 C₀ C₁) p base exits) :
    Installed B p base
      (exits2 (entry C₀ (base + B.len) exits) (entry C₁ (base + B.len + C₀.len) exits)) ∧
    Installed C₀ p (base + B.len) exits ∧ Installed C₁ p (base + B.len + C₀.len) exits :=
  h.seq2_parts (Or.inl (Nat.succ_pos m)) (Or.inl (Nat.succ_pos m))

private theorem s3p {m : Nat} {B : Block 3} {C₀ C₁ C₂ : Block (m + 1)} {p : Program}
    {base : Nat} {exits : Fin (m + 1) → Nat} (h : Installed (seq3 B C₀ C₁ C₂) p base exits) :
    Installed B p base
      (exits3 (entry C₀ (base + B.len) exits) (entry C₁ (base + B.len + C₀.len) exits)
        (entry C₂ (base + B.len + C₀.len + C₁.len) exits)) ∧
    Installed C₀ p (base + B.len) exits ∧ Installed C₁ p (base + B.len + C₀.len) exits ∧
    Installed C₂ p (base + B.len + C₀.len + C₁.len) exits :=
  seq3_parts h (Or.inl (Nat.succ_pos m)) (Or.inl (Nat.succ_pos m)) (Or.inl (Nat.succ_pos m))

private theorem olp {n x : Nat} (h : 1 ≤ x) : 1 ≤ x ^ n := Nat.one_le_pow n x h

private theorem le_sq {x : Nat} : x ≤ x ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_self x

private theorem le_pow_of_pos {x k : Nat} (hx : 1 ≤ x) (hk : 1 ≤ k) : x ≤ x ^ k := by
  simpa only [Nat.pow_one] using Nat.pow_le_pow_right hx hk

private theorem ef_app (a b : List Word) (M : Nat) :
    encodeFields a ++ (encodeFields b ++ blanks M) = encodeFields (a ++ b) ++ blanks M := by
  rw [← List.append_assoc, ← encodeFields_append]

private theorem fc_app (a b : List Word) : fieldsCost (a ++ b) = fieldsCost a + fieldsCost b := by
  induction a with
  | nil => simp [fieldsCost]
  | cons _ _ ih => simp [fieldsCost, ih, Nat.add_assoc]

private theorem flatMap_singleton_id (w : Word) : w.flatMap (fun b => [b]) = w := by
  induction w with
  | nil => rfl
  | cons _ _ ih => simp [ih]

private theorem flatMap_const_true (w : Word) :
    w.flatMap (fun _ => [true]) = List.replicate w.length true := by
  induction w with
  | nil => rfl
  | cons _ _ ih => simp [ih, List.replicate_succ]

private theorem flatMap_const_false (w : Word) :
    w.flatMap (fun _ => [false]) = List.replicate w.length false := by
  induction w with
  | nil => rfl
  | cons _ _ ih => simp [ih, List.replicate_succ]

/-- Standalone transducer program wrapping a `Block 1` word map `B` (`encodeFields [x] ↦
encodeFields [f x]`): enters `encodeFields [x]`, runs `B`, steps right onto cell `0` of
`f x`, and halts with `toTape final.2 = toTape (initial (f x)).2`. -/
def transducerProg (B : Block 1) : Program :=
  let haltBlock : Block 0 := ⟨1, fun _ _ => [constRow 0 0], fun _ _ => rfl⟩
  ((enterFieldBlock.seq (B.seq (Block.atom 2))).seq haltBlock).toProgram

/-- Packaging a `Block 1` transducer `B` into a `BinaryMachine.Program` realizing `f`
in `c * (x.length + 10) ^ k` steps. -/
theorem transducerProg_eval {B : Block 1} (hB_pos : 0 < B.len) (f : Word → Word) (c k : Nat)
    (hrun : ∀ {p base exits} (M : Nat), Installed B p base exits →
      ∀ x : Word, ∃ t M', t ≤ c * (x.length + 10) ^ k ∧
        Executes (step p) (base, [], none, encodeFields [x] ++ blanks M)
          t (exits 0, [], none, encodeFields [f x] ++ blanks M'))
    (x : Word) :
    ∃ t ≤ c * (x.length + 10) ^ k + 2, ∃ final : Config,
      Executes (step (transducerProg B)) (initial x) t final ∧
      step (transducerProg B) final = none ∧
      toTape final.2 = toTape (initial (f x)).2 := by
  set p := transducerProg B
  let haltBlock : Block 0 := ⟨1, fun _ _ => [constRow 0 0], fun _ _ => rfl⟩
  have hinst : Installed ((enterFieldBlock.seq (B.seq (Block.atom 2))).seq haltBlock) p 0 Fin.elim0 :=
    Installed.toProgram _
  have iLeft := hinst.seq_left (Or.inr (by decide : 0 < haltBlock.len))
  have iHalt := hinst.seq_right
  have iEnt := iLeft.seq_left (Or.inl (by decide))
  have iRest := iLeft.seq_right
  have iB := iRest.seq_left (Or.inl (by decide))
  have iAtom := iRest.seq_right
  simp only [Nat.zero_add, enterFieldBlock_len] at iB iRest iAtom
  have s0 := enterFieldBlock_exec iEnt x
  rw [exits1_app, entry_seq, entry_of_pos hB_pos] at s0
  simp only [Nat.zero_add, enterFieldBlock_len] at s0
  obtain ⟨tB, M', htB, hexB⟩ := hrun 0 iB x
  have hpad : toConfig (1, [], none, encodeFields [x] ++ blanks 0) =
      toConfig (1, [], none, x.map some) := by
    simpa [encodeFields, blanks] using
      PNP.BinaryTapeCongruence.padding 1 [] (x.map some) none 0 1
  obtain ⟨c1, hex1, hcfg1⟩ := PNP.BinaryTapeCongruence.executes p hexB hpad
  have hex_at : exits1 (entry (Block.atom 2) (1 + B.len)
      (exits1 (entry haltBlock (enterFieldBlock.seq (B.seq (Block.atom 2))).len Fin.elim0))) 0 =
      1 + B.len := by
    simp [exits1, entry]
  rw [hex_at] at hcfg1
  have hpad_out : toConfig (1 + B.len, [], none, encodeFields [f x] ++ blanks M') =
      toConfig c1 := hcfg1
  set td_out : TapeData := ([], none, encodeFields [f x] ++ blanks M')
  have s2 := Block.atom_exec iAtom (t := td_out) (t' := right td_out) rfl
  obtain ⟨c2, hex2, hcfg2⟩ := PNP.BinaryTapeCongruence.executes p s2 hpad_out
  have hlbl2 : c2.1 = 1 + (B.len + 1) := by
    have hl := PNP.BinaryTapeCongruence.label_eq hcfg2
    simp only [exits1_app, entry, haltBlock, Block.atom_len] at hl
    simpa [Nat.add_assoc] using hl.symm
  have hstep_halt : step p c2 = none := by
    have hq_row := iHalt.2.2 0 (by decide)
    have hq_c2 : c2.1 = 0 + (enterFieldBlock.seq (B.seq (Block.atom 2))).len + 0 := by
      simp [enterFieldBlock_len, hlbl2, Nat.add_assoc]
    rw [← hq_c2] at hq_row
    simp only [step, lookup, hq_row, Option.bind_some, haltBlock, List.getElem?_cons_zero,
      constRow_get, action]
    cases c2.2.2.1 <;> simp [haltBlock]
  have hright_tape : toTape (right td_out) = toTape (initial (f x)).2 := by
    have hnone_l : Turing.ListBlank.mk [none] = Turing.ListBlank.mk ([] : List Symbol) := by
      apply Turing.ListBlank.ext; intro i
      cases i <;> rfl
    have hnone_r : ∀ (ys : List Symbol) (k : Nat),
        Turing.ListBlank.mk (ys ++ List.replicate k none) = Turing.ListBlank.mk ys := by
      intro ys k; apply Turing.ListBlank.ext; intro i
      simp only [Turing.ListBlank.nth_mk, List.getI_eq_getElem?_getD]
      by_cases hi : i < ys.length
      · rw [List.getElem?_append_left hi]
      · have hys : ys[i]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hi)
        rw [List.getElem?_append_right (Nat.le_of_not_lt hi), hys]
        let rep : List Symbol := List.replicate k none
        rcases hr : rep[i - ys.length]? with _ | s
        · rfl
        · obtain rfl := (List.mem_replicate.mp (List.mem_of_getElem? hr)).2; rfl
    dsimp only [td_out, right, encodeFields, blanks, initial]
    cases f x with
    | nil =>
        simp only [List.map_nil, List.nil_append, List.singleton_append, List.head?_cons,
          Option.getD_some, Option.getD_none, List.tail_cons, List.head?_nil, List.tail_nil,
          toTape, Turing.Tape.mk']
        have h0 : Turing.ListBlank.mk (List.replicate M' (none : Symbol)) =
            Turing.ListBlank.mk [] := by
          simpa using hnone_r [] M'
        rw [hnone_l, h0]
    | cons b bs =>
        simp only [List.map_cons, List.cons_append, List.singleton_append, List.append_assoc,
          List.nil_append, List.head?_cons, Option.getD_some, List.tail_cons, toTape,
          Turing.Tape.mk']
        have hr_eq : bs.map some ++ none :: List.replicate M' none =
            bs.map some ++ List.replicate (M' + 1) none := by
          simp [List.replicate_succ]
        rw [hr_eq, hnone_l, hnone_r (bs.map some) (M' + 1)]
  have ht_eq : toTape c2.2 = toTape (initial (f x)).2 := by
    have ht1 : toTape c2.2 = toTape (right td_out) := by
      injection hcfg2 with _ ht
      exact ht.symm
    exact ht1.trans hright_tape
  exact ⟨1 + (tB + 1), by omega, c2, execComp s0 (execComp hex1 hex2), hstep_halt, ht_eq⟩

/-- Check whether the current field at the head (`none :: w.map some ++ none :: R`) is empty (`[]`),
exiting `0` if empty and `1` if nonempty, restoring `(L, none, encodeFields [w] ++ R)`. -/
def isEmptyHeadFieldBlock : Block 2 :=
  (Block.atom 2).seq
    ((Block.branch3 (0, 1) (1, 1) (1, 1)).retarget id)

/-- Program length positivity for `isEmptyHeadFieldBlock`. -/
theorem isEmptyHeadFieldBlock_len_pos : 0 < isEmptyHeadFieldBlock.len := by
  simp [isEmptyHeadFieldBlock]

/-- Exact execution spec for `isEmptyHeadFieldBlock`, branching on whether the head field is empty. -/
theorem isEmptyHeadFieldBlock_exec {p : Program} {base : Nat} {exits : Fin 2 → Nat}
    (h : Installed isEmptyHeadFieldBlock p base exits) (w : Word) (L R : List Symbol) :
    Executes (step p) (base, L, none, encodeFields [w] ++ R) 2
      (exits (if w.isEmpty then 0 else 1), L, none, encodeFields [w] ++ R) := by
  unfold isEmptyHeadFieldBlock at h
  have i1 := sl h
  have i2 := h.seq_right.retarget
  set td0 : TapeData := (L, none, encodeFields [w] ++ R)
  have s1 := Block.atom_exec i1 (t := td0) (t' := right td0) rfl
  rw [exits1_app, entry_of_pos (by decide : 0 < ((Block.branch3 (0, 1) (1, 1) (1, 1)).retarget id).len)] at s1
  cases w with
  | nil =>
      have hrt : right td0 = (none :: L, none, R) := rfl
      rw [hrt] at s1
      have s2 := Block.branch3_exec i2 (t := (none :: L, none, R)) (t' := left (none :: L, none, R)) rfl
      exact execComp s1 s2
  | cons b bs =>
      have hrt : right td0 = (none :: L, some b, bs.map some ++ none :: R) := by
        simp [td0, right, encodeFields]
      rw [hrt] at s1
      have s2 := Block.branch3_exec i2 (t := (none :: L, some b, bs.map some ++ none :: R))
        (t' := left (none :: L, some b, bs.map some ++ none :: R)) (by cases b <;> rfl)
      have hlft : left (none :: L, some b, bs.map some ++ none :: R) = td0 := by
        simp [td0, left, encodeFields]
      rw [hlft] at s2
      cases b <;> exact execComp s1 s2

attribute [irreducible] transducerProg isEmptyHeadFieldBlock

/-! ### Section 1b: Head-Bit Check, Zero-Assignment Formula Evaluation, and Clocked Simulation -/

/-- Branch `0` if `xs.head? ≠ some true`, branch `1` if `xs.head? = some true`,
leaving `encodeFields [xs] ++ R` intact on both exits. -/
def headIsTrueBlock : Block 2 :=
  (Block.atom 2).seq (Block.branch3 (0, 1) (0, 1) (1, 1))

/-- Program length positivity for `headIsTrueBlock`. -/
@[simp] theorem headIsTrueBlock_len_pos : 0 < headIsTrueBlock.len := by decide

/-- Exact specification of `headIsTrueBlock` on `encodeFields [xs] ++ R`. -/
theorem headIsTrueBlock_exec {p : Program} {base : Nat} {exits : Fin 2 → Nat}
    (h : Installed headIsTrueBlock p base exits) (xs : Word) (L R : List Symbol) :
    let ei : Fin 2 := if xs.head? == some true then 1 else 0
    Executes (step p) (base, L, none, encodeFields [xs] ++ R) 2
      (exits ei, L, none, encodeFields [xs] ++ R) := by
  dsimp only
  have i1 := sl h
  have i2 := h.seq_right
  set td0 : TapeData := (L, none, encodeFields [xs] ++ R)
  have s1 := Block.atom_exec i1 (t := td0) (t' := right td0) rfl
  rw [entry_of_pos (by decide)] at s1
  cases xs with
  | nil =>
      have hrt : right td0 = (none :: L, none, R) := by simp [td0, right, encodeFields]
      rw [hrt] at s1
      have s2 := Block.branch3_exec i2 (t := (none :: L, none, R))
        (t' := left (none :: L, none, R)) rfl
      have hlft : left (none :: L, none, R) = td0 := by simp [td0, left, encodeFields]
      rw [hlft] at s2
      simpa using execComp s1 s2
  | cons b bs =>
      have hrt : right td0 = (none :: L, some b, bs.map some ++ none :: R) := by
        simp [td0, right, encodeFields]
      rw [hrt] at s1
      have s2 := Block.branch3_exec i2 (t := (none :: L, some b, bs.map some ++ none :: R))
        (t' := left (none :: L, some b, bs.map some ++ none :: R)) (by cases b <;> rfl)
      have hlft : left (none :: L, some b, bs.map some ++ none :: R) = td0 := by
        simp [td0, left, encodeFields]
      rw [hlft] at s2
      cases b <;> simpa using execComp s1 s2

/-- Inverted program code used to distinguish `evalCode e q t = some false`
from timeout (`none`) via `simCallBlock`. -/
def invertedProgCode (w : Nat) : Nat :=
  let cw := CodedClockedFamily.enumerate w
  Encodable.encode (invertHaltProgram (BinaryMachine.decodeProgram cw.1))

/-- Evaluate `BinaryMachine.evalCode e q (c * (|q| + 1)^k + extra)` on tape
`encodeFields (pre ++ [q, 1^s]) ++ blanks M` where `pre.length = idx`, preserving
`pre ++ [q, 1^s]` on both exits (`1` iff `some true`). -/
def evalSingleCodeBlock (idx e c k extra : Nat) : Block 2 :=
  (pushFieldIrred (idx + 2)).seq <|
    (appendConstIrred (idx + 2) (List.replicate e true)).seq <|
      (pushPolyUnaryBlock c k idx 2).seq <|
        (appendConstIrred (idx + 3) (List.replicate extra true)).seq <|
          (pushFieldIrred (idx + 4)).seq <|
            (mapScanIrred idx 3 (fun b => [b])).seq <|
              (acrossFields2 (idx + 1) (simCallBlock 0 0 0)).seq2
                ((wipeFieldsIrred (idx + 2) 3).retarget (fun _ => 0))
                ((wipeFieldsIrred (idx + 2) 3).retarget (fun _ => 1))

/-- Program length positivity for `evalSingleCodeBlock`. -/
@[simp] theorem evalSingleCodeBlock_len_pos (idx e c k extra : Nat) :
    0 < (evalSingleCodeBlock idx e c k extra).len := by
  unfold evalSingleCodeBlock
  simp only [Block.seq_len]
  exact Nat.add_pos_left (pushFieldIrred_len_pos (idx + 2)) _

private theorem eval_poly_arg_bound {A B x k D : Nat} (hx : 1 ≤ x)
    (hA : A ≤ B * x ^ (k + 1)) (hD : (k + 1) * (2 * k + 4) ≤ D) :
    A ^ (2 * k + 4) ≤ B ^ (2 * k + 4) * x ^ D := by
  calc A ^ (2 * k + 4)
      ≤ (B * x ^ (k + 1)) ^ (2 * k + 4) := Nat.pow_le_pow_left hA (2 * k + 4)
    _ = B ^ (2 * k + 4) * (x ^ (k + 1)) ^ (2 * k + 4) := Nat.mul_pow B (x ^ (k + 1)) (2 * k + 4)
    _ = B ^ (2 * k + 4) * x ^ ((k + 1) * (2 * k + 4)) := by rw [Nat.pow_mul]
    _ ≤ B ^ (2 * k + 4) * x ^ D := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hx hD)

private theorem eval_poly_arg_bound10 {A B x k D : Nat} (hx : 1 ≤ x)
    (hA : A ≤ B * x ^ (k + 1)) (hD : 10 * (k + 1) ≤ D) :
    A ^ 10 ≤ B ^ 10 * x ^ D := by
  calc A ^ 10
      ≤ (B * x ^ (k + 1)) ^ 10 := Nat.pow_le_pow_left hA 10
    _ = B ^ 10 * (x ^ (k + 1)) ^ 10 := Nat.mul_pow B (x ^ (k + 1)) 10
    _ = B ^ 10 * x ^ ((k + 1) * 10) := by rw [Nat.pow_mul]
    _ ≤ B ^ 10 * x ^ D := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hx (by omega))

/-- Polynomial step constant for `evalSingleCodeBlock e c k extra`. -/
def evalSingleCodeConst (e c k extra K : Nat) : Nat :=
  let B := 2 * K + c + e + 2 * extra + 40
  2 * 10 ^ 12 * B ^ 10 + 2 * pushPolyUnaryCost c k * B ^ (2 * k + 4) + 80 * B ^ 2

/-- Polynomial degree exponent for `evalSingleCodeBlock`. -/
def singleCodeDeg (k : Nat) : Nat := 2 * k * k + 12 * k + 20

private theorem singleCode_arith_core
    (t1 t2 t3 t4 t5 t6 t7 tw : Nat)
    (fc qlen s t0 t e extra K c x P B X_D B2 B10 Bpoly Cpu C12 : Nat)
    (hx : x = fc + qlen + 1) (ht : t = t0 + extra)
    (hP1 : 1 ≤ P) (_hB1 : 1 ≤ B) (hC12 : 6 ≤ C12)
    (hB2 : B ≤ B2) (hB10 : 1 ≤ B10)
    (hx_P : x ≤ P) (hP_D : P ≤ X_D) (h2P_D : x * P ≤ X_D)
    (hs_b : s ≤ K * P) (ht0_b : t0 ≤ c * P)
    (hB_ge : 2 * K + c + e + 2 * extra + 33 ≤ B)
    (ht1_b : t1 ≤ 3 * (fc + (qlen + 2 + (s + 2))) + 4)
    (ht2_b : t2 ≤ 2 * (fc + (qlen + 2 + (s + 2))) + 3 * e + 5)
    (ht3_b : t3 ≤ Cpu * (Bpoly * X_D))
    (ht4_b : t4 ≤ 2 * (fc + (qlen + 2 + (s + 2 + (e + 2))) + (t0 + 2)) + 3 * extra + 5)
    (ht5_b : t5 ≤ 3 * (fc + (qlen + 2 + (s + 2 + (e + 2 + (t + 2))))) + 4)
    (ht6_b : t6 ≤ 2 * fc + (qlen + 1) * (2 * qlen + 2 * (s + 2 + (e + 2 + (t + 2))) +
      2 * (0 + qlen * 2) + 3 * 2 + 16))
    (ht7_b : t7 ≤ 2 * (fc + (qlen + 2)) + 1 + C12 * (B10 * X_D))
    (htw_b : tw ≤ 2 * (fc + (qlen + 2 + (s + 2))) + 3 * (e + 2 + (t + 2 + (qlen + 2))) + 1) :
    t1 + t2 + t3 + t4 + t5 + t6 + t7 + tw ≤
      (2 * C12 * B10 + 2 * Cpu * Bpoly + 80 * B2) * X_D := by
  have he_P : e ≤ e * P := Nat.le_mul_of_pos_right e hP1
  have hex_P : extra ≤ extra * P := Nat.le_mul_of_pos_right extra hP1
  have h1_P : 1 ≤ 1 * P := by rw [Nat.one_mul]; exact hP1
  have hfc_P : fc ≤ 1 * P := by rw [Nat.one_mul]; clear * - hx hx_P; omega
  have hq_P : qlen + 1 ≤ 1 * P := by rw [Nat.one_mul]; clear * - hx hx_P; omega
  have ht_P : t ≤ (c + extra) * P := by
    have ha := Nat.add_le_add ht0_b hex_P
    rw [← Nat.add_mul] at ha
    clear * - ht ha; omega
  have hB_lin : fc + qlen + s + t + e + extra + 30 ≤ B * P := by
    have h30 : 30 ≤ 30 * P := Nat.le_mul_of_pos_right 30 hP1
    have hsum : fc + qlen + s + t + e + extra + 30 ≤
        (1 + 1 + K + c + extra + e + extra + 30) * P := by
      have ha0 := Nat.add_le_add hfc_P hq_P
      have ha1 := Nat.add_le_add hs_b ht_P
      have ha2 := Nat.add_le_add he_P hex_P
      have hm1 : 1 * P + 1 * P = (1 + 1) * P := (Nat.add_mul 1 1 P).symm
      have hm2 : (1 + 1) * P + K * P = (1 + 1 + K) * P := (Nat.add_mul _ K P).symm
      have hm3 : (1 + 1 + K) * P + (c + extra) * P = (1 + 1 + K + (c + extra)) * P :=
        (Nat.add_mul _ _ P).symm
      have hm4 : (1 + 1 + K + (c + extra)) * P + e * P = (1 + 1 + K + (c + extra) + e) * P :=
        (Nat.add_mul _ _ P).symm
      have hm5 : (1 + 1 + K + (c + extra) + e) * P + extra * P =
          (1 + 1 + K + (c + extra) + e + extra) * P := (Nat.add_mul _ _ P).symm
      have hm6 : (1 + 1 + K + (c + extra) + e + extra) * P + 30 * P =
          (1 + 1 + K + c + extra + e + extra + 30) * P := by
        rw [← Nat.add_mul]; congr 1; clear * -; omega
      clear * - ha0 ha1 ha2 h30 hm1 hm2 hm3 hm4 hm5 hm6; omega
    exact Nat.le_trans hsum (Nat.mul_le_mul_right P (by clear * - hB_ge; omega))
  have h3 : t3 ≤ 2 * Cpu * Bpoly * X_D := by
    have h12 : 1 ≤ 2 := by decide
    calc t3 ≤ 1 * (Cpu * (Bpoly * X_D)) := by rw [Nat.one_mul]; exact ht3_b
      _ ≤ 2 * (Cpu * (Bpoly * X_D)) := Nat.mul_le_mul_right _ h12
      _ = 2 * Cpu * Bpoly * X_D := by rw [← Nat.mul_assoc, ← Nat.mul_assoc]
  have h7 : t7 ≤ 2 * C12 * B10 * X_D := by
    have h4P : 4 ≤ 4 * P := Nat.le_mul_of_pos_right 4 hP1
    have hfq_P : fc + qlen + 1 ≤ P := by clear * - hx hx_P; omega
    have hpre1 : 2 * (fc + (qlen + 2)) + 1 ≤ 6 * P := by clear * - hfq_P h4P; omega
    have hCB : 6 ≤ C12 * B10 := by
      calc 6 = 6 * 1 := (Nat.mul_one 6).symm
        _ ≤ C12 * B10 := Nat.mul_le_mul hC12 hB10
    have hpre_D : 6 * P ≤ C12 * B10 * X_D := by
      calc 6 * P ≤ C12 * B10 * P := Nat.mul_le_mul_right P hCB
        _ ≤ C12 * B10 * X_D := Nat.mul_le_mul_left _ hP_D
    have hadd := Nat.add_le_add (Nat.le_trans hpre1 hpre_D) ht7_b
    have hC_assoc : C12 * (B10 * X_D) = C12 * B10 * X_D := (Nat.mul_assoc C12 B10 X_D).symm
    have h2 : C12 * B10 * X_D + C12 * B10 * X_D = 2 * C12 * B10 * X_D := by
      rw [← Nat.two_mul, ← Nat.mul_assoc, ← Nat.mul_assoc]
    clear * - hadd hC_assoc h2; omega
  have h6_b : t6 ≤ 12 * B2 * X_D := by
    have hlin6 : 2 * qlen + 2 * (s + 2 + (e + 2 + (t + 2))) + 2 * (0 + qlen * 2) + 3 * 2 + 16 ≤
        6 * (fc + qlen + s + t + e + extra + 30) := by clear * -; omega
    have h6_rem : (qlen + 1) * (2 * qlen + 2 * (s + 2 + (e + 2 + (t + 2))) +
        2 * (0 + qlen * 2) + 3 * 2 + 16) ≤ x * (6 * (B * P)) := by
      have hm := Nat.le_trans hlin6 (Nat.mul_le_mul_left 6 hB_lin)
      have hqx : qlen + 1 ≤ x := by clear * - hx; omega
      exact Nat.mul_le_mul hqx hm
    have h6_main : x * (6 * (B * P)) ≤ 6 * B2 * X_D := by
      calc x * (6 * (B * P))
          = (6 * B) * (x * P) := by
              rw [Nat.mul_left_comm x 6 (B * P), Nat.mul_left_comm x B P, ← Nat.mul_assoc 6 B (x * P)]
        _ ≤ (6 * B) * X_D := Nat.mul_le_mul_left _ h2P_D
        _ ≤ (6 * B2) * X_D := Nat.mul_le_mul_right X_D (Nat.mul_le_mul_left 6 hB2)
    have hfc_D : 2 * fc ≤ 6 * B2 * X_D := by
      have h2B : 2 ≤ 6 * B2 := by
        have : 1 ≤ B2 := Nat.le_trans _hB1 hB2
        clear * - this; omega
      calc 2 * fc ≤ 2 * P := Nat.mul_le_mul_left 2 (by clear * - hfc_P; simpa [Nat.one_mul] using hfc_P)
        _ ≤ 2 * X_D := Nat.mul_le_mul_left 2 hP_D
        _ ≤ (6 * B2) * X_D := Nat.mul_le_mul_right X_D h2B
    have hs6 := Nat.add_le_add hfc_D h6_main
    have hm12 : 6 * B2 * X_D + 6 * B2 * X_D = 12 * B2 * X_D := by
      rw [← Nat.add_mul, ← Nat.add_mul]
    clear * - ht6_b h6_rem hs6 hm12; omega
  have hrem : t1 + t2 + t4 + t5 + tw ≤ 68 * B2 * X_D := by
    have hlin68 : t1 + t2 + t4 + t5 + tw ≤ 30 * (fc + qlen + s + t + e + extra + 30) := by
      clear * - ht ht1_b ht2_b ht4_b ht5_b htw_b; omega
    calc t1 + t2 + t4 + t5 + tw
        ≤ 30 * (B * P) := Nat.le_trans hlin68 (Nat.mul_le_mul_left 30 hB_lin)
      _ = 30 * B * P := (Nat.mul_assoc 30 B P).symm
      _ ≤ 68 * B * P := Nat.mul_le_mul_right _ (by clear * -; omega)
      _ ≤ 68 * B2 * X_D := Nat.mul_le_mul (Nat.mul_le_mul_left 68 hB2) hP_D
  have h6r : t6 + (t1 + t2 + t4 + t5 + tw) ≤ 80 * B2 * X_D := by
    have hs := Nat.add_le_add h6_b hrem
    have hm : 12 * B2 * X_D + 68 * B2 * X_D = 80 * B2 * X_D := by
      rw [← Nat.add_mul, ← Nat.add_mul]
    clear * - hs hm; omega
  have hs := Nat.add_le_add (Nat.add_le_add h7 h3) h6r
  have hm : (2 * C12 * B10 * X_D + 2 * Cpu * Bpoly * X_D) + 80 * B2 * X_D =
      (2 * C12 * B10 + 2 * Cpu * Bpoly + 80 * B2) * X_D := by
    rw [← Nat.add_mul, ← Nat.add_mul]
  have hreord : t1 + t2 + t3 + t4 + t5 + t6 + t7 + tw =
      (t7 + t3) + (t6 + (t1 + t2 + t4 + t5 + tw)) := by clear * -; omega
  exact Nat.le_trans (Nat.le_of_eq hreord) (hm ▸ hs)

private theorem singleCode_arith_bound
    (t1 t2 t3 t4 t5 t6 t7 tw : Nat)
    (fc qlen s t0 t e extra K c k x : Nat)
    (hx : x = fc + qlen + 1) (ht : t = t0 + extra)
    (hs_b : s ≤ K * x ^ (k + 1)) (ht0_b : t0 ≤ c * x ^ (k + 1))
    (ht1_b : t1 ≤ 3 * (fc + (qlen + 2 + (s + 2))) + 4)
    (ht2_b : t2 ≤ 2 * (fc + (qlen + 2 + (s + 2))) + 3 * e + 5)
    (ht3_b : t3 ≤ pushPolyUnaryCost c k *
      (fc + (qlen + 2 + (s + 2 + (e + 2))) + (qlen + 1) + 10) ^ (2 * k + 4))
    (ht4_b : t4 ≤ 2 * (fc + (qlen + 2 + (s + 2 + (e + 2))) + (t0 + 2)) + 3 * extra + 5)
    (ht5_b : t5 ≤ 3 * (fc + (qlen + 2 + (s + 2 + (e + 2 + (t + 2))))) + 4)
    (ht6_b : t6 ≤ 2 * fc + (qlen + 1) * (2 * qlen + 2 * (s + 2 + (e + 2 + (t + 2))) +
      2 * (0 + qlen * 2) + 3 * 2 + 16))
    (ht7_b : t7 ≤ 2 * (fc + (qlen + 2)) + 1 +
      10 ^ 12 * (s + 2 + (e + 2 + (t + 2 + (qlen + 2))) + s + 20) ^ 10)
    (htw_b : tw ≤ 2 * (fc + (qlen + 2 + (s + 2))) + 3 * (e + 2 + (t + 2 + (qlen + 2))) + 1) :
    t1 + t2 + t3 + t4 + t5 + t6 + t7 + tw ≤
      evalSingleCodeConst e c k extra K * x ^ singleCodeDeg k := by
  have hx1 : 1 ≤ x := by clear * - hx; omega
  set P := x ^ (k + 1)
  have hP1 : 1 ≤ P := Nat.one_le_pow _ x hx1
  set D := singleCodeDeg k
  set B := 2 * K + c + e + 2 * extra + 40
  have hB1 : 1 ≤ B := by clear * -; dsimp [B]; omega
  have hB2 : B ≤ B ^ 2 := by
    calc B = B * 1 := (Nat.mul_one B).symm
      _ ≤ B * B := Nat.mul_le_mul_left B hB1
      _ = B ^ 2 := (Nat.pow_two B).symm
  have hB10 : 1 ≤ B ^ 10 := Nat.one_le_pow 10 B hB1
  have hx_P : x ≤ P := le_pow_of_pos hx1 (by clear * -; omega)
  have hD1 : 10 * (k + 1) ≤ D := by clear * -; dsimp [D, singleCodeDeg]; omega
  have hD2 : (k + 1) * (2 * k + 4) ≤ D := by
    have hkk : (k + 1) * (2 * k + 4) = 2 * k * k + 6 * k + 4 := by ring
    dsimp [D, singleCodeDeg]; clear * - hkk; omega
  have hD2' : 2 * (k + 1) ≤ D := by clear * -; dsimp [D, singleCodeDeg]; omega
  have hP_D : P ≤ x ^ D :=
    Nat.pow_le_pow_right hx1 (by clear * -; dsimp [D, singleCodeDeg]; omega)
  have h2P_D : x * P ≤ x ^ D := by
    have hxx : x * P ≤ P * P := Nat.mul_le_mul_right P hx_P
    have hPP : P * P = x ^ (2 * (k + 1)) := by
      dsimp [P]; rw [← Nat.pow_add]; congr 1; clear * -; omega
    exact Nat.le_trans hxx (hPP ▸ Nat.pow_le_pow_right hx1 hD2')
  have he_P : e ≤ e * P := Nat.le_mul_of_pos_right e hP1
  have hex_P : extra ≤ extra * P := Nat.le_mul_of_pos_right extra hP1
  have ht_P : t ≤ (c + extra) * P := by
    have ha := Nat.add_le_add ht0_b hex_P
    rw [← Nat.add_mul] at ha
    clear * - ht ha; omega
  have hfc_P : fc ≤ 1 * P := by rw [Nat.one_mul]; clear * - hx hx_P; omega
  have hq_P : qlen + 1 ≤ 1 * P := by rw [Nat.one_mul]; clear * - hx hx_P; omega
  have harg3 : fc + (qlen + 2 + (s + 2 + (e + 2))) + (qlen + 1) + 10 ≤ B * P := by
    have h17 : 17 ≤ 17 * P := Nat.le_mul_of_pos_right 17 hP1
    have hsum : fc + (qlen + 2 + (s + 2 + (e + 2))) + (qlen + 1) + 10 ≤ (3 + K + e + 17) * P := by
      have hfc_P' : fc ≤ P := by clear * - hfc_P; simpa [Nat.one_mul] using hfc_P
      have hq_P' : qlen + 1 ≤ P := by clear * - hq_P; simpa [Nat.one_mul] using hq_P
      have hm : (3 + K + e + 17) * P = 3 * P + K * P + e * P + 17 * P := by
        repeat rw [Nat.add_mul]
      clear * - hs_b he_P hfc_P' hq_P' h17 hm; omega
    exact Nat.le_trans hsum (Nat.mul_le_mul_right P (by clear * -; dsimp [B]; omega))
  have harg7 : s + 2 + (e + 2 + (t + 2 + (qlen + 2))) + s + 20 ≤ B * P := by
    have h28 : 28 ≤ 28 * P := Nat.le_mul_of_pos_right 28 hP1
    have hsum : s + 2 + (e + 2 + (t + 2 + (qlen + 2))) + s + 20 ≤
        (2 * K + e + (c + extra) + 29) * P := by
      have h29 : 29 * P = 1 * P + 28 * P := by
        rw [show (29 : Nat) = 1 + 28 by decide, Nat.add_mul]
      have hm : (2 * K + e + (c + extra) + 29) * P =
          2 * (K * P) + e * P + (c + extra) * P + 1 * P + 28 * P := by
        rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.mul_assoc 2 K P, h29, ← Nat.add_assoc]
      clear * - hs_b he_P ht_P hq_P h28 hm; omega
    exact Nat.le_trans hsum (Nat.mul_le_mul_right P (by clear * -; dsimp [B]; omega))
  have hp3 : t3 ≤ pushPolyUnaryCost c k * (B ^ (2 * k + 4) * x ^ D) :=
    Nat.le_trans ht3_b (Nat.mul_le_mul_left _ (eval_poly_arg_bound hx1 harg3 hD2))
  have hp7 : t7 ≤ 2 * (fc + (qlen + 2)) + 1 + 10 ^ 12 * (B ^ 10 * x ^ D) := by
    have hp := Nat.mul_le_mul_left (10 ^ 12) (eval_poly_arg_bound10 hx1 harg7 hD1)
    clear * - ht7_b hp; omega
  exact singleCode_arith_core t1 t2 t3 t4 t5 t6 t7 tw
    fc qlen s t0 t e extra K c x P B (x ^ D) (B ^ 2) (B ^ 10) (B ^ (2 * k + 4))
    (pushPolyUnaryCost c k) (10 ^ 12)
    hx ht hP1 hB1 (by decide) hB2 hB10 hx_P hP_D h2P_D hs_b ht0_b
    (by clear * -; dsimp [B]; omega)
    ht1_b ht2_b hp3 ht4_b ht5_b ht6_b hp7 htw_b

/-- Specification of `evalSingleCodeBlock idx e c k extra`: on `pre ++ [q, 1^s]`
with `pre.length = idx`, evaluates `BinaryMachine.evalCode e q (c * (|q| + 1)^k + extra)`
while preserving `pre ++ [q, 1^s]` in `O((fieldsCost pre + |q| + 1) ^ singleCodeDeg k)` steps. -/
theorem evalSingleCodeBlock_exec {idx e c k extra K : Nat}
    {p : Program} {base : Nat} {exits : Fin 2 → Nat}
    (h : Installed (evalSingleCodeBlock idx e c k extra) p base exits)
    (pre : List Word) (hpre : pre.length = idx) (q : Word) (M : Nat)
    (hs_e : e ≤ K * (q.length + 1) ^ k)
    (hs_t : c * (q.length + 1) ^ k + extra ≤ K * (q.length + 1) ^ k) :
    let x := fieldsCost pre + q.length + 1
    let s := K * (q.length + 1) ^ k
    let t := c * (q.length + 1) ^ k + extra
    let uS := List.replicate s true
    let ei : Fin 2 := if decide (BinaryMachine.evalCode e q t = some true) then 1 else 0
    ∃ t_run M',
      t_run ≤ evalSingleCodeConst e c k extra K * x ^ singleCodeDeg k ∧
      Executes (step p) (base, [], none, encodeFields (pre ++ [q, uS]) ++ blanks M) t_run
        (exits ei, [], none, encodeFields (pre ++ [q, uS]) ++ blanks M') := by
  dsimp only
  set fc := fieldsCost pre
  set x := fc + q.length + 1
  set s := K * (q.length + 1) ^ k
  set t0 := c * (q.length + 1) ^ k
  set t := t0 + extra
  set uS := List.replicate s true
  set uE := List.replicate e true
  set uT0 := List.replicate t0 true
  set uExt := List.replicate extra true
  set uT := List.replicate t true
  unfold evalSingleCodeBlock at h
  have i1 := sl h
  have i2 := sl h.seq_right
  have i3 := sl h.seq_right.seq_right
  have i4 := sl h.seq_right.seq_right.seq_right
  have i5 := sl h.seq_right.seq_right.seq_right.seq_right
  have i6 := sl h.seq_right.seq_right.seq_right.seq_right.seq_right
  have h7 := h.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right
  obtain ⟨i7, iW0, iW1⟩ := s2p h7
  obtain ⟨t1, M1, ht1, e1⟩ :=
    pushFieldIrred_exec (pre ++ [q, uS]) (by simp [hpre]) i1 [] M
  obtain ⟨t2, M2, ht2, e2⟩ :=
    appendConstIrred_exec (pre ++ [q, uS]) [] uE (by simp [hpre]) i2 [] M1
  simp only [List.nil_append] at e2
  obtain ⟨t3, M3, ht3, e3⟩ :=
    pushPolyUnaryBlock_exec c k pre [uS, uE] q hpre rfl i3 M2
  obtain ⟨t4, M4, ht4, e4⟩ :=
    appendConstIrred_exec (pre ++ [q, uS, uE]) uT0 uExt (by simp [hpre]) i4 [] M3
  have huT_eq : uT0 ++ uExt = uT := by
    simp only [uT0, uExt, uT, t]
    rw [← List.replicate_add]
  rw [huT_eq] at e4
  obtain ⟨t5, M5, ht5, e5⟩ :=
    pushFieldIrred_exec (pre ++ [q, uS, uE, uT]) (by simp [hpre]) i5 [] M4
  obtain ⟨t6, M6, ht6, e6⟩ :=
    mapScanIrred_exec pre [uS, uE, uT] (fun b => [b]) q [] hpre rfl i6 [] M5
  have hfl_id : List.flatMap (fun b : Bool => [b]) q = q := flatMap_singleton_id q
  simp only [List.nil_append, hfl_id] at e6
  have _ := @acrossFields2_exists
  obtain ⟨t7, R7, ht7, ⟨M7, rfl⟩, e7⟩ := acrossFields2_exists (pre ++ [q])
    (by simpa [hpre] using i7) (L := [])
    (R := encodeFields [uS, uE, uT, q] ++ blanks M6)
    (P := fun R7 => ∃ M7, R7 = encodeFields [uS, uE, uT, q] ++ blanks M7)
    (Bnd := 10 ^ 12 * (fieldsCost [uS, uE, uT, q] + s + 20) ^ 10)
    (ei := if decide (BinaryMachine.evalCode e q t = some true) then 1 else 0)
    (fun hiS => by
      obtain ⟨ts, Ms, hts, hexs⟩ :=
        simCallBlock_exec s e t [] [] [] q hs_e hs_t hiS (leftStack (pre ++ [q]) []) M6
      simp only [List.nil_append, List.cons_append] at hts hexs
      exact ⟨ts, encodeFields [uS, uE, uT, q] ++ blanks Ms, hts, ⟨Ms, rfl⟩, hexs⟩)
  simp only [← List.append_assoc, ← encodeFields_append, List.cons_append, List.nil_append] at e7
  simp only [List.append_assoc, List.cons_append, List.nil_append] at e1 e2 e3 e4 e5 e6 e7
  rw [exits1_app, entry_seq, entry_of_pos (appendConstIrred_len_pos (idx + 2) uE)] at e1
  rw [exits1_app, entry_seq, entry_of_pos (pushPolyUnaryBlock_len_pos c k idx 2)] at e2
  rw [exits1_app, entry_seq, entry_of_pos (appendConstIrred_len_pos (idx + 3) uExt)] at e3
  rw [exits1_app, entry_seq, entry_of_pos (pushFieldIrred_len_pos (idx + 4))] at e4
  rw [exits1_app, entry_seq, entry_of_pos (mapScanIrred_len_pos idx 3 _)] at e5
  rw [exits1_app, entry_of_pos (by
    rw [Block.seq2_len]
    exact Nat.add_pos_left (Nat.add_pos_left (by rw [acrossFields2_len]; omega) _) _)] at e6
  have hrun_eq : t1 + t2 + t3 + t4 + t5 + t6 + t7 +
      (2 * fieldsCost (pre ++ [q, uS]) + 3 * fieldsCost [uE, uT, q] + 1) ≤
      evalSingleCodeConst e c k extra K * x ^ singleCodeDeg k := by
    have hx1 : 1 ≤ x := Nat.succ_pos _
    have hqx : q.length + 1 ≤ x := by clear * -; dsimp [x]; omega
    have hqk : (q.length + 1) ^ k ≤ x ^ (k + 1) :=
      Nat.le_trans (Nat.pow_le_pow_left hqx k) (Nat.pow_le_pow_right hx1 (Nat.le_succ k))
    have hs_b : s ≤ K * x ^ (k + 1) := Nat.mul_le_mul_left K hqk
    have ht0_b : t0 ≤ c * x ^ (k + 1) := Nat.mul_le_mul_left c hqk
    simp only [fc_app] at ht1 ht2 ht3 ht4 ht5 ht7 ⊢
    simp only [fieldsCost, uS, uE, uT0, uExt, uT, List.length_replicate, List.length_nil,
      Nat.add_zero, Nat.reduceAdd, max_self, List.length_singleton]
      at ht1 ht2 ht3 ht4 ht5 ht6 ht7 ⊢
    exact singleCode_arith_bound t1 t2 t3 t4 t5 t6 t7 _
      fc q.length s t0 t e extra K c k x rfl rfl hs_b ht0_b
      (by clear * - ht1; omega) (by clear * - ht2; omega)
      (by simpa only [List.cons_append, List.nil_append, fc_app, fieldsCost,
        List.length_replicate, Nat.add_zero] using ht3)
      (by clear * - ht4; omega) (by clear * - ht5; omega)
      ht6 (by rw [Nat.add_right_comm]; exact ht7) (le_refl _)
  rw [entry_of_pos (by rw [acrossFields2_len]; omega)] at e7
  cases hb : decide (BinaryMachine.evalCode e q t = some true) with
  | false =>
      simp only [hb, Bool.false_eq_true, ↓reduceIte, exits2_zero] at e7 ⊢
      have hpos0 :
          0 < ((wipeFieldsIrred (idx + 2) 3).retarget (fun _ : Fin 1 => (0 : Fin 2))).len := by
        simp only [Block.retarget_len, wipeFieldsIrred_len_pos]
      rw [entry_of_pos hpos0] at e7
      obtain ⟨t8, M8, ht8, e8⟩ :=
        wipeFieldsIrred_exec (pre ++ [q, uS]) [uE, uT, q] (by simp [hpre]) rfl iW0.retarget [] M7
      simp only [List.append_assoc, List.cons_append, List.nil_append] at e8
      rw [acrossFields2_len] at e8
      exact ⟨t1 + t2 + t3 + t4 + t5 + t6 + t7 + t8, M8, by clear * - hrun_eq ht8; omega,
        execComp (execComp (execComp (execComp (execComp (execComp (execComp e1 e2) e3) e4) e5) e6) e7) e8⟩
  | true =>
      simp only [hb, ↓reduceIte, exits2_one] at e7 ⊢
      have hpos1 :
          0 < ((wipeFieldsIrred (idx + 2) 3).retarget (fun _ : Fin 1 => (1 : Fin 2))).len := by
        simp only [Block.retarget_len, wipeFieldsIrred_len_pos]
      rw [entry_of_pos hpos1] at e7
      obtain ⟨t8, M8, ht8, e8⟩ :=
        wipeFieldsIrred_exec (pre ++ [q, uS]) [uE, uT, q] (by simp [hpre]) rfl iW1.retarget [] M7
      simp only [List.append_assoc, List.cons_append, List.nil_append] at e8
      rw [acrossFields2_len] at e8
      exact ⟨t1 + t2 + t3 + t4 + t5 + t6 + t7 + t8, M8, by clear * - hrun_eq ht8; omega,
        execComp (execComp (execComp (execComp (execComp (execComp (execComp e1 e2) e3) e4) e5) e6) e7) e8⟩

attribute [irreducible] evalSingleCodeBlock

/-- Evaluate `CodedClockedFamily.run w q` on `pre ++ [q]` with `pre.length = idx`,
preserving `pre ++ [q]` and exiting `0` (`none`), `1` (`some false`), or `2` (`some true`). -/
def evalClockedPairBlock (idx w : Nat) : Block 3 :=
  let cw := CodedClockedFamily.enumerate w
  let e := cw.1; let c := cw.2.1; let k := cw.2.2
  let eInv := invertedProgCode w
  let K := c + max e eInv + 2
  (pushPolyUnaryBlock K k idx 0).seq <|
    (evalSingleCodeBlock idx e c k 0).seq2
      ((evalSingleCodeBlock idx eInv c k 1).seq2
        ((wipeFieldsIrred (idx + 1) 1).retarget (fun _ => 0))
        ((wipeFieldsIrred (idx + 1) 1).retarget (fun _ => 1)))
      ((wipeFieldsIrred (idx + 1) 1).retarget (fun _ => 2))

/-- Program length positivity for `evalClockedPairBlock`. -/
@[simp] theorem evalClockedPairBlock_len_pos (idx w : Nat) :
    0 < (evalClockedPairBlock idx w).len := by
  unfold evalClockedPairBlock
  simp only [Block.seq_len]
  exact Nat.add_pos_left (pushPolyUnaryBlock_len_pos _ _ idx 0) _

/-- Polynomial step constant for `evalClockedPairBlock w`. -/
def clockedPairConst (w : Nat) : Nat :=
  let cw := CodedClockedFamily.enumerate w
  let e := cw.1; let c := cw.2.1; let k := cw.2.2
  let eInv := invertedProgCode w
  let K := c + max e eInv + 2
  evalSingleCodeConst e c k 0 K + evalSingleCodeConst eInv c k 1 K +
    pushPolyUnaryCost K k * 14 ^ (2 * k + 4) + 20 * (K + 5)

/-- Polynomial degree exponent for `evalClockedPairBlock w`. -/
def clockedPairDeg (w : Nat) : Nat :=
  singleCodeDeg (CodedClockedFamily.enumerate w).2.2

private theorem invertCode_eval_iff (w : Nat) (q : Word) (T : Nat) :
    BinaryMachine.evalCode (invertedProgCode w) q (T + 1) = some true ↔
      BinaryMachine.evalCode (CodedClockedFamily.enumerate w).1 q T = some false := by
  simp only [BinaryMachine.evalCode, BinaryMachine.decodeProgram, invertedProgCode,
    Encodable.encodek, Option.getD_some]
  exact evaluate_invertHaltProgram_iff
    ((Encodable.decode (CodedClockedFamily.enumerate w).1).getD []) q T

private theorem clockedPair_deg_le (k : Nat) :
    2 * k + 4 ≤ singleCodeDeg k ∧ k + 1 ≤ singleCodeDeg k := by
  dsimp only [singleCodeDeg]
  have h1 : 2 * k + 4 ≤ 12 * k + 20 := by omega
  have h2 : k + 1 ≤ 12 * k + 20 := by omega
  exact ⟨Nat.le_trans h1 (Nat.le_add_left _ _), Nat.le_trans h2 (Nat.le_add_left _ _)⟩

private theorem clockedPair_t1_bound {t1 fc qlen K k : Nat}
    (ht1 : t1 ≤ pushPolyUnaryCost K k * (fc + (qlen + 2) + (qlen + 1) + 10) ^ (2 * k + 4)) :
    t1 ≤ pushPolyUnaryCost K k * 14 ^ (2 * k + 4) * (fc + qlen + 1) ^ singleCodeDeg k := by
  set x := fc + qlen + 1
  have hx1 : 1 ≤ x := Nat.succ_pos _
  have ha : fc + (qlen + 2) + (qlen + 1) + 10 ≤ 14 * x := by clear * -; dsimp [x]; omega
  calc t1 ≤ pushPolyUnaryCost K k * (fc + (qlen + 2) + (qlen + 1) + 10) ^ (2 * k + 4) := ht1
    _ ≤ pushPolyUnaryCost K k * (14 * x) ^ (2 * k + 4) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha _)
    _ = pushPolyUnaryCost K k * 14 ^ (2 * k + 4) * x ^ (2 * k + 4) := by
        rw [Nat.mul_pow, Nat.mul_assoc]
    _ ≤ pushPolyUnaryCost K k * 14 ^ (2 * k + 4) * x ^ singleCodeDeg k :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hx1 (clockedPair_deg_le k).1)

private theorem clockedPair_wipe_bound (fc qlen K k : Nat) :
    2 * (fc + (qlen + 2)) + 3 * (K * (qlen + 1) ^ k + 2) + 1 ≤
      20 * (K + 5) * (fc + qlen + 1) ^ singleCodeDeg k := by
  set x := fc + qlen + 1
  have hx1 : 1 ≤ x := Nat.succ_pos _
  have hqx : qlen + 1 ≤ x := by clear * -; dsimp [x]; omega
  have hqk : (qlen + 1) ^ k ≤ x ^ (k + 1) :=
    Nat.le_trans (Nat.pow_le_pow_left hqx k) (Nat.pow_le_pow_right hx1 (Nat.le_succ k))
  have hs1 : K * (qlen + 1) ^ k ≤ K * x ^ (k + 1) := Nat.mul_le_mul_left K hqk
  have hxk_p : x ≤ x ^ (k + 1) := le_pow_of_pos hx1 (Nat.succ_pos k)
  have hfq1 : fc + qlen ≤ x ^ (k + 1) := Nat.le_trans (by clear * -; dsimp [x]; omega) hxk_p
  have h1_P : 1 ≤ x ^ (k + 1) := Nat.one_le_pow _ x hx1
  set P := x ^ (k + 1)
  have h3K : 3 * (K * (qlen + 1) ^ k) ≤ 3 * (K * P) := Nat.mul_le_mul_left 3 hs1
  have h17K : 0 ≤ 17 * (K * P) := Nat.zero_le _
  have hm : 20 * (K + 5) * P = 3 * (K * P) + 17 * (K * P) + 100 * P := by
    have h20 : 20 * (K + 5) = 3 * K + 17 * K + 100 := by clear * -; omega
    rw [h20, Nat.add_mul, Nat.add_mul, Nat.mul_assoc 3 K P, Nat.mul_assoc 17 K P]
  have hstep1 : 2 * (fc + (qlen + 2)) + 3 * (K * (qlen + 1) ^ k + 2) + 1 ≤ 20 * (K + 5) * P := by
    clear * - hfq1 h1_P h3K h17K hm; omega
  exact Nat.le_trans hstep1
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hx1 (clockedPair_deg_le k).2))

private theorem clockedPair_sum_bound {t1 t2 t3 tw c1 c2 c3 c4 D : Nat}
    (ht2 : t2 ≤ c1 * D) (ht3 : t3 ≤ c2 * D) (ht1 : t1 ≤ c3 * D) (htw : tw ≤ c4 * D) :
    t1 + t2 + t3 + tw ≤ (c1 + c2 + c3 + c4) * D := by
  have h1 := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ht2 ht3) ht1) htw
  have h2 : t1 + t2 + t3 + tw ≤ t2 + t3 + t1 + tw := by clear * -; omega
  rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]
  exact Nat.le_trans h2 h1

/-- Specification of `evalClockedPairBlock idx w`: on `pre ++ [q]` with
`pre.length = idx`, preserves `pre ++ [q]` and exits
`optBoolExit (CodedClockedFamily.run w q)` (`0` for `none`, `1` for `some false`,
`2` for `some true`) in polynomial steps in `fieldsCost pre + |q|`. -/
theorem evalClockedPairBlock_exec (idx w : Nat) {p : Program} {base : Nat} {exits : Fin 3 → Nat}
    (h : Installed (evalClockedPairBlock idx w) p base exits)
    (pre : List Word) (hpre : pre.length = idx) (q : Word) (M : Nat) :
    ∃ t M', t ≤ clockedPairConst w * (fieldsCost pre + q.length + 1) ^ clockedPairDeg w ∧
      Executes (step p) (base, [], none, encodeFields (pre ++ [q]) ++ blanks M) t
        (exits (optBoolExit (CodedClockedFamily.run w q)), [], none,
          encodeFields (pre ++ [q]) ++ blanks M') := by
  set cw := CodedClockedFamily.enumerate w
  set e := cw.1; set c := cw.2.1; set k := cw.2.2
  set eInv := invertedProgCode w
  set K := c + max e eInv + 2
  set fc := fieldsCost pre
  set x := fc + q.length + 1
  set s := K * (q.length + 1) ^ k
  set t0 := c * (q.length + 1) ^ k
  set uS := List.replicate s true
  have hqk1 : 1 ≤ (q.length + 1) ^ k := Nat.one_le_pow k (q.length + 1) (Nat.succ_pos _)
  have he_le_s : e ≤ s := by
    calc e ≤ K := by clear * -; dsimp [K]; omega
      _ ≤ K * (q.length + 1) ^ k := Nat.le_mul_of_pos_right _ hqk1
  have heI_le_s : eInv ≤ s := by
    calc eInv ≤ K := by clear * -; dsimp [K]; omega
      _ ≤ K * (q.length + 1) ^ k := Nat.le_mul_of_pos_right _ hqk1
  have ht0_le_s : t0 + 0 ≤ s := Nat.mul_le_mul_right _ (by clear * -; dsimp [K]; omega)
  have ht1_le_s : t0 + 1 ≤ s := by
    have : t0 + 1 ≤ c * (q.length + 1) ^ k + (q.length + 1) ^ k := Nat.add_le_add_left hqk1 _
    calc t0 + 1 ≤ (c + 1) * (q.length + 1) ^ k := by rw [Nat.succ_mul]; exact this
      _ ≤ K * (q.length + 1) ^ k := Nat.mul_le_mul_right _ (by clear * -; dsimp [K]; omega)
  unfold evalClockedPairBlock at h
  dsimp only at h
  change Installed ((pushPolyUnaryBlock K k idx 0).seq _) p base exits at h
  have i1 := sl h
  have h2 := h.seq_right
  obtain ⟨iEv1, hBr0, iW2⟩ := s2p h2
  obtain ⟨iEv2, iW0, iW1⟩ := s2p hBr0
  obtain ⟨t1, M1, ht1, e1⟩ := pushPolyUnaryBlock_exec K k pre [] q hpre rfl i1 M
  dsimp only [k, cw] at e1
  simp only [List.append_assoc, List.cons_append, List.nil_append] at e1
  obtain ⟨t2, M2, ht2, e2⟩ := evalSingleCodeBlock_exec iEv1 pre hpre q M1 he_le_s ht0_le_s
  rw [exits1_app, entry_of_pos (by
    simp only [Block.seq2_len]
    exact Nat.add_pos_left (Nat.add_pos_left (evalSingleCodeBlock_len_pos idx _ _ _ 0) _) _)] at e1
  have hrun_eq : CodedClockedFamily.run w q = BinaryMachine.evalCode e q t0 := by
    dsimp only [CodedClockedFamily.run, ClockedDiagonal.withClocks,
      ClockedDiagonal.suppliedClock, e, c, k, t0, cw]
  have ht1_b : t1 ≤ pushPolyUnaryCost K k * 14 ^ (2 * k + 4) * x ^ clockedPairDeg w := by
    simp only [fc_app, fieldsCost, Nat.add_zero] at ht1
    dsimp only [clockedPairDeg, x, k, cw]
    exact clockedPair_t1_bound ht1
  have hwipe_b : 2 * fieldsCost (pre ++ [q]) + 3 * fieldsCost [uS] + 1 ≤
      20 * (K + 5) * x ^ clockedPairDeg w := by
    simp only [fc_app, fieldsCost, List.length_replicate, uS, Nat.add_zero]
    dsimp only [clockedPairDeg, x, k, cw]
    exact clockedPair_wipe_bound fc q.length K k
  rw [hrun_eq]
  cases hres : BinaryMachine.evalCode e q t0 with
  | some b =>
      cases b with
      | true =>
          have hres' :
              BinaryMachine.evalCode (CodedClockedFamily.enumerate w).1 q
                ((CodedClockedFamily.enumerate w).2.1 *
                  (q.length + 1) ^ (CodedClockedFamily.enumerate w).2.2 + 0) = some true := by
            simpa only [e, c, k, t0, cw, Nat.add_zero] using hres
          simp only [hres, hres', decide_true, ↓reduceIte, exits2_one, optBoolExit] at e2 ⊢
          have hpos2 :
              0 < ((wipeFieldsIrred (idx + 1) 1).retarget (fun _ : Fin 1 => (2 : Fin 3))).len := by
            simp only [Block.retarget_len, wipeFieldsIrred_len_pos]
          rw [entry_of_pos hpos2] at e2
          obtain ⟨tw, Mw, htw, ew⟩ :=
            wipeFieldsIrred_exec (pre ++ [q]) [uS] (by simp [hpre]) rfl iW2.retarget [] M2
          simp only [List.append_assoc, List.cons_append, List.nil_append] at ew
          refine ⟨t1 + t2 + tw, Mw, ?_, execComp (execComp e1 e2) ew⟩
          have hsum := clockedPair_sum_bound ht2
            (Nat.zero_le (evalSingleCodeConst eInv c k 1 K * x ^ clockedPairDeg w))
            ht1_b (le_trans htw hwipe_b)
          exact Nat.le_trans (by clear * -; omega) hsum
      | false =>
          have hres' :
              BinaryMachine.evalCode (CodedClockedFamily.enumerate w).1 q
                ((CodedClockedFamily.enumerate w).2.1 *
                  (q.length + 1) ^ (CodedClockedFamily.enumerate w).2.2 + 0) = some false := by
            simpa only [e, c, k, t0, cw, Nat.add_zero] using hres
          have hinv : BinaryMachine.evalCode eInv q (t0 + 1) = some true :=
            (invertCode_eval_iff w q t0).mpr hres
          dsimp only [eInv, c, k, t0, cw] at hinv
          simp only [hres, hres', decide_false, Bool.false_eq_true, ↓reduceIte, exits2_zero,
            optBoolExit] at e2 ⊢
          rw [entry_of_pos (by
            simp only [Block.seq2_len]
            exact Nat.add_pos_left (Nat.add_pos_left (evalSingleCodeBlock_len_pos idx _ _ _ 1) _) _)]
            at e2
          obtain ⟨t3, M3, ht3, e3⟩ := evalSingleCodeBlock_exec iEv2 pre hpre q M2 heI_le_s ht1_le_s
          dsimp only [eInv, c, k, t0, cw] at e3
          simp only [hinv, decide_true, ↓reduceIte, exits2_one] at e3
          have hpos1 :
              0 < ((wipeFieldsIrred (idx + 1) 1).retarget (fun _ : Fin 1 => (1 : Fin 3))).len := by
            simp only [Block.retarget_len, wipeFieldsIrred_len_pos]
          rw [entry_of_pos hpos1] at e3
          obtain ⟨tw, Mw, htw, ew⟩ :=
            wipeFieldsIrred_exec (pre ++ [q]) [uS] (by simp [hpre]) rfl iW1.retarget [] M3
          simp only [List.append_assoc, List.cons_append, List.nil_append] at ew
          refine ⟨t1 + t2 + t3 + tw, Mw, ?_, execComp (execComp (execComp e1 e2) e3) ew⟩
          exact clockedPair_sum_bound ht2 ht3 ht1_b (le_trans htw hwipe_b)
  | none =>
      have hres' :
          BinaryMachine.evalCode (CodedClockedFamily.enumerate w).1 q
            ((CodedClockedFamily.enumerate w).2.1 *
              (q.length + 1) ^ (CodedClockedFamily.enumerate w).2.2 + 0) = none := by
        simpa only [e, c, k, t0, cw, Nat.add_zero] using hres
      have hinv : BinaryMachine.evalCode eInv q (t0 + 1) ≠ some true := by
        intro htr
        have := (invertCode_eval_iff w q t0).mp htr
        rw [hres] at this
        cases this
      have hdec : decide (BinaryMachine.evalCode eInv q (t0 + 1) = some true) = false :=
        decide_eq_false hinv
      dsimp only [eInv, c, k, t0, cw] at hdec
      simp only [hres, hres', decide_false, Bool.false_eq_true, ↓reduceIte, exits2_zero,
        optBoolExit] at e2 ⊢
      rw [entry_of_pos (by
        simp only [Block.seq2_len]
        exact Nat.add_pos_left (Nat.add_pos_left (evalSingleCodeBlock_len_pos idx _ _ _ 1) _) _)]
        at e2
      obtain ⟨t3, M3, ht3, e3⟩ := evalSingleCodeBlock_exec iEv2 pre hpre q M2 heI_le_s ht1_le_s
      dsimp only [eInv, c, k, t0, cw] at e3
      simp only [hdec, Bool.false_eq_true, ↓reduceIte, exits2_zero] at e3
      have hpos0 :
          0 < ((wipeFieldsIrred (idx + 1) 1).retarget (fun _ : Fin 1 => (0 : Fin 3))).len := by
        simp only [Block.retarget_len, wipeFieldsIrred_len_pos]
      rw [entry_of_pos hpos0] at e3
      obtain ⟨tw, Mw, htw, ew⟩ :=
        wipeFieldsIrred_exec (pre ++ [q]) [uS] (by simp [hpre]) rfl iW0.retarget [] M3
      simp only [List.append_assoc, List.cons_append, List.nil_append] at ew
      refine ⟨t1 + t2 + t3 + tw, Mw, ?_, execComp (execComp (execComp e1 e2) e3) ew⟩
      exact clockedPair_sum_bound ht2 ht3 ht1_b (le_trans htw hwipe_b)

attribute [irreducible] evalClockedPairBlock

/-- Evaluate `evalFormulaNat xs 0` on `encodeFields [xs] ++ blanks M`, preserving `[xs]`
and exiting `optBoolExit (evalFormulaNat xs 0)` (`0` none, `1` false, `2` true). -/
def evalZeroOptBlock : Block 3 :=
  headerBlock.seq2
    ((wipeFieldsIrred 1 1).retarget (fun _ => 0))
    ((pushFieldIrred 2).seq <|
      (mapScanIrred 1 0 (fun _ => [false])).seq <|
        seq3 (verifyFormulaBlock 1)
          ((wipeFieldsIrred 1 2).retarget (fun _ => 0))
          ((wipeFieldsIrred 1 2).retarget (fun _ => 1))
          ((wipeFieldsIrred 1 2).retarget (fun _ => 2)))

/-- Program length positivity for `evalZeroOptBlock`. -/
@[simp] theorem evalZeroOptBlock_len_pos : 0 < evalZeroOptBlock.len := by
  unfold evalZeroOptBlock
  simp only [Block.seq2_len]
  exact Nat.add_pos_left (Nat.add_pos_left headerBlock_len_pos _) _

/-- Specification of `evalZeroOptBlock`: on `[xs]`, preserves `[xs]` and exits
`optBoolExit (evalFormulaNat xs 0)` in `O((|xs| + 1)^3)` steps. -/
theorem evalZeroOptBlock_exec {p : Program} {base : Nat} {exits : Fin 3 → Nat}
    (h : Installed evalZeroOptBlock p base exits) (xs : Word) (M : Nat) :
    ∃ t M', t ≤ 1000000 * (xs.length + 1) ^ 3 ∧
      Executes (step p) (base, [], none, encodeFields [xs] ++ blanks M) t
        (exits (optBoolExit (evalFormulaNat xs 0)), [], none,
          encodeFields [xs] ++ blanks M') := by
  unfold evalZeroOptBlock at h
  obtain ⟨iHd, iW0, hR⟩ := s2p h
  have hspec := headerBlock_exec iHd xs M
  rcases hp : parseUnary xs with _ | ⟨n, body⟩
  · simp only [hp] at hspec
    obtain ⟨hnone, tf, M1, htf, ef⟩ := hspec
    have hev : evalFormulaNat xs 0 = none := by rw [evalFormulaNat_eq, hnone]
    rw [hev, optBoolExit]
    have hpos0 : 0 < ((wipeFieldsIrred 1 1).retarget (fun _ : Fin 1 => (0 : Fin 3))).len := by
      simp only [Block.retarget_len, wipeFieldsIrred_len_pos]
    rw [exits2_zero, entry_of_pos hpos0] at ef
    obtain ⟨tw, M2, htw, ew⟩ :=
      wipeFieldsIrred_exec [xs] [(List.foldl (streamFoldStep headerStep) (0, []) xs).2]
        rfl rfl iW0.retarget [] M1
    have hfold_len : (List.foldl (streamFoldStep headerStep) (0, []) xs).2.length ≤ xs.length := by
      have : ∀ (st : Fin 2 × Word) (l : Word),
          (l.foldl (streamFoldStep headerStep) st).2.length ≤ st.2.length + l.length := by
        intro st l
        induction l generalizing st with
        | nil => simp
        | cons b bs ih =>
            refine Nat.le_trans (ih _) ?_
            dsimp [streamFoldStep, headerStep]
            rcases st.1 with ⟨⟨_ | _⟩, _⟩ <;> cases b <;> (simp; try (clear * -; omega))
      simpa using this (0, []) xs
    have ht_b : tf + tw ≤ 1000000 * (xs.length + 1) ^ 3 := by
      simp only [fieldsCost] at htw
      have hcub : (xs.length + 1) ^ 2 ≤ (xs.length + 1) ^ 3 :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)
      have hlin : xs.length + 1 ≤ (xs.length + 1) ^ 3 :=
        le_pow_of_pos (Nat.succ_pos _) (by decide)
      clear * - htf htw hfold_len hcub hlin; omega
    exact ⟨tf + tw, M2, ht_b, execComp ef ew⟩
  · simp only [hp] at hspec
    obtain ⟨hxs_eq, tf, M1, htf, ef⟩ := hspec
    have hn_le : n ≤ xs.length := by
      have := congrArg List.length hxs_eq
      simp only [List.length_append, List.length_replicate, List.length_cons] at this
      omega
    set uT := List.replicate n true
    set uF := List.replicate n false
    have iP := sl hR
    have iM := sl hR.seq_right
    have hVf := hR.seq_right.seq_right
    obtain ⟨iVf, iW0', iW1', iW2'⟩ := seq3_parts hVf
      (Or.inl (Nat.succ_pos 2)) (Or.inl (Nat.succ_pos 2)) (Or.inl (Nat.succ_pos 2))
    obtain ⟨t2, M2, ht2, e2⟩ := pushFieldIrred_exec [xs, uT] rfl iP [] M1
    obtain ⟨t3, M3, ht3, e3⟩ :=
      mapScanIrred_exec [xs] [] (fun _ => [false]) uT [] rfl rfl iM [] M2
    have hflat_uT : [] ++ List.flatMap (fun _ => [false]) uT = uF := by
      simp only [List.nil_append, uT, uF]
      clear * -
      induction n with
      | zero => rfl
      | succ m ih =>
          simpa [List.replicate_succ, List.flatMap_cons] using congrArg (fun l => false :: l) ih
    rw [hflat_uT] at e3
    have hval0 : PNP.BinaryCounter.value uF = 0 := by
      simp only [uF]
      clear * -
      induction n with
      | zero => rfl
      | succ m ih => simp [List.replicate_succ, PNP.BinaryCounter.value, ih]
    have hvf_ex := verifyFormulaBlock_exec [uT] (by simpa using iVf) body uF [] M3
    have hlen_uF : uF.length = n := List.length_replicate
    dsimp only at hvf_ex
    rw [hlen_uF, ← hxs_eq, hval0] at hvf_ex
    obtain ⟨t4, M4, ht4, e4⟩ := hvf_ex
    rw [exits2_one, entry_seq, entry_of_pos (pushFieldIrred_len_pos 2)] at ef
    rw [exits1_app, entry_seq, entry_of_pos (mapScanIrred_len_pos 1 0 _)] at e2
    rw [exits1_app, entry_of_pos (by
      rw [seq3_len]
      exact Nat.add_pos_left (Nat.add_pos_left (Nat.add_pos_right _
        (by simp [wipeFieldsIrred_len_pos])) _) _)] at e3
    set S := xs.length + fieldsCost [uT] + n + 10
    have hS_le : S ≤ 12 * (xs.length + 1) := by
      simp only [S, fieldsCost, uT, List.length_replicate]; clear * - hn_le; omega
    have hcub : (xs.length + 1) ^ 2 ≤ (xs.length + 1) ^ 3 :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)
    have hlin : xs.length + 1 ≤ (xs.length + 1) ^ 3 :=
      le_pow_of_pos (Nat.succ_pos _) (by decide)
    have hS3 : S ^ 3 ≤ 1728 * (xs.length + 1) ^ 3 := by
      calc S ^ 3 ≤ (12 * (xs.length + 1)) ^ 3 := Nat.pow_le_pow_left hS_le 3
        _ = 1728 * (xs.length + 1) ^ 3 := by ring
    have hpre_b : tf + t2 + t3 + t4 + (2 * fieldsCost [xs] + 3 * fieldsCost [uT, uF] + 1) ≤
        1000000 * (xs.length + 1) ^ 3 := by
      simp only [fieldsCost, uT, uF, List.length_replicate, List.length_singleton, max_self,
        List.length_nil, Nat.add_zero, Nat.zero_add, Nat.reduceAdd] at ht2 ht3 ht4 ⊢
      have ht3_b : t3 ≤ 30 * (xs.length + 1) ^ 2 := by
        simp only [Nat.mul_zero, Nat.add_zero] at ht3
        have h1 : 2 * n + 2 * (n * 2) + 3 * 2 + 16 ≤ 22 * (xs.length + 1) := by
          clear * - hn_le; omega
        have h2 : (n + 1) * (2 * n + 2 * (n * 2) + 3 * 2 + 16) ≤
            (xs.length + 1) * (22 * (xs.length + 1)) :=
          Nat.mul_le_mul (by clear * - hn_le; omega) h1
        have h3 : (xs.length + 1) * (22 * (xs.length + 1)) = 22 * (xs.length + 1) ^ 2 := by ring
        have hxs2 : xs.length + 1 ≤ (xs.length + 1) ^ 2 :=
          le_pow_of_pos (Nat.succ_pos _) (by decide)
        have h1xs : 1 ≤ (xs.length + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
        clear * - ht3 h2 h3 hxs2 h1xs; omega
      have ht4_b : t4 ≤ 500 * (1728 * (xs.length + 1) ^ 3) := by
        clear * - ht4 hS3
        exact Nat.le_trans ht4 (Nat.mul_le_mul_left 500 hS3)
      clear * - htf ht2 ht3_b ht4_b hn_le hcub hlin; omega
    rw [evalFormulaNat_eq]
    cases hdec : decodeFormula xs with
    | none =>
        simp only [hdec, optBoolExit] at e4 ⊢
        have hpos0 : 0 < ((wipeFieldsIrred 1 2).retarget (fun _ : Fin 1 => (0 : Fin 3))).len := by
          simp only [Block.retarget_len, wipeFieldsIrred_len_pos]
        rw [exits3_zero, entry_of_pos hpos0] at e4
        obtain ⟨t5, M5, ht5, e5⟩ := wipeFieldsIrred_exec [xs] [uT, uF] rfl rfl iW0'.retarget [] M4
        exact ⟨_, M5, by clear * - hpre_b ht5; omega,
          execComp (execComp (execComp (execComp ef e2) e3) e4) e5⟩
    | some pf =>
        rcases pf with ⟨nv, f⟩
        simp only [hdec] at e4 ⊢
        cases hfv : f.eval (fun i : Fin nv => Nat.testBit 0 ↑i) with
        | false =>
            simp only [hfv, optBoolExit] at e4 ⊢
            have hpos1 : 0 < ((wipeFieldsIrred 1 2).retarget (fun _ : Fin 1 => (1 : Fin 3))).len := by
              simp only [Block.retarget_len, wipeFieldsIrred_len_pos]
            rw [exits3_one, entry_of_pos hpos1] at e4
            obtain ⟨t5, M5, ht5, e5⟩ :=
              wipeFieldsIrred_exec [xs] [uT, uF] rfl rfl iW1'.retarget [] M4
            exact ⟨_, M5, by clear * - hpre_b ht5; omega,
              execComp (execComp (execComp (execComp ef e2) e3) e4) e5⟩
        | true =>
            simp only [hfv, optBoolExit] at e4 ⊢
            have hpos2 : 0 < ((wipeFieldsIrred 1 2).retarget (fun _ : Fin 1 => (2 : Fin 3))).len := by
              simp only [Block.retarget_len, wipeFieldsIrred_len_pos]
            rw [exits3_two, entry_of_pos hpos2] at e4
            obtain ⟨t5, M5, ht5, e5⟩ :=
              wipeFieldsIrred_exec [xs] [uT, uF] rfl rfl iW2'.retarget [] M4
            exact ⟨_, M5, by clear * - hpre_b ht5; omega,
              execComp (execComp (execComp (execComp ef e2) e3) e4) e5⟩

attribute [irreducible] evalZeroOptBlock

/-! ## Section 2: Clocked `BinaryMachine` Local-Defect Recognizer

Compiles `UniformSATRefuter.hasLocalDefect w` for each fixed clocked candidate
solver `w : Nat` into an explicit polynomial-time `BinaryMachine.Program`
`defectRecognizerProg w`, proving that it halts within
`defectRecognizerConst w * (|xs| + 1) ^ clockedPairDeg w + |xs| + 4` steps
returning `some (hasLocalDefect w xs)`. -/

private theorem restrictStep_length_le (b : Bool) (ph : Nat) (bit : Bool) :
    (SATUniversalSearch.restrictStep b ph bit).2.length ≤ 4 := by
  rcases ph with _ | _ | _ | _ | _ | _ | _ <;> cases bit <;> try cases b <;>
    simp [SATUniversalSearch.restrictStep]

private theorem foldl_restrictFoldStep_length_le (b : Bool) (st : Nat × Word) (w : Word) :
    (w.foldl (SATUniversalSearch.restrictFoldStep b) st).2.length ≤
      st.2.length + 4 * w.length := by
  induction w generalizing st with
  | nil => simp
  | cons bit bs ih =>
      refine Nat.le_trans (ih _) ?_
      have hs := restrictStep_length_le b st.1 bit
      simp only [SATUniversalSearch.restrictFoldStep, List.length_append, List.length_cons]
      clear * - hs; omega

private theorem restrictBody_length_le (b : Bool) (body : Word) :
    (SATUniversalSearch.restrictBody b body).2.length ≤ 4 * body.length := by
  have h := foldl_restrictFoldStep_length_le b (0, []) body
  simpa [SATUniversalSearch.restrictBody] using h

private theorem restrictHeader_length_le (b : Bool) (w : Word) :
    (SATUniversalSearch.restrictHeader b w).length ≤ 4 * w.length := by
  induction w with
  | nil => simp [SATUniversalSearch.restrictHeader]
  | cons bit rest ih =>
      cases bit with
      | false =>
          have hb := restrictBody_length_le b rest
          simp only [SATUniversalSearch.restrictHeader, List.length_cons]
          clear * - hb; omega
      | true =>
          simp only [SATUniversalSearch.restrictHeader, List.length_cons]
          omega

/-- Bit-level 1-variable restriction `SATUniversalSearch.restrictWord b xs`
expands input length by at most a factor of `4` on every word `xs`. -/
theorem searchRestrictWord_length_le (b : Bool) (xs : Word) :
    (SATUniversalSearch.restrictWord b xs).length ≤ 4 * xs.length := by
  cases xs with
  | nil => simp [SATUniversalSearch.restrictWord]
  | cons bit rest =>
      cases bit with
      | false =>
          have hb := restrictBody_length_le b rest
          simp only [SATUniversalSearch.restrictWord, List.length_cons]
          omega
      | true =>
          have hh := restrictHeader_length_le b rest
          simp only [SATUniversalSearch.restrictWord, List.length_cons]
          omega

/-- On any well-formed formula word with at least one variable (`evalFormulaNat xs 0 = some b0`
and `xs.head? = some true`), `UniformSATRefuter.restrictWord` and
`SATUniversalSearch.restrictWord` compute the exact same restricted formula word. -/
theorem refuterRestrict_eq_searchRestrict {xs : Word} {b0 : Bool}
    (hev : evalFormulaNat xs 0 = some b0) (hhd : xs.head? = some true) (b : Bool) :
    UniformSATRefuter.restrictWord xs b = SATUniversalSearch.restrictWord b xs := by
  rw [evalFormulaNat_eq] at hev
  rcases hdec : decodeFormula xs with _ | ⟨n, f⟩
  · simp [hdec] at hev
  · obtain rfl := decodeFormula_sound hdec
    cases n with
    | zero => simp [encodeFormula, unary] at hhd
    | succ m =>
        rw [UniformSATRefuter.restrictWord_encodeFormula f b,
          SATUniversalSearch.restrictWord_encodeFormula f b]

/-- Compile a 2-exit `Block 2` Boolean recognizer operating on `[xs]` into a
standalone `BinaryMachine.Program` halting with `some false` on exit `0` and
`some true` on exit `1`. -/
def boolProgOfBlock (B : Block 2) : Program :=
  (enterFieldBlock.seq (B.seq2 (Block.haltBool false) (Block.haltBool true))).toProgram

/-- If `B : Block 2` decides Boolean predicate `pred` on `[xs]` within `bound xs.length`
steps while preserving `[xs]`, then `boolProgOfBlock B` evaluates to `some (pred xs)`
within `bound xs.length + 2` steps. -/
theorem boolProgOfBlock_eval {B : Block 2} (hB_pos : 0 < B.len)
    (pred : Word → Bool) (bound : Nat → Nat)
    (hrun : ∀ {p base exits} (M : Nat), Installed B p base exits →
      ∀ xs : Word, ∃ t M', t ≤ bound xs.length ∧
        Executes (step p) (base, [], none, encodeFields [xs] ++ blanks M) t
          (exits (if pred xs then 1 else 0), [], none, encodeFields [xs] ++ blanks M'))
    (xs : Word) (T : Nat) (hT : bound xs.length + 2 ≤ T) :
    BinaryMachine.evaluate (boolProgOfBlock B) xs T = some (pred xs) := by
  set p := boolProgOfBlock B
  have hinst : Installed
      (enterFieldBlock.seq (B.seq2 (Block.haltBool false) (Block.haltBool true))) p 0 Fin.elim0 :=
    Installed.toProgram _
  have hR_pos : 0 < (B.seq2 (Block.haltBool false) (Block.haltBool true)).len := by
    rw [Block.seq2_len]
    exact Nat.add_pos_left (Nat.add_pos_left hB_pos _) _
  have iEnt := hinst.seq_left (Or.inr hR_pos)
  have hRest := hinst.seq_right
  simp only [Nat.zero_add, enterFieldBlock_len] at hRest
  obtain ⟨iB, iHf, iHt⟩ := hRest.seq2_parts
    (Or.inr (by decide : 0 < (Block.haltBool false).len))
    (Or.inr (by decide : 0 < (Block.haltBool true).len))
  have s0 := enterFieldBlock_exec iEnt xs
  rw [exits1_app, entry_of_pos hR_pos] at s0
  simp only [Nat.zero_add, enterFieldBlock_len] at s0
  obtain ⟨tB, M', htB, hexB⟩ := hrun 0 iB xs
  have hpad : toConfig (1, [], none, encodeFields [xs] ++ blanks 0) =
      toConfig (1, [], none, xs.map some) := by
    simpa [encodeFields, blanks] using
      PNP.BinaryTapeCongruence.padding 1 [] (xs.map some) none 0 1
  obtain ⟨c1, hex1, hcfg1⟩ := PNP.BinaryTapeCongruence.executes p hexB hpad
  have he1 := execComp s0 hex1
  cases hp : pred xs with
  | false =>
      simp only [hp, Bool.false_eq_true, ↓reduceIte, exits2_zero] at hcfg1
      rw [entry_of_pos (by decide : 0 < (Block.haltBool false).len)] at hcfg1
      obtain ⟨eh, ho⟩ := Block.haltBool_exec false iHf ([], none, encodeFields [xs] ++ blanks M')
      obtain ⟨c2, he2, hcfg2⟩ := PNP.BinaryTapeCongruence.executes p eh hcfg1
      have ho2 : haltOutput p c2 = some false := (PNP.BinaryTapeCongruence.observation p hcfg2).symm.trans ho
      exact evaluate_of_executes_halt (by clear * - htB hT; omega) (execComp he1 he2) ho2
  | true =>
      simp only [hp, ↓reduceIte, exits2_one] at hcfg1
      rw [entry_of_pos (by decide : 0 < (Block.haltBool true).len)] at hcfg1
      obtain ⟨eh, ho⟩ := Block.haltBool_exec true iHt ([], none, encodeFields [xs] ++ blanks M')
      obtain ⟨c2, he2, hcfg2⟩ := PNP.BinaryTapeCongruence.executes p eh hcfg1
      have ho2 : haltOutput p c2 = some true := (PNP.BinaryTapeCongruence.observation p hcfg2).symm.trans ho
      exact evaluate_of_executes_halt (by clear * - htB hT; omega) (execComp he1 he2) ho2

/-- Map `Fin 3 → Fin 2` by explicit outcomes for `0`, `1`, and `2`. -/
def fin3To2 (a b c : Fin 2) : Fin 3 → Fin 2
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨_ + 2, _⟩ => c

/-- Projection lemma for `fin3To2` at index `0`. -/
@[simp] theorem fin3To2_0 (a b c : Fin 2) : fin3To2 a b c 0 = a := rfl

/-- Projection lemma for `fin3To2` at index `1`. -/
@[simp] theorem fin3To2_1 (a b c : Fin 2) : fin3To2 a b c 1 = b := rfl

/-- Projection lemma for `fin3To2` at index `2`. -/
@[simp] theorem fin3To2_2 (a b c : Fin 2) : fin3To2 a b c 2 = c := rfl

/-- Evaluate `CodedClockedFamily.run w (SATUniversalSearch.restrictWord b xs)` on `[xs]`,
preserving `[xs]` and exiting `optBoolExit` (`0` none, `1` false, `2` true). -/
def evalRestrictedPairBlock (w : Nat) (b : Bool) : Block 3 :=
  (pushFieldIrred 1).seq <|
    (mapScanIrred 0 0 (fun bit => [bit])).seq <|
      (acrossFields1 1 (SATUniversalSearch.restrictQueryBlock b)).seq <|
        seq3 (evalClockedPairBlock 1 w)
          ((wipeFieldsIrred 1 1).retarget (fun _ => 0))
          ((wipeFieldsIrred 1 1).retarget (fun _ => 1))
          ((wipeFieldsIrred 1 1).retarget (fun _ => 2))

/-- Program length positivity for `evalRestrictedPairBlock`. -/
@[simp] theorem evalRestrictedPairBlock_len_pos (w : Nat) (b : Bool) :
    0 < (evalRestrictedPairBlock w b).len := by
  unfold evalRestrictedPairBlock
  simp only [Block.seq_len]
  exact Nat.add_pos_left (pushFieldIrred_len_pos 1) _

/-- Polynomial step constant for `evalRestrictedPairBlock w b`. -/
def restrictPairConst (w : Nat) : Nat :=
  clockedPairConst w * 5 ^ clockedPairDeg w + 2500

private theorem restrictPair_arith (t1 t2 t3 t4 t5 xlen qlen C D : Nat)
    (hD : 3 ≤ D) (hq : qlen ≤ 4 * xlen)
    (ht1 : t1 ≤ 2 * (xlen + 2) + 2)
    (ht2 : t2 ≤ 2 * 0 + (xlen + 1) * (2 * xlen + 2 * 0 + 2 * (0 + xlen * 2) + 3 * 2 + 16))
    (ht3 : t3 ≤ 2 * (xlen + 2) + 80 * (xlen + 5) ^ 2)
    (ht4 : t4 ≤ C * (xlen + 2 + qlen + 1) ^ D)
    (ht5 : t5 ≤ 2 * (xlen + 2) + 3 * (qlen + 2) + 1) :
    t1 + t2 + t3 + t4 + t5 ≤ (C * 5 ^ D + 2500) * (xlen + 1) ^ D := by
  set x := xlen + 1
  have hx1 : 1 ≤ x := Nat.succ_pos _
  have h1D : 1 ≤ x ^ D := Nat.one_le_pow D x hx1
  have hxD : x ≤ x ^ D := le_pow_of_pos hx1 (by clear * - hD; omega)
  have hx2D : x ^ 2 ≤ x ^ D := Nat.pow_le_pow_right hx1 (by clear * - hD; omega)
  have ht2_b : t2 ≤ 22 * x ^ D := by
    simp only [Nat.zero_add, Nat.mul_zero] at ht2
    have h1 : 2 * xlen + 2 * (xlen * 2) + 3 * 2 + 16 ≤ 22 * x := by clear * -; dsimp [x]; omega
    have hm := Nat.mul_le_mul_left x h1
    have h2 : x * (22 * x) = 22 * x ^ 2 := by rw [Nat.mul_left_comm, Nat.pow_two]
    have ht2' : t2 ≤ x * (2 * xlen + 2 * (xlen * 2) + 3 * 2 + 16) := by
      clear * - ht2; dsimp [x] at *; omega
    exact Nat.le_trans (Nat.le_trans ht2' hm)
      (h2 ▸ Nat.mul_le_mul_left 22 hx2D)
  have ht3_b : t3 ≤ 2005 * x ^ D := by
    have h5 : xlen + 5 ≤ 5 * x := by clear * -; dsimp [x]; omega
    have hsq : (xlen + 5) ^ 2 ≤ 25 * x ^ 2 := by
      calc (xlen + 5) ^ 2 ≤ (5 * x) ^ 2 := Nat.pow_le_pow_left h5 2
        _ = 25 * x ^ 2 := by rw [Nat.mul_pow]
    have h80 : 80 * (xlen + 5) ^ 2 ≤ 2000 * x ^ D := by
      calc 80 * (xlen + 5) ^ 2 ≤ 80 * (25 * x ^ 2) := Nat.mul_le_mul_left 80 hsq
        _ = 2000 * x ^ 2 := by rw [← Nat.mul_assoc]
        _ ≤ 2000 * x ^ D := Nat.mul_le_mul_left 2000 hx2D
    clear * - ht3 h80 hxD h1D; dsimp [x] at *; omega
  have ht4_b : t4 ≤ C * 5 ^ D * x ^ D := by
    have hq5 : xlen + 2 + qlen + 1 ≤ 5 * x := by clear * - hq; dsimp [x]; omega
    have hpow : (xlen + 2 + qlen + 1) ^ D ≤ 5 ^ D * x ^ D := by
      calc (xlen + 2 + qlen + 1) ^ D ≤ (5 * x) ^ D := Nat.pow_le_pow_left hq5 D
        _ = 5 ^ D * x ^ D := Nat.mul_pow 5 x D
    calc t4 ≤ C * (xlen + 2 + qlen + 1) ^ D := ht4
      _ ≤ C * (5 ^ D * x ^ D) := Nat.mul_le_mul_left C hpow
      _ = C * 5 ^ D * x ^ D := (Nat.mul_assoc C (5 ^ D) (x ^ D)).symm
  have ht15_b : t1 + t5 ≤ 25 * x ^ D := by
    clear * - ht1 ht5 hq hxD h1D; dsimp [x] at *; omega
  have hsum : t1 + t2 + t3 + t4 + t5 ≤ C * 5 ^ D * x ^ D + 2500 * x ^ D := by
    clear * - ht15_b ht2_b ht3_b ht4_b; omega
  rwa [Nat.add_mul]

/-- Specification of `evalRestrictedPairBlock w b`: on `[xs]`, preserves `[xs]`
and exits `optBoolExit (CodedClockedFamily.run w (SATUniversalSearch.restrictWord b xs))`
in `restrictPairConst w * (|xs| + 1) ^ clockedPairDeg w` steps. -/
theorem evalRestrictedPairBlock_exec (w : Nat) (b : Bool) {p : Program} {base : Nat}
    {exits : Fin 3 → Nat} (h : Installed (evalRestrictedPairBlock w b) p base exits)
    (xs : Word) (M : Nat) :
    ∃ t M', t ≤ restrictPairConst w * (xs.length + 1) ^ clockedPairDeg w ∧
      Executes (step p) (base, [], none, encodeFields [xs] ++ blanks M) t
        (exits (optBoolExit (CodedClockedFamily.run w (SATUniversalSearch.restrictWord b xs))),
          [], none, encodeFields [xs] ++ blanks M') := by
  unfold evalRestrictedPairBlock at h
  have i1 := sl h
  have i2 := sl h.seq_right
  have i3 := sl h.seq_right.seq_right
  have h4 := h.seq_right.seq_right.seq_right
  obtain ⟨iEv, iW0, iW1, iW2⟩ := seq3_parts h4
    (Or.inl (Nat.succ_pos 2)) (Or.inl (Nat.succ_pos 2)) (Or.inl (Nat.succ_pos 2))
  obtain ⟨t1, M1, ht1, e1⟩ := pushFieldIrred_exec [xs] rfl i1 [] M
  obtain ⟨t2, M2, ht2, e2⟩ :=
    mapScanIrred_exec [] [] (fun bit => [bit]) xs [] rfl rfl i2 [] M1
  simp only [List.nil_append, flatMap_singleton_id] at e2
  have _ := @acrossFields1_exists
  obtain ⟨t3, R3, ht3, ⟨M3, rfl⟩, e3⟩ := acrossFields1_exists [xs] i3 (L := [])
    (R := encodeFields [xs] ++ blanks M2)
    (P := fun R3 => ∃ M3, R3 = encodeFields [SATUniversalSearch.restrictWord b xs] ++ blanks M3)
    (Bnd := 80 * (xs.length + 5) ^ 2)
    (fun {bR eR} hR => by
      obtain ⟨tr, Mr, htr, hexr⟩ := SATUniversalSearch.restrictQueryBlock_exec b hR xs
        (leftStack [xs] []) M2
      rw [entry_of_pos (SATUniversalSearch.restrictQueryBlock_len_pos b)]
      exact ⟨tr, encodeFields [SATUniversalSearch.restrictWord b xs] ++ blanks Mr,
        htr, ⟨Mr, rfl⟩, hexr⟩)
  set q' := SATUniversalSearch.restrictWord b xs
  simp only [← List.append_assoc, ← encodeFields_append, List.cons_append, List.nil_append] at e3
  obtain ⟨t4, M4, ht4, e4⟩ := evalClockedPairBlock_exec 1 w iEv [xs] rfl q' M3
  simp only [List.cons_append, List.nil_append] at ht4 e4
  rw [exits1_app, entry_seq, entry_of_pos (mapScanIrred_len_pos 0 0 _)] at e1
  rw [exits1_app, entry_seq, entry_of_pos (by rw [acrossFields1_len]; omega)] at e2
  have hpos_af1 : 0 < (acrossFields1 [xs].length (SATUniversalSearch.restrictQueryBlock b)).len := by
    rw [acrossFields1_len, List.length_singleton]; omega
  have hpos_s3 :
      0 < (seq3 (evalClockedPairBlock 1 w)
        ((wipeFieldsIrred 1 1).retarget (fun _ : Fin 1 => (0 : Fin 3)))
        ((wipeFieldsIrred 1 1).retarget (fun _ : Fin 1 => (1 : Fin 3)))
        ((wipeFieldsIrred 1 1).retarget (fun _ : Fin 1 => (2 : Fin 3)))).len := by
    rw [seq3_len]
    exact Nat.add_pos_left (Nat.add_pos_left (Nat.add_pos_left
      (evalClockedPairBlock_len_pos 1 w) _) _) _
  rw [entry_of_pos hpos_af1, exits1_app, entry_of_pos hpos_s3] at e3
  have hdeg3 : 3 ≤ clockedPairDeg w := by
    change 3 ≤ 2 * _ * _ + 12 * _ + 20
    clear * -; omega
  have hq' : q'.length ≤ 4 * xs.length := searchRestrictWord_length_le b xs
  have hsum_b : ∀ t5, t5 ≤ 2 * fieldsCost [xs] + 3 * fieldsCost [q'] + 1 →
      t1 + t2 + t3 + t4 + t5 ≤ restrictPairConst w * (xs.length + 1) ^ clockedPairDeg w := by
    intro t5 ht5
    simp only [fieldsCost, List.length_nil, Nat.add_zero, Nat.reduceAdd, max_self,
      List.length_singleton, Nat.mul_zero] at ht1 ht2 ht3 ht4 ht5
    exact restrictPair_arith t1 t2 t3 t4 t5 xs.length q'.length
      (clockedPairConst w) (clockedPairDeg w) hdeg3 hq'
      (by clear * - ht1; omega) (by clear * - ht2; omega) (by clear * - ht3; omega)
      ht4 (by clear * - ht5; omega)
  rcases hrun : CodedClockedFamily.run w q' with _ | ⟨_ | _⟩
  · simp only [hrun, optBoolExit] at e4 ⊢
    have hpos0 : 0 < ((wipeFieldsIrred 1 1).retarget (fun _ : Fin 1 => (0 : Fin 3))).len := by
      simp only [Block.retarget_len, wipeFieldsIrred_len_pos]
    rw [exits3_zero, entry_of_pos hpos0] at e4
    obtain ⟨t5, M5, ht5, e5⟩ := wipeFieldsIrred_exec [xs] [q'] rfl rfl iW0.retarget [] M4
    exact ⟨_, M5, hsum_b t5 ht5, execComp (execComp (execComp (execComp e1 e2) e3) e4) e5⟩
  · simp only [hrun, optBoolExit] at e4 ⊢
    have hpos1 : 0 < ((wipeFieldsIrred 1 1).retarget (fun _ : Fin 1 => (1 : Fin 3))).len := by
      simp only [Block.retarget_len, wipeFieldsIrred_len_pos]
    rw [exits3_one, entry_of_pos hpos1] at e4
    obtain ⟨t5, M5, ht5, e5⟩ := wipeFieldsIrred_exec [xs] [q'] rfl rfl iW1.retarget [] M4
    exact ⟨_, M5, hsum_b t5 ht5, execComp (execComp (execComp (execComp e1 e2) e3) e4) e5⟩
  · simp only [hrun, optBoolExit] at e4 ⊢
    have hpos2 : 0 < ((wipeFieldsIrred 1 1).retarget (fun _ : Fin 1 => (2 : Fin 3))).len := by
      simp only [Block.retarget_len, wipeFieldsIrred_len_pos]
    rw [exits3_two, entry_of_pos hpos2] at e4
    obtain ⟨t5, M5, ht5, e5⟩ := wipeFieldsIrred_exec [xs] [q'] rfl rfl iW2.retarget [] M4
    exact ⟨_, M5, hsum_b t5 ht5, execComp (execComp (execComp (execComp e1 e2) e3) e4) e5⟩

attribute [irreducible] evalRestrictedPairBlock

/-- Pure Boolean Bellman self-consistency defect predicate for `CodedClockedFamily.run w`
using `SATUniversalSearch.restrictWord`. -/
def bellmanDefect (w : Nat) (xs : Word) : Bool :=
  match CodedClockedFamily.run w xs,
        CodedClockedFamily.run w (SATUniversalSearch.restrictWord false xs),
        CodedClockedFamily.run w (SATUniversalSearch.restrictWord true xs) with
  | some b, some r0, some r1 => b != (r0 || r1)
  | _, _, _ => true

/-- Decide `bellmanDefect w xs` on `[xs]`, preserving `[xs]` and exiting `1` iff
`bellmanDefect w xs = true`. -/
def bellmanDefectBlock (w : Nat) : Block 2 :=
  seq3 (evalClockedPairBlock 0 w)
    ((passJump (0 : Fin 2)).retarget (fun _ => 1))
    (seq3 (evalRestrictedPairBlock w false)
      ((passJump (0 : Fin 2)).retarget (fun _ => 1))
      ((evalRestrictedPairBlock w true).retarget (fin3To2 1 0 1))
      ((passJump (0 : Fin 2)).retarget (fun _ => 1)))
    (seq3 (evalRestrictedPairBlock w false)
      ((passJump (0 : Fin 2)).retarget (fun _ => 1))
      ((evalRestrictedPairBlock w true).retarget (fin3To2 1 1 0))
      ((evalRestrictedPairBlock w true).retarget (fin3To2 1 0 0)))

/-- Program length positivity for `bellmanDefectBlock`. -/
@[simp] theorem bellmanDefectBlock_len_pos (w : Nat) :
    0 < (bellmanDefectBlock w).len := by
  unfold bellmanDefectBlock
  rw [seq3_len]
  exact Nat.add_pos_left (Nat.add_pos_left (Nat.add_pos_left (evalClockedPairBlock_len_pos 0 w) _) _) _

/-- Polynomial step constant for `bellmanDefectBlock w`. -/
def bellmanDefectConst (w : Nat) : Nat :=
  clockedPairConst w + 2 * restrictPairConst w + 2

/-- Specification of `bellmanDefectBlock w`: decides `bellmanDefect w xs` on `[xs]`
within `bellmanDefectConst w * (|xs| + 1) ^ clockedPairDeg w` steps. -/
theorem bellmanDefectBlock_exec (w : Nat) {p : Program} {base : Nat} {exits : Fin 2 → Nat}
    (h : Installed (bellmanDefectBlock w) p base exits) (xs : Word) (M : Nat) :
    ∃ t M', t ≤ bellmanDefectConst w * (xs.length + 1) ^ clockedPairDeg w ∧
      Executes (step p) (base, [], none, encodeFields [xs] ++ blanks M) t
        (exits (if bellmanDefect w xs then 1 else 0), [], none,
          encodeFields [xs] ++ blanks M') := by
  unfold bellmanDefectBlock at h
  obtain ⟨iEv, iJnone, hF, hT⟩ := seq3_parts h
    (Or.inl (Nat.succ_pos 1)) (Or.inl (Nat.succ_pos 1)) (Or.inl (Nat.succ_pos 1))
  obtain ⟨t1, M1, ht1, e1⟩ := evalClockedPairBlock_exec 0 w iEv [] rfl xs M
  simp only [List.nil_append, fieldsCost, Nat.zero_add] at ht1 e1
  set D := (xs.length + 1) ^ clockedPairDeg w
  have hD1 : 1 ≤ D := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hP1 : ∀ (k : Fin 2), 0 < ((passJump (0 : Fin 2)).retarget (fun _ : Fin 2 => k)).len := by
    intro k; simp only [Block.retarget_len, passJump_len_pos]
  have hR1 : ∀ (m : Fin 3 → Fin 2), 0 < ((evalRestrictedPairBlock w true).retarget m).len := by
    intro m; simp only [Block.retarget_len, evalRestrictedPairBlock_len_pos]
  have hS3_pos : ∀ (m1 : Fin 3 → Fin 2) (m2 : Block 2),
      0 < (seq3 (evalRestrictedPairBlock w false)
        ((passJump (0 : Fin 2)).retarget fun _ => 1)
        ((evalRestrictedPairBlock w true).retarget m1)
        m2).len := by
    intro m1 m2
    rw [seq3_len]
    exact Nat.add_pos_left (Nat.add_pos_left (Nat.add_pos_left
      (evalRestrictedPairBlock_len_pos w false) _) _) _
  have hb_sum : ∀ {a b c : Nat},
      a ≤ clockedPairConst w * D → b ≤ restrictPairConst w * D → c ≤ restrictPairConst w * D + 1 →
      a + b + c ≤ bellmanDefectConst w * D := by
    intro a b c ha hb hc
    have hmul : bellmanDefectConst w * D =
        clockedPairConst w * D + 2 * (restrictPairConst w * D) + 2 * D := by
      dsimp [bellmanDefectConst]
      rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc 2 (restrictPairConst w) D]
    clear * - ha hb hc hmul hD1; omega
  rcases hrun : CodedClockedFamily.run w xs with _ | ⟨_ | _⟩
  · have hbd : bellmanDefect w xs = true := by simp [bellmanDefect, hrun]
    simp only [hrun, optBoolExit, hbd, ↓reduceIte, exits3_zero] at e1 ⊢
    rw [entry_of_pos (hP1 1)] at e1
    have e2 := passJump_exec iJnone.retarget ([], none, encodeFields [xs] ++ blanks M1)
    have ht_b : t1 + 1 ≤ bellmanDefectConst w * D :=
      hb_sum ht1 (Nat.zero_le _) (by clear * -; omega)
    exact ⟨t1 + 1, M1, ht_b, execComp e1 e2⟩
  · obtain ⟨iR0, iJf0, iRt0, iJt0⟩ := seq3_parts hF
      (Or.inl (Nat.succ_pos 1)) (Or.inl (Nat.succ_pos 1)) (Or.inl (Nat.succ_pos 1))
    simp only [hrun, optBoolExit, exits3_one] at e1
    rw [entry_of_pos (hS3_pos _ _)] at e1
    obtain ⟨t2, M2, ht2, e2⟩ := evalRestrictedPairBlock_exec w false iR0 xs M1
    rcases hr0 : CodedClockedFamily.run w (SATUniversalSearch.restrictWord false xs) with _ | ⟨_ | _⟩
    · have hbd : bellmanDefect w xs = true := by simp [bellmanDefect, hrun, hr0]
      simp only [hr0, optBoolExit, exits3_zero] at e2
      rw [entry_of_pos (hP1 1)] at e2
      have e3 := passJump_exec iJf0.retarget ([], none, encodeFields [xs] ++ blanks M2)
      simp only [hbd, ↓reduceIte]
      exact ⟨t1 + t2 + 1, M2, hb_sum ht1 ht2 (by clear * -; omega),
        execComp (execComp e1 e2) e3⟩
    · simp only [hr0, optBoolExit, exits3_one] at e2
      rw [entry_of_pos (hR1 _)] at e2
      obtain ⟨t3, M3, ht3, e3⟩ := evalRestrictedPairBlock_exec w true iRt0.retarget xs M2
      rcases hr1 : CodedClockedFamily.run w (SATUniversalSearch.restrictWord true xs) with _ | ⟨_ | _⟩
      · have hbd : bellmanDefect w xs = true := by simp [bellmanDefect, hrun, hr0, hr1]
        simp only [hr1, optBoolExit, fin3To2_0, hbd, ↓reduceIte] at e3 ⊢
        exact ⟨t1 + t2 + t3, M3, hb_sum ht1 ht2 (Nat.le_succ_of_le ht3),
          execComp (execComp e1 e2) e3⟩
      · have hbd : bellmanDefect w xs = false := by simp [bellmanDefect, hrun, hr0, hr1]
        simp only [hr1, optBoolExit, fin3To2_1, hbd, Bool.false_eq_true, ↓reduceIte] at e3 ⊢
        exact ⟨t1 + t2 + t3, M3, hb_sum ht1 ht2 (Nat.le_succ_of_le ht3),
          execComp (execComp e1 e2) e3⟩
      · have hbd : bellmanDefect w xs = true := by simp [bellmanDefect, hrun, hr0, hr1]
        simp only [hr1, optBoolExit, fin3To2_2, hbd, ↓reduceIte] at e3 ⊢
        exact ⟨t1 + t2 + t3, M3, hb_sum ht1 ht2 (Nat.le_succ_of_le ht3),
          execComp (execComp e1 e2) e3⟩
    · have hbd : bellmanDefect w xs = true := by
        unfold bellmanDefect
        rw [hrun, hr0]
        cases CodedClockedFamily.run w (SATUniversalSearch.restrictWord true xs) <;> rfl
      simp only [hr0, optBoolExit, exits3_two] at e2
      rw [entry_of_pos (hP1 1)] at e2
      have e3 := passJump_exec iJt0.retarget ([], none, encodeFields [xs] ++ blanks M2)
      simp only [hbd, ↓reduceIte]
      exact ⟨t1 + t2 + 1, M2, hb_sum ht1 ht2 (Nat.succ_le_of_lt (Nat.pos_of_ne_zero (by omega))),
        execComp (execComp e1 e2) e3⟩
  · obtain ⟨iR0, iJf0, iRt0, iRt1⟩ := seq3_parts hT
      (Or.inl (Nat.succ_pos 1)) (Or.inl (Nat.succ_pos 1)) (Or.inl (Nat.succ_pos 1))
    simp only [hrun, optBoolExit, exits3_two] at e1
    rw [entry_of_pos (hS3_pos _ _)] at e1
    obtain ⟨t2, M2, ht2, e2⟩ := evalRestrictedPairBlock_exec w false iR0 xs M1
    rcases hr0 : CodedClockedFamily.run w (SATUniversalSearch.restrictWord false xs) with _ | ⟨_ | _⟩
    · have hbd : bellmanDefect w xs = true := by simp [bellmanDefect, hrun, hr0]
      simp only [hr0, optBoolExit, exits3_zero] at e2
      rw [entry_of_pos (hP1 1)] at e2
      have e3 := passJump_exec iJf0.retarget ([], none, encodeFields [xs] ++ blanks M2)
      simp only [hbd, ↓reduceIte]
      exact ⟨t1 + t2 + 1, M2, hb_sum ht1 ht2 (Nat.le_add_left 1 _),
        execComp (execComp e1 e2) e3⟩
    · simp only [hr0, optBoolExit, exits3_one] at e2
      rw [entry_of_pos (hR1 _)] at e2
      obtain ⟨t3, M3, ht3, e3⟩ := evalRestrictedPairBlock_exec w true iRt0.retarget xs M2
      rcases hr1 : CodedClockedFamily.run w (SATUniversalSearch.restrictWord true xs) with _ | ⟨_ | _⟩
      · have hbd : bellmanDefect w xs = true := by simp [bellmanDefect, hrun, hr0, hr1]
        simp only [hr1, optBoolExit, fin3To2_0, hbd, ↓reduceIte] at e3 ⊢
        exact ⟨t1 + t2 + t3, M3, hb_sum ht1 ht2 (Nat.le_succ_of_le ht3),
          execComp (execComp e1 e2) e3⟩
      · have hbd : bellmanDefect w xs = true := by simp [bellmanDefect, hrun, hr0, hr1]
        simp only [hr1, optBoolExit, fin3To2_1, hbd, ↓reduceIte] at e3 ⊢
        exact ⟨t1 + t2 + t3, M3, hb_sum ht1 ht2 (Nat.le_succ_of_le ht3),
          execComp (execComp e1 e2) e3⟩
      · have hbd : bellmanDefect w xs = false := by simp [bellmanDefect, hrun, hr0, hr1]
        simp only [hr1, optBoolExit, fin3To2_2, hbd, Bool.false_eq_true, ↓reduceIte] at e3 ⊢
        exact ⟨t1 + t2 + t3, M3, hb_sum ht1 ht2 (Nat.le_succ_of_le ht3),
          execComp (execComp e1 e2) e3⟩
    · simp only [hr0, optBoolExit, exits3_two] at e2
      rw [entry_of_pos (hR1 _)] at e2
      obtain ⟨t3, M3, ht3, e3⟩ := evalRestrictedPairBlock_exec w true iRt1.retarget xs M2
      rcases hr1 : CodedClockedFamily.run w (SATUniversalSearch.restrictWord true xs) with _ | ⟨_ | _⟩
      · have hbd : bellmanDefect w xs = true := by simp [bellmanDefect, hrun, hr0, hr1]
        simp only [hr1, optBoolExit, fin3To2_0, hbd, ↓reduceIte] at e3 ⊢
        exact ⟨t1 + t2 + t3, M3, hb_sum ht1 ht2 (Nat.le_succ_of_le ht3),
          execComp (execComp e1 e2) e3⟩
      · have hbd : bellmanDefect w xs = false := by simp [bellmanDefect, hrun, hr0, hr1]
        simp only [hr1, optBoolExit, fin3To2_1, hbd, Bool.false_eq_true, ↓reduceIte] at e3 ⊢
        exact ⟨t1 + t2 + t3, M3, hb_sum ht1 ht2 (Nat.le_succ_of_le ht3),
          execComp (execComp e1 e2) e3⟩
      · have hbd : bellmanDefect w xs = false := by simp [bellmanDefect, hrun, hr0, hr1]
        simp only [hr1, optBoolExit, fin3To2_2, hbd, Bool.false_eq_true, ↓reduceIte] at e3 ⊢
        exact ⟨t1 + t2 + t3, M3, hb_sum ht1 ht2 (Nat.le_succ_of_le ht3),
          execComp (execComp e1 e2) e3⟩

attribute [irreducible] bellmanDefectBlock

/-- Explicit 2-exit `BinaryMachine` block deciding `UniformSATRefuter.hasLocalDefect w xs`
on `[xs]` while preserving `[xs]` (`1` iff defect holds). -/
def defectRecognizerBlock (w : Nat) : Block 2 :=
  seq3 evalZeroOptBlock
    ((evalClockedPairBlock 0 w).retarget (fin3To2 1 0 1))
    (headIsTrueBlock.seq2
      ((evalClockedPairBlock 0 w).retarget (fin3To2 1 0 1))
      (bellmanDefectBlock w))
    (headIsTrueBlock.seq2
      ((evalClockedPairBlock 0 w).retarget (fin3To2 1 1 0))
      (bellmanDefectBlock w))

/-- Program length positivity for `defectRecognizerBlock`. -/
@[simp] theorem defectRecognizerBlock_len_pos (w : Nat) :
    0 < (defectRecognizerBlock w).len := by
  unfold defectRecognizerBlock
  rw [seq3_len]
  exact Nat.add_pos_left (Nat.add_pos_left (Nat.add_pos_left evalZeroOptBlock_len_pos _) _) _

/-- Polynomial step constant for `defectRecognizerBlock w`. -/
def defectRecognizerConst (w : Nat) : Nat :=
  1000000 + 20 + bellmanDefectConst w

/-- Specification of `defectRecognizerBlock w`: decides `hasLocalDefect w xs` on `[xs]`
within `defectRecognizerConst w * (|xs| + 1) ^ clockedPairDeg w` steps. -/
theorem defectRecognizerBlock_exec (w : Nat) {p : Program} {base : Nat} {exits : Fin 2 → Nat}
    (h : Installed (defectRecognizerBlock w) p base exits) (xs : Word) (M : Nat) :
    ∃ t M', t ≤ defectRecognizerConst w * (xs.length + 1) ^ clockedPairDeg w ∧
      Executes (step p) (base, [], none, encodeFields [xs] ++ blanks M) t
        (exits (if hasLocalDefect w xs then 1 else 0), [], none,
          encodeFields [xs] ++ blanks M') := by
  unfold defectRecognizerBlock at h
  obtain ⟨iZ, iNone, hF, hT⟩ := seq3_parts h
    (Or.inl (Nat.succ_pos 1)) (Or.inl (Nat.succ_pos 1)) (Or.inl (Nat.succ_pos 1))
  obtain ⟨t1, M1, ht1, e1⟩ := evalZeroOptBlock_exec iZ xs M
  set D := (xs.length + 1) ^ clockedPairDeg w
  have hdeg3 : 3 ≤ clockedPairDeg w := by
    change 3 ≤ 2 * _ * _ + 12 * _ + 20
    clear * -; omega
  have h3D : (xs.length + 1) ^ 3 ≤ D := Nat.pow_le_pow_right (Nat.succ_pos _) hdeg3
  have h1D : xs.length + 1 ≤ D := le_pow_of_pos (Nat.succ_pos _) (by clear * - hdeg3; omega)
  have ht1_D : t1 ≤ 1000000 * D := Nat.le_trans ht1 (Nat.mul_le_mul_left _ h3D)
  have hb_sum : ∀ {t2 t3 : Nat}, t2 ≤ 20 * D → t3 ≤ bellmanDefectConst w * D →
      t1 + t2 + t3 ≤ defectRecognizerConst w * D := by
    intro t2 t3 ht2 ht3
    have hmul : defectRecognizerConst w * D =
        1000000 * D + 20 * D + bellmanDefectConst w * D := by
      dsimp [defectRecognizerConst]
      rw [show (1000020 : Nat) = 1000000 + 20 by rfl, Nat.add_mul, Nat.add_mul]
    clear * - ht1_D ht2 ht3 hmul; omega
  have hcb_le_bell : clockedPairConst w ≤ bellmanDefectConst w := by
    dsimp [bellmanDefectConst]; omega
  have hpos_seq2 : ∀ (m : Fin 3 → Fin 2),
      0 < (headIsTrueBlock.seq2 ((evalClockedPairBlock 0 w).retarget m) (bellmanDefectBlock w)).len := by
    intro m
    rw [Block.seq2_len]
    exact Nat.add_pos_left (Nat.add_pos_left headIsTrueBlock_len_pos _) _
  rcases hev : evalFormulaNat xs 0 with _ | ⟨_ | _⟩
  · have hloc : hasLocalDefect w xs = (CodedClockedFamily.run w xs != some false) := by
      rw [hasLocalDefect_eq, hev]
    simp only [hev, optBoolExit, exits3_zero] at e1
    have hposE : 0 < ((evalClockedPairBlock 0 w).retarget (fin3To2 1 0 1)).len := by
      simp only [Block.retarget_len, evalClockedPairBlock_len_pos]
    rw [entry_of_pos hposE] at e1
    obtain ⟨t2, M2, ht2, e2⟩ := evalClockedPairBlock_exec 0 w iNone.retarget [] rfl xs M1
    simp only [List.nil_append, fieldsCost, Nat.zero_add] at ht2 e2
    have ht2_D : t2 ≤ bellmanDefectConst w * D :=
      Nat.le_trans ht2 (Nat.mul_le_mul_right D hcb_le_bell)
    rcases hr : CodedClockedFamily.run w xs with _ | ⟨_ | _⟩
    · simp only [hr, optBoolExit, fin3To2_1] at e2
      simp only [hloc, hr, bne_iff_ne, ne_eq, reduceCtorEq, not_false_eq_true,
        decide_true, ↓reduceIte]
      exact ⟨t1 + t2, M2, hb_sum (Nat.zero_le _) ht2_D, execComp e1 e2⟩
    · simp only [hr, optBoolExit, fin3To2_0] at e2
      simp only [hloc, hr, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      exact ⟨t1 + t2, M2, hb_sum (Nat.zero_le _) ht2_D, execComp e1 e2⟩
    · simp only [hr, optBoolExit, fin3To2_2] at e2
      have hbne : (some true != some false) = true := rfl
      simp only [hloc, hr, hbne, ↓reduceIte]
      exact ⟨t1 + t2, M2, hb_sum (Nat.zero_le _) ht2_D, execComp e1 e2⟩
  · obtain ⟨iHd, iPair, iBell⟩ := s2p hF
    simp only [hev, optBoolExit, exits3_one] at e1
    rw [entry_of_pos (hpos_seq2 _)] at e1
    have e2 := headIsTrueBlock_exec iHd xs [] (blanks M1)
    have ht2_D : (2 : Nat) ≤ 20 * D := by
      have : 2 ≤ 20 * (xs.length + 1) := by clear * -; omega
      exact Nat.le_trans this (Nat.mul_le_mul_left 20 h1D)
    cases hhd : (xs.head? == some true) with
    | false =>
        have hloc : hasLocalDefect w xs = (CodedClockedFamily.run w xs != some false) := by
          rw [hasLocalDefect_eq, hev, hhd]; rfl
        simp only [hhd, Bool.false_eq_true, ↓reduceIte, exits2_zero] at e2
        rw [entry_of_pos (by simp only [Block.retarget_len, evalClockedPairBlock_len_pos])] at e2
        obtain ⟨t3, M3, ht3, e3⟩ := evalClockedPairBlock_exec 0 w iPair.retarget [] rfl xs M1
        simp only [List.nil_append, fieldsCost, Nat.zero_add] at ht3 e3
        have ht3_D : t3 ≤ bellmanDefectConst w * D :=
          Nat.le_trans ht3 (Nat.mul_le_mul_right D hcb_le_bell)
        rcases hr : CodedClockedFamily.run w xs with _ | ⟨_ | _⟩
        · simp only [hr, optBoolExit, fin3To2_1] at e3
          simp only [hloc, hr, bne_iff_ne, ne_eq, reduceCtorEq, not_false_eq_true,
            decide_true, ↓reduceIte]
          exact ⟨t1 + 2 + t3, M3, hb_sum ht2_D ht3_D, execComp (execComp e1 e2) e3⟩
        · simp only [hr, optBoolExit, fin3To2_0] at e3
          simp only [hloc, hr, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          exact ⟨t1 + 2 + t3, M3, hb_sum ht2_D ht3_D, execComp (execComp e1 e2) e3⟩
        · simp only [hr, optBoolExit, fin3To2_2] at e3
          have hbne : (some true != some false) = true := rfl
          simp only [hloc, hr, hbne, ↓reduceIte]
          exact ⟨t1 + 2 + t3, M3, hb_sum ht2_D ht3_D, execComp (execComp e1 e2) e3⟩
    | true =>
        have hhd_eq : xs.head? = some true := beq_iff_eq.mp hhd
        have hloc : hasLocalDefect w xs = bellmanDefect w xs := by
          simp only [hasLocalDefect_eq, hev, hhd, ↓reduceIte, bellmanDefect]
          rw [refuterRestrict_eq_searchRestrict hev hhd_eq false,
            refuterRestrict_eq_searchRestrict hev hhd_eq true]
          rfl
        simp only [hhd, ↓reduceIte, exits2_one] at e2
        rw [entry_of_pos (bellmanDefectBlock_len_pos w)] at e2
        obtain ⟨t3, M3, ht3, e3⟩ := bellmanDefectBlock_exec w iBell xs M1
        rw [hloc]
        exact ⟨t1 + 2 + t3, M3, hb_sum ht2_D ht3, execComp (execComp e1 e2) e3⟩
  · obtain ⟨iHd, iPair, iBell⟩ := s2p hT
    simp only [hev, optBoolExit, exits3_two] at e1
    rw [entry_of_pos (hpos_seq2 _)] at e1
    have e2 := headIsTrueBlock_exec iHd xs [] (blanks M1)
    have ht2_D : (2 : Nat) ≤ 20 * D := by
      have : 2 ≤ 20 * (xs.length + 1) := by clear * -; omega
      exact Nat.le_trans this (Nat.mul_le_mul_left 20 h1D)
    cases hhd : (xs.head? == some true) with
    | false =>
        have hloc : hasLocalDefect w xs = (CodedClockedFamily.run w xs != some true) := by
          rw [hasLocalDefect_eq, hev, hhd]; rfl
        simp only [hhd, Bool.false_eq_true, ↓reduceIte, exits2_zero] at e2
        rw [entry_of_pos (by simp only [Block.retarget_len, evalClockedPairBlock_len_pos])] at e2
        obtain ⟨t3, M3, ht3, e3⟩ := evalClockedPairBlock_exec 0 w iPair.retarget [] rfl xs M1
        simp only [List.nil_append, fieldsCost, Nat.zero_add] at ht3 e3
        have ht3_D : t3 ≤ bellmanDefectConst w * D :=
          Nat.le_trans ht3 (Nat.mul_le_mul_right D hcb_le_bell)
        rcases hr : CodedClockedFamily.run w xs with _ | ⟨_ | _⟩
        · simp only [hr, optBoolExit, fin3To2_0] at e3
          simp only [hloc, hr, bne_iff_ne, ne_eq, reduceCtorEq, not_false_eq_true,
            decide_true, ↓reduceIte]
          exact ⟨t1 + 2 + t3, M3, hb_sum ht2_D ht3_D, execComp (execComp e1 e2) e3⟩
        · simp only [hr, optBoolExit, fin3To2_1] at e3
          have hbne : (some false != some true) = true := rfl
          simp only [hloc, hr, hbne, ↓reduceIte]
          exact ⟨t1 + 2 + t3, M3, hb_sum ht2_D ht3_D, execComp (execComp e1 e2) e3⟩
        · simp only [hr, optBoolExit, fin3To2_2] at e3
          simp only [hloc, hr, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          exact ⟨t1 + 2 + t3, M3, hb_sum ht2_D ht3_D, execComp (execComp e1 e2) e3⟩
    | true =>
        have hhd_eq : xs.head? = some true := beq_iff_eq.mp hhd
        have hloc : hasLocalDefect w xs = bellmanDefect w xs := by
          simp only [hasLocalDefect_eq, hev, hhd, ↓reduceIte, bellmanDefect]
          rw [refuterRestrict_eq_searchRestrict hev hhd_eq false,
            refuterRestrict_eq_searchRestrict hev hhd_eq true]
          rfl
        simp only [hhd, ↓reduceIte, exits2_one] at e2
        rw [entry_of_pos (bellmanDefectBlock_len_pos w)] at e2
        obtain ⟨t3, M3, ht3, e3⟩ := bellmanDefectBlock_exec w iBell xs M1
        rw [hloc]
        exact ⟨t1 + 2 + t3, M3, hb_sum ht2_D ht3, execComp (execComp e1 e2) e3⟩

attribute [irreducible] defectRecognizerBlock

/-- Explicit polynomial-time `BinaryMachine.Program` recognizing
`UniformSATRefuter.hasLocalDefect w`. -/
def defectRecognizerProg (w : Nat) : Program :=
  boolProgOfBlock (defectRecognizerBlock w)

/-- Step-count polynomial bound `(defectRecognizerConst w + 2) * (n + 1) ^ clockedPairDeg w`
for `defectRecognizerProg w` on inputs of length `n`. -/
def defectRecCap (w n : Nat) : Nat :=
  (defectRecognizerConst w + 2) * (n + 1) ^ clockedPairDeg w

/-- Polynomial-time correctness theorem for `defectRecognizerProg w`: halts within
`defectRecCap w xs.length` steps returning `some (hasLocalDefect w xs)`. -/
theorem defectRecognizerProg_spec (w : Nat) (xs : Word) :
    BinaryMachine.evaluate (defectRecognizerProg w) xs (defectRecCap w xs.length) =
      some (hasLocalDefect w xs) := by
  refine boolProgOfBlock_eval (defectRecognizerBlock_len_pos w)
    (hasLocalDefect w) (fun n => defectRecognizerConst w * (n + 1) ^ clockedPairDeg w)
    (fun {p base exits} M h x => defectRecognizerBlock_exec w h x M) xs _ ?_
  have h1D : 1 ≤ (xs.length + 1) ^ clockedPairDeg w := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hm : defectRecCap w xs.length =
      defectRecognizerConst w * (xs.length + 1) ^ clockedPairDeg w +
        2 * (xs.length + 1) ^ clockedPairDeg w := by
    dsimp [defectRecCap]; rw [Nat.add_mul]
  omega

/-! ## Section 3: Direct Cook–Levin Tableau Formula Compiler (`clFormula`)

Constructs a direct, stack-free tableau satisfiability compiler `clFormula p m T`
for any fixed `BinaryMachine.Program` `p`, input bit-length `m`, and step bound `T`,
using flat prefix-conjunction and prefix-disjunction streams (`conjStream`,
`disjStream`), together with its bidirectional semantic correctness proof
(`clFormula_satisfiable_iff`) and prefix witness extractor
(`clFormula_eval_extract_take`). -/

/-! ### Section 3B: Flat-Window Bridge and `clFormula` Correctness -/

private def clTapeData (cells : List Symbol) (pos : Nat) : TapeData :=
  ((cells.take pos).reverse, (cells[pos]?).getD none, cells.drop (pos + 1))

private theorem boundedRun_fst_eq_stepOrStay (p : Program) (t : Nat) (c : Config) :
    (boundedRun p t c).1 = (SATCertificate.stepOrStay p)^[t] c := by
  induction t with
  | zero => rfl
  | succ t ih =>
      simp only [boundedRun, Function.iterate_succ_apply']
      change (tick p (boundedRun p t c)).1 = SATCertificate.stepOrStay p ((SATCertificate.stepOrStay p)^[t] c)
      rw [← ih]
      rcases boundedRun p t c with ⟨c', n'⟩
      dsimp only [tick, SATCertificate.stepOrStay]
      cases step p c' <;> rfl

private theorem clToConfig_init (xs : Word) (T : Nat) :
    toConfig (0, clTapeData (SATCertificate.initWindowCells xs T) T) = toConfig (initial xs) := by
  set ic := SATCertificate.initWindowCells xs T
  have htake : ic.take T = List.replicate T none := by
    simp [ic, SATCertificate.initWindowCells]
  have hdrop : ic.drop T = xs.map some ++ List.replicate (T + 2) none := by
    simp [ic, SATCertificate.initWindowCells]
  have hleft : Turing.ListBlank.mk (ic.take T).reverse = Turing.ListBlank.mk [] := by
    rw [htake, List.reverse_replicate]
    simpa using BinaryTapeCongruence.listBlank_append ([] : List Symbol) T
  have hsym : (ic[T]?).getD none = (xs.map some).head?.getD none := by
    have h0 : ic[T]? = (ic.drop T).head? := by rw [← List.head?_drop]
    rw [h0, hdrop]
    cases xs <;> simp [List.replicate_succ]
  have hright : Turing.ListBlank.mk (ic.drop (T + 1)) = Turing.ListBlank.mk (xs.map some).tail := by
    rw [← List.tail_drop, hdrop]
    cases xs with
    | nil =>
        simpa [List.replicate_succ] using BinaryTapeCongruence.listBlank_append ([] : List Symbol) (T + 1)
    | cons b bs =>
        simpa using BinaryTapeCongruence.listBlank_append (bs.map some) (T + 2)
  change toConfig (0, ((ic.take T).reverse, (ic[T]?).getD none, ic.drop (T + 1))) =
    toConfig (0, ([], (xs.map some).head?.getD none, (xs.map some).tail))
  simp [toConfig, toTape, hleft, hsym, hright]

private theorem clTapeData_write (cells : List Symbol) (pos : Nat)
    (hpos : pos < cells.length) (s : Symbol) :
    write s (clTapeData cells pos) = clTapeData (cells.set pos s) pos := by
  have htake : (cells.set pos s).take pos = cells.take pos := by
    refine List.ext_getElem (by simp) fun i hi1 _ => ?_
    have hip : pos ≠ i := by simp at hi1; omega
    simp [List.getElem_take, List.getElem_set, hip]
  have hdrop : (cells.set pos s).drop (pos + 1) = cells.drop (pos + 1) := by
    refine List.ext_getElem (by simp) fun i _ _ => ?_
    simp [List.getElem_drop, List.getElem_set, show pos ≠ pos + 1 + i by omega]
  simp [write, clTapeData, htake, hdrop, hpos]

private theorem clTapeData_left (cells : List Symbol) (pos : Nat)
    (h1 : 1 ≤ pos) (h2 : pos < cells.length) :
    left (clTapeData cells pos) = clTapeData cells (pos - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, pos = k + 1 := ⟨pos - 1, by omega⟩
  have hk : k < cells.length := by omega
  have htake : (cells.take (k + 1)).reverse = cells[k] :: (cells.take k).reverse := by
    rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.reverse_append,
      List.reverse_singleton, List.singleton_append]
  have hdrop : cells.drop (k + 1) = cells[k + 1] :: cells.drop (k + 2) :=
    List.drop_eq_getElem_cons h2
  dsimp only [left, clTapeData]
  simp only [Nat.add_sub_cancel]
  rw [htake, hdrop]
  simp [hk, h2]

private theorem clTapeData_right (cells : List Symbol) (pos : Nat) (h : pos + 1 < cells.length) :
    right (clTapeData cells pos) = clTapeData cells (pos + 1) := by
  have hp : pos < cells.length := by omega
  have htake : (cells.take (pos + 1)).reverse = cells[pos] :: (cells.take pos).reverse := by
    rw [List.take_add_one, List.getElem?_eq_getElem hp, Option.toList_some, List.reverse_append,
      List.reverse_singleton, List.singleton_append]
  have hdrop : cells.drop (pos + 1) = cells[pos + 1] :: cells.drop (pos + 2) :=
    List.drop_eq_getElem_cons h
  dsimp only [right, clTapeData]
  rw [htake, hdrop]
  simp [hp, h]

private theorem clClassifyTrans_spec (p : Program) (q : Nat) (t : TapeData) (hq : q < p.length + 1) :
    let qo := SATCertificate.classifyTrans p q t.2.1
    qo.1 < p.length + 1 ∧ qo.2 ≤ 5 ∧
      SATCertificate.stepOrStay p (q, t) =
        (qo.1, match qo.2 with
          | 1 => left t | 2 => right t | 3 => write none t
          | 4 => write (some false) t | 5 => write (some true) t | _ => t) := by
  dsimp only [SATCertificate.classifyTrans, SATCertificate.stepOrStay]
  cases hlu : lookup p q t.2.1 with
  | none => simp [step, hlu, hq]
  | some ins =>
      rcases ins with ⟨q', op⟩
      rcases Nat.lt_or_ge q' p.length with hlt | hge
      · match op with
        | 0 => simp [step, hlu, SATCertificate.validActionOp, action, hq]
        | 1 => simp [step, hlu, SATCertificate.validActionOp, hlt, action, Nat.lt_succ_of_lt hlt]
        | 2 => simp [step, hlu, SATCertificate.validActionOp, hlt, action, Nat.lt_succ_of_lt hlt]
        | 3 => simp [step, hlu, SATCertificate.validActionOp, hlt, action, Nat.lt_succ_of_lt hlt]
        | 4 => simp [step, hlu, SATCertificate.validActionOp, hlt, action, Nat.lt_succ_of_lt hlt]
        | 5 => simp [step, hlu, SATCertificate.validActionOp, hlt, action, Nat.lt_succ_of_lt hlt]
        | n + 6 => simp [step, hlu, SATCertificate.validActionOp, action, hq]
      · have hnot : ¬ q' < p.length := Nat.not_lt.mpr hge
        simp [step, hlu, SATCertificate.validActionOp, hnot, hq]

private theorem clWindowStep_spec (p : Program) (q pos : Nat) (cells : List Symbol)
    (hq : q < p.length + 1) (h1 : 1 ≤ pos) (h2 : pos + 1 < cells.length) :
    let st' := SATCertificate.windowStep p (q, (pos, cells))
    st'.1 < p.length + 1 ∧ pos - 1 ≤ st'.2.1 ∧ st'.2.1 ≤ pos + 1 ∧
      st'.2.2.length = cells.length ∧
      (st'.1, clTapeData st'.2.2 st'.2.1) =
        SATCertificate.stepOrStay p (q, clTapeData cells pos) := by
  have hp : pos < cells.length := by omega
  obtain ⟨hq', hop_le, hstep⟩ := clClassifyTrans_spec p q (clTapeData cells pos) hq
  have hhead : (clTapeData cells pos).2.1 = (cells[pos]?).getD none := rfl
  rw [hhead] at hq' hop_le hstep
  dsimp only [SATCertificate.windowStep]
  rcases hqo : SATCertificate.classifyTrans p q ((cells[pos]?).getD none) with ⟨qn, op⟩
  rw [hqo] at hq' hop_le hstep
  rw [hstep]
  match op with
  | 0 => exact ⟨hq', by simp [SATCertificate.applyWindowOp], by simp [SATCertificate.applyWindowOp], rfl, rfl⟩
  | 1 =>
      exact ⟨hq', by simp [SATCertificate.applyWindowOp], by simp [SATCertificate.applyWindowOp]; omega, rfl,
        by simp [SATCertificate.applyWindowOp, clTapeData_left cells pos h1 hp]⟩
  | 2 =>
      exact ⟨hq', by simp [SATCertificate.applyWindowOp]; omega, by simp [SATCertificate.applyWindowOp], rfl,
        by simp [SATCertificate.applyWindowOp, clTapeData_right cells pos h2]⟩
  | 3 =>
      exact ⟨hq', by simp [SATCertificate.applyWindowOp], by simp [SATCertificate.applyWindowOp],
        by simp [SATCertificate.applyWindowOp],
        by simp [SATCertificate.applyWindowOp, clTapeData_write cells pos hp none]⟩
  | 4 =>
      exact ⟨hq', by simp [SATCertificate.applyWindowOp], by simp [SATCertificate.applyWindowOp],
        by simp [SATCertificate.applyWindowOp],
        by simp [SATCertificate.applyWindowOp, clTapeData_write cells pos hp (some false)]⟩
  | 5 =>
      exact ⟨hq', by simp [SATCertificate.applyWindowOp], by simp [SATCertificate.applyWindowOp],
        by simp [SATCertificate.applyWindowOp],
        by simp [SATCertificate.applyWindowOp, clTapeData_write cells pos hp (some true)]⟩
  | _ + 6 => omega

private theorem clWindowStep_iterate_spec (p : Program) (xs : Word) (T t : Nat) (ht : t ≤ T) :
    let st := (SATCertificate.windowStep p)^[t] (0, (T, SATCertificate.initWindowCells xs T))
    st.1 < p.length + 1 ∧ T - t ≤ st.2.1 ∧ st.2.1 ≤ T + t ∧
      st.2.2.length = 2 * T + xs.length + 2 ∧
      (st.1, clTapeData st.2.2 st.2.1) =
        (SATCertificate.stepOrStay p)^[t] (0, clTapeData (SATCertificate.initWindowCells xs T) T) := by
  induction t with
  | zero =>
      dsimp only [Function.iterate_zero, id]
      refine ⟨by omega, by omega, by omega, ?_, rfl⟩
      simp [SATCertificate.initWindowCells]; omega
  | succ t ih =>
      obtain ⟨hq, hlo, hhi, hlen, heq⟩ := ih (by omega)
      rcases hst : (SATCertificate.windowStep p)^[t] (0, (T, SATCertificate.initWindowCells xs T)) with
        ⟨q, pos, cells⟩
      rw [hst] at hq hlo hhi hlen heq
      dsimp only at hq hlo hhi hlen heq
      obtain ⟨hq', hlo', hhi', hlen', hstep⟩ := clWindowStep_spec p q pos cells hq
        (by omega) (by omega)
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hst, ← heq]
      exact ⟨hq', by omega, by omega, hlen'.trans hlen, hstep⟩

private theorem haltOutput_eq_some_true_iff_local (p : Program) (c : Config) :
    haltOutput p c = some true ↔ c.2.2.1 = some true ∧ SATCertificate.acceptsState p c.1 = true := by
  rcases c with ⟨q, l, sym, r⟩
  cases sym with
  | none =>
      simp only [haltOutput, reduceCtorEq, false_and, iff_false]
      cases lookup p q none <;> simp
  | some b =>
      cases b with
      | false =>
          simp only [haltOutput, Option.some.injEq, Bool.false_eq_true, false_and, iff_false]
          rcases lookup p q (some false) with _ | ⟨q', op⟩
          · simp
          · by_cases h : op = 0 <;> simp [h]
      | true =>
          simp only [haltOutput, SATCertificate.acceptsState, true_and]
          rcases lookup p q (some true) with _ | ⟨q', op⟩
          · simp
          · match op with | 0 => simp | _ + 1 => simp

private theorem toConfig_stepOrStay_eq_local (p : Program) {c₁ c₂ : Config}
    (h : toConfig c₁ = toConfig c₂) :
    toConfig (SATCertificate.stepOrStay p c₁) = toConfig (SATCertificate.stepOrStay p c₂) := by
  dsimp only [SATCertificate.stepOrStay]
  have hsc := BinaryTapeCongruence.step_congr p h
  cases hs1 : step p c₁ <;> cases hs2 : step p c₂ <;> simp [hs1, hs2] at hsc
  · exact h
  · exact hsc

private theorem toConfig_iterate_stepOrStay_local (p : Program) (t : Nat) {c₁ c₂ : Config}
    (h : toConfig c₁ = toConfig c₂) :
    toConfig ((SATCertificate.stepOrStay p)^[t] c₁) =
      toConfig ((SATCertificate.stepOrStay p)^[t] c₂) := by
  induction t generalizing c₁ c₂ with
  | zero => exact h
  | succ t ih =>
      simp only [Function.iterate_succ_apply]
      exact ih (toConfig_stepOrStay_eq_local p h)

private theorem evaluate_eq_some_true_iff_clWindow (p : Program) (xs : Word) (T : Nat) :
    BinaryMachine.evaluate p xs T = some true ↔
      let st := (SATCertificate.windowStep p)^[T] (0, (T, SATCertificate.initWindowCells xs T))
      (st.2.2[st.2.1]?).getD none = some true ∧ SATCertificate.acceptsState p st.1 = true := by
  obtain ⟨_, _, _, _, heq⟩ := clWindowStep_iterate_spec p xs T T (Nat.le_refl T)
  have htc := toConfig_iterate_stepOrStay_local p T (clToConfig_init xs T).symm
  have hobs := BinaryTapeCongruence.observation p htc
  rw [BinaryMachine.evaluate]
  change haltOutput p (boundedRun p T (initial xs)).1 = some true ↔ _
  rw [boundedRun_fst_eq_stepOrStay, hobs, ← heq, haltOutput_eq_some_true_iff_local]
  rfl

/-- Number of control states `(p.length + 1)` tracked by the direct Cook–Levin tableau. -/
def clQ (p : Program) : Nat := p.length + 1

/-- Tape window width `2 * T + m + 2` tracked by the direct Cook–Levin tableau. -/
def clW (m T : Nat) : Nat := 2 * T + m + 2

/-- Number of Boolean tableau variables per time row `t ≤ T`. -/
def clStride (p : Program) (m T : Nat) : Nat := clQ p + 9 + 4 * clW m T

/-- Total number of variables in `clFormula p m T`. -/
def clVarCount (p : Program) (m T : Nat) : Nat := m + (T + 1) * clStride p m T

/-- Variable count positivity for `clVarCount p m T`. -/
theorem clVarCount_pos (p : Program) (m T : Nat) : 0 < clVarCount p m T := by
  have hs : 0 < clStride p m T := by simp only [clStride, clQ, clW]; omega
  have hm : 0 < (T + 1) * clStride p m T := Nat.mul_pos (Nat.succ_pos T) hs
  dsimp only [clVarCount]; omega

/-- Tape symbol indexed by `0 ↦ none`, `1 ↦ some false`, `_ ↦ some true`. -/
def clSymIdx : Nat → Symbol
  | 0 => none
  | 1 => some false
  | _ => some true

/-- Propositional truth formula `¬ ⊥`. -/
def truthF {N : Nat} : Formula N := .neg .falsum

/-- Propositional disjunction `¬ (¬ a ∧ ¬ b)`. -/
def disjF {N : Nat} (a b : Formula N) : Formula N := .neg (.conj (.neg a) (.neg b))

/-- Propositional biconditional `(¬ a ∨ b) ∧ (¬ b ∨ a)`. -/
def iffF {N : Nat} (a b : Formula N) : Formula N :=
  .conj (disjF (.neg a) b) (disjF (.neg b) a)

/-- Right-associated conjunction of a list of formulas. -/
def bigConj {N : Nat} (cs : List (Formula N)) : Formula N := cs.foldr .conj truthF

/-- Right-associated disjunction of a list of formulas. -/
def bigDisj {N : Nat} (ds : List (Formula N)) : Formula N := ds.foldr disjF .falsum

/-- Prefix-encoded conjunction stream matching `encodeBody (bigConj cs)`. -/
def conjStream {N : Nat} (cs : List (Formula N)) : Word :=
  cs.flatMap (fun c => [true, false] ++ SATCertificate.encodeBody c)

/-- Prefix-encoded disjunction stream matching `encodeBody (bigDisj ds)`. -/
def disjStream {N : Nat} (ds : List (Formula N)) : Word :=
  ds.flatMap (fun d =>
    [false, true, true, false, false, true] ++ SATCertificate.encodeBody d ++ [false, true])

/-- Body encoding of `bigConj cs` decomposes into flat prefix `conjStream cs`
plus `[false, true, false, false]`. -/
theorem encodeBody_bigConj {N : Nat} (cs : List (Formula N)) :
    SATCertificate.encodeBody (bigConj cs) = conjStream cs ++ [false, true, false, false] := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
      simp only [bigConj, List.foldr_cons, conjStream, List.flatMap_cons,
        SATCertificate.encodeBody, List.append_assoc] at ih ⊢
      rw [ih]

/-- Body encoding of `bigDisj ds` decomposes into flat prefix `disjStream ds`
plus `[false, false]`. -/
theorem encodeBody_bigDisj {N : Nat} (ds : List (Formula N)) :
    SATCertificate.encodeBody (bigDisj ds) = disjStream ds ++ [false, false] := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
      simp only [bigDisj, disjF, List.foldr_cons, disjStream, List.flatMap_cons,
        SATCertificate.encodeBody] at ih ⊢
      rw [ih]
      simp only [List.cons_append, List.nil_append, List.append_assoc]

/-- Prefix-conjunction stream distributes over list concatenation. -/
theorem conjStream_append {N : Nat} (cs₁ cs₂ : List (Formula N)) :
    conjStream (cs₁ ++ cs₂) = conjStream cs₁ ++ conjStream cs₂ := by
  simp only [conjStream, List.flatMap_append]

/-- Prefix-disjunction stream distributes over list concatenation. -/
theorem disjStream_append {N : Nat} (ds₁ ds₂ : List (Formula N)) :
    disjStream (ds₁ ++ ds₂) = disjStream ds₁ ++ disjStream ds₂ := by
  simp only [disjStream, List.flatMap_append]

/-- Evaluation of `bigConj cs` agrees with `cs.all` under assignment `a`. -/
theorem eval_bigConj {N : Nat} (a : Fin N → Bool) (cs : List (Formula N)) :
    (bigConj cs).eval a = cs.all (fun c => c.eval a) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
      simp only [bigConj, List.foldr_cons, FiniteSearch.Formula.eval, List.all_cons] at ih ⊢
      rw [ih]

/-- Evaluation of `bigDisj ds` agrees with `ds.any` under assignment `a`. -/
theorem eval_bigDisj {N : Nat} (a : Fin N → Bool) (ds : List (Formula N)) :
    (bigDisj ds).eval a = ds.any (fun d => d.eval a) := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
      simp only [bigDisj, disjF, List.foldr_cons, FiniteSearch.Formula.eval, List.any_cons,
        Bool.not_and, Bool.not_not] at ih ⊢
      rw [ih]

/-- Base-register selector for relative tableau variable expressions. -/
inductive VarBase where
  | zeroJ
  | row
  | next
  | rowJ4
  | nextJ4
  deriving DecidableEq

/-- Resolve `(VarBase, off)` given `(i, j, rowBase, R)`. -/
def VarBase.idx (rowBase R i j : Nat) : VarBase → Nat
  | .zeroJ => i
  | .row => rowBase
  | .next => rowBase + R
  | .rowJ4 => rowBase + 4 * j
  | .nextJ4 => rowBase + R + 4 * j

/-- Symbolic relative-index propositional expression used identically by `clFormula` and
`clEmitBlock`. -/
inductive RelExpr where
  | falsum
  | neg (e : RelExpr)
  | conj (e₁ e₂ : RelExpr)
  | var (b : VarBase) (off : Nat)

/-- Symbolic disjunction in `RelExpr`. -/
def disjR (a b : RelExpr) : RelExpr := .neg (.conj (.neg a) (.neg b))

/-- Symbolic biconditional in `RelExpr`. -/
def iffR (a b : RelExpr) : RelExpr := .conj (disjR (.neg a) b) (disjR (.neg b) a)

/-- Symbolic n-ary disjunction in `RelExpr`. -/
def bigDisjR (ds : List RelExpr) : RelExpr := ds.foldr disjR .falsum

/-- Total variable constructor returning `.falsum` on out-of-range indices. -/
def mkVar {N : Nat} (v : Nat) : Formula N :=
  if hv : v < N then .var ⟨v, hv⟩ else .falsum

/-- Compile a `RelExpr` into `Formula N` at `(rowBase, R, i, j)`. -/
def RelExpr.toFormula (N rowBase R i j : Nat) : RelExpr → Formula N
  | .falsum => .falsum
  | .neg e => .neg (e.toFormula N rowBase R i j)
  | .conj e₁ e₂ => .conj (e₁.toFormula N rowBase R i j) (e₂.toFormula N rowBase R i j)
  | .var b off => mkVar (b.idx rowBase R i j + off)

/-- Pure `Nat`-indexed Boolean semantics of a `RelExpr`. -/
def RelExpr.evalNat (val : Nat → Bool) (rowBase R i j : Nat) : RelExpr → Bool
  | .falsum => false
  | .neg e => !(e.evalNat val rowBase R i j)
  | .conj e₁ e₂ => e₁.evalNat val rowBase R i j && e₂.evalNat val rowBase R i j
  | .var b off => val (b.idx rowBase R i j + off)

/-- Evaluation of `RelExpr.toFormula` matches `RelExpr.evalNat` under bitvector `a`. -/
theorem RelExpr.toFormula_eval {N : Nat} (a : Fin N → Bool) (rowBase R i j : Nat) (e : RelExpr) :
    (e.toFormula N rowBase R i j).eval a =
      e.evalNat (fun v => if hv : v < N then a ⟨v, hv⟩ else false) rowBase R i j := by
  induction e with
  | falsum => rfl
  | neg e ih => simp only [RelExpr.toFormula, RelExpr.evalNat, FiniteSearch.Formula.eval, ih]
  | conj e₁ e₂ ih₁ ih₂ =>
      simp only [RelExpr.toFormula, RelExpr.evalNat, FiniteSearch.Formula.eval, ih₁, ih₂]
  | var b off =>
      dsimp only [RelExpr.toFormula, RelExpr.evalNat, mkVar]
      split <;> rfl

/-- Relative constraints for initial control state `q = 0`. -/
def clInitStateExprs (p : Program) : List RelExpr :=
  (List.range (clQ p)).map fun q => if q == 0 then .var .row q else .neg (.var .row q)

/-- Relative constraint forcing initial head `head(0, j)` false. -/
def clInitHeadFalseExpr (p : Program) : RelExpr := .neg (.var .rowJ4 (clQ p + 9))

/-- Relative constraint forcing initial head `head(0, T)` true. -/
def clInitHeadTrueExpr (p : Program) : RelExpr := .var .rowJ4 (clQ p + 9)

/-- Relative constraints encoding initial tape symbol `none`. -/
def clInitSymNoneExprs (p : Program) : List RelExpr :=
  [.var .rowJ4 (clQ p + 10), .neg (.var .rowJ4 (clQ p + 11)), .neg (.var .rowJ4 (clQ p + 12))]

/-- Relative constraints coupling initial tape cell `T + i` to input bit `var i`. -/
def clInitSymVarExprs (p : Program) : List RelExpr :=
  [.neg (.var .rowJ4 (clQ p + 10)),
   iffR (.var .rowJ4 (clQ p + 11)) (.neg (.var .zeroJ 0)),
   iffR (.var .rowJ4 (clQ p + 12)) (.var .zeroJ 0)]

/-- Transition `(q, s)` pairs matching `pred (classifyTrans p q (clSymIdx s))`. -/
def clTransDisj (p : Program) (pred : Nat × Nat → Bool) : RelExpr :=
  bigDisjR ((List.range (clQ p)).flatMap fun q =>
    [0, 1, 2].filterMap fun s =>
      if pred (SATCertificate.classifyTrans p q (clSymIdx s)) then
        some (.conj (.var .row q) (.var .row (clQ p + s)))
      else none)

/-- Static row-transition constraints (`st`, `move`, `write`) for program `p`. -/
def clStepTransExprs (p : Program) : List RelExpr :=
  ((List.range (clQ p)).map fun q' =>
    iffR (.var .next q') (clTransDisj p (fun qo => qo.1 == q'))) ++
  [iffR (.var .row (clQ p + 3)) (clTransDisj p (fun qo => qo.2 == 1)),
   iffR (.var .row (clQ p + 4)) (clTransDisj p (fun qo => qo.2 == 2)),
   iffR (.var .row (clQ p + 5)) (clTransDisj p (fun qo => qo.2 != 1 && qo.2 != 2)),
   iffR (.var .row (clQ p + 6)) (clTransDisj p (fun qo => qo.2 == 3)),
   iffR (.var .row (clQ p + 7)) (clTransDisj p (fun qo => qo.2 == 4)),
   iffR (.var .row (clQ p + 8)) (clTransDisj p (fun qo => qo.2 == 5))]

/-- Head-transition biconditional at cell `j = 0`. -/
def clHeadZeroExpr (p : Program) : RelExpr :=
  iffR (.var .nextJ4 (clQ p + 9))
    (disjR (.conj (.var .rowJ4 (clQ p + 9)) (.var .row (clQ p + 5)))
           (.conj (.var .rowJ4 (clQ p + 13)) (.var .row (clQ p + 3))))

/-- Head-transition biconditional at interior cell `j = k + 1` (`1 ≤ j ≤ W - 2`). -/
def clHeadMidExpr (p : Program) : RelExpr :=
  iffR (.var .nextJ4 (clQ p + 13))
    (disjR (.conj (.var .rowJ4 (clQ p + 13)) (.var .row (clQ p + 5)))
      (disjR (.conj (.var .rowJ4 (clQ p + 17)) (.var .row (clQ p + 3)))
             (.conj (.var .rowJ4 (clQ p + 9)) (.var .row (clQ p + 4)))))

/-- Head-transition biconditional at final cell `j = W - 1` (indexed by `j_ctr = W - 2`). -/
def clHeadLastExpr (p : Program) : RelExpr :=
  iffR (.var .nextJ4 (clQ p + 13))
    (disjR (.conj (.var .rowJ4 (clQ p + 13)) (.var .row (clQ p + 5)))
           (.conj (.var .rowJ4 (clQ p + 9)) (.var .row (clQ p + 4))))

/-- Cell-symbol transition biconditionals (`s ∈ {0, 1, 2}`) at cell `j`. -/
def clSymCellExprs (p : Program) : List RelExpr :=
  let noW := .neg (disjR (.var .row (clQ p + 6))
    (disjR (.var .row (clQ p + 7)) (.var .row (clQ p + 8))))
  [0, 1, 2].map fun s =>
    iffR (.var .nextJ4 (clQ p + 10 + s))
      (disjR (.conj (.var .rowJ4 (clQ p + 9)) (.var .row (clQ p + 6 + s)))
             (.conj (.var .rowJ4 (clQ p + 10 + s)) (disjR (.neg (.var .rowJ4 (clQ p + 9))) noW)))

/-- Final accepting configuration constraint (`curSym(T, 2) ∧ ⋁ acceptsState st(T, q)`). -/
def clAcceptExpr (p : Program) : RelExpr :=
  .conj (.var .row (clQ p + 2))
    (bigDisjR (((List.range (clQ p)).filter (SATCertificate.acceptsState p)).map
      fun q => .var .row q))

/-- Biconditional defining `curSym(t, s)` as `⋁_{j < W} (head(t, j) ∧ sym(t, j, s))`. -/
def clCurSymConstraint (p : Program) (m T rowBase s : Nat) : Formula (clVarCount p m T) :=
  iffF (mkVar (rowBase + clQ p + s))
    (bigDisj ((List.range (clW m T)).map fun j =>
      .conj (mkVar (rowBase + clQ p + 9 + 4 * j))
            (mkVar (rowBase + clQ p + 10 + 4 * j + s))))

/-- All initial row-0 constraints of `clFormula p m T`. -/
def clInitConstraints (p : Program) (m T : Nat) : List (Formula (clVarCount p m T)) :=
  let N := clVarCount p m T
  let R := clStride p m T
  (clInitStateExprs p).map (RelExpr.toFormula N m R 0 0) ++
  ((List.range T).map fun j => (clInitHeadFalseExpr p).toFormula N m R 0 j) ++
  [(clInitHeadTrueExpr p).toFormula N m R 0 T] ++
  ((List.range (T + m + 1)).map fun k => (clInitHeadFalseExpr p).toFormula N m R 0 (T + 1 + k)) ++
  ((List.range T).flatMap fun j => (clInitSymNoneExprs p).map (RelExpr.toFormula N m R 0 j)) ++
  ((List.range m).flatMap fun i => (clInitSymVarExprs p).map (RelExpr.toFormula N m R i (T + i))) ++
  ((List.range (T + 2)).flatMap fun k =>
    (clInitSymNoneExprs p).map (RelExpr.toFormula N m R 0 (T + m + k)))

/-- All single-step transition constraints for row `t < T`. -/
def clRowStepConstraints (p : Program) (m T t : Nat) : List (Formula (clVarCount p m T)) :=
  let N := clVarCount p m T
  let R := clStride p m T
  let rb := m + t * R
  [clCurSymConstraint p m T rb 0,
   clCurSymConstraint p m T rb 1,
   clCurSymConstraint p m T rb 2] ++
  (clStepTransExprs p).map (RelExpr.toFormula N rb R 0 0) ++
  [(clHeadZeroExpr p).toFormula N rb R 0 0] ++
  ((List.range (2 * T + m)).map fun k => (clHeadMidExpr p).toFormula N rb R 0 k) ++
  [(clHeadLastExpr p).toFormula N rb R 0 (2 * T + m)] ++
  ((List.range (clW m T)).flatMap fun j => (clSymCellExprs p).map (RelExpr.toFormula N rb R 0 j))

/-- Complete flat conjunction constraint list for `clFormula p m T`. -/
def clConstraints (p : Program) (m T : Nat) : List (Formula (clVarCount p m T)) :=
  let N := clVarCount p m T
  let R := clStride p m T
  clInitConstraints p m T ++
  ((List.range T).flatMap (clRowStepConstraints p m T)) ++
  [clCurSymConstraint p m T (m + T * R) 2,
   (clAcceptExpr p).toFormula N (m + T * R) R 0 0]

/-- Direct Cook–Levin Boolean formula accepting witness `xs` (`|xs| = m`) iff
`BinaryMachine.evaluate p xs T = some true`. -/
def clFormula (p : Program) (m T : Nat) : Formula (clVarCount p m T) :=
  bigConj (clConstraints p m T)

private theorem cl_idx_lt {p : Program} {m T t off : Nat} (ht : t ≤ T)
    (hoff : off < clStride p m T) : m + t * clStride p m T + off < clVarCount p m T := by
  have h1 : (t + 1) * clStride p m T ≤ (T + 1) * clStride p m T :=
    Nat.mul_le_mul_right _ (Nat.succ_le_succ ht)
  rw [Nat.succ_mul] at h1
  dsimp only [clVarCount]
  omega

private theorem cl_symIdx_exhaustive (s : Symbol) :
    ∃ i < 3, clSymIdx i = s ∧ ∀ j < 3, clSymIdx j = s → j = i := by
  rcases s with _ | ⟨_ | _⟩
  · exact ⟨0, by decide, rfl, fun j hj h => by rcases j with _ | _ | _ <;> simp_all [clSymIdx]⟩
  · exact ⟨1, by decide, rfl, fun j hj h => by rcases j with _ | _ | _ <;> simp_all [clSymIdx]⟩
  · exact ⟨2, by decide, rfl, fun j hj h => by (rcases j with _ | _ | _ <;> simp_all [clSymIdx]); omega⟩

private theorem eval_mkVar {N : Nat} (a : Fin N → Bool) (v : Nat) :
    (mkVar v).eval a = (if hv : v < N then a ⟨v, hv⟩ else false) := by
  dsimp only [mkVar]; split <;> rfl

private theorem eval_iffF {N : Nat} (a : Fin N → Bool) (x y : Formula N) :
    (iffF x y).eval a = (x.eval a == y.eval a) := by
  simp only [iffF, disjF, FiniteSearch.Formula.eval]
  cases x.eval a <;> cases y.eval a <;> rfl

private theorem evalNat_iffR (val : Nat → Bool) (rb R i j : Nat) (x y : RelExpr) :
    (iffR x y).evalNat val rb R i j = (x.evalNat val rb R i j == y.evalNat val rb R i j) := by
  simp only [iffR, disjR, RelExpr.evalNat]
  cases x.evalNat val rb R i j <;> cases y.evalNat val rb R i j <;> rfl

private theorem evalNat_disjR (val : Nat → Bool) (rb R i j : Nat) (x y : RelExpr) :
    (disjR x y).evalNat val rb R i j = (x.evalNat val rb R i j || y.evalNat val rb R i j) := by
  simp only [disjR, RelExpr.evalNat]
  cases x.evalNat val rb R i j <;> cases y.evalNat val rb R i j <;> rfl

private theorem evalNat_bigDisjR (val : Nat → Bool) (rb R i j : Nat) (ds : List RelExpr) :
    (bigDisjR ds).evalNat val rb R i j = ds.any (fun d => d.evalNat val rb R i j) := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
      simp only [bigDisjR, List.foldr_cons, List.any_cons, evalNat_disjR] at ih ⊢
      rw [ih]

private theorem clTransDisj_eval (p : Program) (pred : Nat × Nat → Bool)
    (val : Nat → Bool) (rb R q₀ : Nat) (sym₀ : Symbol) (hq₀ : q₀ < clQ p)
    (hQ : ∀ q < clQ p, val (rb + q) = decide (q = q₀))
    (hS : ∀ s < 3, val (rb + clQ p + s) = decide (sym₀ = clSymIdx s)) :
    (clTransDisj p pred).evalNat val rb R 0 0 =
      pred (SATCertificate.classifyTrans p q₀ sym₀) := by
  dsimp only [clTransDisj]
  rw [evalNat_bigDisjR]
  obtain ⟨s₀, hs₀3, hs₀_eq, _⟩ := cl_symIdx_exhaustive sym₀
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨e, ⟨q, hq, hfm⟩, he⟩
    simp only [List.mem_filterMap] at hfm
    rcases hfm with ⟨s, hs, hsome⟩
    have hs3 : s < 3 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl <;> omega
    split_ifs at hsome with hp
    obtain rfl := Option.some.inj hsome
    simp only [RelExpr.evalNat, VarBase.idx, Nat.add_zero, Bool.and_eq_true,
      ← Nat.add_assoc, hQ q hq, hS s hs3, decide_eq_true_eq] at he
    rw [he.1, ← he.2] at hp
    exact hp
  · intro hp
    have hs₀_mem : s₀ ∈ ([0, 1, 2] : List Nat) := by
      have : s₀ = 0 ∨ s₀ = 1 ∨ s₀ = 2 := by omega
      rcases this with rfl | rfl | rfl <;> simp
    refine ⟨.conj (.var .row q₀) (.var .row (clQ p + s₀)), ?_, ?_⟩
    · refine ⟨q₀, hq₀, ?_⟩
      simp only [List.mem_filterMap]
      exact ⟨s₀, hs₀_mem, by rw [hs₀_eq]; simp [hp]⟩
    · simp only [RelExpr.evalNat, VarBase.idx, Nat.add_zero, Bool.and_eq_true,
        hQ q₀ hq₀, ← Nat.add_assoc, hS s₀ hs₀3, hs₀_eq, decide_true]
      exact ⟨trivial, trivial⟩

private def clRowInv (p : Program) (m T : Nat) (xs : Word) (val : Nat → Bool) (t : Nat) : Prop :=
  let st := (SATCertificate.windowStep p)^[t] (0, (T, SATCertificate.initWindowCells xs T))
  let rb := m + t * clStride p m T
  (∀ q < clQ p, val (rb + q) = decide (q = st.1)) ∧
  (∀ j < clW m T, val (rb + clQ p + 9 + 4 * j) = decide (j = st.2.1)) ∧
  (∀ j < clW m T, ∀ s < 3,
    val (rb + clQ p + 10 + 4 * j + s) = decide (st.2.2[j]? = some (clSymIdx s)))

private theorem clRowInv_curSym {p : Program} {m T t s : Nat} {xs : Word} {val : Nat → Bool}
    (ht : t ≤ T) (hs : s < 3) (hxs : xs.length = m)
    (hinv : clRowInv p m T xs val t)
    (a : Fin (clVarCount p m T) → Bool)
    (hval : val = fun v => if hv : v < clVarCount p m T then a ⟨v, hv⟩ else false)
    (hc : (clCurSymConstraint p m T (m + t * clStride p m T) s).eval a = true) :
    let st := (SATCertificate.windowStep p)^[t] (0, (T, SATCertificate.initWindowCells xs T))
    val (m + t * clStride p m T + clQ p + s) =
      decide ((st.2.2[st.2.1]?).getD none = clSymIdx s) := by
  obtain ⟨_, hHead, hSym⟩ := hinv
  have hspec := clWindowStep_iterate_spec p xs T t ht
  dsimp only at hspec
  set st := (SATCertificate.windowStep p)^[t] (0, (T, SATCertificate.initWindowCells xs T))
  have hpos_W : st.2.1 < clW m T := by
    simp only [clW]; omega
  have hpos_cells : st.2.1 < st.2.2.length := by
    rw [hspec.2.2.2.1, hxs]; simp only [clW] at hpos_W; omega
  have eval_mk_val : ∀ v, (mkVar v).eval a = val v := by
    intro v; rw [eval_mkVar, hval]
  dsimp only [clCurSymConstraint] at hc
  rw [eval_iffF, eval_mk_val, eval_bigDisj, beq_iff_eq] at hc
  rw [hc]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨d, ⟨j, hjW, rfl⟩, hd⟩
    simp only [FiniteSearch.Formula.eval, eval_mk_val, Bool.and_eq_true,
      hHead j hjW, hSym j hjW s hs, decide_eq_true_eq] at hd
    rw [hd.1] at hd
    rw [List.getElem?_eq_getElem hpos_cells] at hd ⊢
    rw [Option.some.inj hd.2]
    simp
  · intro heq
    refine ⟨_, ⟨st.2.1, hpos_W, rfl⟩, ?_⟩
    rw [List.getElem?_eq_getElem hpos_cells, Option.getD_some] at heq
    simp [FiniteSearch.Formula.eval, eval_mk_val, hHead st.2.1 hpos_W,
      hSym st.2.1 hpos_W s hs, List.getElem?_eq_getElem hpos_cells, heq]

private theorem clHeadZero_eq (pos op : Nat) (cells : List Symbol) (hpos : 1 ≤ pos) :
    ((decide (0 = pos) && decide (op ≠ 1 ∧ op ≠ 2)) || (decide (1 = pos) && decide (op = 1))) =
      decide (0 = (SATCertificate.applyWindowOp op pos cells).1) := by
  apply Bool.eq_iff_iff.mpr
  match op with
  | 0 | 1 | 2 | 3 | 4 | 5 | _ + 6 =>
      simp [SATCertificate.applyWindowOp]
      try omega

private theorem clHeadMid_eq (k pos op : Nat) (cells : List Symbol) (hpos : 1 ≤ pos) :
    ((decide (k + 1 = pos) && decide (op ≠ 1 ∧ op ≠ 2)) ||
      ((decide (k + 2 = pos) && decide (op = 1)) ||
       (decide (k = pos) && decide (op = 2)))) =
      decide (k + 1 = (SATCertificate.applyWindowOp op pos cells).1) := by
  apply Bool.eq_iff_iff.mpr
  match op with
  | 0 | 1 | 2 | 3 | 4 | 5 | _ + 6 =>
      simp [SATCertificate.applyWindowOp]
      try omega

private theorem clHeadLast_eq (L pos op : Nat) (cells : List Symbol) (hpos : pos ≤ L) :
    ((decide (L + 1 = pos) && decide (op ≠ 1 ∧ op ≠ 2)) ||
      (decide (L = pos) && decide (op = 2))) =
      decide (L + 1 = (SATCertificate.applyWindowOp op pos cells).1) := by
  apply Bool.eq_iff_iff.mpr
  match op with
  | 0 | 1 | 2 | 3 | 4 | 5 | _ + 6 =>
      simp [SATCertificate.applyWindowOp]
      try omega

private theorem clSymCell_eq (j pos op s : Nat) (cells : List Symbol)
    (hj_cells : j < cells.length) (hs : s < 3) :
    ((decide (j = pos) && decide (op = match s with | 0 => 3 | 1 => 4 | _ => 5)) ||
      (decide (cells[j]? = some (clSymIdx s)) &&
        (!decide (j = pos) || !(decide (op = 3) || (decide (op = 4) || decide (op = 5)))))) =
      decide ((SATCertificate.applyWindowOp op pos cells).2[j]? = some (clSymIdx s)) := by
  rcases Nat.lt_trichotomy j pos with hlt | rfl | hgt
  · have hjeq : j ≠ pos := Nat.ne_of_lt hlt
    have hset : ∀ sym, getElem? (cells.set pos sym) j = cells[j]? := fun sym => by
      simp [List.getElem?_set, Ne.symm hjeq]
    match op with
    | 0 | 1 | 2 | _ + 6 => simp [SATCertificate.applyWindowOp, hjeq]
    | 3 | 4 | 5 => simp [SATCertificate.applyWindowOp, hjeq, hset]
  · have hset : ∀ sym, getElem? (cells.set j sym) j = some sym := fun sym => by
      simp [List.getElem?_set, hj_cells]
    rcases s with _ | _ | _ | _ <;> try omega
    all_goals
      match op with
      | 0 | 1 | 2 | _ + 6 => simp [SATCertificate.applyWindowOp, clSymIdx]
      | 3 | 4 | 5 => simp [SATCertificate.applyWindowOp, clSymIdx, hset]
  · have hjeq : j ≠ pos := Nat.ne_of_gt hgt
    have hset : ∀ sym, getElem? (cells.set pos sym) j = cells[j]? := fun sym => by
      simp [List.getElem?_set, Ne.symm hjeq]
    match op with
    | 0 | 1 | 2 | _ + 6 => simp [SATCertificate.applyWindowOp, hjeq]
    | 3 | 4 | 5 => simp [SATCertificate.applyWindowOp, hjeq, hset]

private theorem clBool_eq_decide {b : Bool} {p : Prop} [Decidable p] (h : b = true ↔ p) :
    b = decide p := by
  cases b with
  | false => exact (decide_eq_false (fun hp => Bool.false_ne_true (h.mpr hp))).symm
  | true => exact (decide_eq_true (h.mp rfl)).symm

private theorem clBool_not_not_and_not (a b : Bool) : (!((!a) && (!b))) = (a || b) := by
  cases a <;> cases b <;> rfl

/-- Soundness of `clFormula p m T`: any satisfying assignment yields an `m`-bit word
accepted within `T` steps. -/
theorem clFormula_eval_sound {p : Program} {m T : Nat}
    (a : Fin (clVarCount p m T) → Bool)
    (hsat : (clFormula p m T).eval a = true) :
    let xs : Word := List.ofFn (fun i : Fin m => a ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right m _)⟩)
    xs.length = m ∧ BinaryMachine.evaluate p xs T = some true := by
  let val : Nat → Bool := fun v => if hv : v < clVarCount p m T then a ⟨v, hv⟩ else false
  let xs : Word := List.ofFn (fun i : Fin m => a ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right m _)⟩)
  have hxs_len : xs.length = m := List.length_ofFn
  have hrel_eval : ∀ (e : RelExpr) rowBase i j,
      (e.toFormula (clVarCount p m T) rowBase (clStride p m T) i j).eval a =
        e.evalNat val rowBase (clStride p m T) i j :=
    fun e rb i j => RelExpr.toFormula_eval a rb (clStride p m T) i j e
  have hval_xs : ∀ i (hi : i < m), val i = xs[i]'(by omega) := by
    intro i hi
    have hiN : i < clVarCount p m T := Nat.lt_of_lt_of_le hi (Nat.le_add_right m _)
    simp [val, xs, hiN, hi]
  rw [clFormula, eval_bigConj, List.all_eq_true] at hsat
  have hinit_all : ∀ c ∈ clInitConstraints p m T, c.eval a = true := by
    intro c hc; exact hsat c (by simp [clConstraints, hc])
  have hrow_all : ∀ t < T, ∀ c ∈ clRowStepConstraints p m T t, c.eval a = true := by
    intro t ht c hc
    exact hsat c (List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨t, List.mem_range.mpr ht, hc⟩)))
  have hfin_cs : (clCurSymConstraint p m T (m + T * clStride p m T) 2).eval a = true :=
    hsat _ (by simp [clConstraints])
  have hfin_acc : ((clAcceptExpr p).toFormula (clVarCount p m T) (m + T * clStride p m T)
      (clStride p m T) 0 0).eval a = true :=
    hsat _ (by simp [clConstraints])
  have hinv : ∀ t ≤ T, clRowInv p m T xs val t := by
    intro t
    induction t with
    | zero =>
        intro _
        simp only [clRowInv, Function.iterate_zero, id, Nat.zero_mul, Nat.add_zero]
        refine ⟨?_, ?_, ?_⟩
        · intro q hq
          have he := hinit_all _ (by
            unfold clInitConstraints
            repeat first | exact List.mem_append_left _ (by
              simp only [List.mem_map, clInitStateExprs, List.mem_range]
              exact ⟨_, ⟨q, hq, rfl⟩, rfl⟩) | apply List.mem_append_left)
          rw [hrel_eval] at he
          change (if q == 0 then RelExpr.var .row q else .neg (.var .row q)).evalNat val m
            (clStride p m T) 0 0 = true at he
          rcases Nat.eq_zero_or_pos q with rfl | hpos
          · simp only [beq_self_eq_true, ↓reduceIte, RelExpr.evalNat, VarBase.idx,
              Nat.add_zero] at he
            exact he.trans (decide_eq_true rfl).symm
          · have hq0 : (q == 0) = false := beq_false_of_ne (Nat.ne_of_gt hpos)
            simp only [hq0, Bool.false_eq_true, ↓reduceIte, RelExpr.evalNat, VarBase.idx,
              Nat.add_zero, Bool.not_eq_true'] at he
            exact he.trans (decide_eq_false (Nat.ne_of_gt hpos)).symm
        · intro j hjW
          simp only [clW] at hjW
          rcases Nat.lt_trichotomy j T with hjT | hjeq | hjT
          · have he := hinit_all _ (by
              unfold clInitConstraints
              apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
              apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_right
              exact List.mem_map.mpr ⟨j, List.mem_range.mpr hjT, rfl⟩)
            rw [hrel_eval] at he
            simp only [clInitHeadFalseExpr, RelExpr.evalNat, VarBase.idx, Nat.mul_zero,
              Nat.add_zero, Bool.not_eq_true'] at he
            rw [show m + clQ p + 9 + 4 * j = m + 4 * j + (clQ p + 9) by omega, he]
            exact (decide_eq_false (Nat.ne_of_lt hjT)).symm
          · subst j
            have he := hinit_all _ (by
              unfold clInitConstraints
              apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
              apply List.mem_append_left; apply List.mem_append_right
              exact List.mem_singleton.mpr rfl)
            rw [hrel_eval] at he
            simp only [clInitHeadTrueExpr, RelExpr.evalNat, VarBase.idx, Nat.mul_zero,
              Nat.add_zero] at he
            rw [show m + clQ p + 9 + 4 * T = m + 4 * T + (clQ p + 9) by omega, he]
            exact (decide_eq_true rfl).symm
          · obtain ⟨k, hk, rfl⟩ : ∃ k < T + m + 1, j = T + 1 + k := ⟨j - (T + 1), by omega, by omega⟩
            have he := hinit_all _ (by
              unfold clInitConstraints
              apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
              apply List.mem_append_right
              exact List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)
            rw [hrel_eval] at he
            simp only [clInitHeadFalseExpr, RelExpr.evalNat, VarBase.idx, Nat.mul_zero,
              Nat.add_zero, Bool.not_eq_true'] at he
            rw [show m + clQ p + 9 + 4 * (T + 1 + k) = m + 4 * (T + 1 + k) + (clQ p + 9) by omega,
              he]
            exact (decide_eq_false (by omega : T + 1 + k ≠ T)).symm
        · intro j hjW s hs
          simp only [clW] at hjW
          have hinit_get : ∀ idx < 2 * T + m + 2,
              getElem? (SATCertificate.initWindowCells xs T) idx =
                if idx < T then some none
                else if idx < T + m then xs[idx - T]?.map some
                else some none := by
            intro idx hidx
            simp only [SATCertificate.initWindowCells]
            rcases Nat.lt_or_ge idx (T + m) with hiTm | hiTm
            · rw [List.getElem?_append_left (by simp [hxs_len]; omega)]
              rcases Nat.lt_or_ge idx T with hiT | hiT
              · rw [List.getElem?_append_left (by simp; omega)]
                simp [hiT]
              · rw [List.getElem?_append_right (by simp; omega)]
                simp [List.length_replicate, Nat.not_lt.mpr hiT, hiTm]
            · rw [List.getElem?_append_right (by simp [hxs_len]; omega)]
              have h1 : ¬ idx < T := by omega
              have h2 : ¬ idx < T + m := by omega
              simp [hxs_len, h1, h2, show idx - (T + m) < T + 2 by omega]
          have hget_j := hinit_get j hjW
          refine clBool_eq_decide ?_
          rw [hget_j]
          rcases Nat.lt_or_ge j T with hjT | hjT
          · simp only [hjT, ↓reduceIte]
            have h_mem : ∀ e ∈ clInitSymNoneExprs p,
                (e.toFormula (clVarCount p m T) m (clStride p m T) 0 j).eval a = true := by
              intro e he; apply hinit_all
              unfold clInitConstraints
              apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_right
              exact List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hjT,
                List.mem_map.mpr ⟨e, he, rfl⟩⟩
            have hs_or : s = 0 ∨ s = 1 ∨ s = 2 := by omega
            rcases hs_or with rfl | rfl | rfl
            · have he := h_mem (.var .rowJ4 (clQ p + 10)) (by simp [clInitSymNoneExprs])
              rw [hrel_eval] at he
              simp only [RelExpr.evalNat, VarBase.idx, Nat.mul_zero, Nat.add_zero] at he
              rw [show m + clQ p + 10 + 4 * j + 0 = m + 4 * j + (clQ p + 10) by omega, he]
              simp [clSymIdx]
            · have he := h_mem (.neg (.var .rowJ4 (clQ p + 11))) (by simp [clInitSymNoneExprs])
              rw [hrel_eval] at he
              simp only [RelExpr.evalNat, VarBase.idx, Nat.mul_zero, Nat.add_zero,
                Bool.not_eq_true'] at he
              rw [show m + clQ p + 10 + 4 * j + 1 = m + 4 * j + (clQ p + 11) by omega, he]
              simp [clSymIdx]
            · have he := h_mem (.neg (.var .rowJ4 (clQ p + 12))) (by simp [clInitSymNoneExprs])
              rw [hrel_eval] at he
              simp only [RelExpr.evalNat, VarBase.idx, Nat.mul_zero, Nat.add_zero,
                Bool.not_eq_true'] at he
              rw [show m + clQ p + 10 + 4 * j + 2 = m + 4 * j + (clQ p + 12) by omega, he]
              simp [clSymIdx]
          · rcases Nat.lt_or_ge j (T + m) with hjTm | hjTm
            · simp only [Nat.not_lt.mpr hjT, hjTm, ↓reduceIte]
              obtain ⟨i, hi, rfl⟩ : ∃ i < m, j = T + i := ⟨j - T, by omega, by omega⟩
              have h_mem : ∀ e ∈ clInitSymVarExprs p,
                  (e.toFormula (clVarCount p m T) m (clStride p m T) i (T + i)).eval a = true := by
                intro e he; apply hinit_all
                unfold clInitConstraints
                apply List.mem_append_left; apply List.mem_append_right
                exact List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi,
                  List.mem_map.mpr ⟨e, he, rfl⟩⟩
              have hmap_xs : (xs[T + i - T]?).map some = some (xs[i]'(by rw [hxs_len]; omega)) := by
                simp [Nat.add_sub_cancel_left, List.getElem?_eq_getElem (by rw [hxs_len]; exact hi)]
              rw [hmap_xs]
              have hs_or : s = 0 ∨ s = 1 ∨ s = 2 := by omega
              rcases hs_or with rfl | rfl | rfl
              · have he := h_mem (.neg (.var .rowJ4 (clQ p + 10))) (by simp [clInitSymVarExprs])
                rw [hrel_eval] at he
                simp only [RelExpr.evalNat, VarBase.idx, Nat.mul_zero, Nat.add_zero,
                  Bool.not_eq_true'] at he
                rw [show m + clQ p + 10 + 4 * (T + i) + 0 =
                  m + 4 * (T + i) + (clQ p + 10) by omega, he]
                simp [clSymIdx]
              · have he := h_mem (iffR (.var .rowJ4 (clQ p + 11)) (.neg (.var .zeroJ 0)))
                  (by simp [clInitSymVarExprs])
                rw [hrel_eval, evalNat_iffR] at he
                simp only [RelExpr.evalNat, VarBase.idx, Nat.mul_zero, Nat.add_zero,
                  hval_xs i hi, beq_iff_eq] at he
                rw [show m + clQ p + 10 + 4 * (T + i) + 1 =
                  m + 4 * (T + i) + (clQ p + 11) by omega, he]
                cases xs[i]'(by rw [hxs_len]; omega) <;> simp [clSymIdx]
              · have he := h_mem (iffR (.var .rowJ4 (clQ p + 12)) (.var .zeroJ 0))
                  (by simp [clInitSymVarExprs])
                rw [hrel_eval, evalNat_iffR] at he
                simp only [RelExpr.evalNat, VarBase.idx, Nat.mul_zero, Nat.add_zero,
                  hval_xs i hi, beq_iff_eq] at he
                rw [show m + clQ p + 10 + 4 * (T + i) + 2 =
                  m + 4 * (T + i) + (clQ p + 12) by omega, he]
                cases xs[i]'(by rw [hxs_len]; omega) <;> simp [clSymIdx]
            · simp only [Nat.not_lt.mpr hjT, Nat.not_lt.mpr hjTm, ↓reduceIte]
              obtain ⟨k, hk, rfl⟩ : ∃ k < T + 2, j = T + m + k := ⟨j - (T + m), by omega, by omega⟩
              have h_mem : ∀ e ∈ clInitSymNoneExprs p,
                  (e.toFormula (clVarCount p m T) m (clStride p m T) 0 (T + m + k)).eval a = true := by
                intro e he; apply hinit_all
                unfold clInitConstraints
                apply List.mem_append_right
                exact List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk,
                  List.mem_map.mpr ⟨e, he, rfl⟩⟩
              have hs_or : s = 0 ∨ s = 1 ∨ s = 2 := by omega
              rcases hs_or with rfl | rfl | rfl
              · have he := h_mem (.var .rowJ4 (clQ p + 10)) (by simp [clInitSymNoneExprs])
                rw [hrel_eval] at he
                simp only [RelExpr.evalNat, VarBase.idx, Nat.mul_zero, Nat.add_zero] at he
                rw [show m + clQ p + 10 + 4 * (T + m + k) + 0 =
                  m + 4 * (T + m + k) + (clQ p + 10) by omega, he]
                simp [clSymIdx]
              · have he := h_mem (.neg (.var .rowJ4 (clQ p + 11))) (by simp [clInitSymNoneExprs])
                rw [hrel_eval] at he
                simp only [RelExpr.evalNat, VarBase.idx, Nat.mul_zero, Nat.add_zero,
                  Bool.not_eq_true'] at he
                rw [show m + clQ p + 10 + 4 * (T + m + k) + 1 =
                  m + 4 * (T + m + k) + (clQ p + 11) by omega, he]
                simp [clSymIdx]
              · have he := h_mem (.neg (.var .rowJ4 (clQ p + 12))) (by simp [clInitSymNoneExprs])
                rw [hrel_eval] at he
                simp only [RelExpr.evalNat, VarBase.idx, Nat.mul_zero, Nat.add_zero,
                  Bool.not_eq_true'] at he
                rw [show m + clQ p + 10 + 4 * (T + m + k) + 2 =
                  m + 4 * (T + m + k) + (clQ p + 12) by omega, he]
                simp [clSymIdx]
    | succ t ih =>
        intro ht1
        have ht : t ≤ T := by omega
        have htl : t < T := by omega
        have hinv_t := ih ht
        have hrow_t := hrow_all t htl
        set R := clStride p m T
        set rb := m + t * R
        set rb1 := m + (t + 1) * R
        have hrb1_eq : rb1 = rb + R := by dsimp [rb1, rb]; rw [Nat.succ_mul, Nat.add_assoc]
        have hspec := clWindowStep_iterate_spec p xs T t ht
        set st := (SATCertificate.windowStep p)^[t] (0, (T, SATCertificate.initWindowCells xs T))
        set sym₀ := (st.2.2[st.2.1]?).getD none
        obtain ⟨hq_t, _, _, hlen_t, _⟩ := hspec
        set qo := SATCertificate.classifyTrans p st.1 sym₀
        have hcs0 : val (rb + clQ p + 0) = decide (sym₀ = clSymIdx 0) :=
          clRowInv_curSym ht (by decide) hxs_len hinv_t a rfl
            (hrow_t _ (by simp [clRowStepConstraints]))
        have hcs1 : val (rb + clQ p + 1) = decide (sym₀ = clSymIdx 1) :=
          clRowInv_curSym ht (by decide) hxs_len hinv_t a rfl
            (hrow_t _ (by simp [clRowStepConstraints]))
        have hcs2 : val (rb + clQ p + 2) = decide (sym₀ = clSymIdx 2) :=
          clRowInv_curSym ht (by decide) hxs_len hinv_t a rfl
            (hrow_t _ (by simp [clRowStepConstraints]))
        have hS_t : ∀ s < 3, val (rb + clQ p + s) = decide (sym₀ = clSymIdx s) := by
          intro s hs
          rcases s with _ | _ | _ | _
          · exact hcs0
          · exact hcs1
          · exact hcs2
          · omega
        have htr_mem : ∀ e ∈ clStepTransExprs p,
            (e.toFormula (clVarCount p m T) rb R 0 0).eval a = true := by
          intro e he; apply hrow_t
          simp only [clRowStepConstraints, List.mem_append, List.mem_map]
          exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨e, he, rfl⟩))))
        have hQ_next : ∀ q' < clQ p, val (rb1 + q') = decide (q' = qo.1) := by
          intro q' hq'
          have he := htr_mem _ (by
            simp only [clStepTransExprs, List.mem_append, List.mem_map, List.mem_range]
            exact Or.inl ⟨q', hq', rfl⟩)
          rw [hrel_eval, evalNat_iffR,
            clTransDisj_eval p _ val rb R st.1 sym₀ hq_t hinv_t.1 hS_t] at he
          simp only [RelExpr.evalNat, VarBase.idx, Nat.mul_zero, Nat.add_zero, beq_iff_eq] at he
          rw [hrb1_eq, he]
          apply Bool.eq_iff_iff.mpr
          simp only [beq_iff_eq, decide_eq_true_eq, qo]
          exact eq_comm
        have hm0 : val (rb + (clQ p + 3)) = decide (qo.2 = 1) := by
          have he := htr_mem (iffR (.var .row (clQ p + 3)) (clTransDisj p fun qo => qo.2 == 1))
            (by simp [clStepTransExprs])
          rw [hrel_eval, evalNat_iffR,
            clTransDisj_eval p _ val rb R st.1 sym₀ hq_t hinv_t.1 hS_t] at he
          simp only [RelExpr.evalNat, VarBase.idx, Nat.mul_zero, Nat.add_zero, beq_iff_eq] at he
          rw [he]; apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq, decide_eq_true_eq, qo]
        have hm1 : val (rb + (clQ p + 4)) = decide (qo.2 = 2) := by
          have he := htr_mem (iffR (.var .row (clQ p + 4)) (clTransDisj p fun qo => qo.2 == 2))
            (by simp [clStepTransExprs])
          rw [hrel_eval, evalNat_iffR,
            clTransDisj_eval p _ val rb R st.1 sym₀ hq_t hinv_t.1 hS_t] at he
          simp only [RelExpr.evalNat, VarBase.idx, Nat.mul_zero, Nat.add_zero, beq_iff_eq] at he
          rw [he]; apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq, decide_eq_true_eq, qo]
        have hm2 : val (rb + (clQ p + 5)) = decide (qo.2 ≠ 1 ∧ qo.2 ≠ 2) := by
          have he := htr_mem
            (iffR (.var .row (clQ p + 5)) (clTransDisj p fun qo => qo.2 != 1 && qo.2 != 2))
            (by simp [clStepTransExprs])
          rw [hrel_eval, evalNat_iffR,
            clTransDisj_eval p _ val rb R st.1 sym₀ hq_t hinv_t.1 hS_t] at he
          simp only [RelExpr.evalNat, VarBase.idx, Nat.mul_zero, Nat.add_zero, beq_iff_eq] at he
          rw [he]; apply Bool.eq_iff_iff.mpr
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, qo]
        have hw0 : val (rb + (clQ p + 6)) = decide (qo.2 = 3) := by
          have he := htr_mem (iffR (.var .row (clQ p + 6)) (clTransDisj p fun qo => qo.2 == 3))
            (by simp [clStepTransExprs])
          rw [hrel_eval, evalNat_iffR,
            clTransDisj_eval p _ val rb R st.1 sym₀ hq_t hinv_t.1 hS_t] at he
          simp only [RelExpr.evalNat, VarBase.idx, Nat.mul_zero, Nat.add_zero, beq_iff_eq] at he
          rw [he]; apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq, decide_eq_true_eq, qo]
        have hw1 : val (rb + (clQ p + 7)) = decide (qo.2 = 4) := by
          have he := htr_mem (iffR (.var .row (clQ p + 7)) (clTransDisj p fun qo => qo.2 == 4))
            (by simp [clStepTransExprs])
          rw [hrel_eval, evalNat_iffR,
            clTransDisj_eval p _ val rb R st.1 sym₀ hq_t hinv_t.1 hS_t] at he
          simp only [RelExpr.evalNat, VarBase.idx, Nat.mul_zero, Nat.add_zero, beq_iff_eq] at he
          rw [he]; apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq, decide_eq_true_eq, qo]
        have hw2 : val (rb + (clQ p + 8)) = decide (qo.2 = 5) := by
          have he := htr_mem (iffR (.var .row (clQ p + 8)) (clTransDisj p fun qo => qo.2 == 5))
            (by simp [clStepTransExprs])
          rw [hrel_eval, evalNat_iffR,
            clTransDisj_eval p _ val rb R st.1 sym₀ hq_t hinv_t.1 hS_t] at he
          simp only [RelExpr.evalNat, VarBase.idx, Nat.mul_zero, Nat.add_zero, beq_iff_eq] at he
          rw [he]; apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq, decide_eq_true_eq, qo]
        dsimp only [rb, R] at hm0 hm1 hm2 hw0 hw1 hw2
        have hpos_st : 1 ≤ st.2.1 ∧ st.2.1 + 1 < clW m T := by
          simp only [clW]; omega
        dsimp only [clRowInv]
        rw [Function.iterate_succ_apply']
        change (∀ q < clQ p, val (rb1 + q) = decide (q = (SATCertificate.windowStep p st).1)) ∧ _
        refine ⟨hQ_next, ?_, ?_⟩
        · intro j hjW
          simp only [SATCertificate.windowStep, show SATCertificate.classifyTrans p st.1
            ((st.2.2[st.2.1]?).getD none) = qo from rfl]
          rcases Nat.eq_zero_or_pos j with rfl | hjpos
          · have he := hrow_t ((clHeadZeroExpr p).toFormula (clVarCount p m T) rb R 0 0)
              (by dsimp only [rb, R]; simp [clRowStepConstraints])
            rw [hrel_eval, clHeadZeroExpr, evalNat_iffR, evalNat_disjR] at he
            dsimp only [rb, R] at he
            simp only [RelExpr.evalNat, VarBase.idx, Nat.mul_zero, Nat.add_zero, hm0, hm2,
              beq_iff_eq] at he
            have ha0 := hinv_t.2.1 0 hjW
            have ha1 := hinv_t.2.1 1 (by dsimp only [clW]; omega)
            rw [show rb + R + (clQ p + 9) = rb1 + clQ p + 9 + 4 * 0 by rw [hrb1_eq]; omega,
              show rb + (clQ p + 9) = rb + clQ p + 9 + 4 * 0 by omega,
              show rb + (clQ p + 13) = rb + clQ p + 9 + 4 * 1 by omega, ha0, ha1] at he
            rw [he]
            have hgoal := clHeadZero_eq st.2.1 qo.2 st.2.2 hpos_st.1
            dsimp only [qo, sym₀, st] at hgoal ⊢
            exact hgoal
          · rcases Nat.lt_or_ge j (clW m T - 1) with hjmid | hjlast
            · obtain ⟨k, hk, rfl⟩ : ∃ k < 2 * T + m, j = k + 1 :=
                ⟨j - 1, by simp only [clW] at hjmid; omega, by omega⟩
              have he := hrow_t _ (by
                simp only [clRowStepConstraints, List.mem_append, List.mem_map, List.mem_range]
                exact Or.inl (Or.inl (Or.inr ⟨k, hk, rfl⟩)))
              rw [hrel_eval, clHeadMidExpr, evalNat_iffR, evalNat_disjR, evalNat_disjR] at he
              have ha0 := hinv_t.2.1 k (by dsimp only [clW]; omega)
              have ha1 := hinv_t.2.1 (k + 1) hjW
              have ha2 := hinv_t.2.1 (k + 2) (by dsimp only [clW]; omega)
              simp only [RelExpr.evalNat, VarBase.idx, hm0, hm1, hm2, beq_iff_eq] at he
              rw [show rb + R + 4 * k + (clQ p + 13) =
                  rb1 + clQ p + 9 + 4 * (k + 1) by rw [hrb1_eq]; omega,
                show rb + 4 * k + (clQ p + 13) = rb + clQ p + 9 + 4 * (k + 1) by omega,
                show rb + 4 * k + (clQ p + 17) = rb + clQ p + 9 + 4 * (k + 2) by omega,
                show rb + 4 * k + (clQ p + 9) = rb + clQ p + 9 + 4 * k by omega,
                ha0, ha1, ha2] at he
              rw [he]
              have hgoal := clHeadMid_eq k st.2.1 qo.2 st.2.2 hpos_st.1
              dsimp only [qo, sym₀, st] at hgoal ⊢
              exact hgoal
            · have hj_eq : j = 2 * T + m + 1 := by simp only [clW] at hjW hjlast; omega
              subst hj_eq
              have he := hrow_t ((clHeadLastExpr p).toFormula (clVarCount p m T) rb R 0 (2 * T + m))
                (by dsimp only [rb, R]; simp [clRowStepConstraints])
              rw [hrel_eval, clHeadLastExpr, evalNat_iffR, evalNat_disjR] at he
              dsimp only [rb, R] at he
              have ha0 := hinv_t.2.1 (2 * T + m) (by dsimp only [clW]; omega)
              have ha1 := hinv_t.2.1 (2 * T + m + 1) hjW
              simp only [RelExpr.evalNat, VarBase.idx, hm1, hm2, beq_iff_eq] at he
              rw [show rb + R + 4 * (2 * T + m) + (clQ p + 13) =
                  rb1 + clQ p + 9 + 4 * (2 * T + m + 1) by rw [hrb1_eq]; omega,
                show rb + 4 * (2 * T + m) + (clQ p + 13) =
                  rb + clQ p + 9 + 4 * (2 * T + m + 1) by omega,
                show rb + 4 * (2 * T + m) + (clQ p + 9) =
                  rb + clQ p + 9 + 4 * (2 * T + m) by omega,
                ha0, ha1] at he
              rw [he]
              have hgoal := clHeadLast_eq (2 * T + m) st.2.1 qo.2 st.2.2
                (by simp only [clW] at hpos_st; omega)
              dsimp only [qo, sym₀, st] at hgoal ⊢
              exact hgoal
        · intro j hjW s hs
          simp only [SATCertificate.windowStep, show SATCertificate.classifyTrans p st.1
            ((st.2.2[st.2.1]?).getD none) = qo from rfl]
          have h_mem : ∀ e ∈ clSymCellExprs p,
              (e.toFormula (clVarCount p m T) rb R 0 j).eval a = true := by
            intro e he; apply hrow_t
            simp only [clRowStepConstraints, List.mem_append, List.mem_flatMap, List.mem_map,
              List.mem_range]
            exact Or.inr ⟨j, hjW, e, he, rfl⟩
          have hs_mem : s ∈ ([0, 1, 2] : List Nat) := by
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]; omega
          have he := h_mem _ (by simp only [clSymCellExprs, List.mem_map]; exact ⟨s, hs_mem, rfl⟩)
          rw [hrel_eval, evalNat_iffR] at he
          dsimp only [disjR] at he
          dsimp only [rb, R] at he
          simp only [RelExpr.evalNat, VarBase.idx, clBool_not_not_and_not,
            hw0, hw1, hw2, beq_iff_eq] at he
          rw [show rb + R + 4 * j + (clQ p + 10 + s) =
              rb1 + clQ p + 10 + 4 * j + s by rw [hrb1_eq]; omega,
            show rb + 4 * j + (clQ p + 9) = rb + clQ p + 9 + 4 * j by omega,
            show rb + 4 * j + (clQ p + 10 + s) = rb + clQ p + 10 + 4 * j + s by omega,
            hinv_t.2.1 j hjW, hinv_t.2.2 j hjW s hs] at he
          have hcells_j : j < st.2.2.length := by rw [hlen_t, hxs_len]; simp only [clW] at hjW; omega
          have hs_or : s = 0 ∨ s = 1 ∨ s = 2 := by omega
          rcases hs_or with rfl | rfl | rfl
          · rw [show clQ p + 6 + 0 = clQ p + 6 by omega, hw0] at he
            rw [he]
            have hgoal := clSymCell_eq j st.2.1 qo.2 0 st.2.2 hcells_j (by decide)
            dsimp only [qo, sym₀, st] at hgoal ⊢; exact hgoal
          · rw [show clQ p + 6 + 1 = clQ p + 7 by omega, hw1] at he
            rw [he]
            have hgoal := clSymCell_eq j st.2.1 qo.2 1 st.2.2 hcells_j (by decide)
            dsimp only [qo, sym₀, st] at hgoal ⊢; exact hgoal
          · rw [show clQ p + 6 + 2 = clQ p + 8 by omega, hw2] at he
            rw [he]
            have hgoal := clSymCell_eq j st.2.1 qo.2 2 st.2.2 hcells_j (by decide)
            dsimp only [qo, sym₀, st] at hgoal ⊢; exact hgoal
  have hinvT := hinv T (Nat.le_refl T)
  have hcurT := clRowInv_curSym (Nat.le_refl T) (by decide) hxs_len hinvT a rfl hfin_cs
  rw [hrel_eval, clAcceptExpr] at hfin_acc
  simp only [RelExpr.evalNat, evalNat_bigDisjR, VarBase.idx, Nat.add_zero, Bool.and_eq_true,
    List.any_eq_true, List.mem_map, List.mem_filter, List.mem_range] at hfin_acc
  obtain ⟨hc2, _, ⟨q, ⟨hqQ, hqacc⟩, rfl⟩, hqval⟩ := hfin_acc
  simp only [RelExpr.evalNat, VarBase.idx, Nat.add_zero] at hqval
  rw [show m + T * clStride p m T + (clQ p + 2) = m + T * clStride p m T + clQ p + 2 by omega,
    hcurT, decide_eq_true_eq] at hc2
  rw [hinvT.1 q hqQ, decide_eq_true_eq] at hqval
  refine ⟨hxs_len, (evaluate_eq_some_true_iff_clWindow p xs T).mpr ⟨hc2, ?_⟩⟩
  rw [← hqval]; exact hqacc

private def clAssignVal (p : Program) (xs : Word) (T v : Nat) : Bool :=
  if v < xs.length then xs.getD v false
  else
    let R := clStride p xs.length T
    let t := (v - xs.length) / R
    let off := (v - xs.length) % R
    let st := (SATCertificate.windowStep p)^[t] (0, (T, SATCertificate.initWindowCells xs T))
    let sym₀ := (st.2.2[st.2.1]?).getD none
    let qo := SATCertificate.classifyTrans p st.1 sym₀
    if off < clQ p then decide (off = st.1)
    else if off < clQ p + 9 then
      match off - clQ p with
      | 0 => decide (sym₀ = none)
      | 1 => decide (sym₀ = some false)
      | 2 => decide (sym₀ = some true)
      | 3 => decide (qo.2 = 1)
      | 4 => decide (qo.2 = 2)
      | 5 => decide (qo.2 ≠ 1 ∧ qo.2 ≠ 2)
      | 6 => decide (qo.2 = 3)
      | 7 => decide (qo.2 = 4)
      | _ => decide (qo.2 = 5)
    else
      let c := off - (clQ p + 9)
      let j := c / 4
      let r := c % 4
      if r = 0 then decide (j = st.2.1)
      else decide (st.2.2[j]? = some (clSymIdx (r - 1)))

private theorem clAssign_complete {p : Program} {m T : Nat} {xs : Word}
    (hxs : xs.length = m) (hev : BinaryMachine.evaluate p xs T = some true) :
    FiniteSearch.Satisfiable (clFormula p m T) := by
  subst hxs
  let a : Fin (clVarCount p xs.length T) → Bool := fun i => clAssignVal p xs T i.1
  refine ⟨a, ?_⟩
  let val : Nat → Bool := fun v => if hv : v < clVarCount p xs.length T then a ⟨v, hv⟩ else false
  have hval_lt : ∀ v < clVarCount p xs.length T, val v = clAssignVal p xs T v := by
    intro v hv; simp [val, a, hv]
  have hrow_val : ∀ t ≤ T, ∀ off < clStride p xs.length T,
      val (xs.length + t * clStride p xs.length T + off) =
        clAssignVal p xs T (xs.length + t * clStride p xs.length T + off) := by
    intro t ht off hoff
    exact hval_lt _ (cl_idx_lt ht hoff)
  have hxs_v : ∀ i (hi : i < xs.length), val i = xs[i]'hi := by
    intro i hi
    rw [hval_lt i (Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _))]
    simp [clAssignVal, hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem]
  have hdiv_mod : ∀ t off, off < clStride p xs.length T →
      (xs.length + t * clStride p xs.length T + off - xs.length) / clStride p xs.length T = t ∧
      (xs.length + t * clStride p xs.length T + off - xs.length) % clStride p xs.length T = off := by
    intro t off hoff
    have hsub : xs.length + t * clStride p xs.length T + off - xs.length =
        off + t * clStride p xs.length T := by omega
    have hRpos : 0 < clStride p xs.length T := by dsimp [clStride, clQ, clW]; omega
    rw [hsub, Nat.add_mul_div_right _ _ hRpos,
      Nat.div_eq_of_lt hoff, Nat.zero_add,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hoff]
    exact ⟨rfl, rfl⟩
  have hinv_a : ∀ t ≤ T, clRowInv p xs.length T xs val t := by
    intro t ht
    set R := clStride p xs.length T
    set st := (SATCertificate.windowStep p)^[t] (0, (T, SATCertificate.initWindowCells xs T))
    refine ⟨?_, ?_, ?_⟩
    · intro q hq
      have hoff : q < R := by dsimp [R, clStride]; omega
      rw [hrow_val t ht q hoff]
      obtain ⟨hd, hm⟩ := hdiv_mod t q hoff
      have hn : ¬ xs.length + t * R + q < xs.length := by omega
      dsimp only [R] at hn hd hm ⊢
      simp only [clAssignVal, hn, hd, hm, hq, ↓reduceIte]
    · intro j hjW
      have hoff : clQ p + 9 + 4 * j < R := by dsimp [R, clStride]; omega
      rw [show xs.length + t * R + clQ p + 9 + 4 * j =
          xs.length + t * R + (clQ p + 9 + 4 * j) by omega, hrow_val t ht _ hoff]
      obtain ⟨hd, hm⟩ := hdiv_mod t (clQ p + 9 + 4 * j) hoff
      have hn1 : ¬ xs.length + t * R + (clQ p + 9 + 4 * j) < xs.length := by omega
      have hn2 : ¬ clQ p + 9 + 4 * j < clQ p := by omega
      have hn3 : ¬ clQ p + 9 + 4 * j < clQ p + 9 := by omega
      have hj4 : (clQ p + 9 + 4 * j - (clQ p + 9)) / 4 = j := by omega
      have hr4 : (clQ p + 9 + 4 * j - (clQ p + 9)) % 4 = 0 := by omega
      dsimp only [R] at hn1 hd hm ⊢
      simp only [clAssignVal, hn1, hn2, hn3, hd, hm, hj4, hr4, ↓reduceIte]
    · intro j hjW s hs
      have hoff : clQ p + 10 + 4 * j + s < R := by dsimp [R, clStride]; omega
      rw [show xs.length + t * R + clQ p + 10 + 4 * j + s =
          xs.length + t * R + (clQ p + 10 + 4 * j + s) by omega, hrow_val t ht _ hoff]
      obtain ⟨hd, hm⟩ := hdiv_mod t (clQ p + 10 + 4 * j + s) hoff
      have hn1 : ¬ xs.length + t * R + (clQ p + 10 + 4 * j + s) < xs.length := by omega
      have hn2 : ¬ clQ p + 10 + 4 * j + s < clQ p := by omega
      have hn3 : ¬ clQ p + 10 + 4 * j + s < clQ p + 9 := by omega
      have hj4 : (clQ p + 10 + 4 * j + s - (clQ p + 9)) / 4 = j := by omega
      have hr4 : (clQ p + 10 + 4 * j + s - (clQ p + 9)) % 4 = s + 1 := by omega
      have hne0 : ¬ s + 1 = 0 := by omega
      dsimp only [R] at hn1 hd hm ⊢
      simp only [clAssignVal, hn1, hn2, hn3, hd, hm, hj4, hr4, hne0, ↓reduceIte,
        Nat.add_sub_cancel]
  have hrel_eval : ∀ (e : RelExpr) rowBase i j,
      (e.toFormula (clVarCount p xs.length T) rowBase (clStride p xs.length T) i j).eval a =
        e.evalNat val rowBase (clStride p xs.length T) i j :=
    fun e rb i j => RelExpr.toFormula_eval a rb (clStride p xs.length T) i j e
  have hcur_a : ∀ t ≤ T, ∀ s < 3,
      (clCurSymConstraint p xs.length T (xs.length + t * clStride p xs.length T) s).eval a = true := by
    intro t ht s hs
    have hinv := hinv_a t ht
    have hspec := clWindowStep_iterate_spec p xs T t ht
    set st := (SATCertificate.windowStep p)^[t] (0, (T, SATCertificate.initWindowCells xs T))
    set R := clStride p xs.length T
    have hpos_W : st.2.1 < clW xs.length T := by simp only [clW]; omega
    have hpos_cells : st.2.1 < st.2.2.length := by rw [hspec.2.2.2.1]; simp only [clW] at hpos_W; omega
    have hoff : clQ p + s < R := by dsimp [R, clStride]; omega
    have hv_lhs : val (xs.length + t * R + clQ p + s) =
        decide ((st.2.2[st.2.1]?).getD none = clSymIdx s) := by
      rw [show xs.length + t * R + clQ p + s = xs.length + t * R + (clQ p + s) by omega,
        hrow_val t ht _ hoff]
      obtain ⟨hd, hm⟩ := hdiv_mod t (clQ p + s) hoff
      have hn1 : ¬ xs.length + t * R + (clQ p + s) < xs.length := by omega
      have hn2 : ¬ clQ p + s < clQ p := by omega
      have hp3 : clQ p + s < clQ p + 9 := by omega
      have hsub : clQ p + s - clQ p = s := by omega
      dsimp only [R] at hn1 hd hm ⊢
      simp only [clAssignVal, hn1, hn2, hp3, hd, hm, hsub, ↓reduceIte]
      rcases s with _ | _ | _ | _ <;> first | omega | rfl
    have eval_mk_val : ∀ v, (mkVar v).eval a = val v := fun v => eval_mkVar a v
    dsimp only [clCurSymConstraint]
    rw [eval_iffF, eval_mk_val, hv_lhs, eval_bigDisj, beq_iff_eq]
    dsimp only [R]
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, List.mem_map, List.mem_range]
    constructor
    · intro heq
      refine ⟨_, ⟨st.2.1, hpos_W, rfl⟩, ?_⟩
      rw [List.getElem?_eq_getElem hpos_cells, Option.getD_some] at heq
      simp [FiniteSearch.Formula.eval, eval_mk_val, hinv.2.1 st.2.1 hpos_W,
        hinv.2.2 st.2.1 hpos_W s hs, List.getElem?_eq_getElem hpos_cells, heq, st]
    · rintro ⟨_, ⟨j, hjW, rfl⟩, hd⟩
      simp only [FiniteSearch.Formula.eval, eval_mk_val,
        Bool.and_eq_true, hinv.2.1 j hjW, hinv.2.2 j hjW s hs, decide_eq_true_eq] at hd
      rw [hd.1] at hd
      rw [List.getElem?_eq_getElem hpos_cells] at hd ⊢
      rw [Option.some.inj hd.2]
      simp [st]
  rw [clFormula, eval_bigConj, List.all_eq_true]
  intro c hc
  simp only [clConstraints, List.mem_append, List.mem_flatMap, List.mem_range,
    List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hc
  rcases hc with (hc_init | ⟨t, ht, hc_row⟩) | (rfl | rfl)
  · have hinv0 := hinv_a 0 (Nat.zero_le T)
    simp only [clRowInv, Nat.zero_mul, Nat.add_zero, Function.iterate_zero, id] at hinv0
    simp only [clInitConstraints, clInitStateExprs, List.mem_append, List.mem_map,
      List.mem_flatMap, List.mem_range, List.mem_cons, List.mem_singleton, List.not_mem_nil,
      or_false] at hc_init
    rcases hc_init with ((((((⟨_, ⟨q, hq, rfl⟩, rfl⟩ | ⟨j, hjT, rfl⟩) | rfl) | ⟨k, hk, rfl⟩) |
        ⟨j, hjT, e, he, rfl⟩) | ⟨i, hi, e, he, rfl⟩) | ⟨k, hk, e, he, rfl⟩)
    · rw [hrel_eval]
      rcases Nat.eq_zero_or_pos q with rfl | hqp
      · have h0 := hinv0.1 0 hq
        rw [Nat.add_zero] at h0
        simp [RelExpr.evalNat, VarBase.idx, h0]
      · simp [RelExpr.evalNat, VarBase.idx, beq_false_of_ne (Nat.ne_of_gt hqp), hinv0.1 q hq,
          Nat.ne_of_gt hqp]
    · rw [hrel_eval]
      have hh := hinv0.2.1 j (by simp [clW]; omega)
      rw [show xs.length + clQ p + 9 + 4 * j = xs.length + 4 * j + (clQ p + 9) by omega] at hh
      simp [clInitHeadFalseExpr, RelExpr.evalNat, VarBase.idx, hh, Nat.ne_of_lt hjT]
    · rw [hrel_eval]
      have hh := hinv0.2.1 T (by simp [clW]; omega)
      rw [show xs.length + clQ p + 9 + 4 * T = xs.length + 4 * T + (clQ p + 9) by omega] at hh
      simp [clInitHeadTrueExpr, RelExpr.evalNat, VarBase.idx, hh]
    · rw [hrel_eval]
      have hh := hinv0.2.1 (T + 1 + k) (by simp [clW]; omega)
      rw [show xs.length + clQ p + 9 + 4 * (T + 1 + k) =
        xs.length + 4 * (T + 1 + k) + (clQ p + 9) by omega] at hh
      simp [clInitHeadFalseExpr, RelExpr.evalNat, VarBase.idx, hh, show T + 1 + k ≠ T by omega]
    · rw [hrel_eval]
      have hget : getElem? (SATCertificate.initWindowCells xs T) j = some none := by
        simp [SATCertificate.initWindowCells, List.getElem?_append_left, hjT]
      have hjW : j < clW xs.length T := by simp [clW]; omega
      simp only [clInitSymNoneExprs, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at he
      rcases he with rfl | rfl | rfl
      · have hs := hinv0.2.2 j hjW 0 (by decide)
        rw [show xs.length + clQ p + 10 + 4 * j + 0 = xs.length + 4 * j + (clQ p + 10) by omega] at hs
        simp [RelExpr.evalNat, VarBase.idx, hs, hget, clSymIdx]
      · have hs := hinv0.2.2 j hjW 1 (by decide)
        rw [show xs.length + clQ p + 10 + 4 * j + 1 = xs.length + 4 * j + (clQ p + 11) by omega] at hs
        simp [RelExpr.evalNat, VarBase.idx, hs, hget, clSymIdx]
      · have hs := hinv0.2.2 j hjW 2 (by decide)
        rw [show xs.length + clQ p + 10 + 4 * j + 2 = xs.length + 4 * j + (clQ p + 12) by omega] at hs
        simp [RelExpr.evalNat, VarBase.idx, hs, hget, clSymIdx]
    · rw [hrel_eval]
      have hget : getElem? (SATCertificate.initWindowCells xs T) (T + i) = some (some (xs[i]'hi)) := by
        simp [SATCertificate.initWindowCells, List.getElem?_append_right, List.getElem?_append_left, hi]
      have hjW : T + i < clW xs.length T := by simp [clW]; omega
      simp only [clInitSymVarExprs, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at he
      rcases he with rfl | rfl | rfl
      · have hs := hinv0.2.2 (T + i) hjW 0 (by decide)
        rw [show xs.length + clQ p + 10 + 4 * (T + i) + 0 =
          xs.length + 4 * (T + i) + (clQ p + 10) by omega] at hs
        simp [RelExpr.evalNat, VarBase.idx, hs, hget, clSymIdx]
      · have hs := hinv0.2.2 (T + i) hjW 1 (by decide)
        rw [show xs.length + clQ p + 10 + 4 * (T + i) + 1 =
          xs.length + 4 * (T + i) + (clQ p + 11) by omega] at hs
        rw [evalNat_iffR]
        simp only [RelExpr.evalNat, VarBase.idx, Nat.mul_zero, Nat.add_zero, hs, hxs_v i hi,
          hget, clSymIdx, beq_iff_eq]
        cases xs[i]'hi <;> rfl
      · have hs := hinv0.2.2 (T + i) hjW 2 (by decide)
        rw [show xs.length + clQ p + 10 + 4 * (T + i) + 2 =
          xs.length + 4 * (T + i) + (clQ p + 12) by omega] at hs
        rw [evalNat_iffR]
        simp only [RelExpr.evalNat, VarBase.idx, Nat.mul_zero, Nat.add_zero, hs, hxs_v i hi,
          hget, clSymIdx, beq_iff_eq]
        cases xs[i]'hi <;> rfl
    · rw [hrel_eval]
      have hget : getElem? (SATCertificate.initWindowCells xs T) (T + xs.length + k) = some none := by
        rw [SATCertificate.initWindowCells, List.getElem?_append_right (by simp)]
        simp [hk]
      have hjW : T + xs.length + k < clW xs.length T := by simp [clW]; omega
      simp only [clInitSymNoneExprs, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at he
      rcases he with rfl | rfl | rfl
      · have hs := hinv0.2.2 (T + xs.length + k) hjW 0 (by decide)
        rw [show xs.length + clQ p + 10 + 4 * (T + xs.length + k) + 0 =
          xs.length + 4 * (T + xs.length + k) + (clQ p + 10) by omega] at hs
        simp [RelExpr.evalNat, VarBase.idx, hs, hget, clSymIdx]
      · have hs := hinv0.2.2 (T + xs.length + k) hjW 1 (by decide)
        rw [show xs.length + clQ p + 10 + 4 * (T + xs.length + k) + 1 =
          xs.length + 4 * (T + xs.length + k) + (clQ p + 11) by omega] at hs
        simp [RelExpr.evalNat, VarBase.idx, hs, hget, clSymIdx]
      · have hs := hinv0.2.2 (T + xs.length + k) hjW 2 (by decide)
        rw [show xs.length + clQ p + 10 + 4 * (T + xs.length + k) + 2 =
          xs.length + 4 * (T + xs.length + k) + (clQ p + 12) by omega] at hs
        simp [RelExpr.evalNat, VarBase.idx, hs, hget, clSymIdx]
  · set R := clStride p xs.length T
    set rb := xs.length + t * R
    set rb1 := xs.length + (t + 1) * R
    have hrb1_eq : rb1 = rb + R := by dsimp [rb1, rb]; rw [Nat.succ_mul, Nat.add_assoc]
    have htT : t ≤ T := Nat.le_of_lt ht
    have hinv_t := hinv_a t htT
    have hinv_t1 := hinv_a (t + 1) ht
    have hspec := clWindowStep_iterate_spec p xs T t htT
    set st := (SATCertificate.windowStep p)^[t] (0, (T, SATCertificate.initWindowCells xs T))
    set sym₀ := (st.2.2[st.2.1]?).getD none
    set qo := SATCertificate.classifyTrans p st.1 sym₀
    have hS_t : ∀ s < 3, val (rb + clQ p + s) = decide (sym₀ = clSymIdx s) := by
      intro s hs
      have hoff : clQ p + s < R := by dsimp [R, clStride]; omega
      rw [show rb + clQ p + s = xs.length + t * R + (clQ p + s) by omega, hrow_val t htT _ hoff]
      obtain ⟨hd, hm⟩ := hdiv_mod t (clQ p + s) hoff
      have hn1 : ¬ xs.length + t * R + (clQ p + s) < xs.length := by omega
      have hn2 : ¬ clQ p + s < clQ p := by omega
      have hp3 : clQ p + s < clQ p + 9 := by omega
      have hsub : clQ p + s - clQ p = s := by omega
      dsimp only [R] at hn1 hd hm ⊢
      simp only [clAssignVal, hn1, hn2, hp3, hd, hm, hsub, ↓reduceIte]
      rcases s with _ | _ | _ | _ <;> first | omega | rfl
    have hmo_fn : ∀ idx, 3 ≤ idx → idx ≤ 8 →
        val (rb + (clQ p + idx)) = match idx with
          | 3 => decide (qo.2 = 1) | 4 => decide (qo.2 = 2)
          | 5 => decide (qo.2 ≠ 1 ∧ qo.2 ≠ 2) | 6 => decide (qo.2 = 3)
          | 7 => decide (qo.2 = 4) | _ => decide (qo.2 = 5) := by
      intro idx h3 h8
      have hoff : clQ p + idx < R := by dsimp [R, clStride]; omega
      rw [show rb + (clQ p + idx) = xs.length + t * R + (clQ p + idx) by omega,
        hrow_val t htT _ hoff]
      obtain ⟨hd, hm⟩ := hdiv_mod t (clQ p + idx) hoff
      have hn1 : ¬ xs.length + t * R + (clQ p + idx) < xs.length := by omega
      have hn2 : ¬ clQ p + idx < clQ p := by omega
      have hp3 : clQ p + idx < clQ p + 9 := by omega
      have hsub : clQ p + idx - clQ p = idx := by omega
      dsimp only [R] at hn1 hd hm ⊢
      simp only [clAssignVal, hn1, hn2, hp3, hd, hm, hsub, ↓reduceIte]
      rcases idx with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> first | omega | rfl
    have hm0 := hmo_fn 3 (by decide) (by decide)
    have hm1 := hmo_fn 4 (by decide) (by decide)
    have hm2 := hmo_fn 5 (by decide) (by decide)
    have hw0 := hmo_fn 6 (by decide) (by decide)
    have hw1 := hmo_fn 7 (by decide) (by decide)
    have hw2 := hmo_fn 8 (by decide) (by decide)
    dsimp only [rb, R] at hm0 hm1 hm2 hw0 hw1 hw2
    simp only [clRowStepConstraints, List.mem_append, List.mem_cons, List.mem_singleton,
      List.not_mem_nil, or_false, List.mem_map, List.mem_flatMap, List.mem_range] at hc_row
    rcases hc_row with ((((((rfl | rfl | rfl) | ⟨e, he, rfl⟩) | rfl) | ⟨k, hk, rfl⟩) | rfl) |
        ⟨j, hjW, e, he, rfl⟩)
    · exact hcur_a t htT 0 (by decide)
    · exact hcur_a t htT 1 (by decide)
    · exact hcur_a t htT 2 (by decide)
    · rw [hrel_eval]
      simp only [clStepTransExprs, List.mem_append, List.mem_map, List.mem_range,
        List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
      rcases he with ⟨q', hq', rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [evalNat_iffR, clTransDisj_eval p _ val rb R st.1 sym₀ hspec.1 hinv_t.1 hS_t]
        have hq'_v := hinv_t1.1 q' hq'
        simp only [Function.iterate_succ_apply', SATCertificate.windowStep] at hq'_v
        simp only [RelExpr.evalNat, VarBase.idx, Nat.mul_zero, Nat.add_zero, beq_iff_eq]
        rw [show rb + R + q' = rb1 + q' by rw [hrb1_eq], hq'_v]
        apply Bool.eq_iff_iff.mpr
        simp only [beq_iff_eq, decide_eq_true_eq, qo, sym₀, st]
        exact eq_comm
      all_goals
        rw [evalNat_iffR, clTransDisj_eval p _ val rb R st.1 sym₀ hspec.1 hinv_t.1 hS_t]
        dsimp only [rb, R]
        simp only [RelExpr.evalNat, VarBase.idx, hm0, hm1, hm2, hw0, hw1, hw2,
          Nat.mul_zero, Nat.add_zero]
        rw [beq_iff_eq]
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, beq_iff_eq, qo]
    · rw [hrel_eval, clHeadZeroExpr, evalNat_iffR, evalNat_disjR]
      have hpos_st : 1 ≤ st.2.1 ∧ st.2.1 + 1 < clW xs.length T := by
        simp only [clW]; omega
      have hhd_v := hinv_t1.2.1 0 (by dsimp only [clW]; omega)
      simp only [Function.iterate_succ_apply', SATCertificate.windowStep] at hhd_v
      simp only [RelExpr.evalNat, VarBase.idx, Nat.mul_zero, Nat.add_zero, hm0, hm2, beq_iff_eq]
      rw [show rb + R + (clQ p + 9) = rb1 + clQ p + 9 + 4 * 0 by rw [hrb1_eq]; omega,
        show rb + (clQ p + 9) = rb + clQ p + 9 + 4 * 0 by omega,
        show rb + (clQ p + 13) = rb + clQ p + 9 + 4 * 1 by omega,
        hhd_v, hinv_t.2.1 0 (by dsimp only [clW]; omega), hinv_t.2.1 1 (by dsimp only [clW]; omega)]
      have hgoal := (clHeadZero_eq st.2.1 qo.2 st.2.2 hpos_st.1).symm
      dsimp only [qo, sym₀, st] at hgoal ⊢; exact hgoal
    · rw [hrel_eval, clHeadMidExpr, evalNat_iffR, evalNat_disjR, evalNat_disjR]
      have hpos_st : 1 ≤ st.2.1 ∧ st.2.1 + 1 < clW xs.length T := by
        simp only [clW]; omega
      have hhd_v := hinv_t1.2.1 (k + 1) (by dsimp only [clW]; omega)
      simp only [Function.iterate_succ_apply', SATCertificate.windowStep] at hhd_v
      simp only [RelExpr.evalNat, VarBase.idx, hm0, hm1, hm2, beq_iff_eq]
      rw [show rb + R + 4 * k + (clQ p + 13) = rb1 + clQ p + 9 + 4 * (k + 1) by rw [hrb1_eq]; omega,
        show rb + 4 * k + (clQ p + 13) = rb + clQ p + 9 + 4 * (k + 1) by omega,
        show rb + 4 * k + (clQ p + 17) = rb + clQ p + 9 + 4 * (k + 2) by omega,
        show rb + 4 * k + (clQ p + 9) = rb + clQ p + 9 + 4 * k by omega,
        hhd_v, hinv_t.2.1 k (by dsimp only [clW]; omega),
        hinv_t.2.1 (k + 1) (by dsimp only [clW]; omega), hinv_t.2.1 (k + 2) (by dsimp only [clW]; omega)]
      have hgoal := (clHeadMid_eq k st.2.1 qo.2 st.2.2 hpos_st.1).symm
      dsimp only [qo, sym₀, st] at hgoal ⊢; exact hgoal
    · rw [hrel_eval, clHeadLastExpr, evalNat_iffR, evalNat_disjR]
      have hpos_st : 1 ≤ st.2.1 ∧ st.2.1 + 1 < clW xs.length T := by
        simp only [clW]; omega
      have hhd_v := hinv_t1.2.1 (2 * T + xs.length + 1) (by dsimp only [clW]; omega)
      simp only [Function.iterate_succ_apply', SATCertificate.windowStep] at hhd_v
      simp only [RelExpr.evalNat, VarBase.idx, hm1, hm2, beq_iff_eq]
      rw [show rb + R + 4 * (2 * T + xs.length) + (clQ p + 13) =
          rb1 + clQ p + 9 + 4 * (2 * T + xs.length + 1) by rw [hrb1_eq]; omega,
        show rb + 4 * (2 * T + xs.length) + (clQ p + 13) =
          rb + clQ p + 9 + 4 * (2 * T + xs.length + 1) by omega,
        show rb + 4 * (2 * T + xs.length) + (clQ p + 9) =
          rb + clQ p + 9 + 4 * (2 * T + xs.length) by omega,
        hhd_v, hinv_t.2.1 (2 * T + xs.length) (by dsimp only [clW]; omega),
        hinv_t.2.1 (2 * T + xs.length + 1) (by dsimp only [clW]; omega)]
      have hgoal := (clHeadLast_eq (2 * T + xs.length) st.2.1 qo.2 st.2.2
        (by simp only [clW] at hpos_st; omega)).symm
      dsimp only [qo, sym₀, st] at hgoal ⊢; exact hgoal
    · simp only [clSymCellExprs, List.mem_map, List.mem_cons, List.mem_singleton,
        List.not_mem_nil, or_false] at he
      obtain ⟨s, hs_mem, rfl⟩ := he
      have hs : s < 3 := by rcases hs_mem with rfl | rfl | rfl <;> omega
      rw [hrel_eval, evalNat_iffR]
      dsimp only [disjR]
      simp only [RelExpr.evalNat, VarBase.idx, Nat.mul_zero, Nat.add_zero,
        clBool_not_not_and_not, hw0, hw1, hw2, beq_iff_eq]
      have hsym_v := hinv_t1.2.2 j hjW s hs
      simp only [Function.iterate_succ_apply', SATCertificate.windowStep] at hsym_v
      dsimp only [rb, R]
      have hadd1 : xs.length + t * clStride p xs.length T + clStride p xs.length T +
          4 * j + (clQ p + 10 + s) =
          xs.length + (t + 1) * clStride p xs.length T + clQ p + 10 + 4 * j + s := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      rw [hadd1,
        show xs.length + t * clStride p xs.length T + 4 * j + (clQ p + 9) =
          xs.length + t * clStride p xs.length T + clQ p + 9 + 4 * j by omega,
        show xs.length + t * clStride p xs.length T + 4 * j + (clQ p + 10 + s) =
          xs.length + t * clStride p xs.length T + clQ p + 10 + 4 * j + s by omega,
        hsym_v, hinv_t.2.1 j hjW, hinv_t.2.2 j hjW s hs]
      have hcells_j : j < st.2.2.length := by
        rw [hspec.2.2.2.1]; simp only [clW] at hjW; omega
      have hs_or : s = 0 ∨ s = 1 ∨ s = 2 := by omega
      rcases hs_or with rfl | rfl | rfl
      · rw [show clQ p + 6 + 0 = clQ p + 6 by omega, hw0]
        have hgoal := (clSymCell_eq j st.2.1 qo.2 0 st.2.2 hcells_j (by decide)).symm
        dsimp only [qo, sym₀, st] at hgoal ⊢; exact hgoal
      · rw [show clQ p + 6 + 1 = clQ p + 7 by omega, hw1]
        have hgoal := (clSymCell_eq j st.2.1 qo.2 1 st.2.2 hcells_j (by decide)).symm
        dsimp only [qo, sym₀, st] at hgoal ⊢; exact hgoal
      · rw [show clQ p + 6 + 2 = clQ p + 8 by omega, hw2]
        have hgoal := (clSymCell_eq j st.2.1 qo.2 2 st.2.2 hcells_j (by decide)).symm
        dsimp only [qo, sym₀, st] at hgoal ⊢; exact hgoal
  · exact hcur_a T (Nat.le_refl T) 2 (by decide)
  · obtain ⟨hc2, hacc⟩ := (evaluate_eq_some_true_iff_clWindow p xs T).mp hev
    have hinvT := hinv_a T (Nat.le_refl T)
    have hspecT := clWindowStep_iterate_spec p xs T T (Nat.le_refl T)
    set stT := (SATCertificate.windowStep p)^[T] (0, (T, SATCertificate.initWindowCells xs T))
    set R := clStride p xs.length T
    have hoff2 : clQ p + 2 < R := by dsimp [R, clStride]; omega
    have hval2 : val (xs.length + T * R + (clQ p + 2)) = true := by
      rw [hrow_val T (Nat.le_refl T) (clQ p + 2) hoff2]
      obtain ⟨hd, hm⟩ := hdiv_mod T (clQ p + 2) hoff2
      have hn1 : ¬ xs.length + T * R + (clQ p + 2) < xs.length := by omega
      have hn2 : ¬ clQ p + 2 < clQ p := by omega
      have hp3 : clQ p + 2 < clQ p + 9 := by omega
      have hsub : clQ p + 2 - clQ p = 2 := by omega
      dsimp only [R] at hn1 hd hm ⊢
      simp only [clAssignVal, hn1, hn2, hp3, hd, hm, hsub, ↓reduceIte]
      simpa using hc2
    rw [hrel_eval, clAcceptExpr]
    simp only [RelExpr.evalNat, evalNat_bigDisjR, VarBase.idx, Nat.add_zero, Bool.and_eq_true,
      List.any_eq_true, List.mem_map, List.mem_filter, List.mem_range]
    refine ⟨hval2, _, ⟨stT.1, ⟨hspecT.1, hacc⟩, rfl⟩, ?_⟩
    dsimp only [R]
    simp only [RelExpr.evalNat, VarBase.idx, hinvT.1 stT.1 hspecT.1]
    exact decide_eq_true rfl

/-- Direct Cook–Levin satisfiability equivalence: `clFormula p m T` is satisfiable
if and only if some `m`-bit word `xs` causes `BinaryMachine.evaluate p xs T = some true`. -/
theorem clFormula_satisfiable_iff (p : Program) (m T : Nat) :
    FiniteSearch.Satisfiable (clFormula p m T) ↔
      ∃ xs : Word, xs.length = m ∧ BinaryMachine.evaluate p xs T = some true := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨_, clFormula_eval_sound a ha⟩
  · rintro ⟨xs, hlen, hev⟩
    exact clAssign_complete hlen hev

/-- Witness extraction from any full bitvector assignment satisfying `clFormula p m T`:
the `m`-bit prefix `bs.take m` is accepted by `p` within `T` steps. -/
theorem clFormula_eval_extract_take {p : Program} {m T : Nat} {bs : Word}
    (hbs : bs.length = clVarCount p m T)
    (heval : (clFormula p m T).eval (fun i => bs.getD i.1 false) = true) :
    (bs.take m).length = m ∧ BinaryMachine.evaluate p (bs.take m) T = some true := by
  have hm_le : m ≤ bs.length := by rw [hbs]; dsimp [clVarCount]; omega
  obtain ⟨hlen, hev⟩ := clFormula_eval_sound (fun i => bs.getD i.1 false) heval
  have heq : List.ofFn (fun i : Fin m =>
      bs.getD i.1 false) = bs.take m := by
    refine List.ext_getElem (by simp [List.length_take, hm_le]) fun i hi1 hi2 => ?_
    have him : i < m := by simpa using hi1
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (Nat.lt_of_lt_of_le him hm_le),
      List.getElem_take]
  simp only [List.getD_eq_getElem?_getD] at heq
  refine ⟨by simpa [List.length_take] using hm_le, ?_⟩
  rw [← heq]; exact hev

end PNP.ClockedGSTRefuter


