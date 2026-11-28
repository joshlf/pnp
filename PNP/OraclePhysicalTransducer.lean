import PNP.OracleCircuitVerifier
import PNP.RegisterMachineBlock

/-!
# Physical 2-Tape Oracle Tableau Transducer and Unconditional Class Separation

This module discharges `HasOracleTableauTransducer` (Part 3) unconditionally by
constructing a physical 2-tape `OracleTapeMachine` transducer that transforms any input
`x: Word` into `OracleCircuit.encode (compileOracleVerifier e_V c_V k_V c_w k_w x)` on
Tape 1 with a blank Tape 2 within polynomial steps (maintaining scalar unary registers
bounded by `poly(|x|)` on Tape 2 while streaming encoded circuit bits onto Tape 1),
and then executes relocated `decodeProgram e_sat`.

Consequently, this module establishes unconditionally:
1. `hasOracleTableauTransducer: HasOracleTableauTransducer`
2. `inPA_satBool_iff`, `inPA_oracleCircuitSat_iff`, and `collapsingOracle_iff`
   (`InPA A (satBool A) ↔ ∀ L, InNPA A L → InPA A L`)
3. `no_uniform_class_collapsing_solver_unconditional` (class-level contravariant non-uniformity (`O09`))
-/

namespace PNP.OraclePhysicalTransducer

open PNP.OracleCircuit
open PNP.OracleTapeMachine
open PNP.CircuitClosureOracle
open PNP.CircuitClosureCollapse
open PNP.OracleComplexityClasses
open PNP.OracleCircuitVerifier
open PNP.BinaryBlock
open PNP.RegisterMachineBlock
open PNP.ClockedSearch

set_option linter.unusedSimpArgs false
set_option Elab.async false

/-! ## Section 1: Two-Tape `OBlock` Combinators, Embeddings, and Streaming Gadgets -/

private structure OBlock (k : Nat) where
  len : Nat
  rows : Nat → (Fin k → Nat) → Program
  rows_length : ∀ base exits, (rows base exits).length = len

private def oEntry {k : Nat} (B : OBlock k) (base : Nat) (exits : Fin k → Nat) : Nat :=
  if B.len = 0 then (if h : 0 < k then exits ⟨0, h⟩ else base) else base

@[simp] private theorem oEntry_of_pos {k : Nat} {B : OBlock k} (h : 0 < B.len) (base : Nat)
    (exits : Fin k → Nat) : oEntry B base exits = base := by
  simp [oEntry, Nat.ne_of_gt h]

private def OInstalled {k : Nat} (B : OBlock k) (p : Program) (base : Nat)
    (exits : Fin k → Nat) : Prop :=
  (∀ i : Fin k, exits i < p.length) ∧ base + B.len ≤ p.length ∧
  ∀ j < B.len, GetElem?.getElem? p (base + j) = GetElem?.getElem? (B.rows base exits) j

private theorem OInstalled.entry_lt {k : Nat} {B : OBlock k} {p : Program} {base : Nat}
    {exits : Fin k → Nat} (h : OInstalled B p base exits) (hne : 0 < k ∨ 0 < B.len) :
    oEntry B base exits < p.length := by
  obtain ⟨he, hb, _⟩ := h; unfold oEntry; split
  · split
    · exact he _
    · rcases hne with _ | _ <;> omega
  · omega

private def OBlock.nop : OBlock 1 := ⟨0, fun _ _ => [], fun _ _ => rfl⟩

@[simp] private theorem OBlock.nop_len : OBlock.nop.len = 0 := rfl
@[simp] private theorem oEntry_nop (base : Nat) (exits : Fin 1 → Nat) :
    oEntry OBlock.nop base exits = exits 0 := rfl

private def OBlock.retarget {m k : Nat} (B : OBlock m) (f : Fin m → Fin k) : OBlock k :=
  ⟨B.len, fun base exits => B.rows base (fun i => exits (f i)), fun _ _ => B.rows_length _ _⟩

@[simp] private theorem OBlock.retarget_len {m k : Nat} (B : OBlock m) (f : Fin m → Fin k) :
    (B.retarget f).len = B.len := rfl

private theorem OInstalled.retarget {m k : Nat} {B : OBlock m} {f : Fin m → Fin k} {p : Program}
    {base : Nat} {exits : Fin k → Nat} (h : OInstalled (B.retarget f) p base exits) :
    OInstalled B p base (fun i => exits (f i)) :=
  ⟨fun i => h.1 (f i), h.2.1, h.2.2⟩

private def OBlock.seq {k : Nat} (B₁ : OBlock 1) (B₂ : OBlock k) : OBlock k :=
  ⟨B₁.len + B₂.len, fun base exits =>
    B₁.rows base (exits1 (oEntry B₂ (base + B₁.len) exits)) ++ B₂.rows (base + B₁.len) exits,
    fun _ _ => by simp [B₁.rows_length, B₂.rows_length]⟩

@[simp] private theorem OBlock.seq_len {k : Nat} (B₁ : OBlock 1) (B₂ : OBlock k) :
    (B₁.seq B₂).len = B₁.len + B₂.len := rfl

private theorem oEntry_seq {k : Nat} (B₁ : OBlock 1) (B₂ : OBlock k) (base : Nat)
    (exits : Fin k → Nat) :
    oEntry (B₁.seq B₂) base exits = oEntry B₁ base (exits1 (oEntry B₂ (base + B₁.len) exits)) := by
  by_cases h1 : B₁.len = 0 <;> simp [OBlock.seq, oEntry, h1]

private theorem OInstalled.seq_right {k : Nat} {B₁ : OBlock 1} {B₂ : OBlock k} {p : Program}
    {base : Nat} {exits : Fin k → Nat} (h : OInstalled (B₁.seq B₂) p base exits) :
    OInstalled B₂ p (base + B₁.len) exits :=
  ⟨h.1, by have := h.2.1; simp [OBlock.seq] at this; omega, fun j hj => by
    have hr := h.2.2 (B₁.len + j) (by simp [OBlock.seq]; omega)
    rw [← Nat.add_assoc] at hr; rw [hr]; dsimp only [OBlock.seq]
    change GetElem?.getElem? (_ ++ _) _ = _
    rw [List.getElem?_append_right (by rw [B₁.rows_length]; omega)]
    simp [B₁.rows_length]⟩

private theorem OInstalled.seq_left {k : Nat} {B₁ : OBlock 1} {B₂ : OBlock k} {p : Program}
    {base : Nat} {exits : Fin k → Nat} (h : OInstalled (B₁.seq B₂) p base exits)
    (hne : 0 < k ∨ 0 < B₂.len) :
    OInstalled B₁ p base (exits1 (oEntry B₂ (base + B₁.len) exits)) :=
  ⟨fun _ => h.seq_right.entry_lt hne, by have := h.2.1; simp [OBlock.seq] at this; omega, fun j hj => by
    rw [h.2.2 j (by simp [OBlock.seq]; omega)]; dsimp only [OBlock.seq]
    exact List.getElem?_append_left (by rw [B₁.rows_length]; exact hj)⟩

private def OBlock.seq2 {k : Nat} (B : OBlock 2) (C₀ C₁ : OBlock k) : OBlock k :=
  ⟨B.len + C₀.len + C₁.len, fun base exits =>
    B.rows base (exits2 (oEntry C₀ (base + B.len) exits) (oEntry C₁ (base + B.len + C₀.len) exits)) ++
      C₀.rows (base + B.len) exits ++ C₁.rows (base + B.len + C₀.len) exits,
    fun _ _ => by simp [B.rows_length, C₀.rows_length, C₁.rows_length, Nat.add_assoc]⟩

@[simp] private theorem OBlock.seq2_len {k : Nat} (B : OBlock 2) (C₀ C₁ : OBlock k) :
    (B.seq2 C₀ C₁).len = B.len + C₀.len + C₁.len := rfl

private theorem OInstalled.seq2_parts {k : Nat} {B : OBlock 2} {C₀ C₁ : OBlock k} {p : Program}
    {base : Nat} {exits : Fin k → Nat} (h : OInstalled (B.seq2 C₀ C₁) p base exits)
    (h0 : 0 < k ∨ 0 < C₀.len) (h1 : 0 < k ∨ 0 < C₁.len) :
    OInstalled B p base (exits2 (oEntry C₀ (base + B.len) exits) (oEntry C₁ (base + B.len + C₀.len) exits)) ∧
    OInstalled C₀ p (base + B.len) exits ∧ OInstalled C₁ p (base + B.len + C₀.len) exits := by
  obtain ⟨he, hb, hg⟩ := h; simp only [OBlock.seq2] at hb hg
  have hc0 : OInstalled C₀ p (base + B.len) exits := ⟨he, by omega, fun j hj => by
    have hr := hg (B.len + j) (by omega); rw [← Nat.add_assoc] at hr
    rw [hr, List.append_assoc, List.getElem?_append_right (by rw [B.rows_length]; omega),
      List.getElem?_append_left (by rw [B.rows_length, C₀.rows_length]; omega)]
    simp [B.rows_length]⟩
  have hc1 : OInstalled C₁ p (base + B.len + C₀.len) exits := ⟨he, by omega, fun j hj => by
    have hr := hg (B.len + C₀.len + j) (by omega)
    rw [show base + (B.len + C₀.len + j) = base + B.len + C₀.len + j by omega] at hr
    rw [hr, List.getElem?_append_right (by simp [B.rows_length, C₀.rows_length])]
    simp [B.rows_length, C₀.rows_length]⟩
  refine ⟨⟨fun | ⟨0, _⟩ => hc0.entry_lt h0 | ⟨_ + 1, _⟩ => hc1.entry_lt h1, by omega, fun j hj => ?_⟩, hc0, hc1⟩
  rw [hg j (by omega), List.append_assoc, List.getElem?_append_left (by rw [B.rows_length]; exact hj)]

private def OBlock.loop (body : OBlock 2) : OBlock 1 :=
  ⟨body.len, fun base exits => body.rows base (exits2 (exits 0) base), fun _ _ => body.rows_length _ _⟩

@[simp] private theorem OBlock.loop_len (body : OBlock 2) : body.loop.len = body.len := rfl

private theorem OInstalled.loop {body : OBlock 2} {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (_hpos : 0 < body.len) (h : OInstalled (OBlock.loop body) p base exits) :
    OInstalled body p base (exits2 (exits 0) base) :=
  ⟨fun | ⟨0, _⟩ => h.1 0 | ⟨_ + 1, _⟩ => by simp only [exits2]; have := h.2.1; simp [OBlock.loop] at this; omega,
   h.2.1, h.2.2⟩

private def oRepSeq : Nat → OBlock 1 → OBlock 1
  | 0, _ => OBlock.nop
  | n + 1, B => B.seq (oRepSeq n B)

@[simp] private theorem oRepSeq_len (n : Nat) (B : OBlock 1) : (oRepSeq n B).len = n * B.len := by
  induction n with
  | zero => simp [oRepSeq]
  | succ n ih => simp [oRepSeq, ih, Nat.succ_mul]; omega

private def oListSeq : List (OBlock 1) → OBlock 1
  | [] => OBlock.nop
  | B :: Bs => B.seq (oListSeq Bs)

/-! ### Lifting `BinaryBlock.Block` to Tape 1 (`liftW`) and Tape 2 (`liftQ`) -/

private theorem sym_encode_lt3 (s : Symbol) : Encodable.encode s < 3 := by
  cases s with
  | none => decide
  | some b => cases b <;> decide

private def liftRowW (row : List BinaryMachine.Instruction) : List Instruction :=
  (List.range 9).map fun idx =>
    match GetElem?.getElem? row (idx / 3) with
    | some (next, op) => (next, next, op)
    | none => (0, 0, 0)

private def liftRowQ (row : List BinaryMachine.Instruction) : List Instruction :=
  (List.range 9).map fun idx =>
    match GetElem?.getElem? row (idx % 3) with
    | some (next, op) => (next, next, op + 5)
    | none => (0, 0, 0)

private theorem liftRowW_lookup (row : List BinaryMachine.Instruction) (w q : Symbol) :
    GetElem?.getElem? (liftRowW row) (3 * Encodable.encode w + Encodable.encode q) =
      some (match GetElem?.getElem? row (Encodable.encode w) with
        | some (next, op) => (next, next, op)
        | none => (0, 0, 0)) := by
  have hw := sym_encode_lt3 w
  have hq := sym_encode_lt3 q
  have hidx : 3 * Encodable.encode w + Encodable.encode q < 9 := by omega
  have hdiv : (3 * Encodable.encode w + Encodable.encode q) / 3 = Encodable.encode w := by omega
  simp [liftRowW, List.getElem?_map, List.getElem?_range hidx, hdiv]; rfl

private theorem liftRowQ_lookup (row : List BinaryMachine.Instruction) (w q : Symbol) :
    GetElem?.getElem? (liftRowQ row) (3 * Encodable.encode w + Encodable.encode q) =
      some (match GetElem?.getElem? row (Encodable.encode q) with
        | some (next, op) => (next, next, op + 5)
        | none => (0, 0, 0)) := by
  have hw := sym_encode_lt3 w
  have hq := sym_encode_lt3 q
  have hidx : 3 * Encodable.encode w + Encodable.encode q < 9 := by omega
  have hmod : (3 * Encodable.encode w + Encodable.encode q) % 3 = Encodable.encode q := by omega
  simp [liftRowQ, List.getElem?_map, List.getElem?_range hidx, hmod]; rfl

private def liftW {k : Nat} (B : Block k) : OBlock k where
  len := B.len
  rows base exits := (B.rows base exits).map liftRowW
  rows_length base exits := by simp [B.rows_length]

private def liftQ {k : Nat} (B : Block k) : OBlock k where
  len := B.len
  rows base exits := (B.rows base exits).map liftRowQ
  rows_length base exits := by simp [B.rows_length]

@[simp] private theorem liftW_len {k : Nat} (B : Block k) : (liftW B).len = B.len := rfl
@[simp] private theorem liftQ_len {k : Nat} (B : Block k) : (liftQ B).len = B.len := rfl

private theorem oEntry_liftW {k : Nat} (B : Block k) (base : Nat) (exits : Fin k → Nat) :
    oEntry (liftW B) base exits = entry B base exits := rfl

private theorem oEntry_liftQ {k : Nat} (B : Block k) (base : Nat) (exits : Fin k → Nat) :
    oEntry (liftQ B) base exits = entry B base exits := rfl

private def isoBinProg {k : Nat} (B : Block k) (plen base : Nat) (exits : Fin k → Nat) :
    BinaryMachine.Program :=
  (List.range plen).map fun q =>
    if base ≤ q ∧ q < base + B.len then
      (GetElem?.getElem? (B.rows base exits) (q - base)).getD []
    else []

private theorem isoBinProg_installed {k : Nat} {B : Block k} {plen base : Nat}
    {exits : Fin k → Nat} (hex : ∀ i, exits i < plen) (hble : base + B.len ≤ plen) :
    Installed B (isoBinProg B plen base exits) base exits := by
  refine ⟨fun i => by simp [isoBinProg, hex i], by simp [isoBinProg, hble], fun j hj => ?_⟩
  have hlt : base + j < plen := by omega
  have hcond : base ≤ base + j ∧ base + j < base + B.len := by omega
  have hsub : base + j - base = j := by omega
  have hjlen : j < (B.rows base exits).length := by rw [B.rows_length]; exact hj
  simp [isoBinProg, List.getElem?_map, List.getElem?_range hlt, hcond, hsub,
    List.getElem?_eq_getElem hjlen]

private theorem action_some_op_bounds {op : Nat} {t t' : BinaryMachine.TapeData}
    (h : BinaryMachine.action op t = some t') : 1 ≤ op ∧ op ≤ 5 := by
  unfold BinaryMachine.action at h
  split_ifs at h <;> omega

private theorem liftW_exec_cfg {k : Nat} {B : Block k} {p : Program} {base : Nat}
    {exits : Fin k → Nat} (hinst : OInstalled (liftW B) p base exits) (A : Word → Bool)
    {c₀ cf : BinaryMachine.Config} {t : Nat} {qt : Tape}
    (hex : Executes (BinaryMachine.step (isoBinProg B p.length base exits)) c₀ t cf) :
    OracleTapeMachine.run p A t (c₀.1, (c₀.2, qt)) = (cf.1, (cf.2, qt)) := by
  induction hex with
  | refl => rfl
  | @next c c' final t hs _ ih =>
    rcases c with ⟨q, w⟩; rcases c' with ⟨q', w'⟩
    unfold BinaryMachine.step at hs
    obtain ⟨ins, hlk, hact_if⟩ := Option.bind_eq_some_iff.mp hs
    unfold BinaryMachine.lookup at hlk
    obtain ⟨row, hrow, hins⟩ := Option.bind_eq_some_iff.mp hlk
    have hq_lt : q < p.length := by
      have := (List.getElem?_eq_some_iff.mp hrow).1; simpa [isoBinProg] using this
    simp only [isoBinProg, List.getElem?_map, List.getElem?_range hq_lt, Option.map_some,
      Option.some.injEq] at hrow
    have hrange : base ≤ q ∧ q < base + B.len := by
      by_contra hnr; simp [hnr] at hrow; subst hrow; simp at hins
    simp only [hrange, and_self, ↓reduceIte] at hrow
    have hj : q - base < B.len := by omega
    have hjlen : q - base < (B.rows base exits).length := by rw [B.rows_length]; exact hj
    have hrow_eq : GetElem?.getElem? (B.rows base exits) (q - base) = some row := by
      rw [List.getElem?_eq_getElem hjlen] at hrow ⊢; simp at hrow; exact congrArg some hrow
    have hp_row : GetElem?.getElem? p q = some (liftRowW row) := by
      have h1 := hinst.2.2 (q - base) hj
      rw [show base + (q - base) = q by omega] at h1
      rw [h1]; simp [liftW, List.getElem?_map, hrow_eq]
    have hnext_lt : ins.1 < p.length := by
      by_contra hn; simp [isoBinProg, hn] at hact_if
    simp only [isoBinProg, List.length_map, List.length_range, hnext_lt, ↓reduceIte,
      Option.map_eq_some_iff] at hact_if
    obtain ⟨w_new, hact, hpair⟩ := hact_if
    cases hpair
    have hop := action_some_op_bounds hact
    have hl : OracleTapeMachine.lookup p (q, (w, qt)) = some (ins.1, ins.1, ins.2) := by
      unfold OracleTapeMachine.lookup; dsimp only
      rw [hp_row]; simp [liftRowW_lookup]; rw [hins]
    have hstep1 : OracleTapeMachine.run p A 1 (q, (w, qt)) = (ins.1, (w', qt)) := by
      have hop0 : ins.2 ≠ 0 := by omega
      have hop11 : ins.2 ≠ 11 := by omega
      simp [OracleTapeMachine.run, OracleTapeMachine.machine, hl, hop0, hop11, hnext_lt,
        ordinary, hop.2, hact]
    rw [Nat.add_comm t 1, run_add, hstep1]; exact ih

private theorem liftW_exec {k : Nat} {B : Block k} {p : Program} {base : Nat}
    {exits : Fin k → Nat} (hinst : OInstalled (liftW B) p base exits) (A : Word → Bool)
    {q₀ qf t : Nat} {w₀ wf qt : Tape}
    (hex : Executes (BinaryMachine.step (isoBinProg B p.length base exits)) (q₀, w₀) t (qf, wf)) :
    OracleTapeMachine.run p A t (q₀, (w₀, qt)) = (qf, (wf, qt)) :=
  liftW_exec_cfg hinst A hex

private theorem liftQ_exec_cfg {k : Nat} {B : Block k} {p : Program} {base : Nat}
    {exits : Fin k → Nat} (hinst : OInstalled (liftQ B) p base exits) (A : Word → Bool)
    {c₀ cf : BinaryMachine.Config} {t : Nat} {wt : Tape}
    (hex : Executes (BinaryMachine.step (isoBinProg B p.length base exits)) c₀ t cf) :
    OracleTapeMachine.run p A t (c₀.1, (wt, c₀.2)) = (cf.1, (wt, cf.2)) := by
  induction hex with
  | refl => rfl
  | @next c c' final t hs _ ih =>
    rcases c with ⟨q, qt⟩; rcases c' with ⟨q', qt'⟩
    unfold BinaryMachine.step at hs
    obtain ⟨ins, hlk, hact_if⟩ := Option.bind_eq_some_iff.mp hs
    unfold BinaryMachine.lookup at hlk
    obtain ⟨row, hrow, hins⟩ := Option.bind_eq_some_iff.mp hlk
    have hq_lt : q < p.length := by
      have := (List.getElem?_eq_some_iff.mp hrow).1; simpa [isoBinProg] using this
    simp only [isoBinProg, List.getElem?_map, List.getElem?_range hq_lt, Option.map_some,
      Option.some.injEq] at hrow
    have hrange : base ≤ q ∧ q < base + B.len := by
      by_contra hnr; simp [hnr] at hrow; subst hrow; simp at hins
    simp only [hrange, and_self, ↓reduceIte] at hrow
    have hj : q - base < B.len := by omega
    have hjlen : q - base < (B.rows base exits).length := by rw [B.rows_length]; exact hj
    have hrow_eq : GetElem?.getElem? (B.rows base exits) (q - base) = some row := by
      rw [List.getElem?_eq_getElem hjlen] at hrow ⊢; simp at hrow; exact congrArg some hrow
    have hp_row : GetElem?.getElem? p q = some (liftRowQ row) := by
      have h1 := hinst.2.2 (q - base) hj
      rw [show base + (q - base) = q by omega] at h1
      rw [h1]; simp [liftQ, List.getElem?_map, hrow_eq]
    have hnext_lt : ins.1 < p.length := by
      by_contra hn; simp [isoBinProg, hn] at hact_if
    simp only [isoBinProg, List.length_map, List.length_range, hnext_lt, ↓reduceIte,
      Option.map_eq_some_iff] at hact_if
    obtain ⟨qt_new, hact, hpair⟩ := hact_if
    cases hpair
    have hop := action_some_op_bounds hact
    have hl : OracleTapeMachine.lookup p (q, (wt, qt)) = some (ins.1, ins.1, ins.2 + 5) := by
      unfold OracleTapeMachine.lookup; dsimp only
      rw [hp_row]; simp [liftRowQ_lookup]; rw [hins]
    have hstep1 : OracleTapeMachine.run p A 1 (q, (wt, qt)) = (ins.1, (wt, qt')) := by
      have hop0 : ins.2 + 5 ≠ 0 := by omega
      have hop11 : ins.2 + 5 ≠ 11 := by omega
      have hop5 : ¬(ins.2 + 5 ≤ 5) := by omega
      have hsub5 : ins.2 + 5 - 5 = ins.2 := by omega
      simp [OracleTapeMachine.run, OracleTapeMachine.machine, hl, hop0, hop11, hnext_lt,
        ordinary, hop5, hsub5, hact]
    rw [Nat.add_comm t 1, run_add, hstep1]; exact ih

private theorem liftQ_exec {k : Nat} {B : Block k} {p : Program} {base : Nat}
    {exits : Fin k → Nat} (hinst : OInstalled (liftQ B) p base exits) (A : Word → Bool)
    {q₀ qf t : Nat} {wt qt₀ qtf : Tape}
    (hex : Executes (BinaryMachine.step (isoBinProg B p.length base exits)) (q₀, qt₀) t (qf, qtf)) :
    OracleTapeMachine.run p A t (q₀, (wt, qt₀)) = (qf, (wt, qtf)) :=
  liftQ_exec_cfg hinst A hex

/-! ### Tape-2 Unary Arena Gadgets and Tape-1 Streaming Gadgets -/

private def RegTape (S : Nat) (regs : List Nat) (qt : Tape) : Prop :=
  regs.length = S ∧ ∃ B, qt = (arena regs ++ blanks B, some false, [])

private def StreamTape (x out : Word) (w : Tape) : Prop :=
  ∃ nr, w = ((out.map some).reverse ++ none :: ((x.map some).reverse ++ [none]), none, blanks nr)

private def regInc (S j : Nat) : OBlock 1 := liftQ (incSlot S j)
private def regDec (S j : Nat) : OBlock 2 := liftQ (decSlot S j)

@[simp] private theorem regInc_len_pos (S j : Nat) : 0 < (regInc S j).len := by
  simp [regInc]

@[simp] private theorem regInc_len_ne_zero (S j : Nat) : (regInc S j).len ≠ 0 := by
  simp [regInc]

@[simp] private theorem regDec_len_pos (S j : Nat) : 0 < (regDec S j).len := by
  simp [regDec]

@[simp] private theorem regDec_len_ne_zero (S j : Nat) : (regDec S j).len ≠ 0 := by
  simp [regDec]

private theorem regInc_exec {p : Program} {S j base : Nat} {exits : Fin 1 → Nat}
    (h : OInstalled (regInc S j) p base exits) (A : Word → Bool)
    {regs : List Nat} (wt : Tape) {qt : Tape} (hqt : RegTape S regs qt) (hj : j < S) :
    ∃ t qt', t ≤ 2 * regs.sum + 5 * S + 6 ∧
      RegTape S (regs.set j (regs.getD j 0 + 1)) qt' ∧
      OracleTapeMachine.run p A t (base, (wt, qt)) = (exits 0, (wt, qt')) := by
  obtain ⟨hS, B, rfl⟩ := hqt
  have hb := isoBinProg_installed h.1 h.2.1
  obtain ⟨t, _, ht, hex⟩ := incSlot_exec hb regs hS hj B []
  exact ⟨t, _, by omega, ⟨by simp [hS], B - 1, rfl⟩, liftQ_exec h A hex⟩

private theorem regDec_exec_zero {p : Program} {S j base : Nat} {exits : Fin 2 → Nat}
    (h : OInstalled (regDec S j) p base exits) (A : Word → Bool)
    {regs : List Nat} (wt : Tape) {qt : Tape} (hqt : RegTape S regs qt) (hj : j < S)
    (hz : regs.getD j 0 = 0) :
    ∃ t qt', t ≤ 2 * regs.sum + 5 * S + 6 ∧
      RegTape S regs qt' ∧
      OracleTapeMachine.run p A t (base, (wt, qt)) = (exits 0, (wt, qt')) := by
  obtain ⟨hS, B, rfl⟩ := hqt
  have hb := isoBinProg_installed h.1 h.2.1
  obtain ⟨t, _, ht, hex⟩ := decSlot_exec_zero hb regs hS hj hz B []
  exact ⟨t, _, ht, ⟨hS, B, rfl⟩, liftQ_exec h A hex⟩

private theorem regDec_exec_pos {p : Program} {S j base : Nat} {exits : Fin 2 → Nat}
    (h : OInstalled (regDec S j) p base exits) (A : Word → Bool)
    {regs : List Nat} (wt : Tape) {qt : Tape} (hqt : RegTape S regs qt) (hj : j < S)
    (hpos : 0 < regs.getD j 0) :
    ∃ t qt', t ≤ 2 * regs.sum + 5 * S + 6 ∧
      RegTape S (regs.set j (regs.getD j 0 - 1)) qt' ∧
      OracleTapeMachine.run p A t (base, (wt, qt)) = (exits 1, (wt, qt')) := by
  obtain ⟨hS, B, rfl⟩ := hqt
  have hb := isoBinProg_installed h.1 h.2.1
  obtain ⟨t, B', _, ht, hex⟩ := decSlot_exec_pos hb regs hS hj hpos B []
  exact ⟨t, _, ht, ⟨by simp [hS], B', rfl⟩, liftQ_exec h A hex⟩

private theorem getD_set_same {regs : List Nat} {j : Nat} (hj : j < regs.length) (v : Nat) :
    (regs.set j v).getD j 0 = v := by
  simp [List.getD_eq_getElem?_getD, hj]

private theorem getD_set_ne {regs : List Nat} {i j : Nat} (hne : i ≠ j) (v : Nat) :
    (regs.set j v).getD i 0 = regs.getD i 0 := by
  by_cases hi : i < regs.length
  · by_cases hj : j < regs.length
    · simp [List.getD_eq_getElem?_getD, hi, hj, List.getElem_set, Ne.symm hne]
    · rw [List.set_eq_of_length_le (Nat.le_of_not_lt hj)]
  · have hi' : ¬(i < (regs.set j v).length) := by simp [hi]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi),
      List.getElem?_eq_none (Nat.le_of_not_lt hi')]

private theorem sum_set_le_add (regs : List Nat) (j v : Nat) :
    (regs.set j v).sum ≤ regs.sum + v := by
  induction regs generalizing j with
  | nil => simp
  | cons r rs ih =>
    cases j with
    | zero => simp; omega
    | succ j => have := ih j; simp; omega

private theorem list_set_comm_ne : ∀ (l : List Nat) {i j : Nat}, i ≠ j → ∀ (a b : Nat),
    (l.set i a).set j b = (l.set j b).set i a
  | [], _, _, _, _, _ => rfl
  | _ :: _, 0, 0, hne, _, _ => absurd rfl hne
  | _ :: _, 0, _ + 1, _, _, _ => rfl
  | _ :: _, _ + 1, 0, _, _, _ => rfl
  | x :: ls, _ + 1, _ + 1, hne, a, b =>
      congrArg (x :: ·) (list_set_comm_ne ls (fun h => hne (congrArg Nat.succ h)) a b)

private theorem nat_lt_of_ble {a b : Nat} (h : Nat.ble (a + 1) b = true) : a < b :=
  Nat.le_of_ble_eq_true h

private theorem nat_le_of_ble {a b : Nat} (h : Nat.ble a b = true) : a ≤ b :=
  Nat.le_of_ble_eq_true h

private theorem nat_ne_of_beq {a b : Nat} (h : Nat.beq a b = false) : a ≠ b :=
  fun heq => by subst heq; simp at h

private theorem getD_set_ne_b {regs : List Nat} {i j : Nat} (h : Nat.beq i j = false) (v : Nat) :
    (regs.set j v).getD i 0 = regs.getD i 0 :=
  getD_set_ne (nat_ne_of_beq h) v

private theorem getD_set2_ne_b {regs : List Nat} {i j1 j2 : Nat}
    (h1 : Nat.beq i j1 = false) (h2 : Nat.beq i j2 = false) (v1 v2 : Nat) :
    ((regs.set j1 v1).set j2 v2).getD i 0 = regs.getD i 0 := by
  rw [getD_set_ne_b h2, getD_set_ne_b h1]

private theorem getD_set3_ne_b {regs : List Nat} {i j1 j2 j3 : Nat}
    (h1 : Nat.beq i j1 = false) (h2 : Nat.beq i j2 = false) (h3 : Nat.beq i j3 = false) (v1 v2 v3 : Nat) :
    (((regs.set j1 v1).set j2 v2).set j3 v3).getD i 0 = regs.getD i 0 := by
  rw [getD_set_ne_b h3, getD_set2_ne_b h1 h2]

private theorem getD_set4_ne_b {regs : List Nat} {i j1 j2 j3 j4 : Nat}
    (h1 : Nat.beq i j1 = false) (h2 : Nat.beq i j2 = false) (h3 : Nat.beq i j3 = false)
    (h4 : Nat.beq i j4 = false) (v1 v2 v3 v4 : Nat) :
    ((((regs.set j1 v1).set j2 v2).set j3 v3).set j4 v4).getD i 0 = regs.getD i 0 := by
  rw [getD_set_ne_b h4, getD_set3_ne_b h1 h2 h3]

private theorem getD_set5_ne_b {regs : List Nat} {i j1 j2 j3 j4 j5 : Nat}
    (h1 : Nat.beq i j1 = false) (h2 : Nat.beq i j2 = false) (h3 : Nat.beq i j3 = false)
    (h4 : Nat.beq i j4 = false) (h5 : Nat.beq i j5 = false) (v1 v2 v3 v4 v5 : Nat) :
    (((((regs.set j1 v1).set j2 v2).set j3 v3).set j4 v4).set j5 v5).getD i 0 = regs.getD i 0 := by
  rw [getD_set_ne_b h5, getD_set4_ne_b h1 h2 h3 h4]

private theorem getD_set_same32 {regs : List Nat} (hlen : regs.length = 32) {j : Nat}
    (hj : Nat.ble (j + 1) 32 = true) (v : Nat) :
    (regs.set j v).getD j 0 = v :=
  getD_set_same (hlen ▸ nat_lt_of_ble hj) v

private theorem list_set_comm_ne_b (l : List Nat) {i j : Nat} (h : Nat.beq i j = false) (a b : Nat) :
    (l.set i a).set j b = (l.set j b).set i a :=
  list_set_comm_ne l (nat_ne_of_beq h) a b

private theorem sum_set_le_of {u : List Nat} (j : Nat) {v V S : Nat}
    (hu : u.sum ≤ S) (hv : v ≤ V) : (u.set j v).sum ≤ S + V :=
  Nat.le_trans (sum_set_le_add u j v) (Nat.add_le_add hu hv)

private theorem sum_set2_le_of {u : List Nat} (j1 j2 : Nat) {v1 v2 V1 V2 S : Nat}
    (hu : u.sum ≤ S) (h1 : v1 ≤ V1) (h2 : v2 ≤ V2) :
    ((u.set j1 v1).set j2 v2).sum ≤ S + V1 + V2 :=
  sum_set_le_of j2 (sum_set_le_of j1 hu h1) h2

private theorem sum_set3_le_of {u : List Nat} (j1 j2 j3 : Nat) {v1 v2 v3 V1 V2 V3 S : Nat}
    (hu : u.sum ≤ S) (h1 : v1 ≤ V1) (h2 : v2 ≤ V2) (h3 : v3 ≤ V3) :
    (((u.set j1 v1).set j2 v2).set j3 v3).sum ≤ S + V1 + V2 + V3 :=
  sum_set_le_of j3 (sum_set2_le_of j1 j2 hu h1 h2) h3

private theorem sum_kB_le {a u m k B : Nat} (hm : m + 1 ≤ k) (h : a ≤ u + m * B + B) :
    a ≤ u + k * B := by
  have := Nat.mul_le_mul_right B hm; rw [Nat.add_one_mul] at this; omega

private theorem sum_2B_le {a u m k B : Nat} (hm : m + 2 ≤ k) (h : a ≤ u + m * B + B + B) :
    a ≤ u + k * B := by
  have : (m + 2) * B ≤ k * B := Nat.mul_le_mul_right B hm
  rw [Nat.add_mul, Nat.two_mul] at this; omega

private theorem sum_0_2B_le {a u B : Nat} (h : a ≤ u + B + B) : a ≤ u + 2 * B :=
  sum_kB_le (m := 1) (Nat.le_refl 2) (by rw [Nat.one_mul]; exact h)

private theorem sum_0_3B_le {a u B : Nat} (h : a ≤ u + B + B + B) : a ≤ u + 3 * B :=
  sum_2B_le (m := 1) (Nat.le_refl 3) (by rw [Nat.one_mul]; exact h)

private theorem peak_k {N C u k B c peak : Nat}
    (hk : k ≤ N) (hc : c ≤ C) (h : u + N * B + C ≤ peak) : u + k * B + c ≤ peak := by
  have := Nat.mul_le_mul_right B hk; omega

private theorem peak_mk {N C u m k B c peak : Nat}
    (hmk : m + k ≤ N) (hc : c ≤ C) (h : u + N * B + C ≤ peak) : (u + m * B) + k * B + c ≤ peak := by
  rw [Nat.add_assoc u (m * B) (k * B), ← Nat.add_mul]; exact peak_k hmk hc h

private theorem peak_mk0 {N C u m k B peak : Nat}
    (hmk : m + k ≤ N) (h : u + N * B + C ≤ peak) : (u + m * B) + k * B ≤ peak :=
  Nat.le_trans (Nat.le_add_right _ 0) (peak_mk (c := 0) hmk (Nat.zero_le C) h)

private theorem peak_m1 {N C u m B peak : Nat}
    (hm : m + 1 ≤ N) (h : u + N * B + C ≤ peak) : (u + m * B) + B ≤ peak := by
  rw [show u + m * B + B = (u + m * B) + 1 * B from by rw [Nat.one_mul]]; exact peak_mk0 hm h

private theorem peak_m1_c {N C u m B c peak : Nat}
    (hm : m + 1 ≤ N) (hc : c ≤ C) (h : u + N * B + C ≤ peak) : (u + m * B) + B + c ≤ peak := by
  rw [show u + m * B + B = (u + m * B) + 1 * B from by rw [Nat.one_mul]]; exact peak_mk hm hc h

private theorem set_comm_collapse {u : List Nat} {i j : Nat} (hne : i ≠ j) (a b c d : Nat) :
    (((u.set i a).set j b).set i c).set j d = (u.set j d).set i c := by
  rw [list_set_comm_ne u hne, List.set_set, list_set_comm_ne (u.set j b) hne, List.set_set]

private theorem set_eq_self_of_getD {u : List Nat} {j v : Nat} (hj : j < u.length)
    (hv : u.getD j 0 = v) : u.set j v = u := by
  apply List.ext_getElem (by simp)
  intro i _ hi2
  by_cases hij : j = i
  · subst hij
    have : u[j] = v := by simpa [List.getD_eq_getElem?_getD, hj] using hv
    simp [this]
  · simp [hij]

private theorem sum_set_inc_eq {regs : List Nat} {j : Nat} (hj : j < regs.length) :
    (regs.set j (regs.getD j 0 + 1)).sum = regs.sum + 1 := by
  induction regs generalizing j with
  | nil => simp at hj
  | cons r rs ih =>
    cases j with
    | zero => simp; omega
    | succ j =>
      have := ih (Nat.lt_of_succ_lt_succ hj)
      simpa [Nat.add_assoc, Nat.add_left_comm] using congrArg (r + ·) this

private theorem sum_set_dec_eq {regs : List Nat} {j : Nat} (hj : j < regs.length)
    (hpos : 0 < regs.getD j 0) :
    (regs.set j (regs.getD j 0 - 1)).sum + 1 = regs.sum := by
  induction regs generalizing j with
  | nil => simp at hj
  | cons r rs ih =>
    cases j with
    | zero => simp at hpos ⊢; omega
    | succ j =>
      have h1 := ih (Nat.lt_of_succ_lt_succ hj) (by simpa using hpos)
      have hgd : (r :: rs).getD (j + 1) 0 = rs.getD j 0 := rfl
      rw [hgd]; simp only [List.set_cons_succ, List.sum_cons]; omega

private def clearSlot (S j : Nat) : OBlock 1 := OBlock.loop (regDec S j)

@[simp] private theorem clearSlot_len_pos (S j : Nat) : 0 < (clearSlot S j).len := by
  simp [clearSlot]

@[simp] private theorem clearSlot_len_ne_zero (S j : Nat) : (clearSlot S j).len ≠ 0 := by
  simp [clearSlot]

private theorem clearSlot_exec {p : Program} {S j base : Nat} {exits : Fin 1 → Nat}
    (h : OInstalled (clearSlot S j) p base exits) (A : Word → Bool)
    {regs : List Nat} (wt : Tape) {qt : Tape} (hqt : RegTape S regs qt) (hj : j < S) :
    ∃ t qt', t ≤ (regs.getD j 0 + 1) * (2 * regs.sum + 5 * S + 6) ∧
      RegTape S (regs.set j 0) qt' ∧
      OracleTapeMachine.run p A t (base, (wt, qt)) = (exits 0, (wt, qt')) := by
  have hd := h.loop (regDec_len_pos S j)
  suffices ∀ (v : Nat) (rs : List Nat) (q0 : Tape),
      rs.getD j 0 = v → RegTape S rs q0 →
      ∃ t qt', t ≤ (v + 1) * (2 * rs.sum + 5 * S + 6) ∧
        RegTape S (rs.set j 0) qt' ∧
        OracleTapeMachine.run p A t (base, (wt, q0)) = (exits 0, (wt, qt')) from
    this (regs.getD j 0) regs qt rfl hqt
  intro v
  induction v with
  | zero =>
    intro rs q0 hv hr
    obtain ⟨t, qt', ht, hr', hrun⟩ := regDec_exec_zero hd A wt hr hj hv
    have hset0 : rs.set j 0 = rs := set_eq_self_of_getD (hr.1 ▸ hj) hv
    exact ⟨t, qt', by simpa using ht, hset0.symm ▸ hr', by simpa using hrun⟩
  | succ v ih =>
    intro rs q0 hv hr
    obtain ⟨t1, q1, ht1, hr1, hrun1⟩ := regDec_exec_pos hd A wt hr hj (by omega)
    have hlen : rs.length = S := hr.1
    have hsub : rs.getD j 0 - 1 = v := by omega
    rw [hsub] at hr1
    have hv1 : (rs.set j v).getD j 0 = v := getD_set_same (hlen ▸ hj) v
    have hsum1 : (rs.set j v).sum ≤ rs.sum := by
      have := sum_set_dec_eq (hlen ▸ hj) (by omega : 0 < rs.getD j 0)
      rw [hsub] at this; omega
    obtain ⟨t2, qt', ht2, hr2, hrun2⟩ := ih (rs.set j v) q1 hv1 hr1
    rw [List.set_set] at hr2
    refine ⟨t1 + t2, qt', ?_, hr2, ?_⟩
    · have hmul : (v + 1) * (2 * (rs.set j v).sum + 5 * S + 6) ≤
          (v + 1) * (2 * rs.sum + 5 * S + 6) := Nat.mul_le_mul_left _ (by omega)
      rw [Nat.succ_mul]; omega
    · rw [run_add, hrun1]; exact hrun2

private def moveAdd2 (S src d1 d2 : Nat) : OBlock 1 :=
  OBlock.loop ((regDec S src).seq2
    (OBlock.nop.retarget (fun _ => 0))
    (((regInc S d1).seq (regInc S d2)).retarget (fun _ => 1)))

@[simp] private theorem moveAdd2_len_pos (S src d1 d2 : Nat) : 0 < (moveAdd2 S src d1 d2).len := by
  simp [moveAdd2]

private theorem moveAdd2_exec {p : Program} {S src d1 d2 base : Nat} {exits : Fin 1 → Nat}
    (h : OInstalled (moveAdd2 S src d1 d2) p base exits) (A : Word → Bool)
    (hsrc : src < S) (hd1 : d1 < S) (hd2 : d2 < S)
    (hne01 : src ≠ d1) (hne02 : src ≠ d2) (hne12 : d1 ≠ d2)
    {regs : List Nat} (wt : Tape) {qt : Tape} (hqt : RegTape S regs qt) :
    let v := regs.getD src 0
    ∃ t qt', t ≤ (v + 1) * (6 * (regs.sum + v) + 15 * S + 18) ∧
      RegTape S (((regs.set src 0).set d1 (regs.getD d1 0 + v)).set d2 (regs.getD d2 0 + v)) qt' ∧
      OracleTapeMachine.run p A t (base, (wt, qt)) = (exits 0, (wt, qt')) := by
  have hbody := h.loop (by simp)
  obtain ⟨hdec, _, hinc12⟩ := hbody.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
  have hinc1 := hinc12.retarget.seq_left (Or.inl (by decide))
  have hinc2 := hinc12.retarget.seq_right
  suffices ∀ (v : Nat) (rs : List Nat) (q0 : Tape),
      rs.getD src 0 = v → RegTape S rs q0 →
      ∃ t qt', t ≤ (v + 1) * (6 * (rs.sum + v) + 15 * S + 18) ∧
        RegTape S (((rs.set src 0).set d1 (rs.getD d1 0 + v)).set d2 (rs.getD d2 0 + v)) qt' ∧
        OracleTapeMachine.run p A t (base, (wt, q0)) = (exits 0, (wt, qt')) from
    this (regs.getD src 0) regs qt rfl hqt
  intro v
  induction v with
  | zero =>
    intro rs q0 hv hr
    obtain ⟨t, qt', ht, hr', hrun⟩ := regDec_exec_zero hdec A wt hr hsrc hv
    have heq : (((rs.set src 0).set d1 (rs.getD d1 0 + 0)).set d2 (rs.getD d2 0 + 0)) = rs := by
      simp only [Nat.add_zero]
      rw [set_eq_self_of_getD (hr.1 ▸ hsrc) hv, set_eq_self_of_getD (hr.1 ▸ hd1) rfl, set_eq_self_of_getD (hr.1 ▸ hd2) rfl]
    exact ⟨t, qt', by simp; omega, heq.symm ▸ hr', by simpa [oEntry] using hrun⟩
  | succ v ih =>
    intro rs q0 hv hr
    have hlen := hr.1
    obtain ⟨t1, q1, ht1, hr1, hrun1⟩ := regDec_exec_pos hdec A wt hr hsrc (by omega)
    have hsub : rs.getD src 0 - 1 = v := by omega
    rw [hsub] at hr1
    set rs1 := rs.set src v
    obtain ⟨t2, q2, ht2, hr2, hrun2⟩ := regInc_exec hinc1 A wt hr1 hd1
    set rs2 := rs1.set d1 (rs1.getD d1 0 + 1)
    obtain ⟨t3, q3, ht3, hr3, hrun3⟩ := regInc_exec hinc2 A wt hr2 hd2
    set rs3 := rs2.set d2 (rs2.getD d2 0 + 1)
    have hv3 : rs3.getD src 0 = v := by
      dsimp [rs3, rs2, rs1]
      rw [getD_set_ne hne02, getD_set_ne hne01, getD_set_same (hlen ▸ hsrc)]
    have hsum1 : rs1.sum + 1 = rs.sum := by
      have := sum_set_dec_eq (hlen ▸ hsrc) (by omega : 0 < rs.getD src 0)
      rw [hsub] at this; exact this
    have hsum2 : rs2.sum = rs.sum := by
      have := sum_set_inc_eq (regs := rs1) (j := d1) (by simp [rs1, hlen, hd1])
      dsimp only [rs2]; omega
    have hsum3 : rs3.sum = rs.sum + 1 := by
      have := sum_set_inc_eq (regs := rs2) (j := d2) (by simp [rs2, rs1, hlen, hd2])
      dsimp only [rs3]; omega
    obtain ⟨t4, qt', ht4, hr4, hrun4⟩ := ih rs3 q3 hv3 hr3
    have hfinal_regs : (((rs3.set src 0).set d1 (rs3.getD d1 0 + v)).set d2 (rs3.getD d2 0 + v)) =
        (((rs.set src 0).set d1 (rs.getD d1 0 + (v + 1))).set d2 (rs.getD d2 0 + (v + 1))) := by
      have gd1 : rs3.getD d1 0 = rs.getD d1 0 + 1 := by
        dsimp [rs3, rs2, rs1]
        rw [getD_set_ne hne12, getD_set_same (by simp [hlen, hd1]), getD_set_ne hne01.symm]
      have gd2 : rs3.getD d2 0 = rs.getD d2 0 + 1 := by
        dsimp [rs3, rs2, rs1]
        rw [getD_set_same (by simp [hlen, hd2]), getD_set_ne hne12.symm, getD_set_ne hne02.symm]
      rw [gd1, gd2]
      apply List.ext_getElem (by simp [rs3, rs2, rs1])
      intro i hi1 hi2
      dsimp [rs3, rs2, rs1]
      by_cases h2 : d2 = i
      · subst h2; simp [Nat.add_assoc, Nat.add_comm 1 v]
      · by_cases h1 : d1 = i
        · subst h1; simp [h2, Nat.add_assoc, Nat.add_comm 1 v]
        · by_cases h0 : src = i
          · subst h0; simp [h2, h1]
          · simp [h2, h1, h0]
    rw [hfinal_regs] at hr4
    refine ⟨t1 + (t2 + (t3 + t4)), qt', ?_, hr4, ?_⟩
    · have ht2' : t2 ≤ 2 * rs.sum + 5 * S + 6 := by omega
      have ht3' : t3 ≤ 2 * rs.sum + 5 * S + 6 := by omega
      rw [hsum3] at ht4
      have : rs.sum + 1 + v = rs.sum + (v + 1) := by omega
      rw [this] at ht4
      rw [Nat.succ_mul]; omega
    · rw [run_add, hrun1]
      have hent1 : exits2 (oEntry (OBlock.nop.retarget (fun _ => (0 : Fin 2))) (base + (regDec S src).len) (exits2 (exits 0) base))
          (oEntry (((regInc S d1).seq (regInc S d2)).retarget (fun _ => (1 : Fin 2)))
            (base + (regDec S src).len + (OBlock.nop.retarget (fun _ => (0 : Fin 2))).len) (exits2 (exits 0) base)) 1 =
          base + (regDec S src).len := by simp [oEntry]
      simp only [OBlock.retarget_len, OBlock.nop_len, Nat.add_zero] at hrun2 hrun3
      rw [hent1]
      have hent2 : oEntry (regInc S d2) (base + (regDec S src).len + (regInc S d1).len)
          (fun _ => exits2 (exits 0) base 1) = base + (regDec S src).len + (regInc S d1).len := by simp [oEntry]
      rw [run_add, hrun2, exits1_app, hent2, run_add, hrun3, exits2_one]; exact hrun4

private def moveAdd1 (S src dst : Nat) : OBlock 1 :=
  OBlock.loop ((regDec S src).seq2
    (OBlock.nop.retarget (fun _ => 0))
    ((regInc S dst).retarget (fun _ => 1)))

@[simp] private theorem moveAdd1_len_pos (S src dst : Nat) : 0 < (moveAdd1 S src dst).len := by
  simp [moveAdd1]

private theorem moveAdd1_exec {p : Program} {S src dst base : Nat} {exits : Fin 1 → Nat}
    (h : OInstalled (moveAdd1 S src dst) p base exits) (A : Word → Bool)
    (hsrc : src < S) (hdst : dst < S) (hne : src ≠ dst)
    {regs : List Nat} (wt : Tape) {qt : Tape} (hqt : RegTape S regs qt) :
    let v := regs.getD src 0
    ∃ t qt', t ≤ (v + 1) * (4 * regs.sum + 10 * S + 12) ∧
      RegTape S ((regs.set src 0).set dst (regs.getD dst 0 + v)) qt' ∧
      OracleTapeMachine.run p A t (base, (wt, qt)) = (exits 0, (wt, qt')) := by
  have hbody := h.loop (by simp)
  obtain ⟨hdec, _, hinc⟩ := hbody.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
  suffices ∀ (v : Nat) (rs : List Nat) (q0 : Tape),
      rs.getD src 0 = v → RegTape S rs q0 →
      ∃ t qt', t ≤ (v + 1) * (4 * rs.sum + 10 * S + 12) ∧
        RegTape S ((rs.set src 0).set dst (rs.getD dst 0 + v)) qt' ∧
        OracleTapeMachine.run p A t (base, (wt, q0)) = (exits 0, (wt, qt')) from
    this (regs.getD src 0) regs qt rfl hqt
  intro v
  induction v with
  | zero =>
    intro rs q0 hv hr
    obtain ⟨t, qt', ht, hr', hrun⟩ := regDec_exec_zero hdec A wt hr hsrc hv
    have heq : (rs.set src 0).set dst (rs.getD dst 0 + 0) = rs := by
      simp only [Nat.add_zero]
      rw [set_eq_self_of_getD (hr.1 ▸ hsrc) hv, set_eq_self_of_getD (hr.1 ▸ hdst) rfl]
    exact ⟨t, qt', by simp; omega, heq.symm ▸ hr', by simpa [oEntry] using hrun⟩
  | succ v ih =>
    intro rs q0 hv hr
    have hlen := hr.1
    obtain ⟨t1, q1, ht1, hr1, hrun1⟩ := regDec_exec_pos hdec A wt hr hsrc (by omega)
    have hsub : rs.getD src 0 - 1 = v := by omega
    rw [hsub] at hr1
    set rs1 := rs.set src v
    obtain ⟨t2, q2, ht2, hr2, hrun2⟩ := regInc_exec hinc.retarget A wt hr1 hdst
    set rs2 := rs1.set dst (rs1.getD dst 0 + 1)
    have hv2 : rs2.getD src 0 = v := by
      dsimp [rs2, rs1]; rw [getD_set_ne hne, getD_set_same (hlen ▸ hsrc)]
    have hsum1 : rs1.sum + 1 = rs.sum := by
      have := sum_set_dec_eq (hlen ▸ hsrc) (by omega : 0 < rs.getD src 0)
      rw [hsub] at this; exact this
    have hsum2 : rs2.sum = rs.sum := by
      have := sum_set_inc_eq (regs := rs1) (j := dst) (by simp [rs1, hlen, hdst])
      dsimp only [rs2]; omega
    obtain ⟨t3, qt', ht3, hr3, hrun3⟩ := ih rs2 q2 hv2 hr2
    have hfinal_regs : (rs2.set src 0).set dst (rs2.getD dst 0 + v) =
        (rs.set src 0).set dst (rs.getD dst 0 + (v + 1)) := by
      have gdst : rs2.getD dst 0 = rs.getD dst 0 + 1 := by
        dsimp [rs2, rs1]; rw [getD_set_same (by simp [hlen, hdst]), getD_set_ne hne.symm]
      rw [gdst]
      apply List.ext_getElem (by simp [rs2, rs1])
      intro i hi1 hi2
      dsimp [rs2, rs1]
      by_cases hd : dst = i
      · subst hd; simp [Nat.add_assoc, Nat.add_comm 1 v]
      · by_cases hs : src = i
        · subst hs; simp [hd]
        · simp [hd, hs]
    rw [hfinal_regs] at hr3
    refine ⟨t1 + (t2 + t3), qt', ?_, hr3, ?_⟩
    · rw [hsum2] at ht3; rw [Nat.succ_mul]; omega
    · rw [run_add, hrun1]
      have hent : exits2 (oEntry (OBlock.nop.retarget (fun _ => (0 : Fin 2))) (base + (regDec S src).len) (exits2 (exits 0) base))
          (oEntry ((regInc S dst).retarget (fun _ => (1 : Fin 2)))
            (base + (regDec S src).len + (OBlock.nop.retarget (fun _ => (0 : Fin 2))).len) (exits2 (exits 0) base)) 1 =
          base + (regDec S src).len := by simp [oEntry]
      simp only [OBlock.retarget_len, OBlock.nop_len, Nat.add_zero] at hrun2
      rw [hent, run_add, hrun2, exits2_one]; exact hrun3

private def copyToScratch (S src dst tmp : Nat) : OBlock 1 :=
  (moveAdd2 S src dst tmp).seq (moveAdd1 S tmp src)

@[simp] private theorem copyToScratch_len_pos (S src dst tmp : Nat) :
    0 < (copyToScratch S src dst tmp).len := by simp [copyToScratch]

private theorem copyToScratch_exec {p : Program} {S src dst tmp base : Nat} {exits : Fin 1 → Nat}
    (h : OInstalled (copyToScratch S src dst tmp) p base exits) (A : Word → Bool)
    (hsrc : src < S) (hdst : dst < S) (htmp : tmp < S)
    (hne01 : src ≠ dst) (hne02 : src ≠ tmp) (hne12 : dst ≠ tmp)
    {regs : List Nat} (wt : Tape) {qt : Tape} (hqt : RegTape S regs qt)
    (hdst0 : regs.getD dst 0 = 0) (htmp0 : regs.getD tmp 0 = 0) :
    let v := regs.getD src 0
    ∃ t qt', t ≤ (v + 1) * (20 * regs.sum + 25 * S + 30) ∧
      RegTape S (regs.set dst v) qt' ∧
      OracleTapeMachine.run p A t (base, (wt, qt)) = (exits 0, (wt, qt')) := by
  have hm1 := h.seq_left (Or.inl (by decide))
  have hm2 := h.seq_right
  set v := regs.getD src 0
  have hv_le : v ≤ regs.sum := by
    have hlt : src < regs.length := hqt.1 ▸ hsrc
    have hveq : v = regs[src] := by simp [v, List.getD_eq_getElem?_getD, hlt]
    rw [hveq]; exact List.le_sum_of_mem (List.getElem_mem hlt)
  obtain ⟨t1, q1, ht1, hr1, hrun1⟩ := moveAdd2_exec hm1 A hsrc hdst htmp hne01 hne02 hne12 wt hqt
  simp only [hdst0, htmp0, Nat.zero_add] at hr1
  set regs1 := ((regs.set src 0).set dst v).set tmp v
  have hv1_tmp : regs1.getD tmp 0 = v := by
    dsimp [regs1]; rw [getD_set_same (by simp [hqt.1, htmp])]
  have hv1_src : regs1.getD src 0 = 0 := by
    dsimp [regs1]; rw [getD_set_ne hne02, getD_set_ne hne01, getD_set_same (hqt.1 ▸ hsrc)]
  have hsum1 : regs1.sum ≤ regs.sum + v := by
    have hs0 : (regs.set src 0).sum + v = regs.sum := by
      have hlt : src < regs.length := hqt.1 ▸ hsrc
      have hs_val : regs[src] = v := by simp [v, List.getD_eq_getElem?_getD, hlt]
      have hsp : regs = regs.take src ++ regs[src] :: regs.drop (src + 1) := by simp
      have hsp0 : regs.set src 0 = regs.take src ++ 0 :: regs.drop (src + 1) := by
        rw [List.set_eq_take_cons_drop _ hlt]
      have a0 := congrArg List.sum hsp; have a1 := congrArg List.sum hsp0
      simp [hs_val] at a0 a1; omega
    have hs1 := sum_set_le_add (regs.set src 0) dst v
    have hs2 := sum_set_le_add ((regs.set src 0).set dst v) tmp v
    dsimp only [regs1]; omega
  obtain ⟨t2, qt', ht2, hr2, hrun2⟩ := moveAdd1_exec hm2 A htmp hsrc hne02.symm wt hr1
  rw [hv1_tmp] at ht2; rw [hv1_tmp, hv1_src, Nat.zero_add] at hr2
  have hregs_eq : (regs1.set tmp 0).set src v = regs.set dst v := by
    dsimp only [regs1]
    rw [List.set_set, list_set_comm_ne _ hne02.symm, list_set_comm_ne _ hne01.symm, List.set_set,
      list_set_comm_ne _ hne12, list_set_comm_ne _ hne02,
      set_eq_self_of_getD (hqt.1 ▸ htmp) htmp0, set_eq_self_of_getD (hqt.1 ▸ hsrc) rfl]
  rw [hregs_eq] at hr2
  refine ⟨t1 + t2, qt', ?_, hr2, ?_⟩
  · have ht1' : t1 ≤ (v + 1) * (12 * regs.sum + 15 * S + 18) :=
      le_trans ht1 (Nat.mul_le_mul_left _ (by omega))
    have ht2' : t2 ≤ (v + 1) * (8 * regs.sum + 10 * S + 12) :=
      le_trans ht2 (Nat.mul_le_mul_left _ (by omega))
    calc t1 + t2
        ≤ (v + 1) * (12 * regs.sum + 15 * S + 18) + (v + 1) * (8 * regs.sum + 10 * S + 12) :=
          Nat.add_le_add ht1' ht2'
      _ = (v + 1) * ((12 * regs.sum + 15 * S + 18) + (8 * regs.sum + 10 * S + 12)) :=
          (Nat.mul_add _ _ _).symm
      _ = (v + 1) * (20 * regs.sum + 25 * S + 30) := by congr 1; omega
  · rw [run_add, hrun1, exits1_app, oEntry_of_pos (moveAdd1_len_pos _ _ _)]; exact hrun2

/-! ### User-Register View (`UserTape`), Comparison, `emitBit`, `readX`, `initStream`, `finishStream` -/

private def UserTape (U : Nat) (user : List Nat) (qt : Tape) : Prop :=
  user.length = U ∧ RegTape (U + 3) (user ++ [0, 0, 0]) qt

private theorem pad3_getD_0 {U : Nat} {user : List Nat} (hU : user.length = U) (a b c : Nat) :
    (user ++ [a, b, c]).getD U 0 = a := by
  subst hU; rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl

private theorem pad3_getD_1 {U : Nat} {user : List Nat} (hU : user.length = U) (a b c : Nat) :
    (user ++ [a, b, c]).getD (U + 1) 0 = b := by
  subst hU; rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left]; rfl

private theorem pad3_getD_2 {U : Nat} {user : List Nat} (hU : user.length = U) (a b c : Nat) :
    (user ++ [a, b, c]).getD (U + 2) 0 = c := by
  subst hU; rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left]; rfl

private theorem pad3_set_0 {U : Nat} {user : List Nat} (hU : user.length = U) (a b c v : Nat) :
    (user ++ [a, b, c]).set U v = user ++ [v, b, c] := by
  subst hU; rw [List.set_append_right _ _ (Nat.le_refl _), Nat.sub_self]; rfl

private theorem pad3_set_1 {U : Nat} {user : List Nat} (hU : user.length = U) (a b c v : Nat) :
    (user ++ [a, b, c]).set (U + 1) v = user ++ [a, v, c] := by
  subst hU; rw [List.set_append_right _ _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left]; rfl

private theorem pad3_getD_lt {U j : Nat} {user : List Nat} (hU : user.length = U) (hj : j < U)
    (a b c : Nat) : (user ++ [a, b, c]).getD j 0 = user.getD j 0 := by
  subst hU; rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hj]

private theorem pad3_set_lt {U j : Nat} {user : List Nat} (hU : user.length = U) (hj : j < U)
    (a b c v : Nat) : (user ++ [a, b, c]).set j v = user.set j v ++ [a, b, c] := by
  subst hU; simp [List.set_append, hj]

private def subScratchLoop (S s0 s1 : Nat) : OBlock 1 :=
  OBlock.loop ((regDec S s0).seq2
    (OBlock.nop.retarget (fun _ => 0))
    ((regDec S s1).retarget (fun _ => 1)))

@[simp] private theorem subScratchLoop_len_pos (S s0 s1 : Nat) :
    0 < (subScratchLoop S s0 s1).len := by simp [subScratchLoop]

private theorem subScratchLoop_exec {p : Program} {U base : Nat} {exits : Fin 1 → Nat}
    (h : OInstalled (subScratchLoop (U + 3) U (U + 1)) p base exits) (A : Word → Bool)
    {user : List Nat} (hU : user.length = U) (wt : Tape) :
    ∀ (va vb : Nat) {qt : Tape},
      RegTape (U + 3) (user ++ [va, vb, 0]) qt →
      ∃ t qt', t ≤ (va + 1) * (4 * (user.sum + va + vb) + 10 * (U + 3) + 12) ∧
        RegTape (U + 3) (user ++ [0, vb - va, 0]) qt' ∧
        OracleTapeMachine.run p A t (base, (wt, qt)) = (exits 0, (wt, qt')) := by
  have hbody := h.loop (by simp)
  obtain ⟨hd0, _, hd1⟩ := hbody.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
  intro va
  induction va with
  | zero =>
    intro vb qt hqt
    obtain ⟨t, qt', ht, hr', hrun⟩ := regDec_exec_zero hd0 A wt hqt (by omega) (pad3_getD_0 hU 0 vb 0)
    have hsum : (user ++ [0, vb, 0]).sum = user.sum + 0 + vb := by simp
    exact ⟨t, qt', by rw [hsum] at ht; simp at ht ⊢; omega, by simpa using hr',
      by simpa [oEntry] using hrun⟩
  | succ va ih =>
    intro vb qt hqt
    have hpos0 : 0 < (user ++ [va + 1, vb, 0]).getD U 0 := by rw [pad3_getD_0 hU]; omega
    obtain ⟨t1, q1, ht1, hr1, hrun1⟩ := regDec_exec_pos hd0 A wt hqt (by omega) hpos0
    rw [pad3_getD_0 hU, Nat.add_sub_cancel, pad3_set_0 hU] at hr1
    have hent1 : exits2
        (oEntry (OBlock.nop.retarget (fun _ => (0 : Fin 2))) (base + (regDec (U + 3) U).len) (exits2 (exits 0) base))
        (oEntry ((regDec (U + 3) (U + 1)).retarget (fun _ => (1 : Fin 2)))
          (base + (regDec (U + 3) U).len + (OBlock.nop.retarget (fun _ => (0 : Fin 2))).len) (exits2 (exits 0) base)) 1 =
        base + (regDec (U + 3) U).len := by simp [oEntry]
    have hd1' : OInstalled (regDec (U + 3) (U + 1)) p (base + (regDec (U + 3) U).len) (fun _ => base) := by
      simpa [exits2] using hd1.retarget
    have hstep2 : ∃ t2 q2, t2 ≤ 2 * (user.sum + va + vb) + 5 * (U + 3) + 6 ∧
        RegTape (U + 3) (user ++ [va, vb - 1, 0]) q2 ∧
        OracleTapeMachine.run p A t2 (base + (regDec (U + 3) U).len, (wt, q1)) = (base, (wt, q2)) := by
      cases vb with
      | zero =>
        obtain ⟨t2, q2, ht2, hr2, hrun2⟩ :=
          regDec_exec_zero hd1' A wt hr1 (by omega) (pad3_getD_1 hU va 0 0)
        have hs : (user ++ [va, 0, 0]).sum = user.sum + va + 0 := by simp [Nat.add_assoc]
        exact ⟨t2, q2, by rw [hs] at ht2; exact ht2, hr2, hrun2⟩
      | succ vb' =>
        have hp1 : 0 < (user ++ [va, vb' + 1, 0]).getD (U + 1) 0 := by rw [pad3_getD_1 hU]; omega
        obtain ⟨t2, q2, ht2, hr2, hrun2⟩ := regDec_exec_pos hd1' A wt hr1 (by omega) hp1
        rw [pad3_getD_1 hU, Nat.add_sub_cancel, pad3_set_1 hU] at hr2
        have hs : (user ++ [va, vb' + 1, 0]).sum = user.sum + va + (vb' + 1) := by simp [Nat.add_assoc]
        exact ⟨t2, q2, by rw [hs] at ht2; exact ht2, hr2, hrun2⟩
    obtain ⟨t2, q2, ht2, hr2, hrun2⟩ := hstep2
    obtain ⟨t3, qt', ht3, hr3, hrun3⟩ := ih (vb - 1) hr2
    have hsub_sub : vb - 1 - va = vb - (va + 1) := by omega
    rw [hsub_sub] at hr3
    have hs0 : (user ++ [va + 1, vb, 0]).sum = user.sum + (va + 1) + vb := by simp [Nat.add_assoc]
    rw [hs0] at ht1
    refine ⟨t1 + (t2 + t3), qt', ?_, hr3, ?_⟩
    · have ht3' : t3 ≤ (va + 1) * (4 * (user.sum + (va + 1) + vb) + 10 * (U + 3) + 12) :=
        le_trans ht3 (Nat.mul_le_mul_left _ (by omega))
      rw [Nat.succ_mul]; omega
    · rw [run_add, hrun1, hent1, run_add, hrun2]; exact hrun3

private def cmpLtBlock (U a b : Nat) : OBlock 2 :=
  let S := U + 3
  (copyToScratch S a U (U + 2)).seq
    ((copyToScratch S b (U + 1) (U + 2)).seq
      ((subScratchLoop S U (U + 1)).seq
        ((regDec S (U + 1)).seq2
          (OBlock.nop.retarget (fun _ => 0))
          ((clearSlot S (U + 1)).retarget (fun _ => 1)))))

@[simp] private theorem cmpLtBlock_len_pos (U a b : Nat) : 0 < (cmpLtBlock U a b).len := by
  simp [cmpLtBlock]

private theorem cmpLtBlock_exec {p : Program} {U a b base : Nat} {exits : Fin 2 → Nat}
    (h : OInstalled (cmpLtBlock U a b) p base exits) (A : Word → Bool)
    (ha : a < U) (hb : b < U) {user : List Nat} (wt : Tape) {qt : Tape}
    (hut : UserTape U user qt) :
    let va := user.getD a 0
    let vb := user.getD b 0
    ∃ t qt', t ≤ 4 * (user.sum + 1) * (40 * user.sum + 25 * (U + 3) + 40) ∧
      UserTape U user qt' ∧
      OracleTapeMachine.run p A t (base, (wt, qt)) =
        (exits (if va < vb then 1 else 0), (wt, qt')) := by
  obtain ⟨hU, hqt⟩ := hut
  have hc1 := h.seq_left (Or.inl (Nat.zero_lt_succ _))
  have hr1 := h.seq_right
  have hc2 := hr1.seq_left (Or.inl (Nat.zero_lt_succ _))
  have hr2 := hr1.seq_right
  have hsub := hr2.seq_left (Or.inl (Nat.zero_lt_succ _))
  obtain ⟨hdec, _, hclr⟩ := hr2.seq_right.seq2_parts (Or.inl (Nat.zero_lt_succ _)) (Or.inl (Nat.zero_lt_succ _))
  set va := user.getD a 0
  set vb := user.getD b 0
  have hva_le : va ≤ user.sum := by
    have hlt : a < user.length := hU ▸ ha
    have : va = user[a] := by simp [va, List.getD_eq_getElem?_getD, hlt]
    rw [this]; exact List.le_sum_of_mem (List.getElem_mem hlt)
  have hvb_le : vb ≤ user.sum := by
    have hlt : b < user.length := hU ▸ hb
    have : vb = user[b] := by simp [vb, List.getD_eq_getElem?_getD, hlt]
    rw [this]; exact List.le_sum_of_mem (List.getElem_mem hlt)
  obtain ⟨t1, q1, ht1, hq1, hrun1⟩ := copyToScratch_exec hc1 A (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) wt hqt (pad3_getD_0 hU 0 0 0) (pad3_getD_2 hU 0 0 0)
  have hsum0 : (user ++ [0, 0, 0]).sum = user.sum := by simp
  rw [pad3_getD_lt hU ha, hsum0] at ht1
  rw [pad3_getD_lt hU ha, pad3_set_0 hU] at hq1
  obtain ⟨t2, q2, ht2, hq2, hrun2⟩ := copyToScratch_exec hc2 A (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) wt hq1 (pad3_getD_1 hU va 0 0) (pad3_getD_2 hU va 0 0)
  have hsum_q1 : (user ++ [va, 0, 0]).sum = user.sum + va := by simp [Nat.add_assoc]
  rw [pad3_getD_lt hU hb, hsum_q1] at ht2
  rw [pad3_getD_lt hU hb, pad3_set_1 hU] at hq2
  obtain ⟨t3, q3, ht3, hq3, hrun3⟩ := subScratchLoop_exec hsub A hU wt va vb hq2
  let b3 := base + (copyToScratch (U + 3) a U (U + 2)).len +
    (copyToScratch (U + 3) b (U + 1) (U + 2)).len + (subScratchLoop (U + 3) U (U + 1)).len
  have hb1 : oEntry ((copyToScratch (U + 3) b (U + 1) (U + 2)).seq
      ((subScratchLoop (U + 3) U (U + 1)).seq
        ((regDec (U + 3) (U + 1)).seq2 (OBlock.nop.retarget (fun _ => 0))
          ((clearSlot (U + 3) (U + 1)).retarget (fun _ => 1)))))
      (base + (copyToScratch (U + 3) a U (U + 2)).len) exits =
      base + (copyToScratch (U + 3) a U (U + 2)).len := by simp [oEntry]
  have hb2 : oEntry ((subScratchLoop (U + 3) U (U + 1)).seq
      ((regDec (U + 3) (U + 1)).seq2 (OBlock.nop.retarget (fun _ => 0))
        ((clearSlot (U + 3) (U + 1)).retarget (fun _ => 1))))
      (base + (copyToScratch (U + 3) a U (U + 2)).len + (copyToScratch (U + 3) b (U + 1) (U + 2)).len) exits =
      base + (copyToScratch (U + 3) a U (U + 2)).len + (copyToScratch (U + 3) b (U + 1) (U + 2)).len := by
    simp [oEntry]
  have hb3 : oEntry ((regDec (U + 3) (U + 1)).seq2 (OBlock.nop.retarget (fun _ => 0))
      ((clearSlot (U + 3) (U + 1)).retarget (fun _ => 1))) b3 exits = b3 := by simp [oEntry]
  have hsum_q3 : (user ++ [0, vb - va, 0]).sum = user.sum + (vb - va) := by simp
  set M := (user.sum + 1) * (40 * user.sum + 25 * (U + 3) + 40)
  have h4M : 4 * M = 4 * (user.sum + 1) * (40 * user.sum + 25 * (U + 3) + 40) :=
    (Nat.mul_assoc 4 _ _).symm
  have hb_t1 : t1 ≤ M := le_trans ht1 (Nat.mul_le_mul (by omega) (by omega))
  have hb_t2 : t2 ≤ M := le_trans ht2 (Nat.mul_le_mul (by omega) (by omega))
  have hb_t3 : t3 ≤ M := le_trans ht3 (Nat.mul_le_mul (by omega) (by omega))
  by_cases hlt : va < vb
  · have hp_s1 : 0 < (user ++ [0, vb - va, 0]).getD (U + 1) 0 := by rw [pad3_getD_1 hU]; omega
    obtain ⟨t4, q4, ht4, hq4, hrun4⟩ := regDec_exec_pos hdec A wt hq3 (by omega) hp_s1
    let rem := vb - va - 1
    rw [pad3_getD_1 hU, pad3_set_1 hU] at hq4; rw [hsum_q3] at ht4
    obtain ⟨t5, qt', ht5, hq5, hrun5⟩ := clearSlot_exec hclr.retarget A wt hq4 (by omega)
    rw [pad3_set_1 hU] at hq5
    have hs5 : (user ++ [0, rem, 0]).sum = user.sum + rem := by simp
    rw [pad3_getD_1 hU, hs5] at ht5
    simp only [OBlock.retarget_len, OBlock.nop_len, Nat.add_zero] at hrun5
    have hent4 : exits2
        (oEntry (OBlock.nop.retarget (fun _ => (0 : Fin 2))) (b3 + (regDec (U + 3) (U + 1)).len) exits)
        (oEntry ((clearSlot (U + 3) (U + 1)).retarget (fun _ => (1 : Fin 2)))
          (b3 + (regDec (U + 3) (U + 1)).len + (OBlock.nop.retarget (fun _ => (0 : Fin 2))).len) exits) 1 =
        b3 + (regDec (U + 3) (U + 1)).len := by simp [oEntry]
    have hb_t45 : t4 + t5 ≤ M := by
      have hrem_lt : rem + 1 ≤ user.sum := by omega
      have ht5' : t5 ≤ rem.succ * (4 * user.sum + 5 * (U + 3) + 6) :=
        le_trans ht5 (Nat.mul_le_mul_left _ (by omega))
      have ht4' : t4 ≤ 1 * (4 * user.sum + 5 * (U + 3) + 6) := by omega
      have h45 : t4 + t5 ≤ (rem.succ + 1) * (4 * user.sum + 5 * (U + 3) + 6) := by
        rw [Nat.add_mul]; omega
      exact le_trans h45 (Nat.mul_le_mul (by omega) (by omega))
    refine ⟨t1 + (t2 + (t3 + (t4 + t5))), qt', by rw [← h4M]; omega, ⟨hU, hq5⟩, ?_⟩
    simp only [hlt, ↓reduceIte]
    rw [run_add, hrun1, exits1_app, hb1, run_add, hrun2, exits1_app, hb2,
      run_add, hrun3, exits1_app, hb3, run_add, hrun4]
    change OracleTapeMachine.run p A t5 (exits2 _ _ 1, (wt, q4)) = _
    rw [hent4]; exact hrun5
  · have hz_s1 : (user ++ [0, vb - va, 0]).getD (U + 1) 0 = 0 := by rw [pad3_getD_1 hU]; omega
    obtain ⟨t4, qt', ht4, hq4, hrun4⟩ := regDec_exec_zero hdec A wt hq3 (by omega) hz_s1
    have hsub0 : vb - va = 0 := by omega
    rw [hsub0] at hq4 ht4; rw [hsum0] at ht4
    have hb_t4 : t4 ≤ M := by
      have : 1 * (2 * user.sum + 5 * (U + 3) + 6) ≤ M := Nat.mul_le_mul (by omega) (by omega)
      omega
    refine ⟨t1 + (t2 + (t3 + t4)), qt', by rw [← h4M]; omega, ⟨hU, hq4⟩, ?_⟩
    simp only [hlt, ↓reduceIte]
    rw [run_add, hrun1, exits1_app, hb1, run_add, hrun2, exits1_app, hb2,
      run_add, hrun3, exits1_app, hb3]
    simpa [oEntry] using hrun4

private theorem run_seq {p : Program} {A : Word → Bool} {t1 t2 : Nat} {c0 c1 c2 : Config}
    (h1 : OracleTapeMachine.run p A t1 c0 = c1) (h2 : OracleTapeMachine.run p A t2 c1 = c2) :
    OracleTapeMachine.run p A (t1 + t2) c0 = c2 := by
  rw [run_add, h1, h2]

private def emitBitBlock (b : Bool) : OBlock 1 :=
  liftW ((Block.atom (if b then 5 else 4)).seq (Block.atom 2))

@[simp] private theorem emitBitBlock_len (b : Bool) : (emitBitBlock b).len = 2 := rfl

private theorem emitBitBlock_exec {p : Program} {b : Bool} {base : Nat} {exits : Fin 1 → Nat}
    (h : OInstalled (emitBitBlock b) p base exits) (A : Word → Bool)
    {x out : Word} {wt : Tape} (qt : Tape) (hwt : StreamTape x out wt) :
    ∃ wt', StreamTape x (out ++ [b]) wt' ∧
      OracleTapeMachine.run p A 2 (base, (wt, qt)) = (exits 0, (wt', qt)) := by
  obtain ⟨nr, rfl⟩ := hwt
  have hb := isoBinProg_installed h.1 h.2.1
  have ha1 := hb.seq_left (Or.inl (by decide))
  have ha2 := hb.seq_right
  set L := (out.map some).reverse ++ none :: ((x.map some).reverse ++ [none])
  have hs1 := Block.atom_exec ha1 (t := (L, none, blanks nr))
    (t' := (L, some b, blanks nr)) (by cases b <;> simp [BinaryMachine.action, BinaryMachine.write])
  have hbnr : BinaryMachine.right (L, some b, blanks nr) = (some b :: L, none, blanks (nr - 1)) := by
    cases nr <;> simp [BinaryMachine.right, blanks, List.replicate_succ]
  have hs2 := Block.atom_exec ha2 (t := (L, some b, blanks nr))
    (t' := (some b :: L, none, blanks (nr - 1))) (by simp [BinaryMachine.action, hbnr])
  have hex := execComp (by simpa [entry] using hs1) hs2
  refine ⟨(some b :: L, none, blanks (nr - 1)), ⟨nr - 1, by simp [L, List.append_assoc]⟩, ?_⟩
  exact liftW_exec h A hex

private def skipBitsStay : Block 1 := Block.loop (Block.branch3 (0, 3) (1, 1) (1, 1))

@[simp] private theorem skipBitsStay_len : skipBitsStay.len = 1 := rfl

private theorem skipBitsStay_exec {p : BinaryMachine.Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed skipBitsStay p base exits) (w : Word) (R : List Symbol) :
    Executes (BinaryMachine.step p) (base, leftView ((w.map some).reverse ++ [none]) R)
      (w.length + 1) (exits 0, [], none, (w.map some) ++ R) := by
  have hb := h.loop (by decide)
  induction w using List.reverseRecOn generalizing R with
  | nil =>
    simpa [leftView, BinaryMachine.action, BinaryMachine.write] using
      Block.branch3_exec hb (t := ([], none, R)) (t' := ([], none, R)) rfl
  | append_singleton ws b ih =>
    have hs1 := Block.branch3_exec hb
      (t := leftView (some b :: ((ws.map some).reverse ++ [none])) R)
      (t' := leftView ((ws.map some).reverse ++ [none]) (some b :: R))
      (by cases b <;> simp [BinaryMachine.action, left_leftView_cons])
    have hs1' : Executes (BinaryMachine.step p)
        (base, leftView (some b :: ((ws.map some).reverse ++ [none])) R) 1
        (base, leftView ((ws.map some).reverse ++ [none]) (some b :: R)) := by
      cases b <;> simpa using hs1
    have hs2 := ih (some b :: R)
    simpa [List.map_append, List.reverse_append, List.append_assoc, Nat.add_comm 1] using
      execComp hs1' hs2

private def rewindToX0 : Block 1 :=
  (Block.atom 1).seq (skipBitsLeft.seq (skipBitsStay.seq (Block.atom 2)))

@[simp] private theorem rewindToX0_len : rewindToX0.len = 4 := rfl

private theorem rewindToX0_exec {p : BinaryMachine.Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed rewindToX0 p base exits) (x out : Word) (nr : Nat) :
    let R_out := none :: ((out.map some) ++ blanks (nr + 1))
    let ys := (x.map some) ++ R_out
    Executes (BinaryMachine.step p)
      (base, (out.map some).reverse ++ none :: ((x.map some).reverse ++ [none]), none, blanks nr)
      (out.length + x.length + 4)
      (exits 0, [none], ys.head?.getD none, ys.tail) := by
  have ha1 := h.seq_left (Or.inl (by decide))
  have hr1 := h.seq_right
  have hsbl := hr1.seq_left (Or.inl (by decide))
  have hr2 := hr1.seq_right
  have hsbs := hr2.seq_left (Or.inl (by decide))
  have ha2 := hr2.seq_right
  let L := (out.map some).reverse ++ none :: ((x.map some).reverse ++ [none])
  have h1 := Block.atom_exec ha1 (t := (L, none, blanks nr))
    (t' := leftView L (blanks (nr + 1)))
    (by simp [BinaryMachine.action, BinaryMachine.left, leftView, blanks, List.replicate_succ])
  have h2 := skipBitsLeft_exec hsbl out ((x.map some).reverse ++ [none]) (blanks (nr + 1))
  have h3 := skipBitsStay_exec hsbs x (none :: ((out.map some) ++ blanks (nr + 1)))
  let ys := (x.map some) ++ (none :: ((out.map some) ++ blanks (nr + 1)))
  have hys : ys = ys.head?.getD none :: ys.tail := by cases x <;> rfl
  have h4 := Block.atom_exec ha2 (t := ([], none, ys))
    (t' := ([none], ys.head?.getD none, ys.tail))
    (by rw [hys]; simp [BinaryMachine.action, BinaryMachine.right])
  have hall := execComp (by simpa [L, entry, Nat.add_assoc] using h1)
    (execComp (by simpa [entry, List.append_assoc, Nat.add_assoc] using h2)
      (execComp (by simpa [ys, entry, Nat.add_assoc] using h3)
        (by simpa [Nat.add_assoc] using h4)))
  have ht : 1 + ((out.length + 1) + ((x.length + 1) + 1)) = out.length + x.length + 4 := by omega
  rwa [ht] at hall

private def advanceXLoop (S : Nat) : OBlock 1 :=
  OBlock.loop ((regDec S (S - 3)).seq2
    (OBlock.nop.retarget (fun _ => 0))
    ((liftW (Block.branch3 (k := 2) (1, 3) (1, 2) (1, 2))).retarget (fun _ => 1)))

@[simp] private theorem advanceXLoop_len_pos (S : Nat) : 0 < (advanceXLoop S).len := by
  simp [advanceXLoop]

private theorem advanceXLoop_exec {p : Program} {U base : Nat} {exits : Fin 1 → Nat}
    (h : OInstalled (advanceXLoop (U + 3)) p base exits) (A : Word → Bool)
    {u0 : List Nat} (hu0 : u0.length = U) (x : Word) (R_out : List Symbol)
    (hR0 : R_out.head?.getD none = none) :
    ∀ (rem k : Nat) {qt : Tape},
      RegTape (U + 3) (u0 ++ [rem, 0, 0]) qt →
      let yk := ((x.drop k).map some) ++ R_out
      let yfin := ((x.drop (k + rem)).map some) ++ R_out
      ∃ t qt', t ≤ (rem + 1) * (2 * (u0.sum + rem) + 5 * (U + 3) + 8) ∧
        RegTape (U + 3) (u0 ++ [0, 0, 0]) qt' ∧
        OracleTapeMachine.run p A t
          (base, ((((x.take k).map some).reverse ++ [none], yk.head?.getD none, yk.tail), qt)) =
          (exits 0, ((((x.take (k + rem)).map some).reverse ++ [none], yfin.head?.getD none, yfin.tail), qt')) := by
  have hbody := h.loop (by simp)
  obtain ⟨hd, _, hbr⟩ := hbody.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
  have hsub3 : U + 3 - 3 = U := by omega
  rw [hsub3] at hd
  have hbr' : OInstalled (liftW (Block.branch3 (k := 2) (1, 3) (1, 2) (1, 2))) p
      (base + (regDec (U + 3) U).len) (fun _ => base) := by
    simpa [OBlock.retarget_len, OBlock.nop_len, Nat.add_zero, exits2] using hbr.retarget
  intro rem
  induction rem with
  | zero =>
    intro k qt hqt
    let wk : Tape := (((x.take k).map some).reverse ++ [none],
      ((((x.drop k).map some) ++ R_out).head?.getD none), ((((x.drop k).map some) ++ R_out).tail))
    obtain ⟨t, qt', ht, hr', hrun⟩ := regDec_exec_zero hd A wk hqt (by omega) (pad3_getD_0 hu0 0 0 0)
    have hs : (u0 ++ [0, 0, 0]).sum = u0.sum + 0 := by simp
    exact ⟨t, qt', by rw [hs] at ht; simp at ht ⊢; omega, hr',
      by simpa [wk, oEntry, Nat.add_zero] using hrun⟩
  | succ rem ih =>
    intro k qt hqt
    let yk := ((x.drop k).map some) ++ R_out
    let wk : Tape := (((x.take k).map some).reverse ++ [none], yk.head?.getD none, yk.tail)
    have hpos : 0 < (u0 ++ [rem + 1, 0, 0]).getD U 0 := by rw [pad3_getD_0 hu0]; omega
    obtain ⟨t1, q1, ht1, hr1, hrun1⟩ := regDec_exec_pos hd A wk hqt (by omega) hpos
    rw [pad3_getD_0 hu0, Nat.add_sub_cancel, pad3_set_0 hu0] at hr1
    have hs1 : (u0 ++ [rem + 1, 0, 0]).sum = u0.sum + (rem + 1) := by simp
    rw [hs1] at ht1
    have hent1 : exits2
        (oEntry (OBlock.nop.retarget (fun _ => (0 : Fin 2))) (base + (regDec (U + 3) U).len) (exits2 (exits 0) base))
        (oEntry ((liftW (Block.branch3 (k := 2) (1, 3) (1, 2) (1, 2))).retarget (fun _ => (1 : Fin 2)))
          (base + (regDec (U + 3) U).len + (OBlock.nop.retarget (fun _ => (0 : Fin 2))).len) (exits2 (exits 0) base)) 1 =
        base + (regDec (U + 3) U).len := by simp [oEntry]
    have hb_iso := isoBinProg_installed hbr'.1 hbr'.2.1
    let yk1 := ((x.drop (k + 1)).map some) ++ R_out
    let wk1 : Tape := (((x.take (k + 1)).map some).reverse ++ [none], yk1.head?.getD none, yk1.tail)
    have hw_step : OracleTapeMachine.run p A 1 (base + (regDec (U + 3) U).len, (wk, q1)) = (base, (wk1, q1)) := by
      by_cases hkx : k < x.length
      · have hdrop : x.drop k = x[k] :: x.drop (k + 1) := List.drop_eq_getElem_cons hkx
        have htake : x.take (k + 1) = x.take k ++ [x[k]] := List.take_succ_eq_append_getElem hkx
        have hwk_eq : wk = (((x.take k).map some).reverse ++ [none], some x[k], yk1) := by
          dsimp only [wk, yk, yk1]; rw [hdrop]; rfl
        have hwk1_eq : wk1 = (some x[k] :: (((x.take k).map some).reverse ++ [none]),
            yk1.head?.getD none, yk1.tail) := by
          dsimp only [wk1]; rw [htake, List.map_append, List.reverse_append, List.append_assoc]; rfl
        have hex_w := Block.branch3_exec hb_iso (t := wk) (t' := wk1)
          (by rw [hwk_eq, hwk1_eq]; cases x[k] <;> simp [BinaryMachine.action, BinaryMachine.right])
        exact liftW_exec hbr' A hex_w
      · have hge : x.length ≤ k := Nat.le_of_not_lt hkx
        have hdrop0 : x.drop k = [] := List.drop_eq_nil_of_le hge
        have hdrop1 : x.drop (k + 1) = [] := List.drop_eq_nil_of_le (by omega)
        have htake0 : x.take k = x := List.take_of_length_le hge
        have htake1 : x.take (k + 1) = x := List.take_of_length_le (by omega)
        have hwk_eq : wk = ((x.map some).reverse ++ [none], none, R_out.tail) := by
          simp [wk, yk, hdrop0, htake0, hR0]
        have hwk1_eq : wk1 = wk := by simp [wk, wk1, yk, yk1, hdrop0, hdrop1, htake0, htake1]
        have hex_w := Block.branch3_exec hb_iso (t := wk) (t' := wk)
          (by rw [hwk_eq]; simp [BinaryMachine.action, BinaryMachine.write])
        exact liftW_exec hbr' A (qf := base) (wf := wk1)
          (by rw [hwk1_eq]; rw [hwk_eq] at hex_w ⊢; simpa using hex_w)
    obtain ⟨t2, qt', ht2, hr2, hrun2⟩ := ih (k + 1) hr1
    have hk_add : k + 1 + rem = k + (rem + 1) := by omega
    rw [hk_add] at hrun2
    refine ⟨t1 + (1 + t2), qt', ?_, hr2, ?_⟩
    · have ht2' : t2 ≤ (rem + 1) * (2 * (u0.sum + (rem + 1)) + 5 * (U + 3) + 8) :=
        le_trans ht2 (Nat.mul_le_mul_left _ (by omega))
      rw [Nat.succ_mul]; omega
    · exact run_seq hrun1 (by rw [hent1]; exact run_seq hw_step hrun2)

private def returnFromX : Block 1 :=
  skipBitsRight.seq ((Block.atom 2).seq skipBitsRight)

@[simp] private theorem returnFromX_len : returnFromX.len = 3 := rfl

private theorem returnFromX_exec {p : BinaryMachine.Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed returnFromX p base exits) (x out : Word) (v nr : Nat) :
    let R_out := none :: ((out.map some) ++ blanks (nr + 1))
    let yv := ((x.drop v).map some) ++ R_out
    ∃ t, t ≤ x.length + out.length + 4 ∧
      Executes (BinaryMachine.step p)
        (base, ((x.take v).map some).reverse ++ [none], yv.head?.getD none, yv.tail) t
        (exits 0, (out.map some).reverse ++ none :: ((x.map some).reverse ++ [none]), none, blanks nr) := by
  have hsbr1 := h.seq_left (Or.inl (by decide))
  have hr1 := h.seq_right
  have ha2 := hr1.seq_left (Or.inl (by decide))
  have hsbr2 := hr1.seq_right
  let R0 := (out.map some) ++ blanks (nr + 1)
  have h1 := skipBitsRight_exec hsbr1 (x.drop v) (((x.take v).map some).reverse ++ [none]) R0
  have hcat : ((x.drop v).map some).reverse ++ (((x.take v).map some).reverse ++ [none]) =
      (x.map some).reverse ++ [none] := by
    rw [← List.append_assoc, ← List.reverse_append, ← List.map_append, List.take_append_drop]
  rw [hcat] at h1
  let yo := (out.map some) ++ none :: blanks nr
  have hR0_yo : R0 = yo := by simp [R0, yo, blanks, List.replicate_succ]
  have hyo : yo = yo.head?.getD none :: yo.tail := by cases out <;> rfl
  have h2 := Block.atom_exec ha2
    (t := ((x.map some).reverse ++ [none], none, yo))
    (t' := (none :: ((x.map some).reverse ++ [none]), yo.head?.getD none, yo.tail))
    (by rw [hyo]; simp [BinaryMachine.action, BinaryMachine.right])
  have h3 := skipBitsRight_exec hsbr2 out (none :: ((x.map some).reverse ++ [none])) (blanks nr)
  have hdv_le : (x.drop v).length ≤ x.length := by simp
  refine ⟨((x.drop v).length + 1) + (1 + (out.length + 1)), by omega, ?_⟩
  have h1' : Executes (BinaryMachine.step p)
      (base, ((x.take v).map some).reverse ++ [none],
        (((x.drop v).map some) ++ (none :: R0)).head?.getD none,
        (((x.drop v).map some) ++ (none :: R0)).tail)
      ((x.drop v).length + 1)
      (base + 1, (x.map some).reverse ++ [none], none, yo) := by
    rw [← hR0_yo]; simpa [entry] using h1
  exact execComp h1'
    (execComp (by simpa [yo, entry, Nat.add_assoc] using h2)
      (by simpa [yo, Nat.add_assoc] using h3))

private def readXBlock (U idx dst : Nat) : OBlock 1 :=
  let S := U + 3
  (copyToScratch S idx U (U + 2)).seq
    ((clearSlot S dst).seq
      ((liftW rewindToX0).seq
        ((advanceXLoop S).seq
          (((liftW (Block.branch3 (0, 3) (0, 4) (1, 5))).seq2 OBlock.nop (regInc S dst)).seq
            (liftW returnFromX)))))

@[simp] private theorem readXBlock_len_pos (U idx dst : Nat) : 0 < (readXBlock U idx dst).len := by
  simp [readXBlock]

private theorem readXBlock_exec {p : Program} {U idx dst base : Nat} {exits : Fin 1 → Nat}
    (h : OInstalled (readXBlock U idx dst) p base exits) (A : Word → Bool)
    (hidx : idx < U) (hdst : dst < U)
    {x out : Word} {user : List Nat} {wt qt : Tape}
    (hwt : StreamTape x out wt) (hut : UserTape U user qt) :
    let v := user.getD idx 0
    let bitVal := if OracleCircuit.lookup x v then 1 else 0
    ∃ t qt', t ≤ 4 * (user.sum + 1) * (20 * user.sum + 25 * (U + 3) + 40) +
        2 * out.length + 2 * x.length + 16 ∧
      UserTape U (user.set dst bitVal) qt' ∧
      OracleTapeMachine.run p A t (base, (wt, qt)) = (exits 0, (wt, qt')) := by
  obtain ⟨nr, hwt_eq⟩ := hwt
  obtain ⟨hU, hqt⟩ := hut
  have hc1 := h.seq_left (Or.inl (by decide)); have hr1 := h.seq_right
  have hcl := hr1.seq_left (Or.inl (by decide)); have hr2 := hr1.seq_right
  have hrw := hr2.seq_left (Or.inl (by decide)); have hr3 := hr2.seq_right
  have hadv := hr3.seq_left (Or.inl (by decide)); have hr4 := hr3.seq_right
  have hins := hr4.seq_left (Or.inl (by decide)); have hret := hr4.seq_right
  obtain ⟨hbr, _, hinc⟩ := hins.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
  set v := user.getD idx 0
  have hv_le : v ≤ user.sum := by
    have hlt : idx < user.length := hU ▸ hidx
    have : v = user[idx] := by simp [v, List.getD_eq_getElem?_getD, hlt]
    rw [this]; exact List.le_sum_of_mem (List.getElem_mem hlt)
  obtain ⟨t1, q1, ht1, hq1, hrun1⟩ := copyToScratch_exec hc1 A (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) wt hqt (pad3_getD_0 hU 0 0 0) (pad3_getD_2 hU 0 0 0)
  have hs0 : (user ++ [0, 0, 0]).sum = user.sum := by simp
  rw [pad3_getD_lt hU hidx, hs0] at ht1
  rw [pad3_getD_lt hU hidx, pad3_set_0 hU] at hq1
  obtain ⟨t2, q2, ht2, hq2, hrun2⟩ := clearSlot_exec hcl A wt hq1 (by omega)
  have hs1 : (user ++ [v, 0, 0]).sum = user.sum + v := by simp
  rw [pad3_getD_lt hU hdst, hs1] at ht2
  rw [pad3_set_lt hU hdst] at hq2
  set u0 := user.set dst 0
  have hu0_len : u0.length = U := by simp [u0, hU]
  have hu0_sum : u0.sum ≤ user.sum := by
    simpa [u0] using sum_set_le_add user dst 0
  have hdst_le : user.getD dst 0 ≤ user.sum := by
    have hlt : dst < user.length := hU ▸ hdst
    have : user.getD dst 0 = user[dst] := by simp [List.getD_eq_getElem?_getD, hlt]
    rw [this]; exact List.le_sum_of_mem (List.getElem_mem hlt)
  let R_out := none :: ((out.map some) ++ blanks (nr + 1))
  have hrun3 : OracleTapeMachine.run p A (out.length + x.length + 4)
      (base + (copyToScratch (U + 3) idx U (U + 2)).len + (clearSlot (U + 3) dst).len, (wt, q2)) =
      (base + (copyToScratch (U + 3) idx U (U + 2)).len + (clearSlot (U + 3) dst).len + 4,
        (([none], (((x.map some) ++ R_out).head?.getD none), (((x.map some) ++ R_out).tail)), q2)) := by
    have he_rw : oEntry ((advanceXLoop (U + 3)).seq
        (((liftW (Block.branch3 (0, 3) (0, 4) (1, 5))).seq2 OBlock.nop (regInc (U + 3) dst)).seq
          (liftW returnFromX)))
        (base + (copyToScratch (U + 3) idx U (U + 2)).len + (clearSlot (U + 3) dst).len + (liftW rewindToX0).len) exits =
        base + (copyToScratch (U + 3) idx U (U + 2)).len + (clearSlot (U + 3) dst).len + 4 := by
      simp [oEntry]
    have hrw' : OInstalled (liftW rewindToX0) p
        (base + (copyToScratch (U + 3) idx U (U + 2)).len + (clearSlot (U + 3) dst).len)
        (exits1 (base + (copyToScratch (U + 3) idx U (U + 2)).len + (clearSlot (U + 3) dst).len + 4)) := by
      rw [he_rw] at hrw; exact hrw
    have hex := rewindToX0_exec (isoBinProg_installed hrw'.1 hrw'.2.1) x out nr
    rw [hwt_eq]; exact liftW_exec hrw' A (qt := q2) hex
  obtain ⟨t4, q4, ht4, hq4, hrun4⟩ := advanceXLoop_exec hadv A hu0_len x R_out rfl v 0 hq2
  simp only [List.take_zero, List.map_nil, List.reverse_nil, List.nil_append,
    List.drop_zero, Nat.zero_add] at hrun4
  let yv := ((x.drop v).map some) ++ R_out
  let wv : Tape := (((x.take v).map some).reverse ++ [none], yv.head?.getD none, yv.tail)
  let b5 := base + (copyToScratch (U + 3) idx U (U + 2)).len + (clearSlot (U + 3) dst).len + 4 +
    (advanceXLoop (U + 3)).len
  let b6 := b5 + ((liftW (Block.branch3 (0, 3) (0, 4) (1, 5))).seq2 OBlock.nop (regInc (U + 3) dst)).len
  have hhead_yv : yv.head?.getD none = if v < x.length then some (OracleCircuit.lookup x v) else none := by
    by_cases hvx : v < x.length
    · have hdr : x.drop v = x[v] :: x.drop (v + 1) := List.drop_eq_getElem_cons hvx
      dsimp only [yv]; rw [hdr]; simp [OracleCircuit.lookup, hvx]
    · simp [yv, List.drop_eq_nil_of_le (Nat.le_of_not_lt hvx), R_out, hvx]
  have hstep5 : ∃ t5 q5, t5 ≤ 2 * user.sum + 5 * (U + 3) + 8 ∧
      RegTape (U + 3) (user.set dst (if OracleCircuit.lookup x v then 1 else 0) ++ [0, 0, 0]) q5 ∧
      OracleTapeMachine.run p A t5 (b5, (wv, q4)) = (b6, (wv, q5)) := by
    have hbr_iso := isoBinProg_installed hbr.1 hbr.2.1
    by_cases hbit : OracleCircuit.lookup x v = true
    · have hvx : v < x.length := by
        by_contra hnv
        simp [OracleCircuit.lookup, List.getElem?_eq_none (Nat.le_of_not_lt hnv)] at hbit
      have hwv_hd : wv.2.1 = some true := by simp [wv, hhead_yv, hvx, hbit]
      have hex_b := Block.branch3_exec hbr_iso (t := wv) (t' := wv)
        (by rcases wv with ⟨lw, hw, rw⟩; simp at hwv_hd; subst hwv_hd; simp [BinaryMachine.action, BinaryMachine.write])
      have hrun_b : OracleTapeMachine.run p A 1 (b5, (wv, q4)) = (b5 + 1, (wv, q4)) :=
        liftW_exec hbr A (qf := b5 + 1) (wf := wv) (by simpa [hwv_hd, oEntry] using hex_b)
      simp only [liftW_len, Block.branch3_len, OBlock.nop_len, Nat.add_zero] at hinc
      obtain ⟨t_inc, q5, ht_inc, hq5, hrun_inc⟩ := regInc_exec hinc A wv hq4 (by omega)
      have hu0_gd : (u0 ++ [0, 0, 0]).getD dst 0 = 0 := by
        rw [pad3_getD_lt hu0_len hdst]; exact getD_set_same (hU ▸ hdst) 0
      have hset_u0 : u0.set dst 1 = user.set dst 1 := by simp [u0]
      rw [hu0_gd, Nat.zero_add, pad3_set_lt hu0_len hdst, hset_u0] at hq5
      have hs_u0 : (u0 ++ [0, 0, 0]).sum = u0.sum := by simp
      rw [hs_u0] at ht_inc
      have hb6_eq : exits1 b6 0 = b6 := rfl
      refine ⟨1 + t_inc, q5, by omega, by simpa [hbit] using hq5, ?_⟩
      exact run_seq hrun_b (by simpa [b6, oEntry] using hrun_inc)
    · have hbit_f : OracleCircuit.lookup x v = false := by cases h : OracleCircuit.lookup x v <;> simp_all
      have hwv_not_true : wv.2.1 = none ∨ wv.2.1 = some false := by
        by_cases hvx : v < x.length <;> simp [wv, hhead_yv, hvx, hbit_f]
      refine ⟨1, q4, by omega, by simpa [hbit_f, u0] using hq4,
        liftW_exec hbr A (qf := b6) (wf := wv) ?_⟩
      rcases hwv_not_true with h0 | h0 <;>
        (have hx0 := Block.branch3_exec hbr_iso (t := wv) (t' := wv)
          (by rcases wv with ⟨lw, hw, rw⟩; simp at h0; subst h0; simp [BinaryMachine.action, BinaryMachine.write])
         simpa [h0, b6, oEntry] using hx0)
  obtain ⟨t5, q5, ht5, hq5, hrun5⟩ := hstep5
  obtain ⟨t6, ht6, hex6⟩ := returnFromX_exec (isoBinProg_installed hret.1 hret.2.1) x out v nr
  have hrun6 : OracleTapeMachine.run p A t6 (b6, (wv, q5)) = (exits 0, (wt, q5)) := by
    rw [hwt_eq]; exact liftW_exec hret A hex6
  set M := (user.sum + 1) * (20 * user.sum + 25 * (U + 3) + 40)
  have h4M : 4 * M = 4 * (user.sum + 1) * (20 * user.sum + 25 * (U + 3) + 40) :=
    (Nat.mul_assoc 4 _ _).symm
  have hb1 : t1 ≤ M := le_trans ht1 (Nat.mul_le_mul (by omega) (by omega))
  have hb2 : t2 ≤ M := le_trans ht2 (Nat.mul_le_mul (by omega) (by omega))
  have hb4 : t4 ≤ M := le_trans ht4 (Nat.mul_le_mul (by omega) (by omega))
  have hb5 : t5 ≤ M := by
    have : 1 * (2 * user.sum + 5 * (U + 3) + 8) ≤ M := Nat.mul_le_mul (by omega) (by omega)
    omega
  refine ⟨t1 + (t2 + ((out.length + x.length + 4) + (t4 + (t5 + t6)))), q5,
    by rw [← h4M]; omega, ⟨by simp [hU], hq5⟩, ?_⟩
  let b1 := base + (copyToScratch (U + 3) idx U (U + 2)).len
  let b2 := b1 + (clearSlot (U + 3) dst).len
  let b4 := b2 + 4
  have hrun1' : OracleTapeMachine.run p A t1 (base, (wt, qt)) = (b1, (wt, q1)) := by
    simpa [b1, oEntry] using hrun1
  have hrun2' : OracleTapeMachine.run p A t2 (b1, (wt, q1)) = (b2, (wt, q2)) := by
    simpa [b1, b2, oEntry] using hrun2
  have hrun3' : OracleTapeMachine.run p A (out.length + x.length + 4) (b2, (wt, q2)) =
      (b4, (([none], (((x.map some) ++ R_out).head?.getD none), (((x.map some) ++ R_out).tail)), q2)) := by
    simpa [b1, b2, b4, Nat.add_assoc] using hrun3
  have hrun4' : OracleTapeMachine.run p A t4
      (b4, (([none], (((x.map some) ++ R_out).head?.getD none), (((x.map some) ++ R_out).tail)), q2)) =
      (b5, (wv, q4)) := by
    simpa [b1, b2, b4, b5, wv, yv, oEntry, Nat.add_assoc] using hrun4
  have hrun5' : OracleTapeMachine.run p A t5 (b5, (wv, q4)) = (b6, (wv, q5)) := hrun5
  have hrun6' : OracleTapeMachine.run p A t6 (b6, (wv, q5)) = (exits 0, (wt, q5)) := by
    simpa [b1, b2, b4, b5, b6, Nat.add_assoc] using hrun6
  exact run_seq hrun1' (run_seq hrun2' (run_seq hrun3' (run_seq hrun4' (run_seq hrun5' hrun6'))))

/-! ### Stream Initialization (`initStream`) and Finalization (`finishStream`) -/

private def initArenaBin (S : Nat) : Block 1 :=
  (repSeq S (Block.atom 1)).seq ((repSeq S (Block.atom 2)).seq (Block.atom 4))

@[simp] private theorem initArenaBin_len (S : Nat) : (initArenaBin S).len = 2 * S + 1 := by
  simp [initArenaBin]; omega

private theorem initArenaBin_exec {p : BinaryMachine.Program} {S base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (initArenaBin S) p base exits) :
    Executes (BinaryMachine.step p) (base, blank) (2 * S + 1)
      (exits 0, arena (List.replicate S 0) ++ blanks 0, some false, []) := by
  have hl := h.seq_left (Or.inl (by decide))
  have hr1 := h.seq_right
  have hm := hr1.seq_left (Or.inl (by decide))
  have ha4 := hr1.seq_right
  have hs1 := rep_atom1_blanks S hl []
  have hs2 := rep_atom2_blanks S hm [] none []
  have hs3 := Block.atom_exec ha4 (t := (blanks S, none, []))
    (t' := (blanks S, some false, [])) (by simp [BinaryMachine.action, BinaryMachine.write])
  cases S with
  | zero =>
    simpa [initArenaBin, repSeq, entry, blank, arena, blanks] using hs3
  | succ S' =>
    rw [entry_of_pos (by simp [repSeq])] at hs1 hs2
    have hbl_eq : (([] : List Symbol), none, blanks (S' + 1) ++ []) =
        ([], (blanks (S' + 1) ++ none :: []).head?.getD none, (blanks (S' + 1) ++ none :: []).tail) := by
      simp only [blanks, List.replicate_succ, List.cons_append, List.head?_cons,
        Option.getD_some, List.tail_cons, List.append_nil, Prod.mk.injEq, true_and]
      rw [← List.replicate_succ', List.replicate_succ]
    rw [hbl_eq] at hs1
    simp only [List.append_nil] at hs2
    have hall := execComp (by simpa [entry, Nat.add_assoc] using hs1)
      (execComp (by simpa [entry, Nat.add_assoc] using hs2) (by simpa [Nat.add_assoc] using hs3))
    have har : blanks (S' + 1) = arena (List.replicate (S' + 1) 0) ++ blanks 0 := by
      rw [arena_zeros]; simp [blanks]
    have ht : S' + 1 + (S' + 1 + 1) = 2 * (S' + 1) + 1 := by omega
    rw [har, ht] at hall
    exact hall

private def initStream (U : Nat) : OBlock 1 :=
  let S := U + 3
  (liftQ (initArenaBin S)).seq
    ((liftW ((Block.atom 1).seq (Block.atom 2))).seq
      (OBlock.loop ((liftW (Block.branch3 (k := 2) (0, 2) (1, 2) (1, 2))).seq2
        (OBlock.nop.retarget (fun _ => 0))
        ((regInc S 0).retarget (fun _ => 1)))))

@[simp] private theorem initStream_len_pos (U : Nat) : 0 < (initStream U).len := by
  simp [initStream]

private theorem initStream_exec {p : Program} {U base : Nat} {exits : Fin 1 → Nat}
    (h : OInstalled (initStream U) p base exits) (hU_pos : 0 < U) (A : Word → Bool) (x : Word) :
    ∃ t wt' qt',
      t ≤ (x.length + 2) * (2 * x.length + 5 * (U + 3) + 12) ∧
      StreamTape x [] wt' ∧
      UserTape U (x.length :: List.replicate (U - 1) 0) qt' ∧
      OracleTapeMachine.run p A t (base, (initial x).2) = (exits 0, (wt', qt')) := by
  have hqa := h.seq_left (Or.inl (by decide)); have hr1 := h.seq_right
  have hsetup := hr1.seq_left (Or.inl (by decide)); have hloop := hr1.seq_right
  have hbody := hloop.loop (by simp)
  obtain ⟨hbr, _, hinc⟩ := hbody.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
  let S := U + 3
  have hrun1 : OracleTapeMachine.run p A (2 * S + 1) (base, (initial x).2) =
      (base + (2 * S + 1), ((BinaryMachine.initial x).2, (arena (List.replicate S 0) ++ blanks 0, some false, []))) := by
    have hex := initArenaBin_exec (isoBinProg_installed hqa.1 hqa.2.1)
    simpa [initial, oEntry] using liftQ_exec hqa A hex
  let xh := (x.map some).head?.getD none
  let xt := (x.map some).tail
  let q_init : Tape := (arena (List.replicate S 0) ++ blanks 0, some false, [])
  have hrun2 : OracleTapeMachine.run p A 2 (base + (2 * S + 1), ((BinaryMachine.initial x).2, q_init)) =
      (base + (2 * S + 1) + 2, (([none], xh, xt), q_init)) := by
    have he_lp : oEntry (OBlock.loop ((liftW (Block.branch3 (k := 2) (0, 2) (1, 2) (1, 2))).seq2
        (OBlock.nop.retarget (fun _ => 0)) ((regInc S 0).retarget (fun _ => 1))))
        (base + (2 * S + 1) + 2) exits = base + (2 * S + 1) + 2 := by simp [oEntry]
    have hsetup' : OInstalled (liftW ((Block.atom 1).seq (Block.atom 2))) p
        (base + (2 * S + 1)) (exits1 (base + (2 * S + 1) + 2)) := by
      simpa [S, he_lp, Nat.add_assoc] using hsetup
    have hbi := isoBinProg_installed hsetup'.1 hsetup'.2.1
    have hs1 := Block.atom_exec (hbi.seq_left (Or.inl (by decide)))
      (t := ([], xh, xt)) (t' := ([], none, xh :: xt)) (by simp [BinaryMachine.action, BinaryMachine.left])
    have hs2 := Block.atom_exec hbi.seq_right
      (t := ([], none, xh :: xt)) (t' := ([none], xh, xt)) (by simp [BinaryMachine.action, BinaryMachine.right])
    rw [entry_of_pos (by decide)] at hs1
    exact liftW_exec hsetup' A (qt := q_init) (execComp hs1 hs2)
  let bL := base + (2 * S + 1) + 2
  have hbr_iso := isoBinProg_installed hbr.1 hbr.2.1
  have hinc' : OInstalled (regInc S 0) p (bL + 1) (fun _ => bL) := by
    simpa [OBlock.retarget_len, OBlock.nop_len, Nat.add_zero, exits2] using hinc.retarget
  have hscan : ∀ (rem : Word) (L : List Symbol) (cnt : Nat) {qt : Tape},
      RegTape S (cnt :: List.replicate (S - 1) 0) qt →
      let ys := rem.map some
      ∃ t wt' qt',
        t ≤ (rem.length + 1) * (2 * (cnt + rem.length) + 5 * S + 8) ∧
        wt' = (none :: ((rem.map some).reverse ++ L), none, []) ∧
        RegTape S ((cnt + rem.length) :: List.replicate (S - 1) 0) qt' ∧
        OracleTapeMachine.run p A t (bL, ((L, ys.head?.getD none, ys.tail), qt)) = (exits 0, (wt', qt')) := by
    intro rem
    induction rem with
    | nil =>
      intro L cnt qt hqt
      have hs := Block.branch3_exec hbr_iso (t := (L, none, [])) (t' := (none :: L, none, []))
        (by simp [BinaryMachine.action, BinaryMachine.right])
      have hrun_end : OracleTapeMachine.run p A 1 (bL, ((L, none, []), qt)) =
          (exits 0, ((none :: L, none, []), qt)) :=
        liftW_exec hbr A (by simpa [oEntry, exits2] using hs)
      exact ⟨1, (none :: L, none, []), qt, by simp, by simp, by simpa using hqt, hrun_end⟩
    | cons b bs ih =>
      intro L cnt qt hqt
      let ybs := bs.map some
      have hs := Block.branch3_exec hbr_iso (t := (L, some b, ybs))
        (t' := (some b :: L, ybs.head?.getD none, ybs.tail))
        (by cases b <;> simp [BinaryMachine.action, BinaryMachine.right])
      have hrun_w : OracleTapeMachine.run p A 1 (bL, ((L, some b, ybs), qt)) =
          (bL + 1, ((some b :: L, ybs.head?.getD none, ybs.tail), qt)) :=
        liftW_exec hbr A (by cases b <;> simpa [oEntry, exits2] using hs)
      obtain ⟨t_inc, q1, ht_inc, hq1, hrun_inc⟩ :=
        regInc_exec hinc' A (some b :: L, ybs.head?.getD none, ybs.tail) hqt (by omega)
      simp only [List.getD_cons_zero, List.set_cons_zero] at hq1
      have hsum_c : (cnt :: List.replicate (S - 1) 0).sum = cnt := by simp
      rw [hsum_c] at ht_inc
      obtain ⟨t_rem, wt', qt', ht_rem, hwt', hqt', hrun_rem⟩ := ih (some b :: L) (cnt + 1) hq1
      have hc_add : cnt + 1 + bs.length = cnt + (b :: bs).length := by simp; omega
      rw [hc_add] at ht_rem hqt'
      refine ⟨1 + (t_inc + t_rem), wt', qt', ?_, by simpa [List.append_assoc] using hwt', hqt', ?_⟩
      · simp only [List.length_cons] at ht_rem ⊢
        have h1 : 1 + t_inc ≤ 2 * (cnt + (bs.length + 1)) + 5 * S + 8 := by omega
        rw [Nat.succ_mul]; omega
      · exact run_seq hrun_w (run_seq hrun_inc hrun_rem)
  have hrep_S : List.replicate S 0 = 0 :: List.replicate (S - 1) 0 := by
    have : S = (S - 1) + 1 := by omega
    conv_lhs => rw [this, List.replicate_succ]
  have hqt0 : RegTape S (0 :: List.replicate (S - 1) 0) q_init :=
    ⟨by simp [S], 0, by rw [← hrep_S]⟩
  obtain ⟨t3, wt', qt', ht3, hwt', hqt', hrun3⟩ := hscan x [none] 0 hqt0
  simp only [Nat.zero_add] at ht3 hqt'
  have huser_pad : (x.length :: List.replicate (S - 1) 0) =
      (x.length :: List.replicate (U - 1) 0) ++ [0, 0, 0] := by
    have hSU : S - 1 = (U - 1) + 3 := by omega
    rw [hSU, List.replicate_add]; rfl
  rw [huser_pad] at hqt'
  refine ⟨(2 * S + 1) + (2 + t3), wt', qt', ?_, ⟨0, by simpa [blanks] using hwt'⟩,
    ⟨by simp; omega, hqt'⟩, ?_⟩
  · have ht3' : t3 ≤ (x.length + 1) * (2 * x.length + 5 * (U + 3) + 12) :=
      le_trans ht3 (Nat.mul_le_mul_left _ (by dsimp [S]; omega))
    rw [show x.length + 2 = (x.length + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
    dsimp [S]; omega
  · exact run_seq hrun1 (run_seq hrun2 hrun3)

private def wipeBitsRight : Block 1 :=
  Block.loop ((Block.branch3 (0, 2) (1, 3) (1, 3)).seq2
    (Block.nop.retarget (fun _ => 0))
    ((Block.atom 2).retarget (fun _ => 1)))

@[simp] private theorem wipeBitsRight_len : wipeBitsRight.len = 2 := rfl

private theorem wipeBitsRight_exec {p : BinaryMachine.Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed wipeBitsRight p base exits) (w : Word) (R : List Symbol) :
    ∀ (k : Nat),
      let ys := (w.map some) ++ none :: R
      Executes (BinaryMachine.step p) (base, blanks k, ys.head?.getD none, ys.tail)
        (2 * w.length + 1) (exits 0, blanks (k + w.length + 1), R.head?.getD none, R.tail) := by
  have hbody := h.loop (by decide)
  obtain ⟨hb, _, hc1⟩ := hbody.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
  induction w with
  | nil =>
    intro k
    have hs := Block.branch3_exec hb (t := (blanks k, none, R))
      (t' := (none :: blanks k, R.head?.getD none, R.tail))
      (by simp [BinaryMachine.action, BinaryMachine.right])
    have hbl : (none : Symbol) :: blanks k = blanks (k + 0 + 1) := by simp [blanks, List.replicate_succ]
    rw [hbl] at hs
    simpa [entry] using hs
  | cons b ws ih =>
    intro k
    let yw := (ws.map some) ++ none :: R
    have hs1 := Block.branch3_exec hb (t := (blanks k, some b, yw))
      (t' := (blanks k, none, yw)) (by cases b <;> simp [BinaryMachine.action, BinaryMachine.write])
    have hs2 := Block.atom_exec hc1.retarget (t := (blanks k, none, yw))
      (t' := (none :: blanks k, yw.head?.getD none, yw.tail))
      (by simp [BinaryMachine.action, BinaryMachine.right])
    have h12 : Executes (BinaryMachine.step p) (base, blanks k, some b, yw) 2
        (base, blanks (k + 1), yw.head?.getD none, yw.tail) := by
      have hbl : (none : Symbol) :: blanks k = blanks (k + 1) := by simp [blanks, List.replicate_succ]
      rw [← hbl]
      cases b <;> simpa [entry] using execComp hs1 hs2
    have h3 := ih (k + 1)
    have hadd : k + 1 + ws.length + 1 = k + (b :: ws).length + 1 := by simp; omega
    rw [hadd] at h3
    simpa [yw, List.length_cons, Nat.mul_succ, Nat.add_assoc, Nat.add_comm 2] using execComp h12 h3

private def finishStream (U : Nat) : OBlock 1 :=
  (liftW (rewindToX0.seq wipeBitsRight)).seq (liftQ (wipeArena (U + 3)))

@[simp] private theorem finishStream_len_pos (U : Nat) : 0 < (finishStream U).len := by
  simp [finishStream]

private theorem finishStream_exec {p : Program} {U base : Nat} {exits : Fin 1 → Nat}
    (h : OInstalled (finishStream U) p base exits) (A : Word → Bool)
    {x out : Word} {user : List Nat} {wt qt : Tape}
    (hwt : StreamTape x out wt) (hut : UserTape U user qt) :
    ∃ t wt' qt',
      t ≤ out.length + 3 * x.length + 3 * user.sum + 2 * (U + 3) + 12 ∧
      TapeEquiv wt' (BinaryMachine.initial out).2 ∧
      TapeEquiv qt' blank ∧
      OracleTapeMachine.run p A t (base, (wt, qt)) = (exits 0, (wt', qt')) := by
  obtain ⟨nr, hwt_eq⟩ := hwt
  obtain ⟨hU, _, B, hqt_eq⟩ := hut
  have hw := h.seq_left (Or.inl (by decide))
  have hq := h.seq_right
  have he_q : oEntry (liftQ (wipeArena (U + 3))) (base + (liftW (rewindToX0.seq wipeBitsRight)).len) exits =
      base + 6 := by simp [oEntry, wipeArena]
  rw [he_q] at hw
  have hw_bi := isoBinProg_installed hw.1 hw.2.1
  have hrw := hw_bi.seq_left (Or.inl (by decide))
  have hwb := hw_bi.seq_right
  have hex_rw := rewindToX0_exec hrw x out nr
  rw [entry_of_pos (by decide)] at hex_rw
  have hbl1 : ([none] : List Symbol) = blanks 1 := rfl
  have hex_wb := wipeBitsRight_exec hwb x ((out.map some) ++ blanks (nr + 1)) 1
  rw [← hbl1] at hex_wb
  have hex_w := execComp hex_rw hex_wb
  set R_fin := (out.map some) ++ blanks (nr + 1)
  set wt' : Tape := (blanks (1 + x.length + 1), R_fin.head?.getD none, R_fin.tail)
  have hrun_w : OracleTapeMachine.run p A ((out.length + x.length + 4) + (2 * x.length + 1))
      (base, (wt, qt)) = (base + 6, (wt', qt)) := by
    rw [hwt_eq]; exact liftW_exec hw A (qt := qt) hex_w
  have hq_bi := isoBinProg_installed hq.1 hq.2.1
  obtain ⟨tq, nl, _, htq, hex_q⟩ := wipeArena_exec hq_bi (user ++ [0, 0, 0]) (by simp [hU]) B []
  have hsum_u : (user ++ [0, 0, 0]).sum = user.sum := by simp
  rw [hsum_u] at htq
  have hrun_q : OracleTapeMachine.run p A tq (base + 6, (wt', qt)) =
      (exits 0, (wt', (blanks nl, none, []))) := by
    rw [hqt_eq]; exact liftQ_exec hq A hex_q
  have heq_w : TapeEquiv wt' (BinaryMachine.initial out).2 := by
    refine ⟨⟨[], 1 + x.length + 1, 0, by simp [wt', blanks], by simp [BinaryMachine.initial]⟩, ?_, ?_⟩
    · cases out <;> simp [wt', R_fin, BinaryMachine.initial, blanks, List.replicate_succ]
    · cases out with
      | nil => exact ⟨[], nr, 0, by simp [wt', R_fin, blanks, List.replicate_succ], by simp [BinaryMachine.initial]⟩
      | cons b bs =>
        exact ⟨bs.map some, nr + 1, 0, by simp [wt', R_fin, blanks], by simp [BinaryMachine.initial]⟩
  have heq_q : TapeEquiv (blanks nl, none, []) blank :=
    ⟨⟨[], nl, 0, by simp [blanks], rfl⟩, rfl, BlankEq.refl _⟩
  refine ⟨((out.length + x.length + 4) + (2 * x.length + 1)) + tq, wt', (blanks nl, none, []),
    by omega, heq_w, heq_q, run_seq hrun_w hrun_q⟩

/-! ## Section 2: Compositional Streaming Hoare Logic (`SRuns`) and Arithmetic/Circuit Macros -/

private def UnitCost (U peak xlen olen : Nat) : Nat :=
  4 * (peak + 1) * (40 * peak + 25 * (U + 3) + 40) + 2 * olen + 2 * xlen + 16

private theorem unitCost_mono {U p1 p2 xlen o1 o2 : Nat} (hp : p1 ≤ p2) (ho : o1 ≤ o2) :
    UnitCost U p1 xlen o1 ≤ UnitCost U p2 xlen o2 := by
  unfold UnitCost
  have hm : 4 * (p1 + 1) * (40 * p1 + 25 * (U + 3) + 40) ≤
      4 * (p2 + 1) * (40 * p2 + 25 * (U + 3) + 40) :=
    Nat.mul_le_mul (by omega) (by omega)
  omega

private structure SRuns (U : Nat) (x : Word) (B : OBlock 1)
    (u : List Nat) (out : Word) (steps peak : Nat) (u' : List Nat) (out' : Word) : Prop where
  len_in : u.length = U
  len_out : u'.length = U
  out_mono : out.length ≤ out'.length
  sum_in : u.sum ≤ peak
  sum_out : u'.sum ≤ peak
  exec : ∀ (p : Program) (base : Nat) (exits : Fin 1 → Nat) (A : Word → Bool) (wt qt : Tape),
    OInstalled B p base exits →
    StreamTape x out wt →
    UserTape U u qt →
    ∃ t wt' qt',
      t ≤ steps * UnitCost U peak x.length out'.length ∧
      StreamTape x out' wt' ∧
      UserTape U u' qt' ∧
      OracleTapeMachine.run p A t (oEntry B base exits, (wt, qt)) = (exits 0, (wt', qt'))

private theorem SRuns.mono {U : Nat} {x : Word} {B : OBlock 1}
    {u : List Nat} {out : Word} {steps steps' peak peak' : Nat} {u' : List Nat} {out' : Word}
    (h : SRuns U x B u out steps peak u' out') (hs : steps ≤ steps') (hp : peak ≤ peak') :
    SRuns U x B u out steps' peak' u' out' := by
  refine ⟨h.len_in, h.len_out, h.out_mono, le_trans h.sum_in hp, le_trans h.sum_out hp,
    fun p base exits A wt qt hi hw hq => ?_⟩
  obtain ⟨t, wt', qt', ht, hw', hq', hr⟩ := h.exec p base exits A wt qt hi hw hq
  refine ⟨t, wt', qt', le_trans ht ?_, hw', hq', hr⟩
  exact Nat.mul_le_mul hs (unitCost_mono hp (Nat.le_refl _))

private theorem SRuns.mono_s {U : Nat} {x : Word} {B : OBlock 1}
    {u : List Nat} {out : Word} {steps steps' peak : Nat} {u' : List Nat} {out' : Word}
    (h : SRuns U x B u out steps peak u' out') (hs : steps ≤ steps') :
    SRuns U x B u out steps' peak u' out' := SRuns.mono h hs (Nat.le_refl _)

private theorem sSkip_runs {U : Nat} {x : Word} {u : List Nat} {out : Word} {peak : Nat}
    (hlen : u.length = U) (hs : u.sum ≤ peak) : SRuns U x OBlock.nop u out 0 peak u out :=
  ⟨hlen, hlen, Nat.le_refl _, hs, hs,
    fun _ _ _ _ wt qt _ hw hq => ⟨0, wt, qt, by simp, hw, hq, rfl⟩⟩

private theorem sSeq_runs {U : Nat} {x : Word} {B₁ B₂ : OBlock 1}
    {u u₁ u₂ : List Nat} {out out₁ out₂ : Word} {c₁ c₂ peak : Nat}
    (h₁ : SRuns U x B₁ u out c₁ peak u₁ out₁)
    (h₂ : SRuns U x B₂ u₁ out₁ c₂ peak u₂ out₂) :
    SRuns U x (B₁.seq B₂) u out (c₁ + c₂) peak u₂ out₂ := by
  refine ⟨h₁.len_in, h₂.len_out, le_trans h₁.out_mono h₂.out_mono, h₁.sum_in, h₂.sum_out,
    fun p base exits A wt qt hi hw hq => ?_⟩
  have hi1 := hi.seq_left (Or.inl (by decide))
  have hi2 := hi.seq_right
  obtain ⟨t1, w1, q1, ht1, hw1, hq1, hr1⟩ := h₁.exec p base _ A wt qt hi1 hw hq
  obtain ⟨t2, w2, q2, ht2, hw2, hq2, hr2⟩ := h₂.exec p (base + B₁.len) exits A w1 q1 hi2 hw1 hq1
  refine ⟨t1 + t2, w2, q2, ?_, hw2, hq2, ?_⟩
  · have ht1' : t1 ≤ c₁ * UnitCost U peak x.length out₂.length :=
      le_trans ht1 (Nat.mul_le_mul_left _ (unitCost_mono (Nat.le_refl _) h₂.out_mono))
    rw [Nat.add_mul]; omega
  · rw [oEntry_seq]; exact run_seq hr1 hr2

private theorem sInc_runs {U j : Nat} {x : Word} {u : List Nat} {out : Word} {peak : Nat}
    (hlen : u.length = U) (hj : j < U) (hs : u.sum + 1 ≤ peak) :
    SRuns U x (regInc (U + 3) j) u out 1 peak (u.set j (u.getD j 0 + 1)) out := by
  refine ⟨hlen, by simp [hlen], Nat.le_refl _, by omega, ?_, fun p base exits A wt qt hi hw hut => ?_⟩
  · rw [sum_set_inc_eq (hlen ▸ hj)]; exact hs
  · obtain ⟨hU, hqt⟩ := hut
    obtain ⟨t, qt', ht, hq', hrun⟩ := regInc_exec hi A wt hqt (by omega)
    have hsum0 : (u ++ [0, 0, 0]).sum = u.sum := by simp
    rw [hsum0] at ht
    rw [pad3_getD_lt hU hj, pad3_set_lt hU hj] at hq'
    refine ⟨t, wt, qt', ?_, hw, ⟨by simp [hU], hq'⟩, ?_⟩
    · rw [Nat.one_mul]; unfold UnitCost
      have : 1 * (2 * u.sum + 5 * (U + 3) + 6) ≤ 4 * (peak + 1) * (40 * peak + 25 * (U + 3) + 40) :=
        Nat.mul_le_mul (by omega) (by omega)
      omega
    · rw [oEntry_of_pos (regInc_len_pos _ _)]; exact hrun

private def sDecOne (U j : Nat) : OBlock 1 := (regDec (U + 3) j).retarget (fun _ => 0)

@[simp] private theorem sDecOne_len_pos (U j : Nat) : 0 < (sDecOne U j).len := by
  simp [sDecOne]

private theorem sDecOne_runs {U j : Nat} {x : Word} {u : List Nat} {out : Word} {peak : Nat}
    (hlen : u.length = U) (hj : j < U) (hs : u.sum ≤ peak) :
    SRuns U x (sDecOne U j) u out 1 peak (u.set j (u.getD j 0 - 1)) out := by
  have hj_u : j < u.length := hlen ▸ hj
  have hsub_sum : (u.set j (u.getD j 0 - 1)).sum ≤ u.sum := by
    by_cases hp : 0 < u.getD j 0
    · have := sum_set_dec_eq hj_u hp; omega
    · have hz : u.getD j 0 = 0 := by omega
      rw [hz, Nat.zero_sub, set_eq_self_of_getD hj_u hz]
  refine ⟨hlen, by simp [hlen], Nat.le_refl _, hs, le_trans hsub_sum hs,
    fun p base exits A wt qt hi hw hut => ?_⟩
  obtain ⟨hU, hqt⟩ := hut
  have hi' := hi.retarget
  have hsum0 : (u ++ [0, 0, 0]).sum = u.sum := by simp
  have hbnd : 2 * u.sum + 5 * (U + 3) + 6 ≤ 1 * UnitCost U peak x.length out.length := by
    rw [Nat.one_mul]; unfold UnitCost
    have : 1 * (2 * u.sum + 5 * (U + 3) + 6) ≤ 4 * (peak + 1) * (40 * peak + 25 * (U + 3) + 40) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  rw [oEntry_of_pos (sDecOne_len_pos U j)]
  by_cases hp : 0 < u.getD j 0
  · have hp' : 0 < (u ++ [0, 0, 0]).getD j 0 := by rwa [pad3_getD_lt hU hj]
    obtain ⟨t, qt', ht, hq', hrun⟩ := regDec_exec_pos hi' A wt hqt (by omega) hp'
    rw [hsum0] at ht
    rw [pad3_getD_lt hU hj, pad3_set_lt hU hj] at hq'
    exact ⟨t, wt, qt', le_trans ht hbnd, hw, ⟨by simp [hU], hq'⟩, hrun⟩
  · have hz : u.getD j 0 = 0 := by omega
    have hz' : (u ++ [0, 0, 0]).getD j 0 = 0 := by rw [pad3_getD_lt hU hj]; exact hz
    obtain ⟨t, qt', ht, hq', hrun⟩ := regDec_exec_zero hi' A wt hqt (by omega) hz'
    rw [hsum0] at ht
    have hset0 : u.set j (u.getD j 0 - 1) = u := by
      rw [hz, Nat.zero_sub]; exact set_eq_self_of_getD hj_u hz
    exact ⟨t, wt, qt', le_trans ht hbnd, hw, ⟨by simp [hU], hset0.symm ▸ hq'⟩, hrun⟩

private theorem sClear_runs {U j : Nat} {x : Word} {u : List Nat} {out : Word} {peak : Nat}
    (hlen : u.length = U) (hj : j < U) (hs : u.sum ≤ peak) :
    SRuns U x (clearSlot (U + 3) j) u out 1 peak (u.set j 0) out := by
  have hsum_c : (u.set j 0).sum ≤ u.sum := by simpa using sum_set_le_add u j 0
  refine ⟨hlen, by simp [hlen], Nat.le_refl _, hs, le_trans hsum_c hs,
    fun p base exits A wt qt hi hw hut => ?_⟩
  obtain ⟨hU, hqt⟩ := hut
  obtain ⟨t, qt', ht, hq', hrun⟩ := clearSlot_exec hi A wt hqt (by omega)
  have hsum0 : (u ++ [0, 0, 0]).sum = u.sum := by simp
  have hv_le : u.getD j 0 ≤ u.sum := by
    have hlt : j < u.length := hU ▸ hj
    have : u.getD j 0 = u[j] := by simp [List.getD_eq_getElem?_getD, hlt]
    rw [this]; exact List.le_sum_of_mem (List.getElem_mem hlt)
  rw [pad3_getD_lt hU hj, hsum0] at ht
  rw [pad3_set_lt hU hj] at hq'
  refine ⟨t, wt, qt', ?_, hw, ⟨by simp [hU], hq'⟩, ?_⟩
  · rw [Nat.one_mul]; unfold UnitCost
    have hm : (u.getD j 0 + 1) * (2 * u.sum + 5 * (U + 3) + 6) ≤
        4 * (peak + 1) * (40 * peak + 25 * (U + 3) + 40) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  · rw [oEntry_of_pos (clearSlot_len_pos _ _)]; exact hrun

private theorem sEmitBit_runs {U : Nat} {x : Word} (b : Bool) {u : List Nat} {out : Word} {peak : Nat}
    (hlen : u.length = U) (hs : u.sum ≤ peak) :
    SRuns U x (emitBitBlock b) u out 1 peak u (out ++ [b]) := by
  refine ⟨hlen, hlen, by simp, hs, hs, fun p base exits A wt qt hi hw hut => ?_⟩
  obtain ⟨wt', hw', hrun⟩ := emitBitBlock_exec hi A qt hw
  have hent : oEntry (emitBitBlock b) base exits = base := by simp [emitBitBlock, oEntry]
  refine ⟨2, wt', qt, ?_, hw', hut, by rwa [hent]⟩
  rw [Nat.one_mul]; unfold UnitCost; omega

private theorem sReadX_runs {U idx dst : Nat} {x : Word} {u : List Nat} {out : Word} {peak : Nat}
    (hlen : u.length = U) (hidx : idx < U) (hdst : dst < U) (hs : u.sum + 1 ≤ peak) :
    SRuns U x (readXBlock U idx dst) u out 1 peak
      (u.set dst (if OracleCircuit.lookup x (u.getD idx 0) then 1 else 0)) out := by
  set bval := if OracleCircuit.lookup x (u.getD idx 0) then 1 else 0
  have hbval : bval ≤ 1 := by dsimp [bval]; split_ifs <;> omega
  have hsum' : (u.set dst bval).sum ≤ peak := le_trans (sum_set_le_add u dst bval) (by omega)
  refine ⟨hlen, by simp [hlen], Nat.le_refl _, by omega, hsum', fun p base exits A wt qt hi hw hut => ?_⟩
  obtain ⟨t, qt', ht, hq', hrun⟩ := readXBlock_exec hi A hidx hdst hw hut
  rw [oEntry_of_pos (readXBlock_len_pos U idx dst)]
  refine ⟨t, wt, qt', ?_, hw, hq', hrun⟩
  rw [Nat.one_mul]; unfold UnitCost
  have hm : 4 * (u.sum + 1) * (20 * u.sum + 25 * (U + 3) + 40) ≤
      4 * (peak + 1) * (40 * peak + 25 * (U + 3) + 40) :=
    Nat.mul_le_mul (by omega) (by omega)
  omega

private theorem sReadX32_b {idx dst : Nat} {x : Word} {u : List Nat} {out : Word} {peak : Nat}
    (hlen : u.length = 32) (h : (Nat.ble (idx + 1) 32 && Nat.ble (dst + 1) 32) = true)
    (hs : u.sum + 1 ≤ peak) :
    SRuns 32 x (readXBlock 32 idx dst) u out 1 peak
      (u.set dst (if OracleCircuit.lookup x (u.getD idx 0) then 1 else 0)) out := by
  simp only [Bool.and_eq_true] at h
  exact sReadX_runs hlen (nat_lt_of_ble h.1) (nat_lt_of_ble h.2) hs

private def sIfLt (U a b : Nat) (Bt Bf : OBlock 1) : OBlock 1 :=
  (cmpLtBlock U a b).seq2 Bf Bt

private theorem sIfLt_runs {U a b : Nat} {x : Word} {Bt Bf : OBlock 1}
    {u u' : List Nat} {out out' : Word} {c peak : Nat}
    (hlen : u.length = U) (ha : a < U) (hb : b < U) (hs : u.sum ≤ peak)
    (hbranch : if u.getD a 0 < u.getD b 0 then SRuns U x Bt u out c peak u' out'
               else SRuns U x Bf u out c peak u' out') :
    SRuns U x (sIfLt U a b Bt Bf) u out (1 + c) peak u' out' := by
  have hlen_out : u'.length = U := by split_ifs at hbranch <;> exact hbranch.len_out
  have hout_le : out.length ≤ out'.length := by split_ifs at hbranch <;> exact hbranch.out_mono
  have hu'_le : u'.sum ≤ peak := by split_ifs at hbranch <;> exact hbranch.sum_out
  refine ⟨hlen, hlen_out, hout_le, hs, hu'_le, fun p base exits A wt qt hi hw hut => ?_⟩
  obtain ⟨hcmp, hbf, hbt⟩ := hi.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
  obtain ⟨t1, q1, ht1, hq1, hrun1⟩ := cmpLtBlock_exec hcmp A ha hb wt hut
  have hent : oEntry (sIfLt U a b Bt Bf) base exits = base := by
    simp [sIfLt, oEntry, Nat.ne_of_gt (cmpLtBlock_len_pos U a b)]
  have ht1' : t1 ≤ 1 * UnitCost U peak x.length out'.length := by
    rw [Nat.one_mul]; unfold UnitCost
    have hm : 4 * (u.sum + 1) * (40 * u.sum + 25 * (U + 3) + 40) ≤
        4 * (peak + 1) * (40 * peak + 25 * (U + 3) + 40) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  by_cases hlt : u.getD a 0 < u.getD b 0
  · simp only [hlt, ↓reduceIte, exits2_one] at hbranch hrun1
    obtain ⟨t2, w2, q2, ht2, hw2, hq2, hr2⟩ :=
      hbranch.exec p (base + (cmpLtBlock U a b).len + Bf.len) exits A wt q1 hbt hw hq1
    refine ⟨t1 + t2, w2, q2, by rw [Nat.add_mul]; omega, hw2, hq2, ?_⟩
    rw [hent]; exact run_seq hrun1 hr2
  · simp only [hlt, ↓reduceIte, exits2_zero] at hbranch hrun1
    obtain ⟨t2, w2, q2, ht2, hw2, hq2, hr2⟩ :=
      hbranch.exec p (base + (cmpLtBlock U a b).len) exits A wt q1 hbf hw hq1
    refine ⟨t1 + t2, w2, q2, by rw [Nat.add_mul]; omega, hw2, hq2, ?_⟩
    rw [hent]; exact run_seq hrun1 hr2

private def sForRange (U idx bound : Nat) (Bbody : OBlock 1) : OBlock 1 :=
  (clearSlot (U + 3) idx).seq
    (OBlock.loop ((cmpLtBlock U idx bound).seq2
      (OBlock.nop.retarget (fun _ => 0))
      ((Bbody.seq (regInc (U + 3) idx)).retarget (fun _ => 1))))

private theorem sForRange_runs {U idx bound : Nat} {x : Word} {Bbody : OBlock 1}
    {u : List Nat} {out : Word} {c_step peak : Nat}
    (hlen : u.length = U) (hidx : idx < U) (hbound : bound < U) (hne : idx ≠ bound)
    (hs : u.sum ≤ peak)
    (st : Nat → List Nat × Word)
    (hst0 : st 0 = (u.set idx 0, out))
    (hinv : ∀ i < u.getD bound 0,
      (st i).1.getD idx 0 = i ∧ (st i).1.getD bound 0 = u.getD bound 0 ∧
      ∃ u_mid,
        SRuns U x Bbody (st i).1 (st i).2 c_step peak u_mid (st (i + 1)).2 ∧
        u_mid.getD idx 0 = i ∧ u_mid.getD bound 0 = u.getD bound 0 ∧
        u_mid.sum + 1 ≤ peak ∧
        (st (i + 1)).1 = u_mid.set idx (i + 1)) :
    let N := u.getD bound 0
    SRuns U x (sForRange U idx bound Bbody) u out (2 + N * (c_step + 2)) peak (st N).1 (st N).2 := by
  set N := u.getD bound 0
  have hclr := sClear_runs (U := U) (x := x) (out := out) hlen hidx hs
  let Bloop := OBlock.loop ((cmpLtBlock U idx bound).seq2
    (OBlock.nop.retarget (fun _ => 0))
    ((Bbody.seq (regInc (U + 3) idx)).retarget (fun _ => 1)))
  suffices hlp : ∀ (rem i : Nat), i + rem = N →
      (st i).1.length = U → (st i).1.getD idx 0 = i → (st i).1.getD bound 0 = N →
      (st i).1.sum ≤ peak →
      SRuns U x Bloop (st i).1 (st i).2 (1 + rem * (c_step + 2)) peak (st N).1 (st N).2 by
    have hu0_len : (st 0).1.length = U := by rw [hst0]; simp [hlen]
    have hu0_idx : (st 0).1.getD idx 0 = 0 := by
      rw [hst0]; exact getD_set_same (hlen ▸ hidx) 0
    have hu0_bnd : (st 0).1.getD bound 0 = N := by
      rw [hst0]; exact getD_set_ne hne.symm 0
    have hu0_sum : (st 0).1.sum ≤ peak := by
      rw [hst0]; exact hclr.sum_out
    have hclr' : SRuns U x (clearSlot (U + 3) idx) u out 1 peak (st 0).1 (st 0).2 := by
      rw [hst0]; exact hclr
    have hseq := sSeq_runs hclr' (hlp N 0 (Nat.zero_add N) hu0_len hu0_idx hu0_bnd hu0_sum)
    have hc_eq : 1 + (1 + N * (c_step + 2)) = 2 + N * (c_step + 2) := by omega
    rwa [hc_eq] at hseq
  intro rem
  induction rem with
  | zero =>
    intro i hi hli hgi hgb hgs
    obtain rfl : i = N := by omega
    refine ⟨hli, hli, Nat.le_refl _, hgs, hgs, fun p bL exits A wt qt hi_lp hw hut => ?_⟩
    have hbody := hi_lp.loop (by simp)
    obtain ⟨hcmp, _, _⟩ := hbody.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
    obtain ⟨t1, q1, ht1, hq1, hrun1⟩ := cmpLtBlock_exec hcmp A hidx hbound wt hut
    have hnot_lt : ¬((st N).1.getD idx 0 < (st N).1.getD bound 0) := by omega
    have hex0 : exits2
        (oEntry (OBlock.nop.retarget (fun _ => (0 : Fin 2))) (bL + (cmpLtBlock U idx bound).len) (exits2 (exits 0) bL))
        (oEntry ((Bbody.seq (regInc (U + 3) idx)).retarget (fun _ => (1 : Fin 2)))
          (bL + (cmpLtBlock U idx bound).len + (OBlock.nop.retarget (fun _ => (0 : Fin 2))).len)
          (exits2 (exits 0) bL)) 0 = exits 0 := rfl
    simp only [hnot_lt, ↓reduceIte] at hrun1
    rw [hex0] at hrun1
    have hent : oEntry Bloop bL exits = bL := by
      simp [Bloop, oEntry, Nat.ne_of_gt (cmpLtBlock_len_pos U idx bound)]
    refine ⟨t1, wt, q1, ?_, hw, hq1, by rwa [hent]⟩
    simp only [Nat.zero_mul, Nat.add_zero, Nat.one_mul]; unfold UnitCost
    have hm : 4 * ((st N).1.sum + 1) * (40 * (st N).1.sum + 25 * (U + 3) + 40) ≤
        4 * (peak + 1) * (40 * peak + 25 * (U + 3) + 40) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  | succ rem ih =>
    intro i hi hli hgi hgb hgs
    have hiN : i < N := by omega
    obtain ⟨_, _, u_mid, hbody_runs, hmid_idx, hmid_bnd, hmid_sum, hst_next⟩ := hinv i hiN
    have hinc_runs := sInc_runs (U := U) (x := x) (out := (st (i + 1)).2)
      hbody_runs.len_out hidx hmid_sum
    rw [hmid_idx, ← hst_next] at hinc_runs
    have hbi_runs := sSeq_runs hbody_runs hinc_runs
    have hnext_len : (st (i + 1)).1.length = U := hbi_runs.len_out
    have hnext_idx : (st (i + 1)).1.getD idx 0 = i + 1 := by
      rw [hst_next]; exact getD_set_same (hbody_runs.len_out ▸ hidx) (i + 1)
    have hnext_bnd : (st (i + 1)).1.getD bound 0 = N := by
      rw [hst_next, getD_set_ne hne.symm]; exact hmid_bnd
    have hrem_runs := ih (i + 1) (by omega) hnext_len hnext_idx hnext_bnd hbi_runs.sum_out
    refine ⟨hli, hrem_runs.len_out, le_trans hbi_runs.out_mono hrem_runs.out_mono,
      hgs, hrem_runs.sum_out, fun p bL exits A wt qt hi_lp hw hut => ?_⟩
    have hbody := hi_lp.loop (by simp)
    obtain ⟨hcmp, _, htr⟩ := hbody.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
    obtain ⟨t1, q1, ht1, hq1, hrun1⟩ := cmpLtBlock_exec hcmp A hidx hbound wt hut
    have hlt_i : (st i).1.getD idx 0 < (st i).1.getD bound 0 := by omega
    simp only [hlt_i, ↓reduceIte, exits2_one, OBlock.retarget_len, OBlock.nop_len, Nat.add_zero] at hrun1 htr
    have htr_bi : OInstalled (Bbody.seq (regInc (U + 3) idx)) p
        (bL + (cmpLtBlock U idx bound).len) (fun _ => bL) := htr.retarget
    obtain ⟨t2, w2, q2, ht2, hw2, hq2, hrun2⟩ :=
      hbi_runs.exec p (bL + (cmpLtBlock U idx bound).len) (fun _ => bL) A wt q1 htr_bi hw hq1
    have hent_tr : oEntry ((Bbody.seq (regInc (U + 3) idx)).retarget (fun _ => (1 : Fin 2)))
        (bL + (cmpLtBlock U idx bound).len) (exits2 (exits 0) bL) =
        oEntry (Bbody.seq (regInc (U + 3) idx)) (bL + (cmpLtBlock U idx bound).len) (fun _ => bL) := rfl
    rw [hent_tr] at hrun1
    have hent_lp : oEntry Bloop bL exits = bL := by
      simp [Bloop, oEntry, Nat.ne_of_gt (cmpLtBlock_len_pos U idx bound)]
    obtain ⟨t3, w3, q3, ht3, hw3, hq3, hrun3⟩ := hrem_runs.exec p bL exits A w2 q2 hi_lp hw2 hq2
    rw [hent_lp] at hrun3 ⊢
    refine ⟨t1 + (t2 + t3), w3, q3, ?_, hw3, hq3, run_seq hrun1 (run_seq hrun2 hrun3)⟩
    have ht1' : t1 ≤ 1 * UnitCost U peak x.length (st N).2.length := by
      rw [Nat.one_mul]; unfold UnitCost
      have hm : 4 * ((st i).1.sum + 1) * (40 * (st i).1.sum + 25 * (U + 3) + 40) ≤
          4 * (peak + 1) * (40 * peak + 25 * (U + 3) + 40) :=
        Nat.mul_le_mul (by omega) (by omega)
      omega
    have ht2' : t2 ≤ (c_step + 1) * UnitCost U peak x.length (st N).2.length :=
      le_trans ht2 (Nat.mul_le_mul_left _ (unitCost_mono (Nat.le_refl _) hrem_runs.out_mono))
    have hc_eq : 1 + (c_step + 1) + (1 + rem * (c_step + 2)) = 1 + (rem + 1) * (c_step + 2) := by
      rw [Nat.succ_mul]; omega
    calc t1 + (t2 + t3)
        ≤ 1 * UnitCost U peak x.length (st N).2.length +
          ((c_step + 1) * UnitCost U peak x.length (st N).2.length +
           (1 + rem * (c_step + 2)) * UnitCost U peak x.length (st N).2.length) :=
          Nat.add_le_add ht1' (Nat.add_le_add ht2' ht3)
      _ = (1 + ((c_step + 1) + (1 + rem * (c_step + 2)))) * UnitCost U peak x.length (st N).2.length := by
          rw [← Nat.add_mul, ← Nat.add_mul]
      _ = (1 + (rem + 1) * (c_step + 2)) * UnitCost U peak x.length (st N).2.length := by
          rw [← Nat.add_assoc, hc_eq]

/-! ### Arithmetic, Word, and Clamped-Unary Streaming Macros -/

private def sIncConst (U dst c : Nat) : OBlock 1 := oRepSeq c (regInc (U + 3) dst)

private theorem sIncConst_runs {U dst : Nat} (c : Nat) {x : Word} {u : List Nat} {out : Word}
    {peak : Nat} (hlen : u.length = U) (hdst : dst < U) (hs : u.sum + c ≤ peak) :
    SRuns U x (sIncConst U dst c) u out c peak (u.set dst (u.getD dst 0 + c)) out := by
  induction c generalizing u with
  | zero =>
    have heq : u.set dst (u.getD dst 0 + 0) = u := set_eq_self_of_getD (hlen ▸ hdst) rfl
    rw [heq]; exact sSkip_runs hlen (by omega)
  | succ c ih =>
    have h1 := sInc_runs (x := x) (out := out) (peak := peak) hlen hdst (by omega : u.sum + 1 ≤ peak)
    set u1 := u.set dst (u.getD dst 0 + 1)
    have hu1_sum : u1.sum = u.sum + 1 := sum_set_inc_eq (hlen ▸ hdst)
    have h2 := ih h1.len_out (by omega : u1.sum + c ≤ peak)
    have hu2_eq : u1.set dst (u1.getD dst 0 + c) = u.set dst (u.getD dst 0 + (c + 1)) := by
      dsimp [u1]; rw [getD_set_same (hlen ▸ hdst), List.set_set, Nat.add_assoc, Nat.add_comm 1 c]
    rw [hu2_eq] at h2
    simpa [sIncConst, oRepSeq, Nat.add_comm 1 c] using sSeq_runs h1 h2

private def sSetConst (U dst c : Nat) : OBlock 1 :=
  (clearSlot (U + 3) dst).seq (sIncConst U dst c)

private theorem sSetConst_runs {U dst : Nat} (c : Nat) {x : Word} {u : List Nat} {out : Word}
    {peak : Nat} (hlen : u.length = U) (hdst : dst < U) (hs : u.sum + c ≤ peak) :
    SRuns U x (sSetConst U dst c) u out (1 + c) peak (u.set dst c) out := by
  have h1 := sClear_runs (x := x) (out := out) (peak := peak) hlen hdst (by omega)
  have hsum0 : (u.set dst 0).sum ≤ u.sum := by simpa using sum_set_le_add u dst 0
  have h2 := sIncConst_runs c (x := x) (out := out) (peak := peak) h1.len_out hdst
    (by omega : (u.set dst 0).sum + c ≤ peak)
  rw [getD_set_same (hlen ▸ hdst), Nat.zero_add, List.set_set] at h2
  exact sSeq_runs h1 h2

private theorem sum_set_eq_of_lt {u : List Nat} {j : Nat} (hj : j < u.length) (v : Nat) :
    (u.set j v).sum + u[j] = u.sum + v := by
  induction u generalizing j with
  | nil => simp at hj
  | cons a as ih =>
    cases j with
    | zero => simp; omega
    | succ j => have := ih (Nat.lt_of_succ_lt_succ hj); simp; omega

private def sAddScaledConst (U dst src k tmp : Nat) : OBlock 1 :=
  (sForRange U tmp src (sIncConst U dst k)).seq (clearSlot (U + 3) tmp)

private theorem sAddScaledConst_runs {U dst src tmp : Nat} (k : Nat) {x : Word}
    {u : List Nat} {out : Word} {peak : Nat}
    (hlen : u.length = U) (hdst : dst < U) (hsrc : src < U) (htmp : tmp < U)
    (hne_ds : dst ≠ src) (hne_dt : dst ≠ tmp) (hne_st : src ≠ tmp)
    (htmp0 : u.getD tmp 0 = 0)
    (hs : u.sum + (k + 1) * u.getD src 0 ≤ peak) :
    SRuns U x (sAddScaledConst U dst src k tmp) u out
      (3 + u.getD src 0 * (k + 2)) peak (u.set dst (u.getD dst 0 + k * u.getD src 0)) out := by
  set v := u.getD src 0
  let st : Nat → List Nat × Word := fun i => ((u.set dst (u.getD dst 0 + k * i)).set tmp i, out)
  have hst0 : st 0 = (u.set tmp 0, out) := by
    dsimp only [st]; rw [Nat.mul_zero, Nat.add_zero, set_eq_self_of_getD (hlen ▸ hdst) rfl]
  have hsum_add : ∀ m, (u.set dst (u.getD dst 0 + m)).sum ≤ u.sum + m := by
    intro m
    have hlt : dst < u.length := hlen ▸ hdst
    have hgd : u.getD dst 0 = u[dst] := by simp [List.getD_eq_getElem?_getD, hlt]
    have hse := sum_set_eq_of_lt hlt (u.getD dst 0 + m)
    omega
  have hinv : ∀ i < v,
      (st i).1.getD tmp 0 = i ∧ (st i).1.getD src 0 = v ∧
      ∃ u_mid,
        SRuns U x (sIncConst U dst k) (st i).1 (st i).2 k peak u_mid (st (i + 1)).2 ∧
        u_mid.getD tmp 0 = i ∧ u_mid.getD src 0 = v ∧
        u_mid.sum + 1 ≤ peak ∧
        (st (i + 1)).1 = u_mid.set tmp (i + 1) := by
    intro i hi
    have hst_len : (st i).1.length = U := by simp [st, hlen]
    have hst_tmp : (st i).1.getD tmp 0 = i := by
      dsimp [st]; exact getD_set_same (by simp [hlen, htmp]) i
    have hst_src : (st i).1.getD src 0 = v := by
      dsimp [st]; rw [getD_set_ne hne_st, getD_set_ne hne_ds.symm]
    have hsum_st : (st i).1.sum ≤ u.sum + k * i + i :=
      le_trans (sum_set_le_add _ tmp i) (Nat.add_le_add_right (hsum_add (k * i)) i)
    have hki_le : k * (i + 1) + (i + 1) ≤ (k + 1) * v := by
      calc k * (i + 1) + (i + 1) = (k + 1) * (i + 1) := by rw [Nat.add_one_mul]
        _ ≤ (k + 1) * v := Nat.mul_le_mul_left _ (by omega)
    have hinc := sIncConst_runs k (U := U) (dst := dst) (x := x) (u := (st i).1) (out := out)
      (peak := peak) hst_len hdst (by rw [Nat.mul_succ] at hki_le; omega)
    refine ⟨hst_tmp, hst_src, (st i).1.set dst ((st i).1.getD dst 0 + k), hinc, ?_, ?_, ?_, ?_⟩
    · rw [getD_set_ne hne_dt.symm]; exact hst_tmp
    · rw [getD_set_ne hne_ds.symm]; exact hst_src
    · have hm_sum : ((st i).1.set dst ((st i).1.getD dst 0 + k)).sum ≤ u.sum + k * (i + 1) + i := by
        dsimp [st]
        rw [getD_set_ne hne_dt, getD_set_same (hlen ▸ hdst)]
        have hcomm : ((u.set dst (u.getD dst 0 + k * i)).set tmp i).set dst (u.getD dst 0 + k * i + k) =
            (u.set dst (u.getD dst 0 + k * (i + 1))).set tmp i := by
          rw [list_set_comm_ne _ hne_dt.symm, List.set_set, Nat.mul_succ, Nat.add_assoc]
        rw [hcomm]
        exact le_trans (sum_set_le_add _ tmp i) (Nat.add_le_add_right (hsum_add (k * (i + 1))) i)
      omega
    · dsimp [st]
      rw [getD_set_ne hne_dt, getD_set_same (hlen ▸ hdst), set_comm_collapse hne_dt, Nat.mul_succ, Nat.add_assoc, list_set_comm_ne u hne_dt]
  have hfor := sForRange_runs (U := U) (idx := tmp) (bound := src) (Bbody := sIncConst U dst k)
    (c_step := k) (peak := peak) hlen htmp hsrc hne_st.symm (by omega) st hst0 hinv
  have hclr := sClear_runs (U := U) (x := x) (out := out) (peak := peak) hfor.len_out htmp hfor.sum_out
  have hfin : (st v).1.set tmp 0 = u.set dst (u.getD dst 0 + k * v) := by
    dsimp [st]; rw [List.set_set, list_set_comm_ne _ hne_dt, set_eq_self_of_getD (hlen ▸ htmp) htmp0]
  rw [hfin] at hclr
  have hseq := sSeq_runs hfor hclr
  have hc : (2 + v * (k + 2)) + 1 = 3 + v * (k + 2) := by omega
  rwa [hc] at hseq

private def sAddReg (U dst src tmp : Nat) : OBlock 1 := sAddScaledConst U dst src 1 tmp

private theorem sAddReg_runs {U dst src tmp : Nat} {x : Word} {u : List Nat} {out : Word} {peak : Nat}
    (hlen : u.length = U) (hdst : dst < U) (hsrc : src < U) (htmp : tmp < U)
    (hne_ds : dst ≠ src) (hne_dt : dst ≠ tmp) (hne_st : src ≠ tmp)
    (htmp0 : u.getD tmp 0 = 0)
    (hs : u.sum + 2 * u.getD src 0 ≤ peak) :
    SRuns U x (sAddReg U dst src tmp) u out
      (3 + 3 * u.getD src 0) peak (u.set dst (u.getD dst 0 + u.getD src 0)) out := by
  have h := sAddScaledConst_runs 1 (x := x) (out := out) (peak := peak)
    hlen hdst hsrc htmp hne_ds hne_dt hne_st htmp0 hs
  simpa [sAddReg, Nat.one_mul, Nat.mul_comm _ 3] using h

private def sCopy (U dst src tmp : Nat) : OBlock 1 :=
  (clearSlot (U + 3) dst).seq (sAddReg U dst src tmp)

private theorem sCopy_runs {U dst src tmp : Nat} {x : Word} {u : List Nat} {out : Word} {peak : Nat}
    (hlen : u.length = U) (hdst : dst < U) (hsrc : src < U) (htmp : tmp < U)
    (hne_ds : dst ≠ src) (hne_dt : dst ≠ tmp) (hne_st : src ≠ tmp)
    (htmp0 : u.getD tmp 0 = 0)
    (hs : u.sum + 2 * u.getD src 0 ≤ peak) :
    SRuns U x (sCopy U dst src tmp) u out
      (4 + 3 * u.getD src 0) peak (u.set dst (u.getD src 0)) out := by
  have h1 := sClear_runs (x := x) (out := out) (peak := peak) hlen hdst (by omega)
  have hsum0 : (u.set dst 0).sum ≤ u.sum := by simpa using sum_set_le_add u dst 0
  have hsrc0 : (u.set dst 0).getD src 0 = u.getD src 0 := getD_set_ne hne_ds.symm 0
  have htmp0' : (u.set dst 0).getD tmp 0 = 0 := by rw [getD_set_ne hne_dt.symm]; exact htmp0
  have h2 := sAddReg_runs (x := x) (out := out) (peak := peak) h1.len_out hdst hsrc htmp
    hne_ds hne_dt hne_st htmp0' (by rw [hsrc0]; omega)
  rw [hsrc0, getD_set_same (hlen ▸ hdst), Nat.zero_add, List.set_set] at h2
  have hseq := sSeq_runs h1 h2
  have hc : 1 + (3 + 3 * u.getD src 0) = 4 + 3 * u.getD src 0 := by omega
  rwa [hc] at hseq

private theorem sCopy32_runs {dst src tmp : Nat} {x : Word} {u : List Nat} {out : Word} {peak : Nat}
    (hlen : u.length = 32)
    (h : dst < 32 ∧ src < 32 ∧ tmp < 32 ∧ dst ≠ src ∧ dst ≠ tmp ∧ src ≠ tmp)
    (htmp0 : u.getD tmp 0 = 0) (hs : u.sum + 2 * u.getD src 0 ≤ peak) :
    SRuns 32 x (sCopy 32 dst src tmp) u out (4 + 3 * u.getD src 0) peak (u.set dst (u.getD src 0)) out :=
  sCopy_runs hlen h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2 htmp0 hs

private theorem sCopy32_b {dst src tmp : Nat} {x : Word} {u : List Nat} {out : Word} {peak : Nat}
    (hlen : u.length = 32)
    (h : (Nat.ble (dst + 1) 32 && Nat.ble (src + 1) 32 && Nat.ble (tmp + 1) 32 &&
      !Nat.beq dst src && !Nat.beq dst tmp && !Nat.beq src tmp) = true)
    (htmp0 : u.getD tmp 0 = 0) (hs : u.sum + 2 * u.getD src 0 ≤ peak) :
    SRuns 32 x (sCopy 32 dst src tmp) u out (4 + 3 * u.getD src 0) peak (u.set dst (u.getD src 0)) out := by
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  exact sCopy_runs hlen (nat_lt_of_ble h.1.1.1.1.1) (nat_lt_of_ble h.1.1.1.1.2)
    (nat_lt_of_ble h.1.1.1.2) (nat_ne_of_beq h.1.1.2) (nat_ne_of_beq h.1.2) (nat_ne_of_beq h.2) htmp0 hs

private theorem sSetConst32_b (c : Nat) {dst : Nat} {x : Word} {u : List Nat} {out : Word} {peak : Nat}
    (hlen : u.length = 32) (hdst : Nat.ble (dst + 1) 32 = true) (hs : u.sum + c ≤ peak) :
    SRuns 32 x (sSetConst 32 dst c) u out (1 + c) peak (u.set dst c) out :=
  sSetConst_runs c hlen (nat_lt_of_ble hdst) hs

private theorem sInc32_b {j : Nat} {x : Word} {u : List Nat} {out : Word} {peak : Nat}
    (hlen : u.length = 32) (hj : Nat.ble (j + 1) 32 = true) (hs : u.sum + 1 ≤ peak) :
    SRuns 32 x (regInc 35 j) u out 1 peak (u.set j (u.getD j 0 + 1)) out :=
  sInc_runs hlen (nat_lt_of_ble hj) hs

private theorem sDecOne32_b {j : Nat} {x : Word} {u : List Nat} {out : Word} {peak : Nat}
    (hlen : u.length = 32) (hj : Nat.ble (j + 1) 32 = true) (hs : u.sum ≤ peak) :
    SRuns 32 x (sDecOne 32 j) u out 1 peak (u.set j (u.getD j 0 - 1)) out :=
  sDecOne_runs hlen (nat_lt_of_ble hj) hs

private theorem sIncConst32_b (c : Nat) {dst : Nat} {x : Word} {u : List Nat} {out : Word} {peak : Nat}
    (hlen : u.length = 32) (hdst : Nat.ble (dst + 1) 32 = true) (hs : u.sum + c ≤ peak) :
    SRuns 32 x (sIncConst 32 dst c) u out c peak (u.set dst (u.getD dst 0 + c)) out :=
  sIncConst_runs c hlen (nat_lt_of_ble hdst) hs

private theorem sClear32_b {j : Nat} {x : Word} {u : List Nat} {out : Word} {peak : Nat}
    (hlen : u.length = 32) (hj : Nat.ble (j + 1) 32 = true) (hs : u.sum ≤ peak) :
    SRuns 32 x (clearSlot 35 j) u out 1 peak (u.set j 0) out :=
  sClear_runs hlen (nat_lt_of_ble hj) hs

private theorem sClear2_32_b {j1 j2 : Nat} {x : Word} {u : List Nat} {out : Word} {peak : Nat}
    (hlen : u.length = 32) (h1 : Nat.ble (j1 + 1) 32 = true) (h2 : Nat.ble (j2 + 1) 32 = true)
    (hs : u.sum ≤ peak) :
    SRuns 32 x ((clearSlot 35 j1).seq (clearSlot 35 j2)) u out (1 + 1) peak
      ((u.set j1 0).set j2 0) out :=
  have c1 := sClear32_b hlen h1 hs
  sSeq_runs c1 (sClear32_b c1.len_out h2 c1.sum_out)

private theorem sAddScaledConst32_b (k : Nat) {dst src tmp : Nat} {x : Word} {u : List Nat} {out : Word} {peak : Nat}
    (hlen : u.length = 32)
    (h : (Nat.ble (dst + 1) 32 && Nat.ble (src + 1) 32 && Nat.ble (tmp + 1) 32 &&
      !Nat.beq dst src && !Nat.beq dst tmp && !Nat.beq src tmp) = true)
    (htmp0 : u.getD tmp 0 = 0) (hs : u.sum + (k + 1) * u.getD src 0 ≤ peak) :
    SRuns 32 x (sAddScaledConst 32 dst src k tmp) u out
      (3 + u.getD src 0 * (k + 2)) peak (u.set dst (u.getD dst 0 + k * u.getD src 0)) out := by
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  exact sAddScaledConst_runs k hlen (nat_lt_of_ble h.1.1.1.1.1) (nat_lt_of_ble h.1.1.1.1.2)
    (nat_lt_of_ble h.1.1.1.2) (nat_ne_of_beq h.1.1.2) (nat_ne_of_beq h.1.2) (nat_ne_of_beq h.2) htmp0 hs

private theorem sAddReg32_b {dst src tmp : Nat} {x : Word} {u : List Nat} {out : Word} {peak : Nat}
    (hlen : u.length = 32)
    (h : (Nat.ble (dst + 1) 32 && Nat.ble (src + 1) 32 && Nat.ble (tmp + 1) 32 &&
      !Nat.beq dst src && !Nat.beq dst tmp && !Nat.beq src tmp) = true)
    (htmp0 : u.getD tmp 0 = 0) (hs : u.sum + 2 * u.getD src 0 ≤ peak) :
    SRuns 32 x (sAddReg 32 dst src tmp) u out
      (3 + 3 * u.getD src 0) peak (u.set dst (u.getD dst 0 + u.getD src 0)) out := by
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  exact sAddReg_runs hlen (nat_lt_of_ble h.1.1.1.1.1) (nat_lt_of_ble h.1.1.1.1.2)
    (nat_lt_of_ble h.1.1.1.2) (nat_ne_of_beq h.1.1.2) (nat_ne_of_beq h.1.2) (nat_ne_of_beq h.2) htmp0 hs

private def sSubReg (U dst src tmp : Nat) : OBlock 1 :=
  (sForRange U tmp src (sDecOne U dst)).seq (clearSlot (U + 3) tmp)

private theorem sSubReg_runs {U dst src tmp : Nat} {x : Word} {u : List Nat} {out : Word} {peak : Nat}
    (hlen : u.length = U) (hdst : dst < U) (hsrc : src < U) (htmp : tmp < U)
    (hne_ds : dst ≠ src) (hne_dt : dst ≠ tmp) (hne_st : src ≠ tmp)
    (htmp0 : u.getD tmp 0 = 0)
    (hs : u.sum + u.getD src 0 ≤ peak) :
    SRuns U x (sSubReg U dst src tmp) u out
      (3 + 3 * u.getD src 0) peak (u.set dst (u.getD dst 0 - u.getD src 0)) out := by
  set v := u.getD src 0
  let st : Nat → List Nat × Word := fun i => ((u.set dst (u.getD dst 0 - i)).set tmp i, out)
  have hst0 : st 0 = (u.set tmp 0, out) := by
    dsimp only [st]; rw [Nat.sub_zero, set_eq_self_of_getD (hlen ▸ hdst) rfl]
  have hsum_u_sub : ∀ m, (u.set dst (u.getD dst 0 - m)).sum ≤ u.sum := by
    intro m
    have hlt : dst < u.length := hlen ▸ hdst
    have hgd : u.getD dst 0 = u[dst] := by simp [List.getD_eq_getElem?_getD, hlt]
    have hse := sum_set_eq_of_lt hlt (u.getD dst 0 - m)
    omega
  have hinv : ∀ i < v,
      (st i).1.getD tmp 0 = i ∧ (st i).1.getD src 0 = v ∧
      ∃ u_mid,
        SRuns U x (sDecOne U dst) (st i).1 (st i).2 1 peak u_mid (st (i + 1)).2 ∧
        u_mid.getD tmp 0 = i ∧ u_mid.getD src 0 = v ∧
        u_mid.sum + 1 ≤ peak ∧
        (st (i + 1)).1 = u_mid.set tmp (i + 1) := by
    intro i hi
    have hst_len : (st i).1.length = U := by simp [st, hlen]
    have hst_tmp : (st i).1.getD tmp 0 = i := by
      dsimp [st]; exact getD_set_same (by simp [hlen, htmp]) i
    have hst_src : (st i).1.getD src 0 = v := by
      dsimp [st]; rw [getD_set_ne hne_st, getD_set_ne hne_ds.symm]
    have hsum_st : (st i).1.sum ≤ u.sum + i :=
      le_trans (sum_set_le_add _ tmp i) (Nat.add_le_add_right (hsum_u_sub i) i)
    have hdec := sDecOne_runs (U := U) (j := dst) (x := x) (u := (st i).1) (out := out)
      (peak := peak) hst_len hdst (by omega)
    refine ⟨hst_tmp, hst_src, (st i).1.set dst ((st i).1.getD dst 0 - 1), hdec, ?_, ?_, ?_, ?_⟩
    · rw [getD_set_ne hne_dt.symm]; exact hst_tmp
    · rw [getD_set_ne hne_ds.symm]; exact hst_src
    · have hcomm : ((st i).1.set dst ((st i).1.getD dst 0 - 1)) =
          (u.set dst (u.getD dst 0 - (i + 1))).set tmp i := by
        dsimp [st]; rw [getD_set_ne hne_dt, getD_set_same (hlen ▸ hdst), Nat.sub_sub, list_set_comm_ne _ hne_dt.symm, List.set_set]
      rw [hcomm]
      have := le_trans (sum_set_le_add _ tmp i) (Nat.add_le_add_right (hsum_u_sub (i + 1)) i)
      omega
    · dsimp [st]; rw [getD_set_ne hne_dt, getD_set_same (hlen ▸ hdst), Nat.sub_sub, list_set_comm_ne _ hne_dt.symm, List.set_set, List.set_set]
  have hfor := sForRange_runs (U := U) (idx := tmp) (bound := src) (Bbody := sDecOne U dst)
    (c_step := 1) (peak := peak) hlen htmp hsrc hne_st.symm (by omega) st hst0 hinv
  have hclr := sClear_runs (U := U) (x := x) (out := out) (peak := peak) hfor.len_out htmp hfor.sum_out
  have hfin : (st v).1.set tmp 0 = u.set dst (u.getD dst 0 - v) := by
    dsimp [st]; rw [List.set_set, list_set_comm_ne _ hne_dt, set_eq_self_of_getD (hlen ▸ htmp) htmp0]
  rw [hfin] at hclr
  have hseq := sSeq_runs hfor hclr
  have hc : (2 + v * 3) + 1 = 3 + 3 * v := by omega
  rwa [hc] at hseq

private theorem sSubReg32_b {dst src tmp : Nat} {x : Word} {u : List Nat} {out : Word} {peak : Nat}
    (hlen : u.length = 32)
    (h : (Nat.ble (dst + 1) 32 && Nat.ble (src + 1) 32 && Nat.ble (tmp + 1) 32 &&
      !Nat.beq dst src && !Nat.beq dst tmp && !Nat.beq src tmp) = true)
    (htmp0 : u.getD tmp 0 = 0) (hs : u.sum + u.getD src 0 ≤ peak) :
    SRuns 32 x (sSubReg 32 dst src tmp) u out
      (3 + 3 * u.getD src 0) peak (u.set dst (u.getD dst 0 - u.getD src 0)) out := by
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  exact sSubReg_runs hlen (nat_lt_of_ble h.1.1.1.1.1) (nat_lt_of_ble h.1.1.1.1.2)
    (nat_lt_of_ble h.1.1.1.2) (nat_ne_of_beq h.1.1.2) (nat_ne_of_beq h.1.2) (nat_ne_of_beq h.2) htmp0 hs

private def sMulReg (U dst a b tmp0 tmp1 : Nat) : OBlock 1 :=
  (clearSlot (U + 3) dst).seq
    ((sForRange U tmp0 a (sAddReg U dst b tmp1)).seq (clearSlot (U + 3) tmp0))

private theorem sMulReg_runs {U dst a b tmp0 tmp1 : Nat} {x : Word} {u : List Nat} {out : Word}
    {peak : Nat}
    (hlen : u.length = U) (hdst : dst < U) (ha : a < U) (hb : b < U)
    (ht0 : tmp0 < U) (ht1 : tmp1 < U)
    (hne_da : dst ≠ a) (hne_db : dst ≠ b) (hne_dt0 : dst ≠ tmp0) (hne_dt1 : dst ≠ tmp1)
    (hne_at0 : a ≠ tmp0) (_hne_at1 : a ≠ tmp1)
    (hne_bt0 : b ≠ tmp0) (hne_bt1 : b ≠ tmp1) (hne_t01 : tmp0 ≠ tmp1)
    (ht0_z : u.getD tmp0 0 = 0) (ht1_z : u.getD tmp1 0 = 0)
    (hs : u.sum + u.getD a 0 * u.getD b 0 + u.getD a 0 + 2 * u.getD b 0 ≤ peak) :
    SRuns U x (sMulReg U dst a b tmp0 tmp1) u out
      (4 + u.getD a 0 * (5 + 3 * u.getD b 0)) peak
      (u.set dst (u.getD a 0 * u.getD b 0)) out := by
  set va := u.getD a 0
  set vb := u.getD b 0
  have hclr_d := sClear_runs (x := x) (out := out) (peak := peak) hlen hdst (by omega)
  set u0 := u.set dst 0
  have hu0_sum : u0.sum ≤ u.sum := by simpa [u0] using sum_set_le_add u dst 0
  have hu0_a : u0.getD a 0 = va := getD_set_ne hne_da.symm 0
  let st : Nat → List Nat × Word := fun i => ((u.set dst (i * vb)).set tmp0 i, out)
  have hst0 : st 0 = (u0.set tmp0 0, out) := by
    dsimp only [st, u0]; rw [Nat.zero_mul]
  have hinv : ∀ i < u0.getD a 0,
      (st i).1.getD tmp0 0 = i ∧ (st i).1.getD a 0 = u0.getD a 0 ∧
      ∃ u_mid,
        SRuns U x (sAddReg U dst b tmp1) (st i).1 (st i).2 (3 + 3 * vb) peak u_mid (st (i + 1)).2 ∧
        u_mid.getD tmp0 0 = i ∧ u_mid.getD a 0 = u0.getD a 0 ∧
        u_mid.sum + 1 ≤ peak ∧
        (st (i + 1)).1 = u_mid.set tmp0 (i + 1) := by
    intro i hi
    rw [hu0_a] at hi ⊢
    have hst_len : (st i).1.length = U := by simp [st, hlen]
    have hst_t0 : (st i).1.getD tmp0 0 = i := by
      dsimp [st]; exact getD_set_same (by simp [hlen, ht0]) i
    have hst_a : (st i).1.getD a 0 = va := by
      dsimp [st]; rw [getD_set_ne hne_at0, getD_set_ne hne_da.symm]
    have hst_b : (st i).1.getD b 0 = vb := by
      dsimp [st]; rw [getD_set_ne hne_bt0, getD_set_ne hne_db.symm]
    have hst_t1 : (st i).1.getD tmp1 0 = 0 := by
      dsimp [st]; rw [getD_set_ne hne_t01.symm, getD_set_ne hne_dt1.symm]; exact ht1_z
    have hsum_st : ∀ m k, ((u.set dst m).set tmp0 k).sum ≤ u.sum + m + k := fun m k =>
      le_trans (sum_set_le_add _ tmp0 k) (Nat.add_le_add_right (sum_set_le_add u dst m) k)
    have hivb_le : (i + 1) * vb ≤ va * vb := Nat.mul_le_mul_right vb (by omega)
    have hadd_b : u.sum + i * vb + i + 2 * vb ≤ peak := by
      rw [Nat.succ_mul] at hivb_le; omega
    have hadd := sAddReg_runs (U := U) (dst := dst) (src := b) (tmp := tmp1) (x := x)
      (u := (st i).1) (out := out) (peak := peak)
      hst_len hdst hb ht1 hne_db hne_dt1 hne_bt1 hst_t1
      (by rw [hst_b]; exact le_trans (Nat.add_le_add_right (hsum_st (i * vb) i) (2 * vb)) hadd_b)
    rw [hst_b] at hadd
    refine ⟨hst_t0, hst_a, (st i).1.set dst ((st i).1.getD dst 0 + vb), hadd, ?_, ?_, ?_, ?_⟩
    · rw [getD_set_ne hne_dt0.symm]; exact hst_t0
    · rw [getD_set_ne hne_da.symm]; exact hst_a
    · have hcomm : (st i).1.set dst ((st i).1.getD dst 0 + vb) =
          (u.set dst ((i + 1) * vb)).set tmp0 i := by
        dsimp [st]; rw [getD_set_ne hne_dt0, getD_set_same (hlen ▸ hdst), Nat.succ_mul, list_set_comm_ne _ hne_dt0.symm, List.set_set]
      rw [hcomm]
      have := hsum_st ((i + 1) * vb) i
      omega
    · dsimp [st]; rw [getD_set_ne hne_dt0, getD_set_same (hlen ▸ hdst), Nat.succ_mul, list_set_comm_ne _ hne_dt0.symm, List.set_set, List.set_set]
  have hfor := sForRange_runs (U := U) (idx := tmp0) (bound := a) (Bbody := sAddReg U dst b tmp1)
    (c_step := 3 + 3 * vb) (peak := peak) hclr_d.len_out ht0 ha hne_at0.symm (by omega) st hst0 hinv
  rw [hu0_a] at hfor
  have hclr_t := sClear_runs (U := U) (x := x) (out := out) (peak := peak) hfor.len_out ht0 hfor.sum_out
  have hfin : (st va).1.set tmp0 0 = u.set dst (va * vb) := by
    dsimp [st]; rw [List.set_set, list_set_comm_ne _ hne_dt0, set_eq_self_of_getD (hlen ▸ ht0) ht0_z]
  rw [hfin] at hclr_t
  have hseq := sSeq_runs hclr_d (sSeq_runs hfor hclr_t)
  have hc : 1 + ((2 + va * ((3 + 3 * vb) + 2)) + 1) = 4 + va * (5 + 3 * vb) := by
    have : (3 + 3 * vb) + 2 = 5 + 3 * vb := by omega
    rw [this]; omega
  rwa [hc] at hseq

private def sPowConst (U dst src : Nat) : Nat → (tmp0 tmp1 tmp2 : Nat) → OBlock 1
  | 0, _, _, _ => sSetConst U dst 1
  | k + 1, tmp0, tmp1, tmp2 =>
      (sPowConst U dst src k tmp0 tmp1 tmp2).seq
        ((sCopy U tmp2 dst tmp0).seq
          ((sMulReg U dst tmp2 src tmp0 tmp1).seq (clearSlot (U + 3) tmp2)))

private theorem sPowConst_runs {U dst src tmp0 tmp1 tmp2 : Nat} (k : Nat)
    {x : Word} {u : List Nat} {out : Word} {peak : Nat}
    (hlen : u.length = U) (hdst : dst < U) (hsrc : src < U)
    (ht0 : tmp0 < U) (ht1 : tmp1 < U) (ht2 : tmp2 < U)
    (hne_ds : dst ≠ src) (hne_dt0 : dst ≠ tmp0) (hne_dt1 : dst ≠ tmp1) (hne_dt2 : dst ≠ tmp2)
    (hne_st0 : src ≠ tmp0) (hne_st1 : src ≠ tmp1) (hne_st2 : src ≠ tmp2)
    (hne_t01 : tmp0 ≠ tmp1) (hne_t02 : tmp0 ≠ tmp2) (hne_t12 : tmp1 ≠ tmp2)
    (ht0_z : u.getD tmp0 0 = 0) (ht1_z : u.getD tmp1 0 = 0) (ht2_z : u.getD tmp2 0 = 0)
    (hs : u.sum + 4 * (u.getD src 0 + 1) ^ (k + 1) ≤ peak) :
    SRuns U x (sPowConst U dst src k tmp0 tmp1 tmp2) u out
      ((k + 1) * (20 * (u.getD src 0 + 1) ^ (k + 1))) peak
      (u.set dst (u.getD src 0 ^ k)) out := by
  induction k with
  | zero =>
    have h := sSetConst_runs 1 (U := U) (dst := dst) (x := x) (u := u) (out := out) (peak := peak)
      hlen hdst (by simp at hs ⊢; omega)
    rw [Nat.pow_zero]
    exact h.mono_s (by simp; omega)
  | succ k ih =>
    set b := u.getD src 0
    have hpow_le : (b + 1) ^ (k + 1) ≤ (b + 1) ^ (k + 2) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hbk_le : b ^ k ≤ (b + 1) ^ k := Nat.pow_le_pow_left (by omega) k
    have hs_b : u.sum + 4 * (b + 1) ^ (k + 2) ≤ peak := hs
    have h1 := ih (by omega : u.sum + 4 * (b + 1) ^ (k + 1) ≤ peak)
    set u1 := u.set dst (b ^ k)
    have hu1_sum : u1.sum ≤ u.sum + b ^ k := sum_set_le_add u dst (b ^ k)
    have hu1_dst : u1.getD dst 0 = b ^ k := getD_set_same (hlen ▸ hdst) (b ^ k)
    have hu1_src : u1.getD src 0 = b := getD_set_ne hne_ds.symm _
    have hu1_t0 : u1.getD tmp0 0 = 0 := by rw [getD_set_ne hne_dt0.symm]; exact ht0_z
    have hu1_t1 : u1.getD tmp1 0 = 0 := by rw [getD_set_ne hne_dt1.symm]; exact ht1_z
    have hpeak_copy : u1.sum + 2 * (b ^ k) ≤ peak := by
      have : 3 * b ^ k ≤ 4 * (b + 1) ^ (k + 2) := by
        calc 3 * b ^ k ≤ 3 * (b + 1) ^ (k + 1) :=
              Nat.mul_le_mul_left 3 (le_trans hbk_le (Nat.pow_le_pow_right (by omega) (by omega)))
          _ ≤ 4 * (b + 1) ^ (k + 2) := Nat.mul_le_mul (by omega) hpow_le
      omega
    have h2 := sCopy_runs (U := U) (dst := tmp2) (src := dst) (tmp := tmp0)
      (x := x) (u := u1) (out := out) (peak := peak)
      h1.len_out ht2 hdst ht0 hne_dt2.symm hne_t02.symm hne_dt0 hu1_t0 (by rwa [hu1_dst])
    rw [hu1_dst] at h2
    set u2 := u1.set tmp2 (b ^ k)
    have hu2_sum : u2.sum ≤ u.sum + 2 * b ^ k :=
      le_trans (sum_set_le_add u1 tmp2 (b ^ k)) (by omega)
    have hu2_t2 : u2.getD tmp2 0 = b ^ k := getD_set_same (h1.len_out ▸ ht2) (b ^ k)
    have hu2_src : u2.getD src 0 = b := by rw [getD_set_ne hne_st2]; exact hu1_src
    have hu2_t0 : u2.getD tmp0 0 = 0 := by rw [getD_set_ne hne_t02]; exact hu1_t0
    have hu2_t1 : u2.getD tmp1 0 = 0 := by rw [getD_set_ne hne_t12]; exact hu1_t1
    have hpeak_mul : u2.sum + b ^ k * b + b ^ k + 2 * b ≤ peak := by
      have hpow2 : (b + 1) ^ (k + 2) = (b + 1) ^ (k + 1) * (b + 1) := Nat.pow_succ _ _
      have h3bk : b ^ k ≤ (b + 1) ^ (k + 1) :=
        le_trans hbk_le (Nat.pow_le_pow_right (by omega) (by omega))
      have hbkb : b ^ k * b = b ^ (k + 1) := (Nat.pow_succ b k).symm
      have htot : 3 * b ^ k + b ^ (k + 1) + 2 * b ≤ 4 * (b + 1) ^ (k + 2) := by
        have hbk1 : b ^ (k + 1) ≤ (b + 1) ^ (k + 1) := Nat.pow_le_pow_left (by omega) (k + 1)
        have h_rhs : 4 * (b + 1) ^ (k + 1) + 4 * ((b + 1) ^ (k + 1) * b) = 4 * (b + 1) ^ (k + 2) := by
          rw [hpow2, Nat.mul_add, Nat.mul_one, Nat.mul_add, Nat.add_comm]
        have h2b : 2 * b ≤ 4 * ((b + 1) ^ (k + 1) * b) := by
          have hge1 : 1 ≤ (b + 1) ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
          calc 2 * b ≤ 4 * (1 * b) := by omega
            _ ≤ 4 * ((b + 1) ^ (k + 1) * b) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right b hge1)
        omega
      rw [hbkb]; omega
    have h3 := sMulReg_runs (U := U) (dst := dst) (a := tmp2) (b := src) (tmp0 := tmp0) (tmp1 := tmp1)
      (x := x) (u := u2) (out := out) (peak := peak)
      h2.len_out hdst ht2 hsrc ht0 ht1
      hne_dt2 hne_ds hne_dt0 hne_dt1
      hne_t02.symm hne_t12.symm hne_st0 hne_st1 hne_t01
      hu2_t0 hu2_t1 (by rwa [hu2_t2, hu2_src])
    rw [hu2_t2, hu2_src, ← Nat.pow_succ b k] at h3
    have h4 := sClear_runs (U := U) (j := tmp2) (x := x) (u := u2.set dst (b ^ (k + 1)))
      (out := out) (peak := peak) h3.len_out ht2 h3.sum_out
    have hfin : (u2.set dst (b ^ (k + 1))).set tmp2 0 = u.set dst (b ^ (k + 1)) := by
      dsimp only [u2, u1]; rw [set_comm_collapse hne_dt2, set_eq_self_of_getD (hlen ▸ ht2) ht2_z]
    rw [hfin] at h4
    have hall := sSeq_runs h1 (sSeq_runs h2 (sSeq_runs h3 h4))
    refine hall.mono_s ?_
    have hpow2 : (b + 1) ^ (k + 2) = (b + 1) ^ (k + 1) * (b + 1) := Nat.pow_succ _ _
    have hge1 : 1 ≤ (b + 1) ^ (k + 2) := Nat.one_le_pow _ _ (by omega)
    have hbk_p1 : b ^ k ≤ (b + 1) ^ (k + 1) :=
      le_trans hbk_le (Nat.pow_le_pow_right (by omega) (by omega))
    have hbk_p2 : b ^ k ≤ (b + 1) ^ (k + 2) := le_trans hbk_p1 hpow_le
    have hprod2 : b ^ k * (5 + 3 * b) ≤ 5 * (b + 1) ^ (k + 2) := by
      calc b ^ k * (5 + 3 * b)
          ≤ (b + 1) ^ (k + 1) * (5 * (b + 1)) := Nat.mul_le_mul hbk_p1 (by omega)
        _ = 5 * ((b + 1) ^ (k + 1) * (b + 1)) := by rw [← Nat.mul_assoc, Nat.mul_comm _ 5, Nat.mul_assoc]
        _ = 5 * (b + 1) ^ (k + 2) := by rw [← hpow2]
    have hstep_bnd : (4 + 3 * b ^ k) + ((4 + b ^ k * (5 + 3 * b)) + 1) ≤ 20 * (b + 1) ^ (k + 2) := by
      omega
    have hih_bnd : (k + 1) * (20 * (b + 1) ^ (k + 1)) ≤ (k + 1) * (20 * (b + 1) ^ (k + 2)) :=
      Nat.mul_le_mul_left (k + 1) (Nat.mul_le_mul_left 20 hpow_le)
    calc (k + 1) * (20 * (b + 1) ^ (k + 1)) + ((4 + 3 * b ^ k) + ((4 + b ^ k * (5 + 3 * b)) + 1))
        ≤ (k + 1) * (20 * (b + 1) ^ (k + 2)) + 20 * (b + 1) ^ (k + 2) :=
          Nat.add_le_add hih_bnd hstep_bnd
      _ = ((k + 1) + 1) * (20 * (b + 1) ^ (k + 2)) := (Nat.add_one_mul _ _).symm

private theorem sMulReg32_b {dst a b tmp0 tmp1 : Nat} {x : Word} {u : List Nat} {out : Word} {peak : Nat}
    (hlen : u.length = 32)
    (h : (Nat.ble (dst + 1) 32 && Nat.ble (a + 1) 32 && Nat.ble (b + 1) 32 &&
      Nat.ble (tmp0 + 1) 32 && Nat.ble (tmp1 + 1) 32 &&
      !Nat.beq dst a && !Nat.beq dst b && !Nat.beq dst tmp0 && !Nat.beq dst tmp1 &&
      !Nat.beq a tmp0 && !Nat.beq a tmp1 &&
      !Nat.beq b tmp0 && !Nat.beq b tmp1 && !Nat.beq tmp0 tmp1) = true)
    (ht0_z : u.getD tmp0 0 = 0) (ht1_z : u.getD tmp1 0 = 0)
    (hs : u.sum + u.getD a 0 * u.getD b 0 + u.getD a 0 + 2 * u.getD b 0 ≤ peak) :
    SRuns 32 x (sMulReg 32 dst a b tmp0 tmp1) u out
      (4 + u.getD a 0 * (5 + 3 * u.getD b 0)) peak (u.set dst (u.getD a 0 * u.getD b 0)) out := by
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  exact sMulReg_runs hlen
    (nat_lt_of_ble h.1.1.1.1.1.1.1.1.1.1.1.1.1)
    (nat_lt_of_ble h.1.1.1.1.1.1.1.1.1.1.1.1.2)
    (nat_lt_of_ble h.1.1.1.1.1.1.1.1.1.1.1.2)
    (nat_lt_of_ble h.1.1.1.1.1.1.1.1.1.1.2)
    (nat_lt_of_ble h.1.1.1.1.1.1.1.1.1.2)
    (nat_ne_of_beq h.1.1.1.1.1.1.1.1.2)
    (nat_ne_of_beq h.1.1.1.1.1.1.1.2)
    (nat_ne_of_beq h.1.1.1.1.1.1.2)
    (nat_ne_of_beq h.1.1.1.1.1.2)
    (nat_ne_of_beq h.1.1.1.1.2)
    (nat_ne_of_beq h.1.1.1.2)
    (nat_ne_of_beq h.1.1.2)
    (nat_ne_of_beq h.1.2)
    (nat_ne_of_beq h.2)
    ht0_z ht1_z hs

private theorem sPowConst32_b {dst src tmp0 tmp1 tmp2 : Nat} (k : Nat)
    {x : Word} {u : List Nat} {out : Word} {peak : Nat}
    (hlen : u.length = 32)
    (h : (Nat.ble (dst + 1) 32 && Nat.ble (src + 1) 32 &&
      Nat.ble (tmp0 + 1) 32 && Nat.ble (tmp1 + 1) 32 && Nat.ble (tmp2 + 1) 32 &&
      !Nat.beq dst src && !Nat.beq dst tmp0 && !Nat.beq dst tmp1 && !Nat.beq dst tmp2 &&
      !Nat.beq src tmp0 && !Nat.beq src tmp1 && !Nat.beq src tmp2 &&
      !Nat.beq tmp0 tmp1 && !Nat.beq tmp0 tmp2 && !Nat.beq tmp1 tmp2) = true)
    (ht0_z : u.getD tmp0 0 = 0) (ht1_z : u.getD tmp1 0 = 0) (ht2_z : u.getD tmp2 0 = 0)
    (hs : u.sum + 4 * (u.getD src 0 + 1) ^ (k + 1) ≤ peak) :
    SRuns 32 x (sPowConst 32 dst src k tmp0 tmp1 tmp2) u out
      ((k + 1) * (20 * (u.getD src 0 + 1) ^ (k + 1))) peak
      (u.set dst (u.getD src 0 ^ k)) out := by
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  exact sPowConst_runs k hlen
    (nat_lt_of_ble h.1.1.1.1.1.1.1.1.1.1.1.1.1.1)
    (nat_lt_of_ble h.1.1.1.1.1.1.1.1.1.1.1.1.1.2)
    (nat_lt_of_ble h.1.1.1.1.1.1.1.1.1.1.1.1.2)
    (nat_lt_of_ble h.1.1.1.1.1.1.1.1.1.1.1.2)
    (nat_lt_of_ble h.1.1.1.1.1.1.1.1.1.1.2)
    (nat_ne_of_beq h.1.1.1.1.1.1.1.1.1.2)
    (nat_ne_of_beq h.1.1.1.1.1.1.1.1.2)
    (nat_ne_of_beq h.1.1.1.1.1.1.1.2)
    (nat_ne_of_beq h.1.1.1.1.1.1.2)
    (nat_ne_of_beq h.1.1.1.1.1.2)
    (nat_ne_of_beq h.1.1.1.1.2)
    (nat_ne_of_beq h.1.1.1.2)
    (nat_ne_of_beq h.1.1.2)
    (nat_ne_of_beq h.1.2)
    (nat_ne_of_beq h.2)
    ht0_z ht1_z ht2_z hs

private def sEmitWord (w : Word) : OBlock 1 := oListSeq (w.map emitBitBlock)

private theorem sEmitWord_runs {U : Nat} {x : Word} (w : Word) {u : List Nat} {out : Word} {peak : Nat}
    (hlen : u.length = U) (hs : u.sum ≤ peak) :
    SRuns U x (sEmitWord w) u out w.length peak u (out ++ w) := by
  induction w generalizing out with
  | nil =>
    simpa [sEmitWord, oListSeq] using sSkip_runs (U := U) (x := x) (out := out) hlen hs
  | cons b ws ih =>
    have h1 := sEmitBit_runs (U := U) (x := x) b (u := u) (out := out) hlen hs
    have h2 := ih (out := out ++ [b])
    simpa [sEmitWord, oListSeq, List.append_assoc, Nat.add_comm 1 ws.length] using sSeq_runs h1 h2

private def sEmitUnary (U src tmp : Nat) : OBlock 1 :=
  (sForRange U tmp src (emitBitBlock true)).seq
    ((clearSlot (U + 3) tmp).seq (emitBitBlock false))

private theorem sEmitUnary_runs {U src tmp : Nat} {x : Word} {u : List Nat} {out : Word} {peak : Nat}
    (hlen : u.length = U) (hsrc : src < U) (htmp : tmp < U) (hne : src ≠ tmp)
    (htmp0 : u.getD tmp 0 = 0)
    (hs : u.sum + u.getD src 0 ≤ peak) :
    SRuns U x (sEmitUnary U src tmp) u out
      (4 + 3 * u.getD src 0) peak u (out ++ OracleCircuit.unary (u.getD src 0)) := by
  set v := u.getD src 0
  let st : Nat → List Nat × Word := fun i => (u.set tmp i, out ++ List.replicate i true)
  have hst0 : st 0 = (u.set tmp 0, out) := by simp [st]
  have hinv : ∀ i < v,
      (st i).1.getD tmp 0 = i ∧ (st i).1.getD src 0 = v ∧
      ∃ u_mid,
        SRuns U x (emitBitBlock true) (st i).1 (st i).2 1 peak u_mid (st (i + 1)).2 ∧
        u_mid.getD tmp 0 = i ∧ u_mid.getD src 0 = v ∧
        u_mid.sum + 1 ≤ peak ∧
        (st (i + 1)).1 = u_mid.set tmp (i + 1) := by
    intro i hi
    have hst_len : (st i).1.length = U := by simp [st, hlen]
    have hst_tmp : (st i).1.getD tmp 0 = i := getD_set_same (hlen ▸ htmp) i
    have hst_src : (st i).1.getD src 0 = v := getD_set_ne hne _
    have hst_sum : (st i).1.sum ≤ u.sum + i := sum_set_le_add u tmp i
    have heb := sEmitBit_runs (U := U) (x := x) true (u := (st i).1)
      (out := out ++ List.replicate i true) (peak := peak) hst_len (by omega)
    have hout_next : (out ++ List.replicate i true) ++ [true] = (st (i + 1)).2 := by
      dsimp [st]; rw [List.append_assoc, ← List.replicate_succ']
    rw [hout_next] at heb
    exact ⟨hst_tmp, hst_src, (st i).1, heb, hst_tmp, hst_src, by omega, by dsimp [st]; rw [List.set_set]⟩
  have hfor := sForRange_runs (U := U) (idx := tmp) (bound := src) (Bbody := emitBitBlock true)
    (c_step := 1) (peak := peak) hlen htmp hsrc hne.symm (by omega) st hst0 hinv
  have hclr := sClear_runs (U := U) (j := tmp) (x := x) (u := (st v).1) (out := (st v).2)
    (peak := peak) hfor.len_out htmp hfor.sum_out
  have hfin : (st v).1.set tmp 0 = u := by
    dsimp [st]; rw [List.set_set]; exact set_eq_self_of_getD (hlen ▸ htmp) htmp0
  rw [hfin] at hclr
  have hfalse := sEmitBit_runs (U := U) (x := x) false (u := u)
    (out := out ++ List.replicate v true) (peak := peak) hlen (by omega)
  have hunary : (out ++ List.replicate v true) ++ [false] = out ++ OracleCircuit.unary v := by
    simp [OracleCircuit.unary, List.append_assoc]
  rw [hunary] at hfalse
  have hseq := sSeq_runs hfor (sSeq_runs hclr hfalse)
  have hc : (2 + v * 3) + (1 + 1) = 4 + 3 * v := by omega
  rwa [hc] at hseq

private def sClampIdx (n u : Nat) : Nat := if u < n then u else 0

private def sEmitClampedUnary (U src gReg tmp : Nat) : OBlock 1 :=
  sIfLt U src gReg (sEmitUnary U src tmp) (emitBitBlock false)

private theorem sEmitClampedUnary_runs {U src gReg tmp : Nat} {x : Word}
    {u : List Nat} {out : Word} {peak : Nat}
    (hlen : u.length = U) (hsrc : src < U) (hg : gReg < U) (htmp : tmp < U)
    (hne : src ≠ tmp) (htmp0 : u.getD tmp 0 = 0)
    (hs : u.sum + u.getD src 0 ≤ peak) :
    SRuns U x (sEmitClampedUnary U src gReg tmp) u out
      (5 + 3 * u.getD src 0) peak u
      (out ++ OracleCircuit.unary (sClampIdx (u.getD gReg 0) (u.getD src 0))) := by
  have hbr : if u.getD src 0 < u.getD gReg 0 then
      SRuns U x (sEmitUnary U src tmp) u out (4 + 3 * u.getD src 0) peak u
        (out ++ OracleCircuit.unary (sClampIdx (u.getD gReg 0) (u.getD src 0)))
    else
      SRuns U x (emitBitBlock false) u out (4 + 3 * u.getD src 0) peak u
        (out ++ OracleCircuit.unary (sClampIdx (u.getD gReg 0) (u.getD src 0))) := by
    split_ifs with hlt
    · simp only [sClampIdx, hlt, ↓reduceIte]
      exact sEmitUnary_runs (x := x) (out := out) (peak := peak) hlen hsrc htmp hne htmp0 hs
    · simp only [sClampIdx, hlt, ↓reduceIte]
      have hf := sEmitBit_runs (U := U) (x := x) false (u := u) (out := out) (peak := peak) hlen (by omega)
      simpa [OracleCircuit.unary] using hf.mono_s (by omega)
  have hif := sIfLt_runs (U := U) (a := src) (b := gReg) (c := 4 + 3 * u.getD src 0)
    (peak := peak) hlen hsrc hg (by omega) hbr
  have hc : 1 + (4 + 3 * u.getD src 0) = 5 + 3 * u.getD src 0 := by omega
  rwa [hc] at hif

private theorem oListSeq_runs {U : Nat} {x : Word} {α : Type*} :
    ∀ (xs : List α) (f : α → OBlock 1) (st : Nat → List Nat × Word) (c_step peak : Nat),
      (st 0).1.length = U → (st 0).1.sum ≤ peak →
      (∀ (i : Nat) (hi : i < xs.length),
        SRuns U x (f (xs[i]'hi)) (st i).1 (st i).2 c_step peak
          (st (i + 1)).1 (st (i + 1)).2) →
      SRuns U x (oListSeq (xs.map f)) (st 0).1 (st 0).2 (xs.length * c_step) peak
        (st xs.length).1 (st xs.length).2
  | [], _, st, _, peak, hl0, hs0, _ => by
      simpa [oListSeq] using sSkip_runs (U := U) (x := x) (out := (st 0).2) hl0 hs0
  | a :: xs, f, st, c_step, peak, _, _, hstep => by
      have h0 := hstep 0 (by simp)
      have htail := oListSeq_runs xs f (fun i => st (i + 1)) c_step peak
        h0.len_out h0.sum_out (fun i hi => hstep (i + 1) (Nat.succ_lt_succ hi))
      have hseq := sSeq_runs h0 htail
      have hc : c_step + xs.length * c_step = (a :: xs).length * c_step := by
        simp [Nat.succ_mul, Nat.add_comm]
      simpa [oListSeq, hc] using hseq

/-! ## Section 3: Definitional Mirror of `compileOracleVerifier` and Gate-Builder Blocks -/

private abbrev sGateT := Nat × (Nat × (Nat × List Nat))
private abbrev sWireSym := Nat × Nat
private abbrev sWireTape := List sWireSym × (sWireSym × List sWireSym)
private abbrev sWireState := List Nat × (sWireTape × sWireTape)

private def sToGate (g : sGateT) : Gate :=
  if g.1 = 0 then .falsum else if g.1 = 1 then .verum else if g.1 = 2 then .input g.2.1
  else if g.1 = 3 then .neg g.2.1 else if g.1 = 4 then .conj g.2.1 g.2.2.1
  else if g.1 = 5 then .oracle g.2.2.2 else .falsum

private def sEncodeGateT (g : sGateT) : Word :=
  if g.1 = 0 then [false, false, false]
  else if g.1 = 1 then [false, false, true]
  else if g.1 = 2 then [false, true, false] ++ OracleCircuit.unary g.2.1
  else if g.1 = 3 then [false, true, true] ++ OracleCircuit.unary g.2.1
  else if g.1 = 4 then [true, false, false] ++ OracleCircuit.unary g.2.1 ++ OracleCircuit.unary g.2.2.1
  else if g.1 = 5 then [true, false, true] ++ OracleCircuit.unary g.2.2.2.length ++ OracleCircuit.fields g.2.2.2
  else [false, false, false]

private theorem sEncodeGateT_eq (g : sGateT) : sEncodeGateT g = encodeGate (sToGate g) := by
  unfold sEncodeGateT sToGate
  rcases g with ⟨_ | _ | _ | _ | _ | _ | _, i, j, us⟩ <;> simp [encodeGate]

private theorem flatMap_sEncodeGateT (gs : List sGateT) :
    gs.flatMap sEncodeGateT = encodeGates (gs.map sToGate) := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp [encodeGates, sEncodeGateT_eq, ih]

private def sBaseGates : List sGateT := [(0, 0, 0, []), (1, 0, 0, [])]

private def sEmitInput (vc : Nat) (gs : List sGateT) (i : Nat) : List sGateT × Nat :=
  if i < vc then (gs ++ [(2, i, 0, [])], gs.length) else (gs ++ [(0, 0, 0, [])], gs.length)

private def sEmitNot (gs : List sGateT) (u : Nat) : List sGateT × Nat :=
  (gs ++ [(3, sClampIdx gs.length u, 0, [])], gs.length)

private def sEmitAnd (gs : List sGateT) (u v : Nat) : List sGateT × Nat :=
  (gs ++ [(4, sClampIdx gs.length u, sClampIdx gs.length v, [])], gs.length)

private def sEmitOr (gs : List sGateT) (u v : Nat) : List sGateT × Nat :=
  let r1 := sEmitNot gs u
  let r2 := sEmitNot r1.1 v
  let r3 := sEmitAnd r2.1 r1.2 r2.2
  sEmitNot r3.1 r3.2

private def sEmitMux (gs : List sGateT) (c wt wf : Nat) : List sGateT × Nat :=
  let r1 := sEmitAnd gs c wt
  let r2 := sEmitNot r1.1 c
  let r3 := sEmitAnd r2.1 r2.2 wf
  sEmitOr r3.1 r1.2 r3.2

private def sEmitOracle (gs : List sGateT) (us : List Nat) : List sGateT × Nat :=
  (gs ++ [(5, 0, 0, us.map (sClampIdx gs.length))], gs.length)

private def sEmitAll (gs : List sGateT) (us : List Nat) : List sGateT × Nat :=
  us.foldl (fun acc u => sEmitAnd acc.1 acc.2 u) (gs, 1)

private def sEmitAny (gs : List sGateT) (us : List Nat) : List sGateT × Nat :=
  us.foldl (fun acc u => sEmitOr acc.1 acc.2 u) (gs, 0)

private def sEmitList {α β : Type*} (gs : List sGateT) (xs : List α)
    (step : List sGateT → α → List sGateT × β) : List sGateT × List β :=
  xs.foldl (fun acc x => let r := step acc.1 x; (r.1, acc.2 ++ [r.2])) (gs, [])

private def sEmitSymMux (gs : List sGateT) (c : Nat) (wt wf : sWireSym) : List sGateT × sWireSym :=
  let r1 := sEmitMux gs c wt.1 wf.1
  let r2 := sEmitMux r1.1 c wt.2 wf.2
  (r2.1, (r1.2, r2.2))

private def sEmitSymListMux (gs : List sGateT) (c : Nat) (ts fs : List sWireSym) :
    List sGateT × List sWireSym :=
  sEmitList gs (List.range ts.length) fun g i =>
    sEmitSymMux g c (ts.getD i (0, 0)) (fs.getD i (0, 0))

private def sEmitTapeMux (gs : List sGateT) (c : Nat) (wt wf : sWireTape) : List sGateT × sWireTape :=
  let r1 := sEmitSymListMux gs c wt.1 wf.1
  let r2 := sEmitSymMux r1.1 c wt.2.1 wf.2.1
  let r3 := sEmitSymListMux r2.1 c wt.2.2 wf.2.2
  (r3.1, (r1.2, (r2.2, r3.2)))

private def sWireTapeLeft (wt : sWireTape) : sWireTape :=
  (wt.1.tail ++ [(0, 0)], (wt.1.head?.getD (0, 0), wt.2.1 :: wt.2.2.take (wt.2.2.length - 1)))

private def sWireTapeRight (wt : sWireTape) : sWireTape :=
  (wt.2.1 :: wt.1.take (wt.1.length - 1), (wt.2.2.head?.getD (0, 0), wt.2.2.tail ++ [(0, 0)]))

private def sWireTapeWrite (ws : sWireSym) (wt : sWireTape) : sWireTape :=
  (wt.1, (ws, wt.2.2))

private def sEmitApplyTapeOps (gs : List sGateT) (wt : sWireTape) (fL fR fWN fWF fWT : Nat) :
    List sGateT × sWireTape :=
  let r1 := sEmitTapeMux gs fWT (sWireTapeWrite (1, 1) wt) wt
  let r2 := sEmitTapeMux r1.1 fWF (sWireTapeWrite (1, 0) wt) r1.2
  let r3 := sEmitTapeMux r2.1 fWN (sWireTapeWrite (0, 0) wt) r2.2
  let r4 := sEmitTapeMux r3.1 fR (sWireTapeRight wt) r3.2
  sEmitTapeMux r4.1 fL (sWireTapeLeft wt) r4.2

private def sEmitSymCodeMatches (gs : List sGateT) (ws : sWireSym) : List sGateT × List Nat :=
  let r1 := sEmitNot gs ws.1
  let r2 := sEmitNot r1.1 ws.2
  let r3 := sEmitAnd r2.1 ws.1 r2.2
  let r4 := sEmitAnd r3.1 ws.1 ws.2
  (r4.1, [r1.2, r3.2, r4.2])

private def sEmitCellGrid (Q : Nat) (gs : List sGateT) (stateHot wCodes qCodes : List Nat) :
    List sGateT × List Nat :=
  sEmitList gs (List.range ((Q + 1) * 9)) fun g idx =>
    let r1 := sEmitAnd g (stateHot.getD (idx / 9) 0) (wCodes.getD ((idx % 9) / 3) 0)
    sEmitAnd r1.1 r1.2 (qCodes.getD (idx % 3) 0)

private def sIsAcceptCell (p : Program) (idx : Nat) : Bool :=
  let q := idx / 9
  if q < p.length then
    match (GetElem?.getElem? p q).bind fun row => GetElem?.getElem? row (idx % 9) with
    | some (_, _, 0) => true
    | _ => false
  else false

private def sEmitAcceptFromTable (Q : Nat) (accTable : List Bool) (gs : List sGateT)
    (stateHot : List Nat) (wH qH : sWireSym) : List sGateT × Nat :=
  let nCells := (Q + 1) * 9
  let r1 := sEmitSymCodeMatches gs wH
  let r2 := sEmitSymCodeMatches r1.1 qH
  let r3 := sEmitCellGrid Q r2.1 stateHot r1.2 r2.2
  let r4 := sEmitList r3.1 (List.range nCells) fun g idx =>
    sEmitMux g (if accTable.getD idx false then 1 else 0) (r3.2.getD idx 0) 0
  let r5 := sEmitAny r4.1 r4.2
  let r6 := sEmitAnd r5.1 wH.1 wH.2
  sEmitAnd r6.1 r5.2 r6.2

private def sEmitOracleMux (T : Nat) (gs : List sGateT) (qTape : sWireTape) : List sGateT × Nat :=
  let qSeq := (qTape.2.1 :: qTape.2.2).take T
  let r1 := sEmitList gs (List.range T) fun g m =>
    let s1 := sEmitAll g ((List.range m).map fun j => (qSeq.getD j (0, 0)).1)
    let s2 := sEmitNot s1.1 (qSeq.getD m (0, 0)).1
    let s3 := sEmitAnd s2.1 s1.2 s2.2
    let s4 := sEmitOracle s3.1 ((List.range m).map fun j => (qSeq.getD j (0, 0)).2)
    sEmitAnd s4.1 s3.2 s4.2
  sEmitAny r1.1 r1.2

private def sCellLeadsToState (p : Program) (q wc qc target : Nat) : Nat :=
  let Q := p.length
  if q < Q then
    match (GetElem?.getElem? p q).bind fun row => GetElem?.getElem? row (3 * wc + qc) with
    | none => if target = q then 1 else 0
    | some (qF, qT, op) =>
        if op = 0 then if target = q then 1 else 0
        else if op = 11 then
          if qF < Q ∧ qT < Q then
            if qF = target ∧ qT = target then 1
            else if qF = target then 2
            else if qT = target then 3
            else 0
          else if target = q then 1 else 0
        else if qF < Q ∧ (1 ≤ op ∧ op ≤ 10) then if qF = target then 1 else 0
        else if target = q then 1 else 0
  else if target = q then 1 else 0

private def sCellHasOp (p : Program) (q wc qc targetOp : Nat) : Bool :=
  let Q := p.length
  if q < Q then
    match (GetElem?.getElem? p q).bind fun row => GetElem?.getElem? row (3 * wc + qc) with
    | some (qF, _, op) => decide (qF < Q ∧ op = targetOp)
    | none => false
  else false

private def sEmitTableauStepFromTables (Q : Nat) (leadsTable : List (List Nat))
    (opTable : List (List Bool)) (T : Nat) (gs : List sGateT) (wst : sWireState) :
    List sGateT × sWireState :=
  let nCells := (Q + 1) * 9
  let stateHot := wst.1; let wTape := wst.2.1; let qTape := wst.2.2
  let r1 := sEmitSymCodeMatches gs wTape.2.1
  let r2 := sEmitSymCodeMatches r1.1 qTape.2.1
  let r3 := sEmitCellGrid Q r2.1 stateHot r1.2 r2.2
  let r4 := sEmitOracleMux T r3.1 qTape
  let r5 := sEmitNot r4.1 r4.2
  let r6 := sEmitList r5.1 (List.range (Q + 1)) fun g target =>
    let rowModes := leadsTable.getD target []
    let rt := sEmitList g (List.range nCells) fun gC idx =>
      let cellW := r3.2.getD idx 0
      let mode := rowModes.getD idx 0
      if mode = 1 then sEmitAnd gC cellW 1
      else if mode = 2 then sEmitAnd gC cellW r5.2
      else if mode = 3 then sEmitAnd gC cellW r4.2
      else sEmitAnd gC 0 0
    sEmitAny rt.1 rt.2
  let r7 := sEmitList r6.1 (List.range 10) fun g opIdx =>
    let rowOps := opTable.getD opIdx []
    let rt := sEmitList g (List.range nCells) fun gC idx =>
      if rowOps.getD idx false then sEmitAnd gC (r3.2.getD idx 0) 1 else sEmitAnd gC 0 0
    sEmitAny rt.1 rt.2
  let r8 := sEmitApplyTapeOps r7.1 wTape
    (r7.2.getD 0 0) (r7.2.getD 1 0) (r7.2.getD 2 0) (r7.2.getD 3 0) (r7.2.getD 4 0)
  let r9 := sEmitApplyTapeOps r8.1 qTape
    (r7.2.getD 5 0) (r7.2.getD 6 0) (r7.2.getD 7 0) (r7.2.getD 8 0) (r7.2.getD 9 0)
  (r9.1, (r6.2, (r8.2, r9.2)))

private def sTableauIterStep (Q : Nat) (accTable : List Bool)
    (leadsTable : List (List Nat)) (opTable : List (List Bool)) (T : Nat)
    (st : List sGateT × (sWireState × List Nat)) : List sGateT × (sWireState × List Nat) :=
  let rAcc := sEmitAcceptFromTable Q accTable st.1 st.2.1.1 st.2.1.2.1.2.1 st.2.1.2.2.2.1
  let rNext := sEmitTableauStepFromTables Q leadsTable opTable T rAcc.1 st.2.1
  (rNext.1, (rNext.2, st.2.2 ++ [rAcc.2]))

private def sCompileVerifierTuple (Q : Nat) (accTable : List Bool)
    (leadsTable : List (List Nat)) (opTable : List (List Bool))
    (c_V k_V c_w k_w : Nat) (x : Word) : Nat × (List sGateT × Nat) :=
  let W := c_w * (x.length + 1) ^ k_w
  let pre := OracleCircuit.unary x.length ++ x
  let P := pre.length
  let T := c_V * (P + W + 1) ^ k_V
  let M := P + W + T + 1
  let vc := 2 * W
  let r1 := sEmitList sBaseGates (List.range W) (sEmitInput vc)
  let r2 := sEmitList r1.1 (List.range W) fun g i => sEmitInput vc g (W + i)
  let r3 := sEmitList r2.1 (List.range (W - 1)) fun g i =>
    let s1 := sEmitNot g (r2.2.getD i 0)
    let s2 := sEmitAnd s1.1 (r2.2.getD (i + 1) 0) s1.2
    sEmitNot s2.1 s2.2
  let r4 := sEmitAll r3.1 r3.2
  let initSyms : List sWireSym :=
    (pre.map fun b => (1, if b then 1 else 0)) ++
    ((List.range W).map fun i => (r2.2.getD i 0, r1.2.getD i 0)) ++
    List.replicate (T + 2) (0, 0)
  let wTape₀ : sWireTape := (List.replicate M (0, 0), (initSyms.head?.getD (0, 0), initSyms.tail))
  let qTape₀ : sWireTape := (List.replicate M (0, 0), ((0, 0), List.replicate M (0, 0)))
  let stateHot₀ : List Nat := 1 :: List.replicate Q 0
  let wst₀ : sWireState := (stateHot₀, (wTape₀, qTape₀))
  let r5 := ((sTableauIterStep Q accTable leadsTable opTable T)^[T]) (r4.1, (wst₀, []))
  let r6 := sEmitAcceptFromTable Q accTable r5.1 r5.2.1.1 r5.2.1.2.1.2.1 r5.2.1.2.2.2.1
  let accWires := r5.2.2 ++ [r6.2]
  let r7 := sEmitList r6.1 (List.range (W + 1)) fun g L =>
    let rSel :=
      if W = 0 then sEmitAnd g 1 1
      else if L = 0 then sEmitNot g (r2.2.getD 0 0)
      else if L < W then
        let gn := sEmitNot g (r2.2.getD L 0)
        sEmitAnd gn.1 (r2.2.getD (L - 1) 0) gn.2
      else sEmitAnd g (r2.2.getD (W - 1) 0) 1
    let tL := c_V * (P + L + 1) ^ k_V
    sEmitAnd rSel.1 rSel.2 (accWires.getD tL 0)
  let r8 := sEmitAny r7.1 r7.2
  let r9 := sEmitAnd r8.1 r4.2 r8.2
  (vc, (r9.1, r9.2))

private def sCompileOracleVerifier (e_V c_V k_V c_w k_w : Nat) (x : Word) : Circuit :=
  let p := decodeProgram e_V
  let Q := p.length
  let accTable := (List.range ((Q + 1) * 9)).map (sIsAcceptCell p)
  let leadsTable := (List.range (Q + 1)).map fun target =>
    (List.range ((Q + 1) * 9)).map fun idx => sCellLeadsToState p (idx / 9) ((idx % 9) / 3) (idx % 3) target
  let opTable := (List.range 10).map fun opIdx =>
    (List.range ((Q + 1) * 9)).map fun idx => sCellHasOp p (idx / 9) ((idx % 9) / 3) (idx % 3) (opIdx + 1)
  let t := sCompileVerifierTuple Q accTable leadsTable opTable c_V k_V c_w k_w x
  ⟨t.1, t.2.1.map sToGate, t.2.2⟩

set_option maxRecDepth 50000 in
private theorem sCompileOracleVerifier_eq (e_V c_V k_V c_w k_w : Nat) (x : Word) :
    sCompileOracleVerifier e_V c_V k_V c_w k_w x = compileOracleVerifier e_V c_V k_V c_w k_w x :=
  rfl

private theorem encode_sCompileOracleVerifier (e_V c_V k_V c_w k_w : Nat) (x : Word) :
    let p := decodeProgram e_V
    let Q := p.length
    let accTable := (List.range ((Q + 1) * 9)).map (sIsAcceptCell p)
    let leadsTable := (List.range (Q + 1)).map fun target =>
      (List.range ((Q + 1) * 9)).map fun idx => sCellLeadsToState p (idx / 9) ((idx % 9) / 3) (idx % 3) target
    let opTable := (List.range 10).map fun opIdx =>
      (List.range ((Q + 1) * 9)).map fun idx => sCellHasOp p (idx / 9) ((idx % 9) / 3) (idx % 3) (opIdx + 1)
    let t := sCompileVerifierTuple Q accTable leadsTable opTable c_V k_V c_w k_w x
    OracleCircuit.encode (compileOracleVerifier e_V c_V k_V c_w k_w x) =
      OracleCircuit.unary t.1 ++ OracleCircuit.unary t.2.1.length ++
        OracleCircuit.unary t.2.2 ++ t.2.1.flatMap sEncodeGateT := by
  dsimp only
  rw [← sCompileOracleVerifier_eq]
  unfold sCompileOracleVerifier OracleCircuit.encode
  dsimp only
  rw [List.length_map, flatMap_sEncodeGateT]

/-! ### Fixed-Arena (`U = 32`) Scratch Invariants, `WireExpr`, and Primitive Gate Emitters -/

private def CleanFrom (k : Nat) (u : List Nat) : Prop :=
  u.length = 32 ∧ ∀ j, k ≤ j → j < 32 → u.getD j 0 = 0

private theorem CleanFrom.mono {k₁ k₂ : Nat} (hle : k₁ ≤ k₂) {u : List Nat}
    (h : CleanFrom k₁ u) : CleanFrom k₂ u :=
  ⟨h.1, fun j hj1 hj2 => h.2 j (le_trans hle hj1) hj2⟩

private theorem CleanFrom.set_lt {k : Nat} {u : List Nat} (h : CleanFrom k u)
    {r : Nat} (hr : r < k) (v : Nat) : CleanFrom k (u.set r v) := by
  refine ⟨by simp [h.1], fun j hj1 hj2 => ?_⟩
  rw [getD_set_ne (by omega)]; exact h.2 j hj1 hj2

private theorem CleanFrom.getD_zero {k : Nat} {u : List Nat} (h : CleanFrom k u)
    {j : Nat} (hj1 : k ≤ j) (hj2 : j < 32) : u.getD j 0 = 0 :=
  h.2 j hj1 hj2

private theorem CleanFrom.step_zero {k : Nat} {u : List Nat}
    (hk : u.getD k 0 = 0) (h : CleanFrom (k + 1) u) : CleanFrom k u :=
  ⟨h.1, fun j hj1 hj2 => by
    by_cases hjk : j = k
    · subst hjk; exact hk
    · exact h.2 j (Nat.lt_of_le_of_ne hj1 (Ne.symm hjk)) hj2⟩

private theorem CleanFrom.set_zero_any {k : Nat} {u : List Nat} (h : CleanFrom k u)
    {r : Nat} (hr : r < 32) : CleanFrom k (u.set r 0) :=
  ⟨by simp [h.1], fun j hj1 hj2 => by
    by_cases hjr : j = r
    · subst hjr; exact getD_set_same (h.1 ▸ hr) 0
    · rw [getD_set_ne hjr]; exact h.2 j hj1 hj2⟩

private theorem CleanFrom.mono_b {k₁ k₂ : Nat} (hle : Nat.ble k₁ k₂ = true) {u : List Nat}
    (h : CleanFrom k₁ u) : CleanFrom k₂ u :=
  h.mono (nat_le_of_ble hle)

private theorem CleanFrom.set_lt_b {k : Nat} {u : List Nat} (h : CleanFrom k u)
    {r : Nat} (hr : Nat.ble (r + 1) k = true) (v : Nat) : CleanFrom k (u.set r v) :=
  h.set_lt (nat_lt_of_ble hr) v

private theorem CleanFrom.getD_zero_b {k : Nat} {u : List Nat} (h : CleanFrom k u)
    {j : Nat} (hj1 : Nat.ble k j = true) (hj2 : Nat.ble (j + 1) 32 = true) : u.getD j 0 = 0 :=
  h.2 j (nat_le_of_ble hj1) (nat_lt_of_ble hj2)

private theorem CleanFrom.set_zero_any_b {k : Nat} {u : List Nat} (h : CleanFrom k u)
    {r : Nat} (hr : Nat.ble (r + 1) 32 = true) : CleanFrom k (u.set r 0) :=
  h.set_zero_any (nat_lt_of_ble hr)

private theorem CleanFrom.step_set_zero_b {k : Nat} {u : List Nat}
    (hk : Nat.ble (k + 1) 32 = true) (h : CleanFrom (k + 1) u) : CleanFrom k (u.set k 0) :=
  CleanFrom.step_zero (getD_set_same (h.1 ▸ nat_lt_of_ble hk) 0) (h.set_zero_any_b hk)

private theorem CleanFrom.set2_eq_zero_b {k : Nat} {u : List Nat}
    (hk : Nat.ble (k + 2) 32 = true) (h : CleanFrom (k + 2) u) :
    CleanFrom k ((u.set k 0).set (k + 1) 0) := by
  have hk1 : k + 1 < 32 := nat_lt_of_ble (a := k + 1) hk
  have hk0 : k < 32 := Nat.lt_trans (Nat.lt_succ_self k) hk1
  refine ⟨by simp [h.1], fun j hj1 hj2 => ?_⟩
  by_cases hj_1 : j = k + 1
  · subst hj_1; exact getD_set_same (by simp [h.1, hk1]) 0
  · rw [getD_set_ne hj_1]
    by_cases hj_0 : j = k
    · subst hj_0; exact getD_set_same (h.1 ▸ hk0) 0
    · rw [getD_set_ne hj_0]; exact h.2 j (by omega) hj2

private theorem set_1clear_comm {u : List Nat} {i j : Nat}
    (hj : j < u.length) (hz : u.getD j 0 = 0) (vi vj : Nat) (hne : i ≠ j) :
    ((u.set j vj).set i vi).set j 0 = u.set i vi := by
  rw [list_set_comm_ne _ hne, List.set_set, set_eq_self_of_getD hj hz]

private theorem cf_set1 {u : List Nat} {k i j : Nat} (hc : CleanFrom k u) (vi vj : Nat)
    (h : k ≤ j ∧ j < 32 ∧ i ≠ j) :
    ((u.set j vj).set i vi).set j 0 = u.set i vi :=
  set_1clear_comm (hc.1 ▸ h.2.1) (hc.getD_zero h.1 h.2.1) vi vj h.2.2

private theorem cf_set1_ow {u : List Nat} {k i j : Nat} (hc : CleanFrom k u) (v0 vj vi : Nat)
    (h : k ≤ j ∧ j < 32 ∧ i ≠ j) :
    (((u.set i v0).set j vj).set i vi).set j 0 = u.set i vi := by
  rw [set_1clear_comm (by simp [hc.1, h.2.1]) (by rw [getD_set_ne h.2.2.symm]; exact hc.getD_zero h.1 h.2.1) vi vj h.2.2, List.set_set]

private theorem set_2clear_comm {u : List Nat} {i a b : Nat}
    (ha : a < u.length) (hb : b < u.length)
    (hza : u.getD a 0 = 0) (hzb : u.getD b 0 = 0) (vi va vb : Nat)
    (h : i ≠ a ∧ i ≠ b ∧ a ≠ b) :
    ((((u.set a va).set b vb).set i vi).set a 0).set b 0 = u.set i vi := by
  rw [list_set_comm_ne _ h.1, list_set_comm_ne _ h.2.2.symm, List.set_set, set_eq_self_of_getD ha hza]
  exact set_1clear_comm hb hzb vi vb h.2.1

private theorem cf_set2 {u : List Nat} {k i a b : Nat} (hc : CleanFrom k u) (vi va vb : Nat)
    (h : k ≤ a ∧ k ≤ b ∧ a < 32 ∧ b < 32 ∧ i ≠ a ∧ i ≠ b ∧ a ≠ b) :
    ((((u.set a va).set b vb).set i vi).set a 0).set b 0 = u.set i vi :=
  set_2clear_comm (hc.1 ▸ h.2.2.1) (hc.1 ▸ h.2.2.2.1)
    (hc.getD_zero h.1 h.2.2.1) (hc.getD_zero h.2.1 h.2.2.2.1) vi va vb
    ⟨h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

private theorem cf_set1_b {u : List Nat} {k i j : Nat} (hc : CleanFrom k u) (vi vj : Nat)
    (h : (Nat.ble k j && Nat.ble (j + 1) 32 && !Nat.beq i j) = true) :
    ((u.set j vj).set i vi).set j 0 = u.set i vi := by
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  exact cf_set1 hc vi vj ⟨nat_le_of_ble h.1.1, nat_lt_of_ble h.1.2, nat_ne_of_beq h.2⟩

private theorem cf_set2_b {u : List Nat} {k i a b : Nat} (hc : CleanFrom k u) (vi va vb : Nat)
    (h : (Nat.ble k a && Nat.ble k b && Nat.ble (a + 1) 32 && Nat.ble (b + 1) 32 &&
      !Nat.beq i a && !Nat.beq i b && !Nat.beq a b) = true) :
    ((((u.set a va).set b vb).set i vi).set a 0).set b 0 = u.set i vi := by
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  exact cf_set2 hc vi va vb ⟨nat_le_of_ble h.1.1.1.1.1.1, nat_le_of_ble h.1.1.1.1.1.2,
    nat_lt_of_ble h.1.1.1.1.2, nat_lt_of_ble h.1.1.1.2,
    nat_ne_of_beq h.1.1.2, nat_ne_of_beq h.1.2, nat_ne_of_beq h.2⟩

private theorem sClear2_cf_b {k i a b : Nat} {x : Word} {u : List Nat} {out : Word} {peak : Nat}
    (hc : CleanFrom k u) (vi va vb : Nat)
    (h : (Nat.ble k a && Nat.ble k b && Nat.ble (a + 1) 32 && Nat.ble (b + 1) 32 &&
      !Nat.beq i a && !Nat.beq i b && !Nat.beq a b) = true)
    (hs : (((u.set a va).set b vb).set i vi).sum ≤ peak) :
    SRuns 32 x ((clearSlot 35 a).seq (clearSlot 35 b))
      (((u.set a va).set b vb).set i vi) out (1 + 1) peak (u.set i vi) out := by
  have hb := h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hb
  exact cf_set2_b hc vi va vb h ▸ sClear2_32_b (by simp [hc.1]) hb.1.1.1.1.2 hb.1.1.1.2 hs

private theorem cf_set2_ow {u : List Nat} {k i a b : Nat} (hc : CleanFrom k u) (v0 va vb vi : Nat)
    (h : k ≤ a ∧ k ≤ b ∧ a < 32 ∧ b < 32 ∧ i ≠ a ∧ i ≠ b ∧ a ≠ b) :
    (((((u.set i v0).set a va).set b vb).set i vi).set a 0).set b 0 = u.set i vi := by
  rw [set_2clear_comm (by simp [hc.1, h.2.2.1]) (by simp [hc.1, h.2.2.2.1])
    (by rw [getD_set_ne h.2.2.2.2.1.symm]; exact hc.getD_zero h.1 h.2.2.1)
    (by rw [getD_set_ne h.2.2.2.2.2.1.symm]; exact hc.getD_zero h.2.1 h.2.2.2.1) vi va vb ⟨h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩, List.set_set]

private theorem set_clear_other {u : List Nat} {i j : Nat} (hne : i ≠ j)
    (hj : j < u.length) (hz : u.getD j 0 = 0) (vi vj : Nat) :
    ((u.set i vi).set j vj).set j 0 = u.set i vi := by
  rw [List.set_set]; exact set_eq_self_of_getD (by simp [hj]) (by rw [getD_set_ne hne.symm]; exact hz)

private theorem list_sum_drop_zero : ∀ {u : List Nat} {k : Nat},
    (∀ j, k ≤ j → j < u.length → u.getD j 0 = 0) → (u.drop k).sum = 0
  | [], _, _ => by simp
  | x :: xs, 0, h => by
      have hx : x = 0 := h 0 (Nat.zero_le 0) (Nat.zero_lt_succ _)
      have hxs : (xs.drop 0).sum = 0 :=
        list_sum_drop_zero (u := xs) (k := 0) (fun j _ hj => h (j + 1) (Nat.zero_le _) (Nat.succ_lt_succ hj))
      change x + (xs.drop 0).sum = 0
      rw [hx, hxs]
  | _ :: xs, k + 1, h =>
      list_sum_drop_zero (u := xs) (k := k) (fun j hj1 hj2 => h (j + 1) (Nat.succ_le_succ hj1) (Nat.succ_lt_succ hj2))

private theorem list_sum_split : ∀ (u : List Nat) (k : Nat),
    u.sum = (u.take k).sum + (u.drop k).sum
  | [], _ => by simp
  | _ :: _, 0 => (Nat.zero_add _).symm
  | x :: xs, k + 1 =>
      (congrArg (x + ·) (list_sum_split xs k)).trans (Nat.add_assoc x _ _).symm

private theorem list_sum_take_succ : ∀ (u : List Nat) (k : Nat),
    (u.take (k + 1)).sum = (u.take k).sum + u.getD k 0
  | [], _ => by simp
  | x :: _, 0 => by simp [List.getD_eq_getElem?_getD]
  | x :: xs, k + 1 => by
      have hgd : (x :: xs).getD (k + 1) 0 = xs.getD k 0 := by simp [List.getD_eq_getElem?_getD]
      change x + (xs.take (k + 1)).sum = (x + (xs.take k).sum) + (x :: xs).getD (k + 1) 0
      rw [list_sum_take_succ xs k, hgd, Nat.add_assoc]

private theorem list_sum_of_clean {u : List Nat} {k : Nat}
    (hc : CleanFrom k u) : u.sum = (u.take k).sum := by
  have hd : (u.drop k).sum = 0 :=
    list_sum_drop_zero (fun j hj1 hj2 => hc.getD_zero hj1 (hc.1 ▸ hj2))
  rw [list_sum_split u k, hd, Nat.add_zero]

private theorem list_sum_take_eq_range : ∀ (n : Nat) (u : List Nat),
    (u.take n).sum = ((List.range n).map (u.getD · 0)).sum
  | 0, _ => rfl
  | n + 1, u => by
      rw [list_sum_take_succ, List.range_succ, List.map_append, List.map_cons, List.map_nil,
        List.sum_append, List.sum_singleton, list_sum_take_eq_range n u]

private theorem set_3clear_comm {u : List Nat} {k i a b c : Nat} (hc : CleanFrom k u)
    (vi va vb vc : Nat)
    (h : k ≤ a ∧ k ≤ b ∧ k ≤ c ∧ a < 32 ∧ b < 32 ∧ c < 32 ∧ i ≠ a ∧ i ≠ b ∧ i ≠ c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c) :
    ((((((u.set a va).set b vb).set c vc).set i vi).set a 0).set b 0).set c 0 = u.set i vi := by
  rw [list_set_comm_ne _ h.2.2.2.2.2.2.1, list_set_comm_ne _ h.2.2.2.2.2.2.2.2.2.2.1.symm,
    list_set_comm_ne _ h.2.2.2.2.2.2.2.2.2.1.symm,
    List.set_set, set_eq_self_of_getD (hc.1 ▸ h.2.2.2.1) (hc.getD_zero h.1 h.2.2.2.1)]
  exact cf_set2 hc vi vb vc ⟨h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2⟩

private def BuilderOut (emit : Bool) (hdr : Word) (gs : List sGateT) : Word :=
  if emit then hdr ++ gs.flatMap sEncodeGateT else hdr

private theorem builderOut_snoc (emit : Bool) (hdr : Word) (gs : List sGateT) (g : sGateT) :
    BuilderOut emit hdr (gs ++ [g]) =
      BuilderOut emit hdr gs ++ (if emit then sEncodeGateT g else []) := by
  cases emit <;> simp [BuilderOut, List.append_assoc]

private def bEmitMaybeWord (emit : Bool) (w : Word) : OBlock 1 :=
  if emit then sEmitWord w else OBlock.nop

private theorem bEmitMaybeWord_runs (emit : Bool) (w : Word) {x : Word}
    {u : List Nat} {out : Word} {peak : Nat} (hlen : u.length = 32) (hs : u.sum ≤ peak) :
    SRuns 32 x (bEmitMaybeWord emit w) u out w.length peak u
      (out ++ (if emit then w else [])) := by
  cases emit
  · simpa [bEmitMaybeWord] using (sSkip_runs (U := 32) (x := x) (out := out) hlen hs).mono_s
      (Nat.zero_le _)
  · simpa [bEmitMaybeWord] using sEmitWord_runs (U := 32) (x := x) w (u := u) (out := out) hlen hs

private def bEmitMaybeClamped (emit : Bool) (src : Nat) : OBlock 1 :=
  if emit then sEmitClampedUnary 32 src 1 31 else OBlock.nop

private theorem bEmitMaybeClamped_runs (emit : Bool) {src : Nat} (hsrc : src < 31)
    {x : Word} {u : List Nat} {out : Word} {peak : Nat}
    (hc : CleanFrom 31 u) (hs : u.sum + u.getD src 0 ≤ peak) :
    SRuns 32 x (bEmitMaybeClamped emit src) u out
      (5 + 3 * u.getD src 0) peak u
      (out ++ (if emit then OracleCircuit.unary (sClampIdx (u.getD 1 0) (u.getD src 0)) else [])) := by
  cases emit
  · simpa [bEmitMaybeClamped] using
      (sSkip_runs (U := 32) (x := x) (out := out) hc.1 (by omega)).mono_s (by omega)
  · simpa [bEmitMaybeClamped] using
      sEmitClampedUnary_runs (U := 32) (src := src) (gReg := 1) (tmp := 31) (x := x) (out := out)
        hc.1 (by omega) (by decide) (by decide) (by omega)
        (hc.getD_zero (Nat.le_refl 31) (by decide)) hs

private def bEmitMaybeUnary (emit : Bool) (src : Nat) : OBlock 1 :=
  if emit then sEmitUnary 32 src 31 else OBlock.nop

private theorem bEmitMaybeUnary_runs (emit : Bool) {src : Nat} (hsrc : src < 31)
    {x : Word} {u : List Nat} {out : Word} {peak : Nat}
    (hc : CleanFrom 31 u) (hs : u.sum + u.getD src 0 ≤ peak) :
    SRuns 32 x (bEmitMaybeUnary emit src) u out
      (4 + 3 * u.getD src 0) peak u
      (out ++ (if emit then OracleCircuit.unary (u.getD src 0) else [])) := by
  cases emit
  · simpa [bEmitMaybeUnary] using
      (sSkip_runs (U := 32) (x := x) (out := out) hc.1 (by omega)).mono_s (by omega)
  · simpa [bEmitMaybeUnary] using
      sEmitUnary_runs (U := 32) (src := src) (tmp := 31) (x := x) (out := out)
        hc.1 (by omega) (by decide) (by omega)
        (hc.getD_zero (Nat.le_refl 31) (by decide)) hs

private inductive WireExpr where
  | const (c : Nat)
  | regAdd (r : Nat) (off : Nat)
  | reg2Add (r1 r2 : Nat) (off : Nat)

private def WireExpr.eval (u : List Nat) : WireExpr → Nat
  | .const c => c
  | .regAdd r off => u.getD r 0 + off
  | .reg2Add r1 r2 off => u.getD r1 0 + u.getD r2 0 + off

private def WireExpr.Safe (bound : Nat) : WireExpr → Prop
  | .const _ => True
  | .regAdd r _ => r < bound ∧ r ≠ 1
  | .reg2Add r1 r2 _ => r1 < bound ∧ r2 < bound ∧ r1 ≠ 1 ∧ r2 ≠ 1

private theorem WireExpr.Safe.mono {b1 b2 : Nat} (hle : b1 ≤ b2) {e : WireExpr}
    (h : e.Safe b1) : e.Safe b2 := by
  cases e with
  | const _ => trivial
  | regAdd _ _ => exact ⟨Nat.lt_of_lt_of_le h.1 hle, h.2⟩
  | reg2Add _ _ _ => exact ⟨Nat.lt_of_lt_of_le h.1 hle, Nat.lt_of_lt_of_le h.2.1 hle, h.2.2⟩

private theorem WireExpr.Safe.mono_b {b1 b2 : Nat} (hle : Nat.ble b1 b2 = true) {e : WireExpr}
    (h : e.Safe b1) : e.Safe b2 :=
  h.mono (nat_le_of_ble hle)

private theorem safe_regAdd_b {r off k : Nat} (h : (Nat.ble (r + 1) k && !Nat.beq r 1) = true) :
    (WireExpr.regAdd r off).Safe k := by
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  exact ⟨nat_lt_of_ble h.1, nat_ne_of_beq h.2⟩

private theorem safe_reg2Add_b {r1 r2 off k : Nat}
    (h : (Nat.ble (r1 + 1) k && Nat.ble (r2 + 1) k && !Nat.beq r1 1 && !Nat.beq r2 1) = true) :
    (WireExpr.reg2Add r1 r2 off).Safe k := by
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  exact ⟨nat_lt_of_ble h.1.1.1, nat_lt_of_ble h.1.1.2, nat_ne_of_beq h.1.2, nat_ne_of_beq h.2⟩

private theorem WireExpr.eval_set_g {u : List Nat} {e : WireExpr} {bound : Nat}
    (hs : e.Safe bound) (v : Nat) : e.eval (u.set 1 v) = e.eval u := by
  cases e with
  | const _ => rfl
  | regAdd r off => dsimp [WireExpr.eval]; rw [getD_set_ne hs.2]
  | reg2Add r1 r2 off => dsimp [WireExpr.eval]; rw [getD_set_ne hs.2.2.1, getD_set_ne hs.2.2.2]

private theorem WireExpr.eval_set_ge {u : List Nat} {e : WireExpr} {bound j : Nat}
    (hs : e.Safe bound) (hj : bound ≤ j) (v : Nat) : e.eval (u.set j v) = e.eval u := by
  cases e with
  | const _ => rfl
  | regAdd r off =>
      have h1 := hs.1
      dsimp [WireExpr.eval]; rw [getD_set_ne (by omega)]
  | reg2Add r1 r2 off =>
      have h1 := hs.1; have h2 := hs.2.1
      dsimp [WireExpr.eval]; rw [getD_set_ne (by omega), getD_set_ne (by omega)]

private def bLoadExpr27 : WireExpr → OBlock 1
  | .const c => sSetConst 32 27 c
  | .regAdd r off => (sCopy 32 27 r 29).seq (sIncConst 32 27 off)
  | .reg2Add r1 r2 off =>
      (sCopy 32 27 r1 29).seq ((sAddReg 32 27 r2 29).seq (sIncConst 32 27 off))

private theorem bLoadExpr27_runs {B : Nat} (e : WireExpr) (hsafe : e.Safe 27)
    {x : Word} {u : List Nat} {out : Word} {peak : Nat}
    (hc : CleanFrom 27 u) (he_le : e.eval u ≤ B) (hsum : u.sum + 3 * B + 4 ≤ peak) :
    SRuns 32 x (bLoadExpr27 e) u out (10 + 7 * B) peak (u.set 27 (e.eval u)) out := by
  have ht29 : u.getD 29 0 = 0 := hc.getD_zero_b rfl rfl
  cases e with
  | const c =>
      dsimp [WireExpr.eval] at he_le ⊢
      have h1 := sSetConst32_b c (dst := 27) (x := x) (u := u) (out := out) (peak := peak)
        hc.1 rfl (by omega)
      exact h1.mono_s (by omega)
  | regAdd r off =>
      obtain ⟨hr, _⟩ := hsafe
      dsimp [WireExpr.eval] at he_le ⊢
      have h1 := sCopy_runs (U := 32) (dst := 27) (src := r) (tmp := 29) (x := x) (u := u)
        (out := out) (peak := peak) hc.1 (nat_lt_of_ble rfl) (by omega) (nat_lt_of_ble rfl)
        (by omega) (nat_ne_of_beq rfl) (by omega) ht29 (by omega)
      have hu1_sum : (u.set 27 (u.getD r 0)).sum ≤ u.sum + u.getD r 0 := sum_set_le_add _ _ _
      have h2 := sIncConst32_b off (dst := 27) (x := x)
        (u := u.set 27 (u.getD r 0)) (out := out) (peak := peak)
        h1.len_out rfl (by omega)
      rw [getD_set_same32 hc.1 rfl, List.set_set] at h2
      exact (sSeq_runs h1 h2).mono_s (by omega)
  | reg2Add r1 r2 off =>
      obtain ⟨hr1, hr2, _⟩ := hsafe
      dsimp [WireExpr.eval] at he_le ⊢
      have h1 := sCopy_runs (U := 32) (dst := 27) (src := r1) (tmp := 29) (x := x) (u := u)
        (out := out) (peak := peak) hc.1 (nat_lt_of_ble rfl) (by omega) (nat_lt_of_ble rfl)
        (by omega) (nat_ne_of_beq rfl) (by omega) ht29 (by omega)
      set u1 := u.set 27 (u.getD r1 0)
      have hu1_sum : u1.sum ≤ u.sum + u.getD r1 0 := sum_set_le_add _ _ _
      have hu1_r2 : u1.getD r2 0 = u.getD r2 0 := getD_set_ne (by omega) _
      have hu1_29 : u1.getD 29 0 = 0 := (getD_set_ne_b rfl _).trans ht29
      have h2 := sAddReg_runs (U := 32) (dst := 27) (src := r2) (tmp := 29) (x := x)
        (u := u1) (out := out) (peak := peak) h1.len_out (nat_lt_of_ble rfl) (by omega) (nat_lt_of_ble rfl)
        (by omega) (nat_ne_of_beq rfl) (by omega) hu1_29 (by rw [hu1_r2]; omega)
      rw [hu1_r2, getD_set_same32 hc.1 rfl, List.set_set] at h2
      set u2 := u.set 27 (u.getD r1 0 + u.getD r2 0)
      have hu2_sum : u2.sum ≤ u.sum + u.getD r1 0 + u.getD r2 0 := by
        dsimp only [u2]
        have := sum_set_le_add u 27 (u.getD r1 0 + u.getD r2 0); omega
      have h3 := sIncConst32_b off (dst := 27) (x := x) (u := u2) (out := out)
        (peak := peak) h2.len_out rfl (by omega)
      rw [getD_set_same32 hc.1 rfl, List.set_set] at h3
      exact (sSeq_runs h1 (sSeq_runs h2 h3)).mono_s (by omega)

private def bEvalEmitClamped (emit : Bool) (e : WireExpr) : OBlock 1 :=
  if emit then (bLoadExpr27 e).seq ((sEmitClampedUnary 32 27 1 31).seq (clearSlot 35 27))
  else OBlock.nop

private theorem bEvalEmitClamped_runs (emit : Bool) {B : Nat} (e : WireExpr) (hsafe : e.Safe 27)
    {x : Word} {u : List Nat} {out : Word} {peak : Nat}
    (hc : CleanFrom 27 u) (he_le : e.eval u ≤ B) (hsum : u.sum + 3 * B + 4 ≤ peak) :
    SRuns 32 x (bEvalEmitClamped emit e) u out (16 + 10 * B) peak u
      (out ++ (if emit then OracleCircuit.unary (sClampIdx (u.getD 1 0) (e.eval u)) else [])) := by
  cases emit
  · simpa [bEvalEmitClamped] using
      (sSkip_runs (U := 32) (x := x) (out := out) hc.1 (by omega)).mono_s (by omega)
  · simp only [bEvalEmitClamped, ↓reduceIte]
    have h1 := bLoadExpr27_runs (B := B) e hsafe (x := x) (out := out) (peak := peak) hc he_le hsum
    set u1 := u.set 27 (e.eval u)
    have hu1_sum : u1.sum ≤ u.sum + e.eval u := sum_set_le_add u 27 (e.eval u)
    have hu1_27 : u1.getD 27 0 = e.eval u := getD_set_same32 hc.1 rfl _
    have hu1_1 : u1.getD 1 0 = u.getD 1 0 := getD_set_ne_b rfl _
    have hu1_31 : u1.getD 31 0 = 0 := (getD_set_ne_b rfl _).trans (hc.getD_zero_b rfl rfl)
    have h2 := sEmitClampedUnary_runs (U := 32) (src := 27) (gReg := 1) (tmp := 31)
      (x := x) (u := u1) (out := out) (peak := peak)
      h1.len_out (nat_lt_of_ble rfl) (nat_lt_of_ble rfl) (nat_lt_of_ble rfl)
      (nat_ne_of_beq rfl) hu1_31 (by rw [hu1_27]; omega)
    rw [hu1_27, hu1_1] at h2
    have h3 := sClear32_b (j := 27) (x := x) (u := u1)
      (out := out ++ OracleCircuit.unary (sClampIdx (u.getD 1 0) (e.eval u)))
      (peak := peak) h2.len_out rfl h2.sum_out
    have hfin : u1.set 27 0 = u := by
      dsimp [u1]; rw [List.set_set]
      exact set_eq_self_of_getD (hc.1 ▸ nat_lt_of_ble rfl) (hc.getD_zero_b rfl rfl)
    rw [hfin] at h3
    exact (sSeq_runs h1 (sSeq_runs h2 h3)).mono_s (by omega)

private def GateStep (B : Nat) : Nat := 200 * (B + 1)

private theorem gs_pos (B : Nat) : 200 ≤ GateStep B := by
  rw [show GateStep B = 200 * (B + 1) from rfl]
  exact Nat.le_mul_of_pos_right 200 (Nat.succ_pos B)

private theorem gs_const {c a B : Nat} (ha : a ≤ 200 * c) : a ≤ c * GateStep B := by
  have hg := gs_pos B
  have hcm := Nat.mul_le_mul_left c hg
  rw [Nat.mul_comm c 200] at hcm
  exact le_trans ha hcm

private theorem gs_lin {c a b v B : Nat} (hv : v ≤ B) (ha : a ≤ 200 * c) (hb : b ≤ 200 * c) :
    a + b * v ≤ c * GateStep B := by
  have hg : GateStep B = 200 * B + 200 := by unfold GateStep; rw [Nat.mul_add, Nat.mul_one]
  calc a + b * v ≤ 200 * c + (200 * c) * B := Nat.add_le_add ha (Nat.mul_le_mul hb hv)
    _ = c * (200 * B + 200) := by rw [Nat.mul_add, Nat.mul_comm 200 c, Nat.mul_assoc, Nat.add_comm]
    _ = c * GateStep B := by rw [hg]

private theorem gs_1_add_gs (B : Nat) : 1 + GateStep B ≤ 2 * GateStep B := by
  rw [Nat.two_mul]; exact Nat.add_le_add_right (gs_const (c := 1) (by decide) |>.trans (Nat.one_mul _).le) _

private theorem gs_2_add_gs (B : Nat) : 1 + (1 + GateStep B) ≤ 2 * GateStep B := by
  rw [← Nat.add_assoc, Nat.two_mul]; exact Nat.add_le_add_right (gs_const (c := 1) (by decide) |>.trans (Nat.one_mul _).le) _

private theorem gs_mut_b {s B : Nat} (hs : s ≤ B) :
    1 + (1 + ((4 + 3 * s) + (1 + (GateStep B + 1)))) ≤ 2 * GateStep B := by
  have h1 : 8 + 3 * s ≤ GateStep B := (gs_lin (c := 1) hs (by decide) (by decide)).trans (Nat.one_mul _).le
  rw [Nat.two_mul]; omega

private theorem gs_mut_d {s B : Nat} (hs : s ≤ B) :
    1 + ((4 + 3 * s) + (1 + ((1 + GateStep B) + 1))) ≤ 2 * GateStep B := by
  have h1 : 8 + 3 * s ≤ GateStep B := (gs_lin (c := 1) hs (by decide) (by decide)).trans (Nat.one_mul _).le
  rw [Nat.two_mul]; omega

private theorem gs_mut_e {s B : Nat} (hs : s ≤ B) :
    1 + ((4 + 3 * s) + (1 + ((1 + 1) + 1))) ≤ 2 * GateStep B :=
  le_trans (show 1 + ((4 + 3 * s) + (1 + ((1 + 1) + 1))) ≤ 9 + 3 * s by omega)
    (gs_lin (c := 2) hs (by decide) (by decide))

private theorem gs_4g {g B : Nat} (hg : g ≤ B) :
    (4 + 3 * g) + (GateStep B + (GateStep B + (GateStep B + (GateStep B + 1)))) ≤ 5 * GateStep B := by
  have h1 : 5 + 3 * g ≤ GateStep B := (gs_lin (c := 1) hg (by decide) (by decide)).trans (Nat.one_mul _).le
  omega

private theorem gs_8g {g B : Nat} (hg : g ≤ B) :
    (4 + 3 * g) + (GateStep B + (GateStep B + (GateStep B + (5 * GateStep B + 1)))) ≤ 10 * GateStep B := by
  have h1 : 5 + 3 * g ≤ GateStep B := (gs_lin (c := 1) hg (by decide) (by decide)).trans (Nat.one_mul _).le
  omega

private def bEmitInput (emit : Bool) (eIdx : WireExpr) : OBlock 1 :=
  (bLoadExpr27 eIdx).seq
    ((sIfLt 32 27 6
      ((bEmitMaybeWord emit [false, true, false]).seq (bEmitMaybeUnary emit 27))
      (bEmitMaybeWord emit [false, false, false])).seq
      ((clearSlot 35 27).seq (regInc 35 1)))

private theorem bEmitInput_runs (emit : Bool) {B : Nat} (eIdx : WireExpr) (hsafe : eIdx.Safe 27)
    {x hdr : Word} {gs : List sGateT} {u : List Nat} {peak : Nat}
    (hc : CleanFrom 27 u) (hg : u.getD 1 0 = gs.length)
    (he_le : eIdx.eval u ≤ B) (hsum : u.sum + 3 * B + 4 ≤ peak) :
    let r := sEmitInput (u.getD 6 0) gs (eIdx.eval u)
    SRuns 32 x (bEmitInput emit eIdx) u (BuilderOut emit hdr gs) (GateStep B) peak
      (u.set 1 r.1.length) (BuilderOut emit hdr r.1) := by
  set idx := eIdx.eval u
  set vc := u.getD 6 0
  set out0 := BuilderOut emit hdr gs
  have h1 := bLoadExpr27_runs (B := B) eIdx hsafe (x := x) (out := out0) (peak := peak) hc he_le hsum
  set u1 := u.set 27 idx
  have hu1_sum : u1.sum ≤ u.sum + idx := sum_set_le_add u 27 idx
  have hu1_27 : u1.getD 27 0 = idx := getD_set_same32 hc.1 rfl _
  have hu1_6 : u1.getD 6 0 = vc := getD_set_ne_b rfl _
  have hc31 : CleanFrom 31 u1 := (hc.mono_b rfl).set_lt_b rfl idx
  set out_br := out0 ++ (if emit then
    (if idx < vc then [false, true, false] ++ OracleCircuit.unary idx else [false, false, false]) else [])
  have hbr : if u1.getD 27 0 < u1.getD 6 0 then
      SRuns 32 x ((bEmitMaybeWord emit [false, true, false]).seq (bEmitMaybeUnary emit 27))
        u1 out0 (7 + 3 * idx) peak u1 out_br
    else
      SRuns 32 x (bEmitMaybeWord emit [false, false, false])
        u1 out0 (7 + 3 * idx) peak u1 out_br := by
    rw [hu1_27, hu1_6]
    split_ifs with hlt
    · have hw := bEmitMaybeWord_runs emit [false, true, false] (x := x) (u := u1) (out := out0)
        (peak := peak) h1.len_out (by omega)
      have hun := bEmitMaybeUnary_runs emit (src := 27) (nat_lt_of_ble rfl) (x := x) (u := u1)
        (out := out0 ++ (if emit then [false, true, false] else [])) (peak := peak)
        hc31 (by rw [hu1_27]; omega)
      rw [hu1_27] at hun
      have hout_eq : (out0 ++ (if emit then [false, true, false] else [])) ++
          (if emit then OracleCircuit.unary idx else []) = out_br := by
        cases emit <;> simp [out_br, hlt, List.append_assoc]
      rw [hout_eq] at hun
      exact (sSeq_runs hw hun).mono_s (by simp; omega)
    · have hw := bEmitMaybeWord_runs emit [false, false, false] (x := x) (u := u1) (out := out0)
        (peak := peak) h1.len_out (by omega)
      have hout_eq : out0 ++ (if emit then [false, false, false] else []) = out_br := by
        cases emit <;> simp [out_br, hlt]
      rw [hout_eq] at hw
      exact hw.mono_s (by simp; omega)
  have h2 := sIfLt_runs (U := 32) (a := 27) (b := 6) (c := 7 + 3 * idx) (peak := peak)
    h1.len_out (nat_lt_of_ble rfl) (nat_lt_of_ble rfl) (by omega) hbr
  have h3 := sClear32_b (j := 27) (x := x) (u := u1) (out := out_br) (peak := peak)
    h2.len_out rfl h2.sum_out
  have hfin : u1.set 27 0 = u := by
    dsimp [u1]; rw [List.set_set]
    exact set_eq_self_of_getD (hc.1 ▸ nat_lt_of_ble rfl) (hc.getD_zero_b rfl rfl)
  rw [hfin] at h3
  have h4 := sInc32_b (j := 1) (x := x) (u := u) (out := out_br) (peak := peak)
    hc.1 rfl (by omega)
  have hall := sSeq_runs h1 (sSeq_runs h2 (sSeq_runs h3 h4))
  have hr_len : u.getD 1 0 + 1 = (sEmitInput vc gs idx).1.length := by
    rw [hg]; dsimp [sEmitInput]; split_ifs <;> simp
  have hr_out : out_br = BuilderOut emit hdr (sEmitInput vc gs idx).1 := by
    dsimp [sEmitInput]
    by_cases hlt : idx < vc
    · simp only [hlt, ↓reduceIte]
      rw [builderOut_snoc]; dsimp [out_br, out0, sEncodeGateT]; simp [hlt]
    · simp only [hlt, ↓reduceIte]
      rw [builderOut_snoc]; dsimp [out_br, out0, sEncodeGateT]; simp [hlt]
  rw [hr_len, hr_out] at hall
  exact hall.mono_s (by unfold GateStep; omega)

private def bEmitNot (emit : Bool) (eu : WireExpr) : OBlock 1 :=
  (bEmitMaybeWord emit [false, true, true]).seq
    ((bEvalEmitClamped emit eu).seq (regInc 35 1))

private theorem bEmitNot_runs (emit : Bool) {B : Nat} (eu : WireExpr) (hsafe : eu.Safe 27)
    {x hdr : Word} {gs : List sGateT} {u : List Nat} {peak : Nat}
    (hc : CleanFrom 27 u) (hg : u.getD 1 0 = gs.length)
    (he_le : eu.eval u ≤ B) (hsum : u.sum + 3 * B + 4 ≤ peak) :
    let r := sEmitNot gs (eu.eval u)
    SRuns 32 x (bEmitNot emit eu) u (BuilderOut emit hdr gs) (GateStep B) peak
      (u.set 1 r.1.length) (BuilderOut emit hdr r.1) := by
  set out0 := BuilderOut emit hdr gs
  have h1 := bEmitMaybeWord_runs emit [false, true, true] (x := x) (u := u) (out := out0)
    (peak := peak) hc.1 (by omega)
  have h2 := bEvalEmitClamped_runs emit (B := B) eu hsafe (x := x) (u := u)
    (out := out0 ++ (if emit then [false, true, true] else [])) (peak := peak) hc he_le hsum
  have h3 := sInc_runs (U := 32) (j := 1) (x := x) (u := u)
    (out := (out0 ++ (if emit then [false, true, true] else [])) ++
      (if emit then OracleCircuit.unary (sClampIdx (u.getD 1 0) (eu.eval u)) else []))
    (peak := peak) hc.1 (by decide) (by omega)
  have hall := sSeq_runs h1 (sSeq_runs h2 h3)
  have hout_eq : (out0 ++ (if emit then [false, true, true] else [])) ++
      (if emit then OracleCircuit.unary (sClampIdx (u.getD 1 0) (eu.eval u)) else []) =
      BuilderOut emit hdr (sEmitNot gs (eu.eval u)).1 := by
    dsimp [sEmitNot]; rw [builderOut_snoc, hg]
    cases emit <;> simp [out0, sEncodeGateT, List.append_assoc]
  have hlen_eq : u.getD 1 0 + 1 = (sEmitNot gs (eu.eval u)).1.length := by rw [hg]; simp [sEmitNot]
  rw [hout_eq, hlen_eq] at hall
  exact hall.mono_s (by simp; unfold GateStep; omega)

private def bEmitAnd (emit : Bool) (eu ev : WireExpr) : OBlock 1 :=
  (bEmitMaybeWord emit [true, false, false]).seq
    ((bEvalEmitClamped emit eu).seq ((bEvalEmitClamped emit ev).seq (regInc 35 1)))

private theorem bEmitAnd_runs (emit : Bool) {B : Nat} (eu ev : WireExpr)
    (hsu : eu.Safe 27) (hsv : ev.Safe 27)
    {x hdr : Word} {gs : List sGateT} {u : List Nat} {peak : Nat}
    (hc : CleanFrom 27 u) (hg : u.getD 1 0 = gs.length)
    (hu_le : eu.eval u ≤ B) (hv_le : ev.eval u ≤ B) (hsum : u.sum + 3 * B + 4 ≤ peak) :
    let r := sEmitAnd gs (eu.eval u) (ev.eval u)
    SRuns 32 x (bEmitAnd emit eu ev) u (BuilderOut emit hdr gs) (GateStep B) peak
      (u.set 1 r.1.length) (BuilderOut emit hdr r.1) := by
  set out0 := BuilderOut emit hdr gs
  have h1 := bEmitMaybeWord_runs emit [true, false, false] (x := x) (u := u) (out := out0)
    (peak := peak) hc.1 (by omega)
  have h2 := bEvalEmitClamped_runs emit (B := B) eu hsu (x := x) (u := u)
    (out := out0 ++ (if emit then [true, false, false] else [])) (peak := peak) hc hu_le hsum
  have h3 := bEvalEmitClamped_runs emit (B := B) ev hsv (x := x) (u := u)
    (out := (out0 ++ (if emit then [true, false, false] else [])) ++
      (if emit then OracleCircuit.unary (sClampIdx (u.getD 1 0) (eu.eval u)) else []))
    (peak := peak) hc hv_le hsum
  have h4 := sInc_runs (U := 32) (j := 1) (x := x) (u := u)
    (out := ((out0 ++ (if emit then [true, false, false] else [])) ++
      (if emit then OracleCircuit.unary (sClampIdx (u.getD 1 0) (eu.eval u)) else [])) ++
      (if emit then OracleCircuit.unary (sClampIdx (u.getD 1 0) (ev.eval u)) else []))
    (peak := peak) hc.1 (by decide) (by omega)
  have hall := sSeq_runs h1 (sSeq_runs h2 (sSeq_runs h3 h4))
  have hout_eq : ((out0 ++ (if emit then [true, false, false] else [])) ++
      (if emit then OracleCircuit.unary (sClampIdx (u.getD 1 0) (eu.eval u)) else [])) ++
      (if emit then OracleCircuit.unary (sClampIdx (u.getD 1 0) (ev.eval u)) else []) =
      BuilderOut emit hdr (sEmitAnd gs (eu.eval u) (ev.eval u)).1 := by
    dsimp [sEmitAnd]; rw [builderOut_snoc, hg]
    cases emit <;> simp [out0, sEncodeGateT, List.append_assoc]
  have hlen_eq : u.getD 1 0 + 1 = (sEmitAnd gs (eu.eval u) (ev.eval u)).1.length := by
    rw [hg]; simp [sEmitAnd]
  rw [hout_eq, hlen_eq] at hall
  exact hall.mono_s (by simp; unfold GateStep; omega)

private def bEmitOr (emit : Bool) (eu ev : WireExpr) : OBlock 1 :=
  (sCopy 32 26 1 29).seq
    ((bEmitNot emit eu).seq
      ((bEmitNot emit ev).seq
        ((bEmitAnd emit (.regAdd 26 0) (.regAdd 26 1)).seq
          ((bEmitNot emit (.regAdd 26 2)).seq (clearSlot 35 26)))))

private theorem sum_set1_add {u : List Nat} {k v w : Nat} (hc : CleanFrom k u)
    (hg : u.getD 1 0 = v) (hw : w = v + 1) : (u.set 1 w).sum ≤ u.sum + 1 := by
  subst hw; have hlt : 1 < u.length := hc.1 ▸ by decide
  have hgd : u.getD 1 0 = u[1] := by simp [List.getD_eq_getElem?_getD, hlt]
  have hse := sum_set_eq_of_lt hlt (v + 1); rw [← hgd, hg] at hse; omega

private theorem emit_peak4 {us u0 u1 u2 u3 g0 B peak : Nat}
    (hg : g0 + 4 ≤ B) (h0 : u0 ≤ us + g0) (h1 : u1 ≤ u0 + 1) (h2 : u2 ≤ u1 + 1) (h3 : u3 ≤ u2 + 1)
    (hp : us + 4 * B + 8 ≤ peak) :
    u3 + 3 * B + 4 ≤ peak := by omega

private theorem emit_peak7 {us u0 u1 u2 u3 g0 B peak : Nat}
    (hg : g0 + 7 ≤ B) (h0 : u0 ≤ us + g0) (h1 : u1 ≤ u0 + 1) (h2 : u2 ≤ u1 + 1) (h3 : u3 ≤ u2 + 1)
    (hp : us + 5 * B + 16 ≤ peak) :
    u3 + 4 * B + 8 ≤ peak := by omega

private theorem bEmitOr_runs (emit : Bool) {B : Nat} (eu ev : WireExpr)
    (hsu : eu.Safe 26) (hsv : ev.Safe 26)
    {x hdr : Word} {gs : List sGateT} {u : List Nat} {peak : Nat}
    (hc : CleanFrom 26 u) (hg : u.getD 1 0 = gs.length)
    (hg_le : gs.length + 4 ≤ B) (hu_le : eu.eval u ≤ B) (hv_le : ev.eval u ≤ B)
    (hsum : u.sum + 4 * B + 8 ≤ peak) :
    let r := sEmitOr gs (eu.eval u) (ev.eval u)
    SRuns 32 x (bEmitOr emit eu ev) u (BuilderOut emit hdr gs) (5 * GateStep B) peak
      (u.set 1 r.1.length) (BuilderOut emit hdr r.1) := by
  set g0 := gs.length
  have hcopy := sCopy32_b (dst := 26) (src := 1) (tmp := 29) (x := x) (u := u)
    (out := BuilderOut emit hdr gs) (peak := peak) hc.1 rfl (hc.getD_zero_b rfl rfl) (by rw [hg]; omega)
  rw [hg] at hcopy
  set u0 := u.set 26 g0
  have hc0 : CleanFrom 27 u0 := (hc.mono_b rfl).set_lt_b rfl g0
  have hu0_sum : u0.sum ≤ u.sum + g0 := sum_set_le_add u 26 g0
  have hu0_g : u0.getD 1 0 = g0 := (getD_set_ne_b rfl _).trans hg
  have heu0 : eu.eval u0 = eu.eval u := eu.eval_set_ge hsu (nat_le_of_ble rfl) g0
  have h1 := bEmitNot_runs emit (B := B) eu (hsu.mono_b rfl) (x := x) (hdr := hdr)
    (gs := gs) (u := u0) (peak := peak) hc0 hu0_g (heu0.symm ▸ hu_le) (by omega)
  rw [heu0] at h1
  set r1 := sEmitNot gs (eu.eval u)
  have hr1_len : r1.1.length = g0 + 1 ∧ r1.2 = g0 := ⟨by simp [r1, sEmitNot, g0], rfl⟩
  set u1 := u0.set 1 r1.1.length
  have hc1 : CleanFrom 27 u1 := hc0.set_lt_b rfl _
  have hu1_g : u1.getD 1 0 = r1.1.length := getD_set_same32 hc0.1 rfl _
  have hu1_sum : u1.sum ≤ u0.sum + 1 := sum_set1_add hc0 hu0_g hr1_len.1
  have hev1 : ev.eval u1 = ev.eval u := (ev.eval_set_g hsv _).trans (ev.eval_set_ge hsv (nat_le_of_ble rfl) g0)
  have h2 := bEmitNot_runs emit (B := B) ev (hsv.mono_b rfl) (x := x) (hdr := hdr)
    (gs := r1.1) (u := u1) (peak := peak) hc1 hu1_g (hev1.symm ▸ hv_le)
    (emit_peak4 hg_le hu0_sum hu1_sum (Nat.le_succ _) (Nat.le_succ _) hsum)
  rw [hev1] at h2
  set r2 := sEmitNot r1.1 (ev.eval u)
  have hr2_len : r2.1.length = g0 + 2 ∧ r2.2 = g0 + 1 := ⟨by simp [r2, sEmitNot, hr1_len.1], hr1_len.1⟩
  set u2 := u1.set 1 r2.1.length
  have hc2 : CleanFrom 27 u2 := hc1.set_lt_b rfl _
  have hu2_g : u2.getD 1 0 = r2.1.length := getD_set_same32 hc1.1 rfl _
  have hu2_sum : u2.sum ≤ u1.sum + 1 := sum_set1_add hc1 (hu1_g.trans hr1_len.1) hr2_len.1
  have hu2_26 : u2.getD 26 0 = g0 :=
    (getD_set2_ne_b rfl rfl ..).trans (getD_set_same32 hc.1 rfl _)
  have h3 := bEmitAnd_runs emit (B := B) (.regAdd 26 0) (.regAdd 26 1)
    (safe_regAdd_b rfl) (safe_regAdd_b rfl) (x := x) (hdr := hdr) (gs := r2.1)
    (u := u2) (peak := peak) hc2 hu2_g
    (by dsimp [WireExpr.eval]; rw [hu2_26]; exact Nat.le_trans (Nat.le_add_right _ _) hg_le)
    (by dsimp [WireExpr.eval]; rw [hu2_26]; exact Nat.le_trans (Nat.add_le_add_left (nat_le_of_ble rfl) _) hg_le)
    (emit_peak4 hg_le hu0_sum hu1_sum hu2_sum (Nat.le_succ _) hsum)
  rw [show (WireExpr.regAdd 26 0).eval u2 = r1.2 from by dsimp [WireExpr.eval]; rw [hu2_26, hr1_len.2],
      show (WireExpr.regAdd 26 1).eval u2 = r2.2 from by dsimp [WireExpr.eval]; rw [hu2_26, hr2_len.2]] at h3
  set r3 := sEmitAnd r2.1 r1.2 r2.2
  have hr3_len : r3.1.length = g0 + 3 ∧ r3.2 = g0 + 2 := ⟨by simp [r3, sEmitAnd, hr2_len.1], hr2_len.1⟩
  set u3 := u2.set 1 r3.1.length
  have hc3 : CleanFrom 27 u3 := hc2.set_lt_b rfl _
  have hu3_g : u3.getD 1 0 = r3.1.length := getD_set_same32 hc2.1 rfl _
  have hu3_sum : u3.sum ≤ u2.sum + 1 := sum_set1_add hc2 (hu2_g.trans hr2_len.1) hr3_len.1
  have hu3_26 : u3.getD 26 0 = g0 := (getD_set_ne_b rfl _).trans hu2_26
  have h4 := bEmitNot_runs emit (B := B) (.regAdd 26 2) (safe_regAdd_b rfl) (x := x)
    (hdr := hdr) (gs := r3.1) (u := u3) (peak := peak) hc3 hu3_g
    (by dsimp [WireExpr.eval]; rw [hu3_26]; exact Nat.le_trans (Nat.add_le_add_left (nat_le_of_ble rfl) _) hg_le)
    (emit_peak4 hg_le hu0_sum hu1_sum hu2_sum hu3_sum hsum)
  rw [show (WireExpr.regAdd 26 2).eval u3 = r3.2 from by dsimp [WireExpr.eval]; rw [hu3_26, hr3_len.2]] at h4
  set r4 := sEmitNot r3.1 r3.2
  have hclr := sClear32_b (j := 26) (x := x) (u := u3.set 1 r4.1.length)
    (out := BuilderOut emit hdr r4.1) (peak := peak) h4.len_out rfl h4.sum_out
  rw [show (u3.set 1 r4.1.length).set 26 0 = u.set 1 r4.1.length from by
    dsimp only [u3, u2, u1, u0]; rw [List.set_set, List.set_set, List.set_set]; exact cf_set1_b hc _ _ rfl] at hclr
  exact (sSeq_runs hcopy (sSeq_runs h1 (sSeq_runs h2 (sSeq_runs h3 (sSeq_runs h4 hclr))))).mono_s
    (gs_4g (Nat.le_trans (Nat.le_add_right g0 4) hg_le))

private def bEmitMux (emit : Bool) (ec et ef : WireExpr) : OBlock 1 :=
  (sCopy 32 25 1 29).seq
    ((bEmitAnd emit ec et).seq
      ((bEmitNot emit ec).seq
        ((bEmitAnd emit (.regAdd 25 1) ef).seq
          ((bEmitOr emit (.regAdd 25 0) (.regAdd 25 2)).seq (clearSlot 35 25)))))

private theorem bEmitMux_runs (emit : Bool) {B : Nat} (ec et ef : WireExpr)
    (hsc : ec.Safe 25) (hst : et.Safe 25) (hsf : ef.Safe 25)
    {x hdr : Word} {gs : List sGateT} {u : List Nat} {peak : Nat}
    (hc : CleanFrom 25 u) (hg : u.getD 1 0 = gs.length)
    (hg_le : gs.length + 7 ≤ B)
    (hc_le : ec.eval u ≤ B) (ht_le : et.eval u ≤ B) (hf_le : ef.eval u ≤ B)
    (hsum : u.sum + 5 * B + 16 ≤ peak) :
    let r := sEmitMux gs (ec.eval u) (et.eval u) (ef.eval u)
    SRuns 32 x (bEmitMux emit ec et ef) u (BuilderOut emit hdr gs) (10 * GateStep B) peak
      (u.set 1 r.1.length) (BuilderOut emit hdr r.1) := by
  set g0 := gs.length
  have hcopy := sCopy32_b (dst := 25) (src := 1) (tmp := 29) (x := x) (u := u)
    (out := BuilderOut emit hdr gs) (peak := peak) hc.1 rfl (hc.getD_zero_b rfl rfl) (by rw [hg]; omega)
  rw [hg] at hcopy
  set u0 := u.set 25 g0
  have hc0_26 : CleanFrom 26 u0 := (hc.mono_b rfl).set_lt_b rfl g0
  have hc0 : CleanFrom 27 u0 := hc0_26.mono_b rfl
  have hu0_sum : u0.sum ≤ u.sum + g0 := sum_set_le_add u 25 g0
  have hu0_g : u0.getD 1 0 = g0 := (getD_set_ne_b rfl _).trans hg
  have hec0 : ec.eval u0 = ec.eval u := ec.eval_set_ge hsc (nat_le_of_ble rfl) g0
  have het0 : et.eval u0 = et.eval u := et.eval_set_ge hst (nat_le_of_ble rfl) g0
  have h1 := bEmitAnd_runs emit (B := B) ec et (hsc.mono_b rfl) (hst.mono_b rfl)
    (x := x) (hdr := hdr) (gs := gs) (u := u0) (peak := peak) hc0 hu0_g (hec0.symm ▸ hc_le) (het0.symm ▸ ht_le) (by omega)
  rw [hec0, het0] at h1
  set r1 := sEmitAnd gs (ec.eval u) (et.eval u)
  have hr1_len : r1.1.length = g0 + 1 ∧ r1.2 = g0 := ⟨by simp [r1, sEmitAnd, g0], rfl⟩
  set u1 := u0.set 1 r1.1.length
  have hc1_26 : CleanFrom 26 u1 := hc0_26.set_lt_b rfl _
  have hc1 : CleanFrom 27 u1 := hc1_26.mono_b rfl
  have hu1_g : u1.getD 1 0 = r1.1.length := getD_set_same32 hc0.1 rfl _
  have hu1_sum : u1.sum ≤ u0.sum + 1 := sum_set1_add hc0 hu0_g hr1_len.1
  have hec1 : ec.eval u1 = ec.eval u := (ec.eval_set_g hsc _).trans hec0
  have h2 := bEmitNot_runs emit (B := B) ec (hsc.mono_b rfl) (x := x) (hdr := hdr)
    (gs := r1.1) (u := u1) (peak := peak) hc1 hu1_g (hec1.symm ▸ hc_le)
    (Nat.le_trans (by omega : u1.sum + 3 * B + 4 ≤ u1.sum + 4 * B + 8)
      (emit_peak7 hg_le hu0_sum hu1_sum (Nat.le_succ _) (Nat.le_succ _) hsum))
  rw [hec1] at h2
  set r2 := sEmitNot r1.1 (ec.eval u)
  have hr2_len : r2.1.length = g0 + 2 ∧ r2.2 = g0 + 1 := ⟨by simp [r2, sEmitNot, hr1_len.1], hr1_len.1⟩
  set u2 := u1.set 1 r2.1.length
  have hc2_26 : CleanFrom 26 u2 := hc1_26.set_lt_b rfl _
  have hc2 : CleanFrom 27 u2 := hc2_26.mono_b rfl
  have hu2_sum : u2.sum ≤ u1.sum + 1 := sum_set1_add hc1 (hu1_g.trans hr1_len.1) hr2_len.1
  have hu2_25 : u2.getD 25 0 = g0 := (getD_set2_ne_b rfl rfl _ _).trans (getD_set_same32 hc.1 rfl _)
  have hef2 : ef.eval u2 = ef.eval u :=
    (ef.eval_set_g hsf _).trans ((ef.eval_set_g hsf _).trans (ef.eval_set_ge hsf (nat_le_of_ble rfl) g0))
  have h3 := bEmitAnd_runs emit (B := B) (.regAdd 25 1) ef (safe_regAdd_b rfl) (hsf.mono_b rfl)
    (x := x) (hdr := hdr) (gs := r2.1) (u := u2) (peak := peak) hc2 (getD_set_same32 hc1.1 rfl _)
    (by dsimp [WireExpr.eval]; rw [hu2_25]; exact Nat.le_trans (Nat.add_le_add_left (nat_le_of_ble rfl) _) hg_le)
    (hef2.symm ▸ hf_le)
    (Nat.le_trans (by omega : u2.sum + 3 * B + 4 ≤ u2.sum + 4 * B + 8)
      (emit_peak7 hg_le hu0_sum hu1_sum hu2_sum (Nat.le_succ _) hsum))
  rw [show (WireExpr.regAdd 25 1).eval u2 = r2.2 from by dsimp [WireExpr.eval]; rw [hu2_25, ← hr2_len.2], hef2] at h3
  set r3 := sEmitAnd r2.1 r2.2 (ef.eval u)
  have hr3_len : r3.1.length = g0 + 3 ∧ r3.2 = g0 + 2 := ⟨by simp [r3, sEmitAnd, hr2_len.1], hr2_len.1⟩
  set u3 := u2.set 1 r3.1.length
  have hc3_26 : CleanFrom 26 u3 := hc2_26.set_lt_b rfl _
  have hu3_sum : u3.sum ≤ u2.sum + 1 := sum_set1_add hc2 (getD_set_same32 hc1.1 rfl _ |>.trans hr2_len.1) hr3_len.1
  have hu3_25 : u3.getD 25 0 = g0 := (getD_set_ne_b rfl _).trans hu2_25
  have h4 := bEmitOr_runs emit (B := B) (.regAdd 25 0) (.regAdd 25 2)
    (safe_regAdd_b rfl) (safe_regAdd_b rfl) (x := x) (hdr := hdr) (gs := r3.1)
    (u := u3) (peak := peak) hc3_26 (getD_set_same32 hc2.1 rfl _) (hr3_len.1.symm ▸ (Nat.add_assoc g0 3 4).symm ▸ hg_le)
    (by dsimp [WireExpr.eval]; rw [hu3_25]; exact Nat.le_trans (Nat.le_add_right _ _) hg_le)
    (by dsimp [WireExpr.eval]; rw [hu3_25]; exact Nat.le_trans (Nat.add_le_add_left (nat_le_of_ble rfl) _) hg_le)
    (emit_peak7 hg_le hu0_sum hu1_sum hu2_sum hu3_sum hsum)
  rw [show (WireExpr.regAdd 25 0).eval u3 = r1.2 from by dsimp [WireExpr.eval]; rw [hu3_25, ← hr1_len.2],
      show (WireExpr.regAdd 25 2).eval u3 = r3.2 from by dsimp [WireExpr.eval]; rw [hu3_25, ← hr3_len.2]] at h4
  set r4 := sEmitOr r3.1 r1.2 r3.2
  have hclr := sClear32_b (j := 25) (x := x) (u := u3.set 1 r4.1.length)
    (out := BuilderOut emit hdr r4.1) (peak := peak) h4.len_out rfl h4.sum_out
  rw [show (u3.set 1 r4.1.length).set 25 0 = u.set 1 r4.1.length from by
    dsimp only [u3, u2, u1, u0]; rw [List.set_set, List.set_set, List.set_set]; exact cf_set1_b hc _ _ rfl] at hclr
  exact (sSeq_runs hcopy (sSeq_runs h1 (sSeq_runs h2 (sSeq_runs h3 (sSeq_runs h4 hclr))))).mono_s
    (gs_8g (Nat.le_trans (Nat.le_add_right g0 7) hg_le))

attribute [irreducible] bLoadExpr27 bEvalEmitClamped bEmitInput bEmitNot bEmitAnd bEmitOr bEmitMux
attribute [irreducible] sIncConst sSetConst sAddScaledConst sAddReg sCopy sSubReg sMulReg sPowConst

/-! ### Section 3B: Fixed-Stride Gate Offsets and `sWireTape` Slot Equations -/

private theorem sEmitList_nil {α β : Type*} (gs : List sGateT)
    (step : List sGateT → α → List sGateT × β) :
    sEmitList gs [] step = (gs, []) := rfl

private theorem sEmitList_snoc {α β : Type*} (gs : List sGateT) (xs : List α) (a : α)
    (step : List sGateT → α → List sGateT × β) :
    sEmitList gs (xs ++ [a]) step =
      let r0 := sEmitList gs xs step
      let r := step r0.1 a
      (r.1, r0.2 ++ [r.2]) := by
  simp [sEmitList, List.foldl_append]

private theorem sEmitAll_nil (gs : List sGateT) : sEmitAll gs [] = (gs, 1) := rfl

private theorem sEmitAll_snoc (gs : List sGateT) (us : List Nat) (u : Nat) :
    sEmitAll gs (us ++ [u]) =
      let r0 := sEmitAll gs us
      sEmitAnd r0.1 r0.2 u := by
  simp [sEmitAll, List.foldl_append]

private theorem sEmitAny_nil (gs : List sGateT) : sEmitAny gs [] = (gs, 0) := rfl

private theorem sEmitAny_snoc (gs : List sGateT) (us : List Nat) (u : Nat) :
    sEmitAny gs (us ++ [u]) =
      let r0 := sEmitAny gs us
      sEmitOr r0.1 r0.2 u := by
  simp [sEmitAny, List.foldl_append]

private theorem sEmitOr_len (gs : List sGateT) (u v : Nat) :
    (sEmitOr gs u v).1.length = gs.length + 4 ∧ (sEmitOr gs u v).2 = gs.length + 3 := by
  simp [sEmitOr, sEmitNot, sEmitAnd]

private theorem sEmitMux_len (gs : List sGateT) (c wt wf : Nat) :
    (sEmitMux gs c wt wf).1.length = gs.length + 7 ∧ (sEmitMux gs c wt wf).2 = gs.length + 6 := by
  simp [sEmitMux, sEmitOr, sEmitAnd, sEmitNot]

attribute [irreducible] sEmitOr sEmitMux

private theorem sEmitSymMux_len (gs : List sGateT) (c : Nat) (wt wf : sWireSym) :
    (sEmitSymMux gs c wt wf).1.length = gs.length + 14 ∧
    (sEmitSymMux gs c wt wf).2 = (gs.length + 6, gs.length + 13) := by
  dsimp only [sEmitSymMux]
  have h1 := sEmitMux_len gs c wt.1 wf.1
  have h2 := sEmitMux_len (sEmitMux gs c wt.1 wf.1).1 c wt.2 wf.2
  exact ⟨by omega, Prod.ext (by omega) (by omega)⟩

private theorem sEmitAll_len (gs : List sGateT) (us : List Nat) :
    (sEmitAll gs us).1.length = gs.length + us.length ∧
    (sEmitAll gs us).2 = (if us.length = 0 then 1 else gs.length + us.length - 1) := by
  induction us using List.reverseRecOn with
  | nil => simp [sEmitAll]
  | append_singleton ys y ih =>
      rw [sEmitAll_snoc]; dsimp only
      simp only [sEmitAnd, List.length_append, List.length_singleton, Nat.succ_ne_zero, ↓reduceIte]
      exact ⟨by omega, by omega⟩

private theorem sEmitAny_len (gs : List sGateT) (us : List Nat) :
    (sEmitAny gs us).1.length = gs.length + 4 * us.length ∧
    (sEmitAny gs us).2 = (if us.length = 0 then 0 else gs.length + 4 * us.length - 1) := by
  induction us using List.reverseRecOn with
  | nil => simp [sEmitAny]
  | append_singleton ys y ih =>
      rw [sEmitAny_snoc]; dsimp only
      have hor := sEmitOr_len (sEmitAny gs ys).1 (sEmitAny gs ys).2 y
      simp only [List.length_append, List.length_singleton, Nat.succ_ne_zero, ↓reduceIte]
      exact ⟨by omega, by omega⟩

private def WellSizedTape (M : Nat) (wt : sWireTape) : Prop :=
  wt.1.length = M ∧ wt.2.2.length = M

private def tapeSlot (M : Nat) (wt : sWireTape) (s : Nat) : sWireSym :=
  if s < M then wt.1.getD s (0, 0)
  else if s = M then wt.2.1
  else wt.2.2.getD (s - (M + 1)) (0, 0)

private def contigSym (base k : Nat) : sWireSym :=
  (base + 14 * k + 6, base + 14 * k + 13)

private def contigTape (M base : Nat) : sWireTape :=
  ((List.range M).map (fun i => contigSym base i),
   (contigSym base M,
    (List.range M).map (fun j => contigSym base (M + 1 + j))))

private theorem wellSizedTape_contigTape (M base : Nat) :
    WellSizedTape M (contigTape M base) := by
  simp [WellSizedTape, contigTape]

private theorem tapeSlot_contigTape {M base s : Nat} (hs : s < 2 * M + 1) :
    tapeSlot M (contigTape M base) s = contigSym base s := by
  unfold tapeSlot contigTape
  dsimp only
  split_ifs with hlt heq
  · simp [List.getD_eq_getElem?_getD, List.getElem?_range hlt]
  · subst heq; rfl
  · have hj : s - (M + 1) < M := by omega
    have hadd : M + 1 + (s - (M + 1)) = s := by omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_range hj, hadd]

private theorem wellSizedTape_write {M : Nat} (ws : sWireSym) {wt : sWireTape}
    (h : WellSizedTape M wt) : WellSizedTape M (sWireTapeWrite ws wt) :=
  ⟨h.1, h.2⟩

private theorem wellSizedTape_left {M : Nat} (hM : 1 ≤ M) {wt : sWireTape}
    (h : WellSizedTape M wt) : WellSizedTape M (sWireTapeLeft wt) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩ <;> simp [sWireTapeLeft, h1, h2] <;> omega

private theorem wellSizedTape_right {M : Nat} (hM : 1 ≤ M) {wt : sWireTape}
    (h : WellSizedTape M wt) : WellSizedTape M (sWireTapeRight wt) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩ <;> simp [sWireTapeRight, h1, h2] <;> omega

private theorem getD_tail_append_zero {xs : List sWireSym} {M k : Nat}
    (hlen : xs.length = M) (hM : 1 ≤ M) (hk : k < M) :
    (xs.tail ++ [(0, 0)]).getD k (0, 0) =
      if k + 1 < M then xs.getD (k + 1) (0, 0) else (0, 0) := by
  rcases xs with _ | ⟨a, as⟩
  · simp at hlen; omega
  · simp only [List.length_cons] at hlen
    have has_len : as.length = M - 1 := by omega
    dsimp only [List.tail_cons]
    by_cases hk1 : k + 1 < M
    · have hk_as : k < as.length := by omega
      have hk1_xs : k + 1 < (a :: as).length := by simp; omega
      simp [hk1, List.getD_eq_getElem?_getD, List.getElem?_append_left hk_as,
        List.getElem?_eq_getElem hk_as]
    · have hk_eq : k = as.length := by omega
      subst hk_eq
      simp [hk1, List.getD_eq_getElem?_getD]

private theorem getD_cons_take_pred {a : sWireSym} {xs : List sWireSym} {M k : Nat}
    (hlen : xs.length = M) (hk : k < M) :
    (a :: xs.take (M - 1)).getD k (0, 0) =
      if k = 0 then a else xs.getD (k - 1) (0, 0) := by
  cases k with
  | zero => rfl
  | succ j =>
      have hj : j < M - 1 := by omega
      have hj_xs : j < xs.length := by omega
      simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj,
        List.getElem?_eq_getElem hj_xs]

private theorem head_getD_eq_getD_zero {xs : List sWireSym} {M : Nat}
    (hlen : xs.length = M) (hM : 1 ≤ M) :
    xs.head?.getD (0, 0) = xs.getD 0 (0, 0) := by
  rcases xs with _ | ⟨a, as⟩
  · simp at hlen; omega
  · rfl

private theorem tapeSlot_write {M : Nat} (ws : sWireSym) (wt : sWireTape) (s : Nat) :
    tapeSlot M (sWireTapeWrite ws wt) s =
      if s = M then ws else tapeSlot M wt s := by
  unfold tapeSlot sWireTapeWrite; dsimp only
  by_cases hlt : s < M
  · have hne : s ≠ M := by omega
    simp [hlt, hne]
  · by_cases heq : s = M
    · simp [hlt, heq]
    · simp [hlt, heq]

private theorem tapeSlot_left {M : Nat} (hM : 1 ≤ M) {wt : sWireTape}
    (hwt : WellSizedTape M wt) {s : Nat} (hs : s < 2 * M + 1) :
    tapeSlot M (sWireTapeLeft wt) s =
      if s < M then
        if s + 1 < M then tapeSlot M wt (s + 1) else (0, 0)
      else if M < s then tapeSlot M wt (s - 1)
      else tapeSlot M wt 0 := by
  unfold sWireTapeLeft
  by_cases hlt : s < M
  · simp only [tapeSlot, hlt, ↓reduceIte, hwt.1]
    rw [getD_tail_append_zero hwt.1 hM hlt]
    split_ifs with hs1
    · simp [hs1]
    · rfl
  · by_cases hgt : M < s
    · have hneM : s ≠ M := by omega
      have hnot_lt : ¬(s < M) := hlt
      have hj : s - (M + 1) < M := by omega
      simp only [tapeSlot, hnot_lt, hneM, hgt, ↓reduceIte, hwt.2]
      rw [getD_cons_take_pred hwt.2 hj]
      by_cases hj0 : s - (M + 1) = 0
      · have hs1 : s - 1 = M := by omega
        simp [hj0, hs1]
      · have hs1_gt : ¬(s - 1 < M) ∧ s - 1 ≠ M := by omega
        have hsub : s - 1 - (M + 1) = s - (M + 1) - 1 := by omega
        simp [hj0, hs1_gt.1, hs1_gt.2, hsub]
    · have hsM : s = M := by omega
      have h0M : 0 < M := by omega
      rw [hsM]
      simp [tapeSlot, h0M, head_getD_eq_getD_zero hwt.1 hM]

private theorem tapeSlot_right {M : Nat} (hM : 1 ≤ M) {wt : sWireTape}
    (hwt : WellSizedTape M wt) {s : Nat} (hs : s < 2 * M + 1) :
    tapeSlot M (sWireTapeRight wt) s =
      if s < M then
        if s < 1 then tapeSlot M wt M else tapeSlot M wt (s - 1)
      else if s + 1 < 2 * M + 1 then tapeSlot M wt (s + 1)
      else (0, 0) := by
  unfold sWireTapeRight
  by_cases hlt : s < M
  · simp only [tapeSlot, hlt, ↓reduceIte, hwt.1]
    rw [getD_cons_take_pred hwt.1 hlt]
    by_cases hs0 : s = 0
    · subst hs0; simp
    · have hs0' : ¬(s < 1) := by omega
      have hs1_lt : s - 1 < M := by omega
      simp [hs0, hs0', hs1_lt]
  · by_cases hsM : s = M
    · rw [hsM]
      have h1 : M + 1 < 2 * M + 1 := by omega
      have hnot1 : ¬(M + 1 < M) ∧ M + 1 ≠ M := by omega
      simp [tapeSlot, h1, hnot1.1, hnot1.2, head_getD_eq_getD_zero hwt.2 hM]
    · have hj : s - (M + 1) < M := by omega
      simp only [tapeSlot, hlt, hsM, ↓reduceIte, hwt.2]
      rw [getD_tail_append_zero hwt.2 hM hj]
      by_cases hj1 : s - (M + 1) + 1 < M
      · have h1 : s + 1 < 2 * M + 1 := by omega
        have hnot1 : ¬(s + 1 < M) ∧ s + 1 ≠ M := by omega
        have hsub : s + 1 - (M + 1) = s - (M + 1) + 1 := by omega
        simp [hj1, h1, hnot1.1, hnot1.2, hsub]
      · have h1 : ¬(s + 1 < 2 * M + 1) := by omega
        simp [hj1, h1]

private def sTapeMuxIter (M c : Nat) (wt wf : sWireTape) (gs : List sGateT) (n : Nat) : List sGateT :=
  (List.range n).foldl (fun g s => (sEmitSymMux g c (tapeSlot M wt s) (tapeSlot M wf s)).1) gs

private theorem sTapeMuxIter_zero (M c : Nat) (wt wf : sWireTape) (gs : List sGateT) :
    sTapeMuxIter M c wt wf gs 0 = gs := rfl

private theorem sTapeMuxIter_succ (M c : Nat) (wt wf : sWireTape) (gs : List sGateT) (n : Nat) :
    sTapeMuxIter M c wt wf gs (n + 1) =
      (sEmitSymMux (sTapeMuxIter M c wt wf gs n) c (tapeSlot M wt n) (tapeSlot M wf n)).1 := by
  simp [sTapeMuxIter, List.range_succ, List.foldl_append]

private theorem sTapeMuxIter_len (M c : Nat) (wt wf : sWireTape) (gs : List sGateT) (n : Nat) :
    (sTapeMuxIter M c wt wf gs n).length = gs.length + 14 * n := by
  induction n with
  | zero => simp [sTapeMuxIter_zero]
  | succ n ih =>
      rw [sTapeMuxIter_succ, (sEmitSymMux_len _ _ _ _).1, ih]
      omega

private theorem sEmitSymListMux_spec (gs : List sGateT) (c : Nat) (ts fs : List sWireSym) :
    sEmitSymListMux gs c ts fs =
      ((List.range ts.length).foldl
        (fun g i => (sEmitSymMux g c (ts.getD i (0, 0)) (fs.getD i (0, 0))).1) gs,
       (List.range ts.length).map (fun i => contigSym gs.length i)) := by
  unfold sEmitSymListMux
  suffices ∀ n,
      sEmitList gs (List.range n) (fun g i => sEmitSymMux g c (ts.getD i (0, 0)) (fs.getD i (0, 0))) =
        ((List.range n).foldl
          (fun g i => (sEmitSymMux g c (ts.getD i (0, 0)) (fs.getD i (0, 0))).1) gs,
         (List.range n).map (fun i => contigSym gs.length i)) from this ts.length
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [List.range_succ, sEmitList_snoc, ih]
      dsimp only
      have hlen : ((List.range n).foldl
          (fun g i => (sEmitSymMux g c (ts.getD i (0, 0)) (fs.getD i (0, 0))).1) gs).length =
          gs.length + 14 * n := by
        clear ih
        induction n with
        | zero => simp
        | succ m ihm =>
            rw [List.range_succ, List.foldl_append]
            simp only [List.foldl_cons, List.foldl_nil]
            rw [(sEmitSymMux_len _ _ _ _).1, ihm]; omega
      have hsm := sEmitSymMux_len
        ((List.range n).foldl (fun g i => (sEmitSymMux g c (ts.getD i (0, 0)) (fs.getD i (0, 0))).1) gs)
        c (ts.getD n (0, 0)) (fs.getD n (0, 0))
      rw [hlen] at hsm
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.map_append,
        List.map_cons, List.map_nil]
      refine Prod.ext rfl ?_
      rw [hsm.2]; unfold contigSym; simp

private theorem sEmitTapeMux_eq_iter {M : Nat} (gs : List sGateT) (c : Nat) {wt wf : sWireTape}
    (hwt : WellSizedTape M wt) :
    sEmitTapeMux gs c wt wf =
      (sTapeMuxIter M c wt wf gs (2 * M + 1), contigTape M gs.length) := by
  dsimp only [sEmitTapeMux]
  rw [sEmitSymListMux_spec gs c wt.1 wf.1, hwt.1]
  set g1 := (List.range M).foldl
    (fun g i => (sEmitSymMux g c (wt.1.getD i (0, 0)) (wf.1.getD i (0, 0))).1) gs
  have hg1_eq : g1 = sTapeMuxIter M c wt wf gs M := by
    dsimp [g1]
    suffices ∀ k ≤ M,
        (List.range k).foldl
          (fun g i => (sEmitSymMux g c (wt.1.getD i (0, 0)) (wf.1.getD i (0, 0))).1) gs =
          sTapeMuxIter M c wt wf gs k from this M (Nat.le_refl _)
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
        have hkM : k < M := by omega
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          ih (by omega), sTapeMuxIter_succ]
        simp [tapeSlot, hkM]
  have hg1_len : g1.length = gs.length + 14 * M := by
    rw [hg1_eq, sTapeMuxIter_len]
  have h2 := sEmitSymMux_len g1 c wt.2.1 wf.2.1
  set g2 := (sEmitSymMux g1 c wt.2.1 wf.2.1).1
  have hg2_eq : g2 = sTapeMuxIter M c wt wf gs (M + 1) := by
    rw [sTapeMuxIter_succ, ← hg1_eq]; simp [tapeSlot, g2]
  have hg2_len : g2.length = gs.length + 14 * (M + 1) := by
    rw [hg2_eq, sTapeMuxIter_len]
  rw [sEmitSymListMux_spec g2 c wt.2.2 wf.2.2, hwt.2]
  set g3 := (List.range M).foldl
    (fun g j => (sEmitSymMux g c (wt.2.2.getD j (0, 0)) (wf.2.2.getD j (0, 0))).1) g2
  have hg3_eq : g3 = sTapeMuxIter M c wt wf gs (2 * M + 1) := by
    have h2M1 : 2 * M + 1 = (M + 1) + M := by omega
    rw [h2M1]
    suffices ∀ k,
        (List.range k).foldl
          (fun g j => (sEmitSymMux g c (wt.2.2.getD j (0, 0)) (wf.2.2.getD j (0, 0))).1) g2 =
          sTapeMuxIter M c wt wf gs ((M + 1) + k) from this M
    intro k
    induction k with
    | zero => simpa using hg2_eq
    | succ k ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
          ← Nat.add_assoc (M + 1) k 1, sTapeMuxIter_succ]
        have hnot1 : ¬((M + 1) + k < M) ∧ (M + 1) + k ≠ M := by omega
        have hsub : (M + 1) + k - (M + 1) = k := by omega
        simp [tapeSlot, hnot1.1, hnot1.2, hsub]
  refine Prod.ext hg3_eq ?_
  unfold contigTape
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · rw [h2.2, hg1_len]; rfl
  · refine List.map_congr_left fun j _ => ?_
    rw [hg2_len]; unfold contigSym; exact Prod.ext (by omega) (by omega)

private theorem sEmitTapeMux_len {M : Nat} (gs : List sGateT) (c : Nat) {wt wf : sWireTape}
    (hwt : WellSizedTape M wt) :
    (sEmitTapeMux gs c wt wf).1.length = gs.length + 14 * (2 * M + 1) ∧
    (sEmitTapeMux gs c wt wf).2 = contigTape M gs.length := by
  rw [sEmitTapeMux_eq_iter gs c hwt]
  exact ⟨sTapeMuxIter_len M c wt wf gs (2 * M + 1), rfl⟩

attribute [irreducible] sEmitSymListMux sEmitTapeMux

private theorem sEmitApplyTapeOps_spec {M : Nat} (hM : 1 ≤ M) (gs : List sGateT) {wt : sWireTape}
    (hwt : WellSizedTape M wt) (fL fR fWN fWF fWT : Nat) :
    (sEmitApplyTapeOps gs wt fL fR fWN fWF fWT).1.length =
      gs.length + 5 * (14 * (2 * M + 1)) ∧
    (sEmitApplyTapeOps gs wt fL fR fWN fWF fWT).2 =
      contigTape M (gs.length + 4 * (14 * (2 * M + 1))) := by
  unfold sEmitApplyTapeOps
  dsimp only
  have h1 := (sEmitTapeMux_len gs fWT (wf := wt) (wellSizedTape_write (1, 1) hwt)).1
  set r1 := sEmitTapeMux gs fWT (sWireTapeWrite (1, 1) wt) wt
  have h2 := (sEmitTapeMux_len r1.1 fWF (wf := r1.2) (wellSizedTape_write (1, 0) hwt)).1
  set r2 := sEmitTapeMux r1.1 fWF (sWireTapeWrite (1, 0) wt) r1.2
  have h3 := (sEmitTapeMux_len r2.1 fWN (wf := r2.2) (wellSizedTape_write (0, 0) hwt)).1
  set r3 := sEmitTapeMux r2.1 fWN (sWireTapeWrite (0, 0) wt) r2.2
  have h4 := (sEmitTapeMux_len r3.1 fR (wf := r3.2) (wellSizedTape_right hM hwt)).1
  set r4 := sEmitTapeMux r3.1 fR (sWireTapeRight wt) r3.2
  have h5 := sEmitTapeMux_len r4.1 fL (wf := r4.2) (wellSizedTape_left hM hwt)
  refine ⟨by omega, ?_⟩
  rw [h5.2]; congr 1; omega

private theorem sEmitList_range_fixed (gs : List sGateT) (N stride off : Nat)
    (step : List sGateT → Nat → List sGateT × Nat)
    (hstep : ∀ g i, i < N → (step g i).1.length = g.length + stride ∧ (step g i).2 = g.length + off) :
    sEmitList gs (List.range N) step =
      ((List.range N).foldl (fun g i => (step g i).1) gs,
       (List.range N).map (fun i => gs.length + stride * i + off)) ∧
    ((List.range N).foldl (fun g i => (step g i).1) gs).length = gs.length + stride * N := by
  suffices ∀ k ≤ N,
      sEmitList gs (List.range k) step =
        ((List.range k).foldl (fun g i => (step g i).1) gs,
         (List.range k).map (fun i => gs.length + stride * i + off)) ∧
      ((List.range k).foldl (fun g i => (step g i).1) gs).length = gs.length + stride * k from
    this N (Nat.le_refl _)
  intro k hk
  induction k with
  | zero => simp [sEmitList]
  | succ k ih =>
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      have hst := hstep ((List.range k).foldl (fun g i => (step g i).1) gs) k (by omega)
      rw [List.range_succ, sEmitList_snoc, ih1]
      dsimp only
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.map_append, List.map_cons, List.map_nil]
      refine ⟨Prod.ext rfl ?_, by rw [Nat.mul_succ]; omega⟩
      rw [hst.2, ih2]

private theorem sEmitAll_map_range (gs : List sGateT) (N : Nat) (f : Nat → Nat) :
    (sEmitAll gs ((List.range N).map f)).1 =
      (List.range N).foldl
        (fun g i => (sEmitAnd g (if i = 0 then 1 else gs.length + i - 1) (f i)).1) gs ∧
    (sEmitAll gs ((List.range N).map f)).2 =
      (if N = 0 then 1 else gs.length + N - 1) ∧
    (sEmitAll gs ((List.range N).map f)).1.length = gs.length + N := by
  induction N with
  | zero => simp [sEmitAll]
  | succ n ih =>
      obtain ⟨ih1, ih2, ih3⟩ := ih
      rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, sEmitAll_snoc]
      dsimp only
      rw [ih1, ih2]
      have hlen_fn : ((List.range n).foldl
          (fun g i => (sEmitAnd g (if i = 0 then 1 else gs.length + i - 1) (f i)).1) gs).length =
          gs.length + n := by rw [← ih1, ih3]
      have hand_spec : ∀ g u v, (sEmitAnd g u v).1.length = g.length + 1 ∧ (sEmitAnd g u v).2 = g.length :=
        fun _ _ _ => ⟨by simp [sEmitAnd], rfl⟩
      obtain ⟨hand_len, hand_2⟩ := hand_spec
        ((List.range n).foldl (fun g i => (sEmitAnd g (if i = 0 then 1 else gs.length + i - 1) (f i)).1) gs)
        (if n = 0 then 1 else gs.length + n - 1) (f n)
      rw [hlen_fn] at hand_len hand_2
      refine ⟨?_, ?_, by omega⟩
      · simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
      · rw [hand_2]; simp only [Nat.succ_ne_zero, ↓reduceIte]; omega

private theorem sEmitAny_map_range (gs : List sGateT) (N : Nat) (f : Nat → Nat) :
    (sEmitAny gs ((List.range N).map f)).1 =
      (List.range N).foldl
        (fun g i => (sEmitOr g (if i = 0 then 0 else gs.length + 4 * i - 1) (f i)).1) gs ∧
    (sEmitAny gs ((List.range N).map f)).2 =
      (if N = 0 then 0 else gs.length + 4 * N - 1) ∧
    (sEmitAny gs ((List.range N).map f)).1.length = gs.length + 4 * N := by
  induction N with
  | zero => simp [sEmitAny]
  | succ n ih =>
      obtain ⟨ih1, ih2, ih3⟩ := ih
      rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, sEmitAny_snoc]
      dsimp only
      rw [ih1, ih2]
      have hor := sEmitOr_len
        ((List.range n).foldl (fun g i => (sEmitOr g (if i = 0 then 0 else gs.length + 4 * i - 1) (f i)).1) gs)
        (if n = 0 then 0 else gs.length + 4 * n - 1) (f n)
      have hlen_fn : ((List.range n).foldl
          (fun g i => (sEmitOr g (if i = 0 then 0 else gs.length + 4 * i - 1) (f i)).1) gs).length =
          gs.length + 4 * n := by rw [← ih1, ih3]
      refine ⟨?_, ?_, by omega⟩
      · simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
      · simp only [Nat.succ_ne_zero, ↓reduceIte]; omega

private theorem sEmitSymCodeMatches_spec (gs : List sGateT) (ws : sWireSym) :
    (sEmitSymCodeMatches gs ws).1.length = gs.length + 4 ∧
    (sEmitSymCodeMatches gs ws).2 = [gs.length, gs.length + 2, gs.length + 3] := by
  simp [sEmitSymCodeMatches, sEmitNot, sEmitAnd]

private theorem sEmitCellGrid_spec (Q : Nat) (gs : List sGateT) (stateHot wCodes qCodes : List Nat) :
    (sEmitCellGrid Q gs stateHot wCodes qCodes).1.length = gs.length + 2 * ((Q + 1) * 9) ∧
    (sEmitCellGrid Q gs stateHot wCodes qCodes).2 =
      (List.range ((Q + 1) * 9)).map (fun idx => gs.length + 2 * idx + 1) := by
  unfold sEmitCellGrid
  have h := sEmitList_range_fixed gs ((Q + 1) * 9) 2 1
    (fun g idx =>
      let r1 := sEmitAnd g (stateHot.getD (idx / 9) 0) (wCodes.getD ((idx % 9) / 3) 0)
      sEmitAnd r1.1 r1.2 (qCodes.getD (idx % 3) 0))
    (fun g idx _ => by simp [sEmitAnd])
  rw [h.1]; exact ⟨h.2, rfl⟩

private def accGates (Q : Nat) : Nat := 10 + 13 * ((Q + 1) * 9)

private theorem sEmitAcceptFromTable_len (Q : Nat) (accTable : List Bool) (gs : List sGateT)
    (stateHot : List Nat) (wH qH : sWireSym) :
    (sEmitAcceptFromTable Q accTable gs stateHot wH qH).1.length = gs.length + accGates Q ∧
    (sEmitAcceptFromTable Q accTable gs stateHot wH qH).2 = gs.length + accGates Q - 1 := by
  dsimp only [sEmitAcceptFromTable]
  have h1 := (sEmitSymCodeMatches_spec gs wH).1
  set r1 := sEmitSymCodeMatches gs wH
  have h2 := (sEmitSymCodeMatches_spec r1.1 qH).1
  set r2 := sEmitSymCodeMatches r1.1 qH
  have h3 := sEmitCellGrid_spec Q r2.1 stateHot r1.2 r2.2
  set r3 := sEmitCellGrid Q r2.1 stateHot r1.2 r2.2
  have h4 := sEmitList_range_fixed r3.1 ((Q + 1) * 9) 7 6
    (fun g idx => sEmitMux g (if accTable.getD idx false then 1 else 0) (r3.2.getD idx 0) 0)
    (fun g idx _ => sEmitMux_len g _ _ _)
  set r4 := sEmitList r3.1 (List.range ((Q + 1) * 9))
    (fun g idx => sEmitMux g (if accTable.getD idx false then 1 else 0) (r3.2.getD idx 0) 0)
  have hr4_1 : r4.1.length = r3.1.length + 7 * ((Q + 1) * 9) := by rw [h4.1]; exact h4.2
  have hr4_2 : r4.2.length = (Q + 1) * 9 := by rw [h4.1]; simp
  have h5 := sEmitAny_len r4.1 r4.2
  have hnc : (Q + 1) * 9 ≠ 0 := by omega
  simp only [hr4_2, hnc, ↓reduceIte] at h5
  set r5 := sEmitAny r4.1 r4.2
  unfold accGates
  simp only [sEmitAnd, List.length_append, List.length_singleton]
  exact ⟨by omega, by omega⟩

private def oracleMuxPrefix : Nat → Nat
  | 0 => 0
  | m + 1 => oracleMuxPrefix m + (m + 4)

private def oracleMuxGates (T : Nat) : Nat := oracleMuxPrefix T + 4 * T

private theorem oracleMuxPrefix_le (T : Nat) : oracleMuxPrefix T ≤ (T + 4) * T := by
  induction T with
  | zero => simp [oracleMuxPrefix]
  | succ m ih =>
      simp only [oracleMuxPrefix]
      calc oracleMuxPrefix m + (m + 4)
          ≤ (m + 4) * m + (m + 4) := Nat.add_le_add_right ih _
        _ = (m + 4) * (m + 1) := (Nat.mul_succ _ _).symm
        _ ≤ (m + 1 + 4) * (m + 1) := Nat.mul_le_mul_right _ (by omega)

private theorem sEmitOracleMux_spec (T : Nat) (gs : List sGateT) (qTape : sWireTape) :
    let qSeq := (qTape.2.1 :: qTape.2.2).take T
    let step := fun g m =>
      let s1 := sEmitAll g ((List.range m).map fun j => (qSeq.getD j (0, 0)).1)
      let s2 := sEmitNot s1.1 (qSeq.getD m (0, 0)).1
      let s3 := sEmitAnd s2.1 s1.2 s2.2
      let s4 := sEmitOracle s3.1 ((List.range m).map fun j => (qSeq.getD j (0, 0)).2)
      sEmitAnd s4.1 s3.2 s4.2
    sEmitList gs (List.range T) step =
      ((List.range T).foldl (fun g m => (step g m).1) gs,
       (List.range T).map (fun m => gs.length + oracleMuxPrefix m + m + 3)) ∧
    (sEmitOracleMux T gs qTape).1.length = gs.length + oracleMuxGates T ∧
    (sEmitOracleMux T gs qTape).2 = (if T = 0 then 0 else gs.length + oracleMuxGates T - 1) := by
  intro qSeq step
  have hstep_len : ∀ g m, (step g m).1.length = g.length + (m + 4) ∧ (step g m).2 = g.length + m + 3 := by
    intro g m
    dsimp only [step]
    have hs1 := (sEmitAll_len g ((List.range m).map fun j => (qSeq.getD j (0, 0)).1)).1
    simp only [List.length_map, List.length_range] at hs1
    simp only [sEmitNot, sEmitAnd, sEmitOracle, List.length_append, List.length_singleton]
    exact ⟨by omega, by omega⟩
  have hr1 : ∀ k,
      sEmitList gs (List.range k) step =
        ((List.range k).foldl (fun g m => (step g m).1) gs,
         (List.range k).map (fun m => gs.length + oracleMuxPrefix m + m + 3)) ∧
      ((List.range k).foldl (fun g m => (step g m).1) gs).length = gs.length + oracleMuxPrefix k := by
    intro k
    induction k with
    | zero => simp [sEmitList, oracleMuxPrefix]
    | succ k ih =>
        obtain ⟨ih1, ih2⟩ := ih
        have hst := hstep_len ((List.range k).foldl (fun g m => (step g m).1) gs) k
        rw [List.range_succ, sEmitList_snoc, ih1]
        dsimp only
        simp only [List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.map_append, List.map_cons, List.map_nil, oracleMuxPrefix]
        refine ⟨Prod.ext rfl ?_, by omega⟩
        rw [hst.2, ih2]
  obtain ⟨hr1_eq, hr1_len⟩ := hr1 T
  refine ⟨hr1_eq, ?_, ?_⟩
  · dsimp only [sEmitOracleMux]
    change (sEmitAny (sEmitList gs (List.range T) step).1 (sEmitList gs (List.range T) step).2).1.length = _
    rw [hr1_eq]; dsimp only
    have hany := sEmitAny_len ((List.range T).foldl (fun g m => (step g m).1) gs)
      ((List.range T).map (fun m => gs.length + oracleMuxPrefix m + m + 3))
    simp only [List.length_map, List.length_range, hr1_len] at hany
    unfold oracleMuxGates; omega
  · dsimp only [sEmitOracleMux]
    change (sEmitAny (sEmitList gs (List.range T) step).1 (sEmitList gs (List.range T) step).2).2 = _
    rw [hr1_eq]; dsimp only
    have hany := sEmitAny_len ((List.range T).foldl (fun g m => (step g m).1) gs)
      ((List.range T).map (fun m => gs.length + oracleMuxPrefix m + m + 3))
    simp only [List.length_map, List.length_range, hr1_len] at hany
    unfold oracleMuxGates; rw [hany.2]; split_ifs <;> omega

private def shOff (Q T : Nat) : Nat := 9 + 2 * ((Q + 1) * 9) + oracleMuxGates T
private def wtOff (Q T : Nat) : Nat := shOff Q T + (Q + 11) * (5 * ((Q + 1) * 9))
private def tabStepGates (Q T M : Nat) : Nat := wtOff Q T + 10 * (14 * (2 * M + 1))
private def iterStepGates (Q T M : Nat) : Nat := accGates Q + tabStepGates Q T M

private theorem sEmitTableauStepFromTables_spec (Q : Nat) (leadsTable : List (List Nat))
    (opTable : List (List Bool)) (T : Nat) {M : Nat} (hM : 1 ≤ M)
    (gs : List sGateT) {wst : sWireState}
    (hw1 : WellSizedTape M wst.2.1) (hw2 : WellSizedTape M wst.2.2) :
    let nCells := (Q + 1) * 9
    let S := 14 * (2 * M + 1)
    let r := sEmitTableauStepFromTables Q leadsTable opTable T gs wst
    r.1.length = gs.length + tabStepGates Q T M ∧
    r.2.1 = (List.range (Q + 1)).map
      (fun target => gs.length + shOff Q T + target * (5 * nCells) + (5 * nCells - 1)) ∧
    r.2.2.1 = contigTape M (gs.length + wtOff Q T + 4 * S) ∧
    r.2.2.2 = contigTape M (gs.length + wtOff Q T + 9 * S) := by
  intro nCells S
  dsimp only [sEmitTableauStepFromTables]
  have h1 := (sEmitSymCodeMatches_spec gs wst.2.1.2.1).1
  set r1 := sEmitSymCodeMatches gs wst.2.1.2.1
  have h2 := (sEmitSymCodeMatches_spec r1.1 wst.2.2.2.1).1
  set r2 := sEmitSymCodeMatches r1.1 wst.2.2.2.1
  have h3 := (sEmitCellGrid_spec Q r2.1 wst.1 r1.2 r2.2).1
  set r3 := sEmitCellGrid Q r2.1 wst.1 r1.2 r2.2
  have h4 := (sEmitOracleMux_spec T r3.1 wst.2.2).2.1
  set r4 := sEmitOracleMux T r3.1 wst.2.2
  set r5 := sEmitNot r4.1 r4.2
  have hr5_len : r5.1.length = gs.length + shOff Q T := by
    unfold shOff; simp only [r5, sEmitNot, List.length_append, List.length_singleton]; omega
  have hnc_ne : nCells ≠ 0 := by dsimp [nCells]; omega
  let step6 := fun (g : List sGateT) (target : Nat) =>
    let rowModes := leadsTable.getD target []
    let rt := sEmitList g (List.range nCells) fun gC idx =>
      let cellW := r3.2.getD idx 0
      let mode := rowModes.getD idx 0
      if mode = 1 then sEmitAnd gC cellW 1
      else if mode = 2 then sEmitAnd gC cellW r5.2
      else if mode = 3 then sEmitAnd gC cellW r4.2
      else sEmitAnd gC 0 0
    sEmitAny rt.1 rt.2
  have hr6 := sEmitList_range_fixed r5.1 (Q + 1) (5 * nCells) (5 * nCells - 1) step6
    (fun g target _ => by
      let inner := fun (gC : List sGateT) (idx : Nat) =>
        let cellW := r3.2.getD idx 0
        let mode := (leadsTable.getD target []).getD idx 0
        if mode = 1 then sEmitAnd gC cellW 1
        else if mode = 2 then sEmitAnd gC cellW r5.2
        else if mode = 3 then sEmitAnd gC cellW r4.2
        else sEmitAnd gC 0 0
      have hrt := sEmitList_range_fixed g nCells 1 0 inner
        (fun gC idx _ => by dsimp only [inner]; split_ifs <;> simp [sEmitAnd])
      have hany := sEmitAny_len (sEmitList g (List.range nCells) inner).1 (sEmitList g (List.range nCells) inner).2
      change (sEmitAny (sEmitList g (List.range nCells) inner).1 (sEmitList g (List.range nCells) inner).2).1.length = _ ∧
        (sEmitAny (sEmitList g (List.range nCells) inner).1 (sEmitList g (List.range nCells) inner).2).2 = _
      exact ⟨hany.1.trans (by rw [hrt.1, hrt.2]; simp; omega),
             hany.2.trans (by rw [hrt.1, hrt.2]; simp [hnc_ne]; omega)⟩)
  set r6 := sEmitList r5.1 (List.range (Q + 1)) step6
  have hr6_len : r6.1.length = r5.1.length + (5 * nCells) * (Q + 1) := by
    rw [hr6.1]; exact hr6.2
  have hr6_2 : r6.2 = (List.range (Q + 1)).map
      (fun target => gs.length + shOff Q T + target * (5 * nCells) + (5 * nCells - 1)) := by
    rw [hr6.1]; dsimp only
    refine List.map_congr_left fun target _ => ?_
    rw [hr5_len, Nat.mul_comm (5 * nCells) target]
  let step7 := fun (g : List sGateT) (opIdx : Nat) =>
    let rowOps := opTable.getD opIdx []
    let rt := sEmitList g (List.range nCells) fun gC idx =>
      if rowOps.getD idx false then sEmitAnd gC (r3.2.getD idx 0) 1 else sEmitAnd gC 0 0
    sEmitAny rt.1 rt.2
  have hr7 := sEmitList_range_fixed r6.1 10 (5 * nCells) (5 * nCells - 1) step7
    (fun g opIdx _ => by
      let inner := fun (gC : List sGateT) (idx : Nat) =>
        if (opTable.getD opIdx []).getD idx false then sEmitAnd gC (r3.2.getD idx 0) 1 else sEmitAnd gC 0 0
      have hrt := sEmitList_range_fixed g nCells 1 0 inner
        (fun gC idx _ => by dsimp only [inner]; split_ifs <;> simp [sEmitAnd])
      have hany := sEmitAny_len (sEmitList g (List.range nCells) inner).1 (sEmitList g (List.range nCells) inner).2
      change (sEmitAny (sEmitList g (List.range nCells) inner).1 (sEmitList g (List.range nCells) inner).2).1.length = _ ∧
        (sEmitAny (sEmitList g (List.range nCells) inner).1 (sEmitList g (List.range nCells) inner).2).2 = _
      exact ⟨hany.1.trans (by rw [hrt.1, hrt.2]; simp; omega),
             hany.2.trans (by rw [hrt.1, hrt.2]; simp [hnc_ne]; omega)⟩)
  set r7 := sEmitList r6.1 (List.range 10) step7
  have hr7_len : r7.1.length = gs.length + wtOff Q T := by
    have h7l : r7.1.length = r6.1.length + (5 * nCells) * 10 := by rw [hr7.1]; exact hr7.2
    unfold wtOff; dsimp [nCells] at h7l hr6_len; rw [h7l, hr6_len, hr5_len]
    have : (5 * ((Q + 1) * 9)) * (Q + 1) + (5 * ((Q + 1) * 9)) * 10 =
        (Q + 11) * (5 * ((Q + 1) * 9)) := by
      rw [Nat.mul_comm _ (Q + 1), Nat.mul_comm _ 10, ← Nat.add_mul]
    omega
  have hr8 := sEmitApplyTapeOps_spec hM r7.1 hw1
    (r7.2.getD 0 0) (r7.2.getD 1 0) (r7.2.getD 2 0) (r7.2.getD 3 0) (r7.2.getD 4 0)
  set r8 := sEmitApplyTapeOps r7.1 wst.2.1
    (r7.2.getD 0 0) (r7.2.getD 1 0) (r7.2.getD 2 0) (r7.2.getD 3 0) (r7.2.getD 4 0)
  have hr9 := sEmitApplyTapeOps_spec hM r8.1 hw2
    (r7.2.getD 5 0) (r7.2.getD 6 0) (r7.2.getD 7 0) (r7.2.getD 8 0) (r7.2.getD 9 0)
  refine ⟨?_, hr6_2, ?_, ?_⟩
  · unfold tabStepGates; omega
  · rw [hr8.2, hr7_len]
  · rw [hr9.2, hr8.1, hr7_len]; congr 1; dsimp [S]; omega

/-! ### Section 3C: `RepParams`, `RepWst`, Initial `wTape₀` Equations, and Slot/State Loaders -/

private theorem sIfLt_true {U a b : Nat} {x : Word} {Bt : OBlock 1} (Bf : OBlock 1)
    {u u' : List Nat} {out out' : Word} {c peak : Nat}
    (hlen : u.length = U) (ha : a < U) (hb : b < U) (hs : u.sum ≤ peak)
    (hlt : u.getD a 0 < u.getD b 0)
    (ht : SRuns U x Bt u out c peak u' out') :
    SRuns U x (sIfLt U a b Bt Bf) u out (1 + c) peak u' out' :=
  sIfLt_runs hlen ha hb hs (by simp only [hlt, ↓reduceIte]; exact ht)

private theorem sIfLt_false {U a b : Nat} {x : Word} (Bt : OBlock 1) {Bf : OBlock 1}
    {u u' : List Nat} {out out' : Word} {c peak : Nat}
    (hlen : u.length = U) (ha : a < U) (hb : b < U) (hs : u.sum ≤ peak)
    (hnlt : ¬(u.getD a 0 < u.getD b 0))
    (hf : SRuns U x Bf u out c peak u' out') :
    SRuns U x (sIfLt U a b Bt Bf) u out (1 + c) peak u' out' :=
  sIfLt_runs hlen ha hb hs (by simp only [hnlt, ↓reduceIte]; exact hf)

private theorem sIfLt32_true {a b : Nat} {x : Word} {Bt : OBlock 1} (Bf : OBlock 1)
    {u u' : List Nat} {out out' : Word} {c peak : Nat}
    (hlen : u.length = 32) (hab : (Nat.ble (a + 1) 32 && Nat.ble (b + 1) 32) = true)
    (hs : u.sum ≤ peak) (hlt : u.getD a 0 < u.getD b 0)
    (ht : SRuns 32 x Bt u out c peak u' out') :
    SRuns 32 x (sIfLt 32 a b Bt Bf) u out (1 + c) peak u' out' := by
  simp only [Bool.and_eq_true] at hab
  exact sIfLt_true Bf hlen (nat_lt_of_ble hab.1) (nat_lt_of_ble hab.2) hs hlt ht

private theorem sIfLt32_false {a b : Nat} {x : Word} (Bt : OBlock 1) {Bf : OBlock 1}
    {u u' : List Nat} {out out' : Word} {c peak : Nat}
    (hlen : u.length = 32) (hab : (Nat.ble (a + 1) 32 && Nat.ble (b + 1) 32) = true)
    (hs : u.sum ≤ peak) (hnlt : ¬(u.getD a 0 < u.getD b 0))
    (hf : SRuns 32 x Bf u out c peak u' out') :
    SRuns 32 x (sIfLt 32 a b Bt Bf) u out (1 + c) peak u' out' := by
  simp only [Bool.and_eq_true] at hab
  exact sIfLt_false Bt hlen (nat_lt_of_ble hab.1) (nat_lt_of_ble hab.2) hs hnlt hf

private def symBit (sndBit : Bool) (ws : sWireSym) : Nat :=
  if sndBit then ws.2 else ws.1

private def sInitSyms (x : Word) (W T : Nat) : List sWireSym :=
  let pre := OracleCircuit.unary x.length ++ x
  (pre.map fun b => (1, if b then 1 else 0)) ++
    ((List.range W).map fun i => (2 + W + i, 2 + i)) ++
    List.replicate (T + 2) (0, 0)

private def sWTape0 (x : Word) (W T : Nat) : sWireTape :=
  let M := (2 * x.length + 1) + W + T + 1
  let syms := sInitSyms x W T
  (List.replicate M (0, 0), (syms.head?.getD (0, 0), syms.tail))

private def sQTape0 (M : Nat) : sWireTape :=
  (List.replicate M (0, 0), ((0, 0), List.replicate M (0, 0)))

private def sWst0 (Q : Nat) (x : Word) (W T : Nat) : sWireState :=
  let M := (2 * x.length + 1) + W + T + 1
  (1 :: List.replicate Q 0, (sWTape0 x W T, sQTape0 M))

private theorem pre_length_eq (x : Word) :
    (OracleCircuit.unary x.length ++ x).length = 2 * x.length + 1 := by
  simp [OracleCircuit.unary]; omega

private theorem sInitSyms_length (x : Word) (W T : Nat) :
    (sInitSyms x W T).length = ((2 * x.length + 1) + W + T + 1) + 1 := by
  simp [sInitSyms, OracleCircuit.unary]; omega

private theorem wellSizedTape_sWTape0 (x : Word) (W T : Nat) :
    WellSizedTape ((2 * x.length + 1) + W + T + 1) (sWTape0 x W T) := by
  refine ⟨by simp [sWTape0], ?_⟩
  dsimp [sWTape0]
  have hlen := sInitSyms_length x W T
  simp [hlen]

private theorem wellSizedTape_sQTape0 (M : Nat) : WellSizedTape M (sQTape0 M) := by
  simp [WellSizedTape, sQTape0]

private theorem tapeSlot_sQTape0 {M s : Nat} : tapeSlot M (sQTape0 M) s = (0, 0) := by
  unfold tapeSlot sQTape0; dsimp only
  simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split_ifs <;> rfl

private theorem sInitSyms_getD (x : Word) (W T idx : Nat) :
    (sInitSyms x W T).getD idx (0, 0) =
      if idx < x.length then (1, 1)
      else if idx < x.length + 1 then (1, 0)
      else if idx < 2 * x.length + 1 then
        (1, if OracleCircuit.lookup x (idx - (x.length + 1)) then 1 else 0)
      else if idx < (2 * x.length + 1) + W then
        (2 + W + (idx - (2 * x.length + 1)), 2 + (idx - (2 * x.length + 1)))
      else (0, 0) := by
  unfold sInitSyms
  dsimp only
  set pre := OracleCircuit.unary x.length ++ x
  have hpre_len : pre.length = 2 * x.length + 1 := pre_length_eq x
  set l1 := pre.map (fun b => (1, if b then 1 else 0))
  set l2 := (List.range W).map (fun i => (2 + W + i, 2 + i))
  set l3 := List.replicate (T + 2) ((0 : Nat), (0 : Nat))
  have hl1_len : l1.length = 2 * x.length + 1 := by simp [l1, hpre_len]
  have hl2_len : l2.length = W := by simp [l2]
  by_cases h1 : idx < 2 * x.length + 1
  · have hidx_l1 : idx < (l1 ++ l2).length := by simp [hl1_len]; omega
    have hidx_l1' : idx < l1.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hidx_l1,
      List.getElem?_append_left hidx_l1']
    simp only [l1, List.getElem?_map]
    by_cases ha : idx < x.length
    · have hp : pre[idx]? = some true := by
        dsimp [pre, OracleCircuit.unary]
        rw [List.getElem?_append_left (by simp; omega),
          List.getElem?_append_left (by simp [ha]), List.getElem?_replicate]
        simp [ha]
      simp [ha, hp]
    · by_cases hb : idx < x.length + 1
      · have heq : idx = x.length := by omega
        subst heq
        have hp : pre[x.length]? = some false := by
          dsimp [pre, OracleCircuit.unary]
          rw [List.getElem?_append_left (by simp),
            List.getElem?_append_right (by simp)]
          simp
        simp [hp]
      · have hp : pre[idx]? = some (OracleCircuit.lookup x (idx - (x.length + 1))) := by
          dsimp [pre, OracleCircuit.unary]
          have hkx : idx - (x.length + 1) < x.length := by omega
          rw [List.getElem?_append_right (by simp; omega)]
          simp only [List.length_append, List.length_replicate, List.length_singleton]
          unfold OracleCircuit.lookup
          rw [List.getElem?_eq_getElem hkx]; rfl
        simp [ha, hb, h1, hp]
  · by_cases h2 : idx < (2 * x.length + 1) + W
    · have ha : ¬(idx < x.length) := by omega
      have hb : ¬(idx < x.length + 1) := by omega
      have hidx_l12 : idx < (l1 ++ l2).length := by simp [hl1_len, hl2_len]; omega
      have hge_l1 : l1.length ≤ idx := by omega
      have hiW : idx - (2 * x.length + 1) < W := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hidx_l12,
        List.getElem?_append_right hge_l1]
      simp [ha, hb, h1, h2, hl1_len, l2, List.getElem?_range hiW]
    · have ha : ¬(idx < x.length) := by omega
      have hb : ¬(idx < x.length + 1) := by omega
      have hge_l12 : (l1 ++ l2).length ≤ idx := by simp [hl1_len, hl2_len]; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge_l12]
      simp only [ha, hb, h1, h2, ↓reduceIte, l3, List.getElem?_replicate]
      split_ifs <;> rfl

private theorem tapeSlot_sWTape0 (x : Word) (W T s : Nat) :
    let M := (2 * x.length + 1) + W + T + 1
    tapeSlot M (sWTape0 x W T) s =
      if s < M then (0, 0) else (sInitSyms x W T).getD (s - M) (0, 0) := by
  intro M
  unfold tapeSlot sWTape0
  dsimp only
  have hlen := sInitSyms_length x W T
  by_cases hlt : s < M
  · simp only [hlt, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split_ifs <;> rfl
  · simp only [hlt, ↓reduceIte]
    rcases hsyms : sInitSyms x W T with _ | ⟨a, as⟩
    · rw [hsyms] at hlen; simp at hlen
    · by_cases hsM : s = M
      · rw [hsM, Nat.sub_self]; simp
      · have hpos : s - M = (s - (M + 1)) + 1 := by omega
        simp [hsM, hpos]

private structure RepParams (x : Word) (W T : Nat) (u : List Nat) : Prop where
  r0 : u.getD 0 0 = x.length
  r2 : u.getD 2 0 = W
  r3 : u.getD 3 0 = 2 * x.length + 1
  r4 : u.getD 4 0 = T
  r5 : u.getD 5 0 = (2 * x.length + 1) + W + T + 1
  r6 : u.getD 6 0 = 2 * W
  r7 : u.getD 7 0 = 2 * ((2 * x.length + 1) + W + T + 1) + 1
  r8 : u.getD 8 0 = x.length + 1
  r9 : u.getD 9 0 = (2 * x.length + 1) + W
  r10 : u.getD 10 0 = 1

private theorem rep_ne {j k : Nat} (hj : j = 1 ∨ 11 ≤ j) (h1 : k ≠ 1) (h11 : k < 11) : k ≠ j := by
  omega

private theorem RepParams.set_ne {x : Word} {W T : Nat} {u : List Nat}
    (h : RepParams x W T u) {j : Nat} (hj : j = 1 ∨ 11 ≤ j) (v : Nat) :
    RepParams x W T (u.set j v) where
  r0 := (getD_set_ne (rep_ne hj (nat_ne_of_beq rfl) (nat_lt_of_ble rfl)) v).trans h.r0
  r2 := (getD_set_ne (rep_ne hj (nat_ne_of_beq rfl) (nat_lt_of_ble rfl)) v).trans h.r2
  r3 := (getD_set_ne (rep_ne hj (nat_ne_of_beq rfl) (nat_lt_of_ble rfl)) v).trans h.r3
  r4 := (getD_set_ne (rep_ne hj (nat_ne_of_beq rfl) (nat_lt_of_ble rfl)) v).trans h.r4
  r5 := (getD_set_ne (rep_ne hj (nat_ne_of_beq rfl) (nat_lt_of_ble rfl)) v).trans h.r5
  r6 := (getD_set_ne (rep_ne hj (nat_ne_of_beq rfl) (nat_lt_of_ble rfl)) v).trans h.r6
  r7 := (getD_set_ne (rep_ne hj (nat_ne_of_beq rfl) (nat_lt_of_ble rfl)) v).trans h.r7
  r8 := (getD_set_ne (rep_ne hj (nat_ne_of_beq rfl) (nat_lt_of_ble rfl)) v).trans h.r8
  r9 := (getD_set_ne (rep_ne hj (nat_ne_of_beq rfl) (nat_lt_of_ble rfl)) v).trans h.r9
  r10 := (getD_set_ne (rep_ne hj (nat_ne_of_beq rfl) (nat_lt_of_ble rfl)) v).trans h.r10

private theorem RepParams.set_ne_b {x : Word} {W T : Nat} {u : List Nat}
    (h : RepParams x W T u) {j : Nat} (hj : (Nat.beq j 1 || Nat.ble 11 j) = true) (v : Nat) :
    RepParams x W T (u.set j v) :=
  h.set_ne (by
    cases h1 : Nat.beq j 1
    · simp [h1] at hj; exact Or.inr hj
    · exact Or.inl (Nat.eq_of_beq_eq_true h1)) v

private structure RepWst (B Q : Nat) (x : Word) (W T : Nat) (wst : sWireState) (u : List Nat) : Prop where
  sh_len : wst.1.length = Q + 1
  wt_sz : WellSizedTape ((2 * x.length + 1) + W + T + 1) wst.2.1
  qt_sz : WellSizedTape ((2 * x.length + 1) + W + T + 1) wst.2.2
  bnd_basic : 2 + 2 * W ≤ B ∧ 2 * ((2 * x.length + 1) + W + T + 1) + 2 ≤ B
  mode :
    (u.getD 14 0 = 0 ∧ wst = sWst0 Q x W T) ∨
    (u.getD 14 0 = 1 ∧
      wst.1 = (List.range (Q + 1)).map
        (fun q => u.getD 15 0 + q * (5 * ((Q + 1) * 9)) + (5 * ((Q + 1) * 9) - 1)) ∧
      wst.2.1 = contigTape ((2 * x.length + 1) + W + T + 1) (u.getD 16 0) ∧
      wst.2.2 = contigTape ((2 * x.length + 1) + W + T + 1) (u.getD 17 0) ∧
      u.getD 15 0 + (Q + 1) * (5 * ((Q + 1) * 9)) ≤ B ∧
      u.getD 16 0 + 14 * (2 * ((2 * x.length + 1) + W + T + 1) + 1) ≤ B ∧
      u.getD 17 0 + 14 * (2 * ((2 * x.length + 1) + W + T + 1) + 1) ≤ B)

private theorem RepWst.set_ne {B Q : Nat} {x : Word} {W T : Nat} {wst : sWireState} {u : List Nat}
    (h : RepWst B Q x W T wst u) {j : Nat} (hj : j < 14 ∨ 18 ≤ j) (v : Nat) :
    RepWst B Q x W T wst (u.set j v) := by
  refine ⟨h.sh_len, h.wt_sz, h.qt_sz, h.bnd_basic, ?_⟩
  have h14 : (u.set j v).getD 14 0 = u.getD 14 0 := getD_set_ne (by omega) v
  have h15 : (u.set j v).getD 15 0 = u.getD 15 0 := getD_set_ne (by omega) v
  have h16 : (u.set j v).getD 16 0 = u.getD 16 0 := getD_set_ne (by omega) v
  have h17 : (u.set j v).getD 17 0 = u.getD 17 0 := getD_set_ne (by omega) v
  rw [h14, h15, h16, h17]; exact h.mode

private theorem RepWst.set_ne_b {B Q : Nat} {x : Word} {W T : Nat} {wst : sWireState} {u : List Nat}
    (h : RepWst B Q x W T wst u) {j : Nat} (hj : (Nat.ble (j + 1) 14 || Nat.ble 18 j) = true) (v : Nat) :
    RepWst B Q x W T wst (u.set j v) :=
  h.set_ne (by
    cases h1 : Nat.ble (j + 1) 14
    · simp [h1] at hj; exact Or.inr hj
    · exact Or.inl (nat_lt_of_ble h1)) v

private theorem opt_one_le_gate (B : Nat) : 1 ≤ GateStep B := by unfold GateStep; omega

private theorem acceptTable_cost_mono (N B : Nat) :
    let G := GateStep B
    (20 + 4 * N) * G + (N * (10 * G) + (N * (5 * G) + (G + (G + (1 + (1 + 1)))))) ≤ (30 + 20 * N) * G := by
  dsimp only
  have hc : GateStep B + (GateStep B + 3) ≤ 10 * GateStep B := by unfold GateStep; omega
  generalize GateStep B = G at hc ⊢
  calc (20 + 4 * N) * G + (N * (10 * G) + (N * (5 * G) + (G + (G + (1 + (1 + 1))))))
      ≤ (20 + 4 * N) * G + ((N * 10) * G + ((N * 5) * G + 10 * G)) := by
          simp only [← Nat.mul_assoc]; exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left hc _) _) _
    _ ≤ (30 + 20 * N) * G := by simp only [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)

private theorem applyTapeOps_cost_mono {g0 M B : Nat} (hg : g0 ≤ B) (hM : 2 * M + 2 ≤ B) :
    let G := GateStep B; let K := 30 * (2 * M + 1) + 4; let C := 3 + (2 * M + 1) * (14 + 2)
    (4 + 3 * g0) + (K * G + ((K * G + C) + ((K * G + C) + ((K * G + C) + (K * G + 1))))) ≤
      (150 * (2 * M + 1) + 30) * G := by
  dsimp only
  have hc : (4 + 3 * g0) + 3 * (3 + (2 * M + 1) * 16) + 1 ≤ 10 * GateStep B := by unfold GateStep; omega
  set K := 30 * (2 * M + 1) + 4
  generalize GateStep B = G at hc ⊢
  calc _ = ((4 + 3 * g0) + 3 * (3 + (2 * M + 1) * 16) + 1) + 5 * (K * G) := by omega
    _ ≤ 10 * G + (5 * K) * G := Nat.add_le_add hc (by rw [Nat.mul_assoc])
    _ = (10 + 5 * K) * G := by rw [← Nat.add_mul]
    _ = (150 * (2 * M + 1) + 30) * G := by apply congrArg (· * G); dsimp [K]; omega

private theorem oracleMux_cost_mono {g0 T B : Nat} (hg : g0 ≤ B) :
    let G := GateStep B
    (4 + 3 * g0) + ((3 + T * ((10 * T + 20) * G + 2)) + ((4 + 3 * g0) + (1 + ((3 + T * (7 * G + 2)) + 1)))) ≤
      (10 * T * T + 32 * T + 16) * G := by
  dsimp only; set G := GateStep B
  have hf : (4 + 3 * g0) + 3 + (4 + 3 * g0) + 1 + 3 + 1 ≤ 16 * G := by dsimp [G]; unfold GateStep; omega
  have hG : 2 ≤ G := by dsimp [G]; unfold GateStep; omega
  have h1 : T * ((10 * T + 20) * G + 2) ≤ (10 * T * T + 22 * T) * G := by
    calc T * ((10 * T + 20) * G + 2)
        ≤ T * ((10 * T + 20) * G + G) := Nat.mul_le_mul_left T (Nat.add_le_add_left hG _)
      _ = (10 * T * T + 21 * T) * G := by ring
      _ ≤ (10 * T * T + 22 * T) * G := Nat.mul_le_mul_right G (by omega)
  have h2G : 7 * G + 2 ≤ 10 * G := by dsimp [G]; unfold GateStep; omega
  have h2 : T * (7 * G + 2) ≤ (10 * T) * G :=
    (Nat.mul_le_mul_left T h2G).trans (le_of_eq (by ring))
  calc _ = ((4 + 3 * g0) + 3 + (4 + 3 * g0) + 1 + 3 + 1) + T * ((10 * T + 20) * G + 2) + T * (7 * G + 2) := by omega
    _ ≤ 16 * G + (10 * T * T + 22 * T) * G + (10 * T) * G := Nat.add_le_add (Nat.add_le_add hf h1) h2
    _ = (10 * T * T + 32 * T + 16) * G := by ring

private theorem tabStep_cost_mono {g5 g6 Q T M B : Nat} (h5 : g5 ≤ B) (h6 : g6 ≤ B) :
    let N := (Q + 1) * 9; let G := GateStep B; let D := 150 * (2 * M + 1) + 30
    ((20 + 4 * N) * G + (1 + 1)) +
      ((10 * T * T + 32 * T + 16) * G + (G + (((4 + 3 * g5) + 1) + ((4 + 3 * g5) + ((Q + 1) * (6 * N)) * G)))) +
      (((1 + 1) + ((4 + 3 * g6) + ((60 * N) * G + ((4 + 3 * g5) + 1)))) + (D * G + (D * G + 16 * G))) ≤
      (10 * T * T + 32 * T + (Q + 12) * (60 * N) + 300 * (2 * M + 1) + 136) * G := by
  dsimp only; set N := (Q + 1) * 9; set G := GateStep B
  set Rest := (20 + 4 * N) * G + (10 * T * T + 32 * T + 16) * G + ((Q + 1) * (6 * N)) * G +
    (60 * N) * G + (150 * (2 * M + 1) + 30) * G + (150 * (2 * M + 1) + 30) * G + 16 * G
  have hc1 : 2 + (G + ((4 + 3 * g5) + 1) + (4 + 3 * g5)) + ((1 + 1) + (4 + 3 * g6) + ((4 + 3 * g5) + 1)) ≤ 24 * G := by
    dsimp [G]; unfold GateStep; omega
  have hqn : 4 * N + (Q + 1) * (6 * N) + 60 * N ≤ (Q + 12) * (60 * N) := by
    calc 4 * N + (Q + 1) * (6 * N) + 60 * N
        ≤ 1 * (60 * N) + (Q + 1) * (60 * N) + 10 * (60 * N) :=
          Nat.add_le_add (Nat.add_le_add (by omega) (Nat.mul_le_mul_left (Q + 1) (by omega))) (by omega)
      _ = (Q + 12) * (60 * N) := by ring
  calc _ = (2 + (G + ((4 + 3 * g5) + 1) + (4 + 3 * g5)) + ((1 + 1) + (4 + 3 * g6) + ((4 + 3 * g5) + 1))) + Rest := by dsimp [Rest]; omega
    _ ≤ 24 * G + Rest := Nat.add_le_add_right hc1 _
    _ ≤ (10 * T * T + 32 * T + (Q + 12) * (60 * N) + 300 * (2 * M + 1) + 136) * G := by
        dsimp only [Rest]
        have hM300 : 150 * (2 * M + 1) + 150 * (2 * M + 1) = 300 * (2 * M + 1) := (Nat.add_mul 150 150 _).symm
        repeat rw [← Nat.add_mul _ _ G]
        exact Nat.mul_le_mul_right G (by
          generalize 10 * T * T = TT; generalize (Q + 1) * (6 * N) = QN1 at hqn ⊢
          generalize (Q + 12) * (60 * N) = QN2 at hqn ⊢
          generalize 150 * (2 * M + 1) = M1 at hM300 ⊢; generalize 300 * (2 * M + 1) = M3 at hM300 ⊢; omega)

private theorem mul_gs_add2_mono {m w k B : Nat} (hm : m ≤ w) :
    3 + m * (k * GateStep B + 2) ≤ ((k + 1) * w + 1) * GateStep B := by
  have hG : 3 ≤ GateStep B := by unfold GateStep; omega
  calc 3 + m * (k * GateStep B + 2)
      ≤ GateStep B + w * (k * GateStep B + GateStep B) :=
        Nat.add_le_add hG (Nat.mul_le_mul hm (Nat.add_le_add_left (by omega) _))
    _ = ((k + 1) * w + 1) * GateStep B := by ring

private theorem pass34_final_cost (W B : Nat) :
    let G := GateStep B
    G + ((6 * W + 1) * G + (G + ((4 * W + 1) * G + (G + G)))) = (10 * W + 6) * G := by dsimp only; ring

private theorem suffix67_cost_mono (Q W T k_V PWK B : Nat) :
    let G := GateStep B; let c7 := (k_V + 2) * (22 * PWK) + (T + 15) * G
    ((30 + 20 * ((Q + 1) * 9)) * G + G) + (2 * G + (3 + (W + 1) * (c7 + 2))) ≤
      (W + 1) * ((k_V + 2) * (22 * PWK) + (T + 16) * G) + (34 + 20 * ((Q + 1) * 9)) * G := by
  dsimp only; set G := GateStep B; set c7 := (k_V + 2) * (22 * PWK) + (T + 15) * G
  have hc7 : c7 + 2 ≤ (k_V + 2) * (22 * PWK) + (T + 16) * G := by
    have h16 : (T + 16) * G = (T + 15) * G + G := by ring
    have h2G : 2 ≤ G := by dsimp [G]; unfold GateStep; omega
    dsimp only [c7]; rw [h16]; omega
  have hR7 : 3 + (W + 1) * (c7 + 2) ≤ G + (W + 1) * ((k_V + 2) * (22 * PWK) + (T + 16) * G) :=
    Nat.add_le_add (by dsimp [G]; unfold GateStep; omega) (Nat.mul_le_mul_left (W + 1) hc7)
  exact (Nat.add_le_add_left (Nat.add_le_add_left hR7 _) _).trans (le_of_eq (by ring))

private theorem suffix89_final_cost (W B : Nat) :
    let G := GateStep B
    (G + (8 * W + 9) * G) + (2 * G + G) = (8 * W + 13) * G := by dsimp only; ring

private def bLoadStateWire (Q q dst : Nat) : OBlock 1 :=
  sIfLt 32 14 10
    (sSetConst 32 dst (if q = 0 then 1 else 0))
    ((sCopy 32 dst 15 29).seq
      (sIncConst 32 dst (q * (5 * ((Q + 1) * 9)) + (5 * ((Q + 1) * 9) - 1))))

private theorem bLoadStateWire_runs {B Q q dst : Nat} (hq : q < Q + 1)
    (_hdst_lo : 18 ≤ dst) (hdst_hi : dst < 25)
    {x : Word} {W T : Nat} {wst : sWireState} {u : List Nat} {out : Word} {peak : Nat}
    (hc : CleanFrom 25 u) (hp : RepParams x W T u) (hw : RepWst B Q x W T wst u)
    (hsum : u.sum + 4 * B + 8 ≤ peak) :
    SRuns 32 x (bLoadStateWire Q q dst) u out (GateStep B) peak
      (u.set dst (wst.1.getD q 0)) out ∧
    wst.1.getD q 0 ≤ B := by
  have ht29 : u.getD 29 0 = 0 := hc.getD_zero_b rfl rfl
  rcases hw.mode with ⟨h14, rfl⟩ | ⟨h14, hsh, _, _, hb15, _, _⟩
  · have hlt : u.getD 14 0 < u.getD 10 0 := h14.symm ▸ hp.r10.symm ▸ nat_lt_of_ble rfl
    have hval : (sWst0 Q x W T).1.getD q 0 = (if q = 0 then 1 else 0) := by
      dsimp [sWst0]
      cases q with
      | zero => rfl
      | succ q' =>
          have hq' : q' < Q := by omega
          simp [List.getD_eq_getElem?_getD, List.getElem?_replicate, hq']
    have hbnd : (sWst0 Q x W T).1.getD q 0 ≤ B := by
      have := hw.bnd_basic.1; rw [hval]; split_ifs <;> omega
    have hbr : SRuns 32 x (sSetConst 32 dst (if q = 0 then 1 else 0)) u out
        (1 + (if q = 0 then 1 else 0)) peak (u.set dst ((sWst0 Q x W T).1.getD q 0)) out := by
      rw [hval]
      exact sSetConst_runs _ hc.1 (by omega) (by split_ifs <;> omega)
    exact ⟨(sIfLt_true _ hc.1 (nat_lt_of_ble rfl) (nat_lt_of_ble rfl) (by omega) hlt hbr).mono_s
      (by unfold GateStep; split_ifs <;> omega), hbnd⟩
  · have hlt : ¬(u.getD 14 0 < u.getD 10 0) := by rw [h14, hp.r10]; exact Nat.lt_irrefl 1
    set c_off := q * (5 * ((Q + 1) * 9)) + (5 * ((Q + 1) * 9) - 1)
    have hval : wst.1.getD q 0 = u.getD 15 0 + c_off := by
      rw [hsh]; simp [List.getD_eq_getElem?_getD, List.getElem?_range hq, c_off, Nat.add_assoc]
    have hcoff_le : u.getD 15 0 + c_off ≤ B := by
      have h1 : (q + 1) * (5 * ((Q + 1) * 9)) ≤ (Q + 1) * (5 * ((Q + 1) * 9)) :=
        Nat.mul_le_mul_right _ hq
      rw [Nat.add_one_mul] at h1; dsimp [c_off]; omega
    have h1 := sCopy_runs (U := 32) (dst := dst) (src := 15) (tmp := 29)
      (x := x) (u := u) (out := out) (peak := peak)
      hc.1 (by omega) (nat_lt_of_ble rfl) (nat_lt_of_ble rfl) (by omega) (by omega) (nat_ne_of_beq rfl) ht29 (by omega)
    have hu1_sum : (u.set dst (u.getD 15 0)).sum ≤ u.sum + u.getD 15 0 := sum_set_le_add _ _ _
    have h2 := sIncConst_runs c_off (U := 32) (dst := dst)
      (x := x) (u := u.set dst (u.getD 15 0)) (out := out) (peak := peak)
      h1.len_out (by omega) (by omega)
    rw [getD_set_same (hc.1 ▸ by omega), List.set_set, ← hval] at h2
    exact ⟨(sIfLt_false _ hc.1 (nat_lt_of_ble rfl) (nat_lt_of_ble rfl) (by omega) hlt (sSeq_runs h1 h2)).mono_s
      (by unfold GateStep; omega), by rw [hval]; exact hcoff_le⟩

attribute [irreducible] bLoadStateWire

private def bLoadOrigTapeSymBit (isQ sndBit : Bool) (srcSlot dst : Nat) : OBlock 1 :=
  sIfLt 32 14 10
    (if isQ then clearSlot 35 dst
     else
       sIfLt 32 srcSlot 5
         (clearSlot 35 dst)
         ((sCopy 32 25 srcSlot 29).seq
           ((sSubReg 32 25 5 29).seq
             ((sIfLt 32 25 0
               (sSetConst 32 dst 1)
               (sIfLt 32 25 8
                 (sSetConst 32 dst (if sndBit then 0 else 1))
                 (sIfLt 32 25 3
                   (if sndBit then (sSubReg 32 25 8 29).seq (readXBlock 32 25 dst)
                    else sSetConst 32 dst 1)
                   (sIfLt 32 25 9
                     ((sSubReg 32 25 3 29).seq
                       (if sndBit then (sSetConst 32 dst 2).seq (sAddReg 32 dst 25 29)
                        else (sSetConst 32 dst 2).seq ((sAddReg 32 dst 2 29).seq (sAddReg 32 dst 25 29))))
                     (clearSlot 35 dst))))).seq
               (clearSlot 35 25)))))
    (let baseReg := if isQ then 17 else 16
     (sCopy 32 dst baseReg 29).seq
       ((sAddScaledConst 32 dst srcSlot 14 29).seq
         (sIncConst 32 dst (if sndBit then 13 else 6))))

private theorem sInit_hdW_tail (sndBit : Bool) {B dst : Nat}
    (hdst_lo : 18 ≤ dst) (hdst_hi : dst < 25)
    {x : Word} {W iW : Nat} {u0 : List Nat} {out : Word} {peak : Nat}
    (hu0_len : u0.length = 32) (hu0_29 : u0.getD 29 0 = 0)
    (hW_u0 : u0.getD 2 0 = W) (hiW_W : iW < W)
    (h2W_le : 2 + 2 * W ≤ B) (hsum : u0.sum + iW + 6 * W + 6 ≤ peak) :
    let u2 := u0.set 25 iW
    let v := if sndBit then 2 + iW else 2 + W + iW
    SRuns 32 x
      (if sndBit then (sSetConst 32 dst 2).seq (sAddReg 32 dst 25 29)
       else (sSetConst 32 dst 2).seq ((sAddReg 32 dst 2 29).seq (sAddReg 32 dst 25 29)))
      u2 out (10 + 6 * B) peak (u2.set dst v) out ∧ v ≤ B := by
  have hdst32 : dst < 32 := Nat.lt_trans hdst_hi (nat_lt_of_ble rfl)
  have hne_d29 : dst ≠ 29 := Nat.ne_of_lt (Nat.lt_of_lt_of_le hdst_hi (nat_le_of_ble rfl))
  have hne_d25 : dst ≠ 25 := Nat.ne_of_lt hdst_hi
  have hne_d2 : dst ≠ 2 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (nat_lt_of_ble rfl) hdst_lo)
  have hu2_len : (u0.set 25 iW).length = 32 := by simp [hu0_len]
  have hu2_sum : (u0.set 25 iW).sum ≤ u0.sum + iW := sum_set_le_add u0 25 iW
  have hu2_29 : (u0.set 25 iW).getD 29 0 = 0 := (getD_set_ne_b rfl _).trans hu0_29
  have hu2_25 : (u0.set 25 iW).getD 25 0 = iW := getD_set_same32 hu0_len rfl _
  have hu2_2 : (u0.set 25 iW).getD 2 0 = W := (getD_set_ne_b rfl _).trans hW_u0
  have ha1 := sSetConst_runs 2 (U := 32) (dst := dst) (x := x) (u := u0.set 25 iW) (out := out)
    (peak := peak) hu2_len hdst32 (by omega)
  have hs1 : ((u0.set 25 iW).set dst 2).sum ≤ (u0.set 25 iW).sum + 2 := sum_set_le_add _ dst 2
  cases sndBit
  · have ha2 := sAddReg_runs (U := 32) (dst := dst) (src := 2) (tmp := 29)
      (x := x) (u := (u0.set 25 iW).set dst 2) (out := out) (peak := peak)
      ha1.len_out hdst32 (nat_lt_of_ble rfl) (nat_lt_of_ble rfl) hne_d2 hne_d29 (nat_ne_of_beq rfl)
      (by rw [getD_set_ne hne_d29.symm]; exact hu2_29)
      (by rw [getD_set_ne hne_d2.symm, hu2_2]; omega)
    rw [getD_set_same (hu2_len ▸ hdst32), getD_set_ne hne_d2.symm, hu2_2, List.set_set] at ha2
    have hs2 : ((u0.set 25 iW).set dst (2 + W)).sum ≤ (u0.set 25 iW).sum + (2 + W) := sum_set_le_add _ dst _
    have ha3 := sAddReg_runs (U := 32) (dst := dst) (src := 25) (tmp := 29)
      (x := x) (u := (u0.set 25 iW).set dst (2 + W)) (out := out) (peak := peak)
      ha2.len_out hdst32 (nat_lt_of_ble rfl) (nat_lt_of_ble rfl) hne_d25 hne_d29 (nat_ne_of_beq rfl)
      (by rw [getD_set_ne hne_d29.symm]; exact hu2_29)
      (by rw [getD_set_ne hne_d25.symm, hu2_25]; omega)
    rw [getD_set_same (hu2_len ▸ hdst32), getD_set_ne hne_d25.symm, hu2_25, List.set_set] at ha3
    exact ⟨(sSeq_runs ha1 (sSeq_runs ha2 ha3)).mono_s (by omega), by dsimp; omega⟩
  · have ha2 := sAddReg_runs (U := 32) (dst := dst) (src := 25) (tmp := 29)
      (x := x) (u := (u0.set 25 iW).set dst 2) (out := out) (peak := peak)
      ha1.len_out hdst32 (nat_lt_of_ble rfl) (nat_lt_of_ble rfl) hne_d25 hne_d29 (nat_ne_of_beq rfl)
      (by rw [getD_set_ne hne_d29.symm]; exact hu2_29)
      (by rw [getD_set_ne hne_d25.symm, hu2_25]; omega)
    rw [getD_set_same (hu2_len ▸ hdst32), getD_set_ne hne_d25.symm, hu2_25, List.set_set] at ha2
    exact ⟨(sSeq_runs ha1 ha2).mono_s (by omega), by dsimp; omega⟩

private theorem bLoadOrigTapeSymBit_sInitSyms (sndBit : Bool) {B dst : Nat}
    (hdst_lo : 18 ≤ dst) (hdst_hi : dst < 25)
    {x : Word} {W T idx : Nat} {u0 : List Nat} {out : Word} {peak : Nat}
    (hu0_len : u0.length = 32) (_hu0_25 : u0.getD 25 0 = 0) (hu0_29 : u0.getD 29 0 = 0)
    (hp0 : RepParams x W T u0) (hidx_le : idx ≤ (2 * x.length + 1) + W + T + 1)
    (h2W_le : 2 + 2 * W ≤ B) (h2M_le : 2 * ((2 * x.length + 1) + W + T + 1) + 2 ≤ B)
    (hsum : u0.sum + idx + 12 * B + 20 ≤ peak) :
    let v := symBit sndBit ((sInitSyms x W T).getD idx (0, 0))
    ∃ idx_end,
      SRuns 32 x
        (sIfLt 32 25 0 (sSetConst 32 dst 1)
          (sIfLt 32 25 8 (sSetConst 32 dst (if sndBit then 0 else 1))
            (sIfLt 32 25 3
              (if sndBit then (sSubReg 32 25 8 29).seq (readXBlock 32 25 dst) else sSetConst 32 dst 1)
              (sIfLt 32 25 9
                ((sSubReg 32 25 3 29).seq
                  (if sndBit then (sSetConst 32 dst 2).seq (sAddReg 32 dst 25 29)
                   else (sSetConst 32 dst 2).seq ((sAddReg 32 dst 2 29).seq (sAddReg 32 dst 25 29))))
                (clearSlot 35 dst)))))
        (u0.set 25 idx) out (20 + 10 * B) peak ((u0.set dst v).set 25 idx_end) out ∧ v ≤ B := by
  set u1 := u0.set 25 idx
  have hu1_len : u1.length = 32 := by simp [u1, hu0_len]
  have hu1_sum : u1.sum ≤ u0.sum + idx := sum_set_le_add u0 25 idx
  have hu1_25 : u1.getD 25 0 = idx := getD_set_same32 hu0_len rfl _
  have hu1_29 : u1.getD 29 0 = 0 := by rw [getD_set_ne_b rfl]; exact hu0_29
  have hp1 : RepParams x W T u1 := hp0.set_ne_b rfl idx
  have hdst32 : dst < 32 := Nat.lt_trans hdst_hi (nat_lt_of_ble rfl)
  have hne_d29 : dst ≠ 29 := Nat.ne_of_lt (Nat.lt_of_lt_of_le hdst_hi (nat_le_of_ble rfl))
  have hne_d25 : dst ≠ 25 := Nat.ne_of_lt hdst_hi
  have hne_d2 : dst ≠ 2 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (nat_lt_of_ble rfl) hdst_lo)
  have h25_32 : 25 < 32 := nat_lt_of_ble rfl
  have h29_32 : 29 < 32 := nat_lt_of_ble rfl
  have hne_25_3 : 25 ≠ 3 := nat_ne_of_beq rfl
  have hne_25_8 : 25 ≠ 8 := nat_ne_of_beq rfl
  have hne_25_29 : 25 ≠ 29 := nat_ne_of_beq rfl
  have hne_3_29 : 3 ≠ 29 := nat_ne_of_beq rfl
  have hne_8_29 : 8 ≠ 29 := nat_ne_of_beq rfl
  have hne_2_29 : 2 ≠ 29 := nat_ne_of_beq rfl
  have hcomm1 : ∀ w, u1.set dst w = (u0.set dst w).set 25 idx :=
    fun w => list_set_comm_ne u0 hne_d25.symm idx w
  have mkConst : ∀ (c : Nat), c ≤ 1 →
      SRuns 32 x (sSetConst 32 dst c) u1 out 2 peak ((u0.set dst c).set 25 idx) out := fun c hc => by
    have h := sSetConst_runs c (U := 32) (dst := dst) (x := x) (u := u1) (out := out)
      (peak := peak) hu1_len hdst32 (by omega)
    rw [hcomm1] at h; exact h.mono_s (by omega)
  rw [sInitSyms_getD]
  by_cases ha : idx < x.length
  · have ha' : u1.getD 25 0 < u1.getD 0 0 := by rw [hu1_25, hp1.r0]; exact ha
    have h11 : symBit sndBit (1, 1) = 1 := by cases sndBit <;> rfl
    refine ⟨idx, ?_, ?_⟩
    · simp only [ha, ↓reduceIte, h11]
      exact (sIfLt32_true _ hu1_len rfl (by omega) ha' (mkConst 1 (Nat.le_refl 1))).mono_s (by omega)
    · simp only [ha, ↓reduceIte, h11]; omega
  · have ha' : ¬(u1.getD 25 0 < u1.getD 0 0) := by rw [hu1_25, hp1.r0]; exact ha
    by_cases hb : idx < x.length + 1
    · have hb' : u1.getD 25 0 < u1.getD 8 0 := by rw [hu1_25, hp1.r8]; exact hb
      set b01 := if sndBit then 0 else 1
      have hv_b : symBit sndBit (1, 0) = b01 := by cases sndBit <;> rfl
      refine ⟨idx, ?_, ?_⟩
      · simp only [ha, hb, ↓reduceIte, hv_b]
        exact (sIfLt32_false _ hu1_len rfl (by omega) ha'
          (sIfLt32_true _ hu1_len rfl (by omega) hb'
            (mkConst b01 (by dsimp [b01]; split_ifs <;> omega)))).mono_s (by omega)
      · simp only [ha, hb, ↓reduceIte, symBit]; split_ifs <;> omega
    · have hb' : ¬(u1.getD 25 0 < u1.getD 8 0) := by rw [hu1_25, hp1.r8]; exact hb
      by_cases hcP : idx < 2 * x.length + 1
      · have hcP' : u1.getD 25 0 < u1.getD 3 0 := by rw [hu1_25, hp1.r3]; exact hcP
        cases sndBit
        · refine ⟨idx, ?_, ?_⟩
          · simp only [ha, hb, hcP, ↓reduceIte, symBit]
            exact (sIfLt32_false _ hu1_len rfl (by omega) ha'
              (sIfLt32_false _ hu1_len rfl (by omega) hb'
                (sIfLt32_true _ hu1_len rfl (by omega) hcP'
                  (mkConst 1 (Nat.le_refl 1))))).mono_s (by omega)
          · simp only [ha, hb, hcP, ↓reduceIte, symBit]; dsimp; omega
        · have hsub := sSubReg32_b (dst := 25) (src := 8) (tmp := 29)
            (x := x) (u := u1) (out := out) (peak := peak)
            hu1_len rfl hu1_29 (by rw [hp1.r8]; omega)
          rw [hu1_25, hp1.r8] at hsub
          set k_x := idx - (x.length + 1)
          have hu2_eq : u1.set 25 k_x = u0.set 25 k_x := List.set_set ..
          rw [hu2_eq] at hsub
          have hu2_sum : (u0.set 25 k_x).sum ≤ u0.sum + k_x := sum_set_le_add u0 25 k_x
          have hrd := sReadX_runs (U := 32) (idx := 25) (dst := dst)
            (x := x) (u := u0.set 25 k_x) (out := out) (peak := peak)
            hsub.len_out h25_32 hdst32 (by omega)
          rw [getD_set_same32 hu0_len rfl] at hrd
          set b_lk := if OracleCircuit.lookup x k_x then 1 else 0
          rw [list_set_comm_ne u0 hne_d25.symm k_x b_lk] at hrd
          have hseq := sSeq_runs hsub hrd
          refine ⟨k_x, ?_, ?_⟩
          · simp only [ha, hb, hcP, ↓reduceIte, symBit]
            exact (sIfLt32_false _ hu1_len rfl (by omega) ha'
              (sIfLt32_false _ hu1_len rfl (by omega) hb'
                (sIfLt32_true _ hu1_len rfl (by omega) hcP' hseq))).mono_s (by omega)
          · simp only [ha, hb, hcP, ↓reduceIte, symBit, b_lk]; split_ifs <;> omega
      · have hcP' : ¬(u1.getD 25 0 < u1.getD 3 0) := by rw [hu1_25, hp1.r3]; exact hcP
        by_cases hdW : idx < (2 * x.length + 1) + W
        · have hdW' : u1.getD 25 0 < u1.getD 9 0 := by rw [hu1_25, hp1.r9]; exact hdW
          have hsub := sSubReg32_b (dst := 25) (src := 3) (tmp := 29)
            (x := x) (u := u1) (out := out) (peak := peak) hu1_len rfl hu1_29 (by rw [hp1.r3]; omega)
          rw [hu1_25, hp1.r3] at hsub
          set iW := idx - (2 * x.length + 1)
          rw [show u1.set 25 iW = u0.set 25 iW from List.set_set ..] at hsub
          obtain ⟨htail, hv_B⟩ := sInit_hdW_tail sndBit hdst_lo hdst_hi hu0_len hu0_29 hp0.r2 (iW := iW)
            (peak := peak) (by dsimp [iW]; omega) h2W_le (by dsimp [iW] at *; omega)
          have hseq := sSeq_runs hsub htail
          rw [list_set_comm_ne u0 hne_d25.symm iW _] at hseq
          have hsym_eq : symBit sndBit (2 + W + iW, 2 + iW) =
              (if sndBit then 2 + iW else 2 + W + iW) := by cases sndBit <;> rfl
          refine ⟨iW, ?_, ?_⟩
          · simp only [ha, hb, hcP, hdW, ↓reduceIte, hsym_eq]
            exact (sIfLt32_false _ hu1_len rfl (by omega) ha'
              (sIfLt32_false _ hu1_len rfl (by omega) hb'
                (sIfLt32_false _ hu1_len rfl (by omega) hcP'
                  (sIfLt32_true _ hu1_len rfl (by omega) hdW' hseq)))).mono_s (by omega)
          · simp only [ha, hb, hcP, hdW, ↓reduceIte, hsym_eq]; exact hv_B
        · have hdW' : ¬(u1.getD 25 0 < u1.getD 9 0) := by rw [hu1_25, hp1.r9]; exact hdW
          have hclr := sClear_runs (U := 32) (j := dst) (x := x) (u := u1) (out := out)
            (peak := peak) hu1_len hdst32 (by omega)
          rw [hcomm1] at hclr
          refine ⟨idx, ?_, ?_⟩
          · have hv0 : symBit sndBit (0, 0) = 0 := by cases sndBit <;> rfl
            simp only [ha, hb, hcP, hdW, ↓reduceIte, hv0]
            exact (sIfLt32_false _ hu1_len rfl (by omega) ha'
              (sIfLt32_false _ hu1_len rfl (by omega) hb'
                (sIfLt32_false _ hu1_len rfl (by omega) hcP'
                  (sIfLt32_false _ hu1_len rfl (by omega) hdW' hclr)))).mono_s (by omega)
          · have hv0 : symBit sndBit (0, 0) = 0 := by cases sndBit <;> rfl
            simp only [ha, hb, hcP, hdW, ↓reduceIte, hv0]; exact Nat.zero_le B

private theorem bLoadOrigTapeSymBit_runs (isQ sndBit : Bool) {B Q srcSlot dst : Nat}
    (hsrc_hi : srcSlot < 25) (hdst_lo : 18 ≤ dst) (hdst_hi : dst < 25) (hne_sd : srcSlot ≠ dst)
    {x : Word} {W T : Nat} {wst : sWireState} {u : List Nat} {out : Word} {peak : Nat}
    (hc : CleanFrom 25 u) (hp : RepParams x W T u) (hw : RepWst B Q x W T wst u)
    (hs_lt : u.getD srcSlot 0 < 2 * ((2 * x.length + 1) + W + T + 1) + 1)
    (hsum : u.sum + 20 * B + 20 ≤ peak) :
    let M := (2 * x.length + 1) + W + T + 1
    let wt := if isQ then wst.2.2 else wst.2.1
    let v := symBit sndBit (tapeSlot M wt (u.getD srcSlot 0))
    SRuns 32 x (bLoadOrigTapeSymBit isQ sndBit srcSlot dst) u out (GateStep B) peak
      (u.set dst v) out ∧ v ≤ B := by
  set M := (2 * x.length + 1) + W + T + 1
  set s := u.getD srcSlot 0
  have ht25 : u.getD 25 0 = 0 := hc.getD_zero_b rfl rfl
  have ht29 : u.getD 29 0 = 0 := hc.getD_zero_b rfl rfl
  have h2W_le : 2 + 2 * W ≤ B := hw.bnd_basic.1
  have h2M_le : 2 * M + 2 ≤ B := hw.bnd_basic.2
  have hsrc32 : srcSlot < 32 := by omega
  have hdst32 : dst < 32 := by omega
  have h25_32 : 25 < 32 := nat_lt_of_ble rfl
  have h29_32 : 29 < 32 := nat_lt_of_ble rfl
  have h5_32 : 5 < 32 := nat_lt_of_ble rfl
  rcases hw.mode with ⟨h14, rfl⟩ | ⟨h14, _, hwt_eq, hqt_eq, _, hb16, hb17⟩
  · have hlt14 : u.getD 14 0 < u.getD 10 0 := by rw [h14, hp.r10]; exact Nat.one_pos
    cases isQ
    · dsimp only [sWst0, bLoadOrigTapeSymBit, Bool.false_eq_true, ↓reduceIte]
      have hts : tapeSlot M (sWTape0 x W T) s =
          if s < M then (0, 0) else (sInitSyms x W T).getD (s - M) (0, 0) :=
        tapeSlot_sWTape0 x W T s
      set v := symBit sndBit (tapeSlot M (sWTape0 x W T) s)
      by_cases hsM : s < M
      · have hv0 : v = 0 := by dsimp [v]; rw [hts]; simp only [hsM, ↓reduceIte]; cases sndBit <;> rfl
        have hsM' : u.getD srcSlot 0 < u.getD 5 0 := by rw [hp.r5]; exact hsM
        have hclr := sClear_runs (U := 32) (j := dst) (x := x) (u := u) (out := out) (peak := peak)
          hc.1 hdst32 (by omega)
        rw [← hv0] at hclr
        exact ⟨(sIfLt32_true _ hc.1 rfl (by omega) hlt14
          (sIfLt_true _ hc.1 hsrc32 h5_32 (by omega) hsM' hclr)).mono_s
          ((gs_const (c := 1) (nat_le_of_ble rfl)).trans (Nat.one_mul _).le),
          by change v ≤ B; rw [hv0]; exact Nat.zero_le B⟩
      · have hsM' : ¬(u.getD srcSlot 0 < u.getD 5 0) := by rw [hp.r5]; exact hsM
        set idx := s - M
        have hidx_le : idx ≤ M := by omega
        have hv_eq : v = symBit sndBit ((sInitSyms x W T).getD idx (0, 0)) := by
          dsimp [v]; rw [hts]; simp only [hsM, ↓reduceIte, idx]
        have hc1 := sCopy_runs (U := 32) (dst := 25) (src := srcSlot) (tmp := 29)
          (x := x) (u := u) (out := out) (peak := peak)
          hc.1 h25_32 hsrc32 h29_32 (by omega) (by omega) (by omega) ht29 (by omega)
        have hu1_sum : (u.set 25 s).sum ≤ u.sum + s := sum_set_le_add u 25 s
        have hc2 := sSubReg_runs (U := 32) (dst := 25) (src := 5) (tmp := 29)
          (x := x) (u := u.set 25 s) (out := out) (peak := peak)
          hc1.len_out h25_32 h5_32 h29_32 (nat_ne_of_beq rfl) (nat_ne_of_beq rfl) (nat_ne_of_beq rfl)
          ((getD_set_ne_b rfl _).trans ht29) (by rw [getD_set_ne_b rfl, hp.r5]; omega)
        rw [getD_set_same32 hc.1 rfl, getD_set_ne_b rfl, hp.r5, List.set_set] at hc2
        obtain ⟨idx_end, hrun_in, hv_le⟩ := bLoadOrigTapeSymBit_sInitSyms sndBit hdst_lo hdst_hi
          (u0 := u) (out := out) (peak := peak) hc.1 ht25 ht29 hp hidx_le h2W_le h2M_le (by dsimp [idx, M] at *; omega)
        rw [← hv_eq] at hrun_in hv_le
        have hclr25 := sClear32_b (j := 25) (x := x)
          (u := (u.set dst v).set 25 idx_end) (out := out) (peak := peak)
          hrun_in.len_out rfl hrun_in.sum_out
        rw [set_clear_other (by omega) (hc.1 ▸ h25_32) ht25 v idx_end] at hclr25
        exact ⟨(sIfLt32_true _ hc.1 rfl (by omega) hlt14
          (sIfLt_false _ hc.1 hsrc32 h5_32 (by omega) hsM'
            (sSeq_runs hc1 (sSeq_runs hc2 (sSeq_runs hrun_in hclr25))))).mono_s
          (by dsimp [M] at h2M_le; unfold GateStep; omega), hv_le⟩
    · dsimp only [sWst0, bLoadOrigTapeSymBit, ↓reduceIte]
      have hv0 : symBit sndBit (tapeSlot M (sQTape0 M) s) = 0 := by
        rw [tapeSlot_sQTape0]; cases sndBit <;> rfl
      have hclr := sClear_runs (U := 32) (j := dst) (x := x) (u := u) (out := out) (peak := peak)
        hc.1 hdst32 (by omega)
      rw [← hv0] at hclr
      exact ⟨(sIfLt32_true _ hc.1 rfl (by omega) hlt14 hclr).mono_s
        ((gs_const (c := 1) (nat_le_of_ble rfl)).trans (Nat.one_mul _).le),
        by rw [show (if true = true then sQTape0 M else sWTape0 x W T) = sQTape0 M from rfl, hv0]; exact Nat.zero_le B⟩
  · have hlt14 : ¬(u.getD 14 0 < u.getD 10 0) := by rw [h14, hp.r10]; exact Nat.not_lt.mpr (Nat.le_refl 1)
    dsimp only [bLoadOrigTapeSymBit]
    let baseReg := if isQ then 17 else 16
    have hbReg_lt : baseReg < 32 := by cases isQ <;> exact nat_lt_of_ble rfl
    have hbReg_ne_dst : dst ≠ baseReg := by cases isQ <;> dsimp [baseReg] <;> omega
    have hbReg_ne_29 : baseReg ≠ 29 := by cases isQ <;> exact nat_ne_of_beq rfl
    set base := u.getD baseReg 0
    have hbase_le : base + 14 * (2 * M + 1) ≤ B := by
      dsimp [base, baseReg]; cases isQ <;> assumption
    have hwt_contig : (if isQ then wst.2.2 else wst.2.1) = contigTape M base := by
      dsimp [base, baseReg]; cases isQ <;> assumption
    set c_bit := if sndBit then 13 else 6
    have hv_eq : symBit sndBit (tapeSlot M (if isQ then wst.2.2 else wst.2.1) s) =
        base + 14 * s + c_bit := by
      rw [hwt_contig, tapeSlot_contigTape hs_lt]
      cases sndBit <;> rfl
    have hv_le : base + 14 * s + c_bit ≤ B := by
      have hs1 : 14 * (s + 1) ≤ 14 * (2 * M + 1) := Nat.mul_le_mul_left 14 hs_lt
      cases sndBit <;> dsimp [c_bit] <;> omega
    have h1 := sCopy_runs (U := 32) (dst := dst) (src := baseReg) (tmp := 29)
      (x := x) (u := u) (out := out) (peak := peak)
      hc.1 hdst32 hbReg_lt h29_32 hbReg_ne_dst (by omega) hbReg_ne_29 ht29 (by omega)
    have hu1_sum : (u.set dst base).sum ≤ u.sum + base := sum_set_le_add u dst base
    have h2 := sAddScaledConst_runs 14 (U := 32) (dst := dst) (src := srcSlot) (tmp := 29)
      (x := x) (u := u.set dst base) (out := out) (peak := peak)
      h1.len_out hdst32 hsrc32 h29_32 hne_sd.symm (by omega) (by omega)
      ((getD_set_ne (by omega) _).trans ht29)
      (by rw [getD_set_ne hne_sd]; omega)
    rw [getD_set_same (hc.1 ▸ hdst32), getD_set_ne hne_sd, List.set_set] at h2
    have hu2_sum : (u.set dst (base + 14 * s)).sum ≤ u.sum + (base + 14 * s) :=
      sum_set_le_add u dst _
    have h3 := sIncConst_runs c_bit (U := 32) (dst := dst)
      (x := x) (u := u.set dst (base + 14 * s)) (out := out) (peak := peak)
      h2.len_out hdst32 (by dsimp [c_bit]; cases sndBit <;> omega)
    rw [getD_set_same (hc.1 ▸ hdst32), List.set_set, ← hv_eq] at h3
    have hseq := sSeq_runs h1 (sSeq_runs h2 h3)
    exact ⟨(sIfLt32_false _ hc.1 rfl (by omega) hlt14 hseq).mono_s
      (by unfold GateStep; dsimp [c_bit]; cases sndBit <;> omega),
      by rw [hv_eq]; exact hv_le⟩

attribute [irreducible] bLoadOrigTapeSymBit

private def mutTapeOfKind (opKind : Nat) (wt : sWireTape) : sWireTape :=
  if opKind = 0 then sWireTapeWrite (1, 1) wt
  else if opKind = 1 then sWireTapeWrite (1, 0) wt
  else if opKind = 2 then sWireTapeWrite (0, 0) wt
  else if opKind = 3 then sWireTapeRight wt
  else sWireTapeLeft wt

private def bLoadMutTapeSymBit (isQ sndBit : Bool) (opKind srcSlot dst : Nat) : OBlock 1 :=
  if opKind < 3 then
    let ws : sWireSym := if opKind = 0 then (1, 1) else if opKind = 1 then (1, 0) else (0, 0)
    sIfLt 32 srcSlot 5
      (bLoadOrigTapeSymBit isQ sndBit srcSlot dst)
      (sIfLt 32 5 srcSlot
        (bLoadOrigTapeSymBit isQ sndBit srcSlot dst)
        (sSetConst 32 dst (symBit sndBit ws)))
  else if opKind = 3 then
    sIfLt 32 srcSlot 5
      (sIfLt 32 srcSlot 10
        (bLoadOrigTapeSymBit isQ sndBit 5 dst)
        ((sCopy 32 24 srcSlot 29).seq
          ((sDecOne 32 24).seq
            ((bLoadOrigTapeSymBit isQ sndBit 24 dst).seq (clearSlot 35 24)))))
      ((sCopy 32 24 srcSlot 29).seq
        ((regInc 35 24).seq
          ((sIfLt 32 24 7
            (bLoadOrigTapeSymBit isQ sndBit 24 dst)
            (clearSlot 35 dst)).seq (clearSlot 35 24))))
  else
    sIfLt 32 srcSlot 5
      ((sCopy 32 24 srcSlot 29).seq
        ((regInc 35 24).seq
          ((sIfLt 32 24 5
            (bLoadOrigTapeSymBit isQ sndBit 24 dst)
            (clearSlot 35 dst)).seq (clearSlot 35 24))))
      (sIfLt 32 5 srcSlot
        ((sCopy 32 24 srcSlot 29).seq
          ((sDecOne 32 24).seq
            ((bLoadOrigTapeSymBit isQ sndBit 24 dst).seq (clearSlot 35 24))))
        (bLoadOrigTapeSymBit isQ sndBit 24 dst))

private theorem bLoadMut_decStep (isQ sndBit : Bool) {B Q srcSlot dst : Nat}
    (hsrc_hi : srcSlot < 24) (hdst_lo : 18 ≤ dst) (hdst_hi : dst < 24)
    {x : Word} {W T : Nat} {wst : sWireState} {u : List Nat} {out : Word} {peak : Nat}
    (hc : CleanFrom 24 u) (hp : RepParams x W T u) (hw : RepWst B Q x W T wst u)
    (hs_pos : 1 ≤ u.getD srcSlot 0)
    (hs_lt : u.getD srcSlot 0 < 2 * ((2 * x.length + 1) + W + T + 1) + 1)
    (hsum : u.sum + 22 * B + 24 ≤ peak) :
    let M := (2 * x.length + 1) + W + T + 1
    let wt := if isQ then wst.2.2 else wst.2.1
    let s := u.getD srcSlot 0
    let v := symBit sndBit (tapeSlot M wt (s - 1))
    SRuns 32 x
      ((sCopy 32 24 srcSlot 29).seq
        ((sDecOne 32 24).seq ((bLoadOrigTapeSymBit isQ sndBit 24 dst).seq (clearSlot 35 24))))
      u out ((4 + 3 * s) + (1 + (GateStep B + 1))) peak (u.set dst v) out ∧ v ≤ B := by
  set M := (2 * x.length + 1) + W + T + 1
  set s := u.getD srcSlot 0
  have hs_le_B : s ≤ B := by have := hw.bnd_basic.2; dsimp [M] at *; omega
  have hne_d24 : dst ≠ 24 := Nat.ne_of_lt hdst_hi
  have ht24 : u.getD 24 0 = 0 := hc.getD_zero_b rfl rfl
  have hc1 := sCopy_runs (U := 32) (dst := 24) (src := srcSlot) (tmp := 29) (x := x) (u := u)
    (out := out) (peak := peak) hc.1 (nat_lt_of_ble rfl) (Nat.lt_trans hsrc_hi (nat_lt_of_ble rfl))
    (nat_lt_of_ble rfl) (Nat.ne_of_lt hsrc_hi).symm (nat_ne_of_beq rfl)
    (Nat.ne_of_lt (Nat.lt_of_lt_of_le hsrc_hi (nat_le_of_ble rfl))) (hc.getD_zero_b rfl rfl) (by omega)
  have hu1_sum : (u.set 24 s).sum ≤ u.sum + s := sum_set_le_add u 24 s
  have hc2 := sDecOne32_b (j := 24) (x := x) (u := u.set 24 s) (out := out) (peak := peak) hc1.len_out rfl (by omega)
  rw [getD_set_same32 hc.1 rfl, List.set_set] at hc2
  set u1 := u.set 24 (s - 1)
  have hu1_sum' : u1.sum ≤ u.sum + (s - 1) := sum_set_le_add u 24 (s - 1)
  obtain ⟨hld, hv_le⟩ := bLoadOrigTapeSymBit_runs isQ sndBit (B := B) (Q := Q)
    (srcSlot := 24) (nat_lt_of_ble rfl) hdst_lo (Nat.lt_trans hdst_hi (nat_lt_of_ble rfl)) hne_d24.symm
    (u := u1) (out := out) (peak := peak)
    ((hc.mono_b rfl).set_lt_b rfl _) (hp.set_ne_b rfl _) (hw.set_ne_b rfl _)
    (by dsimp [u1]; rw [getD_set_same32 hc.1 rfl]; dsimp [M] at *; omega) (by omega)
  dsimp only [u1] at hld hv_le
  rw [getD_set_same32 hc.1 rfl, list_set_comm_ne u hne_d24.symm _ _] at hld
  rw [getD_set_same32 hc.1 rfl] at hv_le
  have hclr := sClear32_b (j := 24) (x := x)
    (u := (u.set dst (symBit sndBit (tapeSlot M (if isQ then wst.2.2 else wst.2.1) (s - 1)))).set 24 (s - 1))
    (out := out) (peak := peak) hld.len_out rfl hld.sum_out
  rw [set_clear_other hne_d24 (hc.1 ▸ nat_lt_of_ble rfl) ht24] at hclr
  exact ⟨sSeq_runs hc1 (sSeq_runs hc2 (sSeq_runs hld hclr)), hv_le⟩

private theorem bLoadMut_incIfStep (isQ sndBit : Bool) {B Q srcSlot dst boundReg boundVal : Nat}
    (hsrc_hi : srcSlot < 24) (hdst_lo : 18 ≤ dst) (hdst_hi : dst < 24)
    {x : Word} {W T : Nat}
    (hbReg_lt : boundReg < 32) (hbReg_val : ∀ (u' : List Nat), RepParams x W T u' → u'.getD boundReg 0 = boundVal)
    (hb_le_2M1 : boundVal ≤ 2 * ((2 * x.length + 1) + W + T + 1) + 1)
    {wst : sWireState} {u : List Nat} {out : Word} {peak : Nat}
    (hc : CleanFrom 24 u) (hp : RepParams x W T u) (hw : RepWst B Q x W T wst u)
    (hs_lt : u.getD srcSlot 0 < 2 * ((2 * x.length + 1) + W + T + 1) + 1)
    (hsum : u.sum + 22 * B + 24 ≤ peak) :
    let M := (2 * x.length + 1) + W + T + 1
    let wt := if isQ then wst.2.2 else wst.2.1
    let s := u.getD srcSlot 0
    let v := if s + 1 < boundVal then symBit sndBit (tapeSlot M wt (s + 1)) else symBit sndBit (0, 0)
    SRuns 32 x
      ((sCopy 32 24 srcSlot 29).seq
        ((regInc 35 24).seq
          ((sIfLt 32 24 boundReg (bLoadOrigTapeSymBit isQ sndBit 24 dst) (clearSlot 35 dst)).seq
            (clearSlot 35 24))))
      u out ((4 + 3 * s) + (1 + ((1 + GateStep B) + 1))) peak (u.set dst v) out ∧ v ≤ B := by
  set M := (2 * x.length + 1) + W + T + 1
  set s := u.getD srcSlot 0
  have hs_le_B : s ≤ B := by have := hw.bnd_basic.2; dsimp [M] at *; omega
  have hsrc32 : srcSlot < 32 := Nat.lt_trans hsrc_hi (nat_lt_of_ble rfl)
  have hdst32 : dst < 32 := Nat.lt_trans hdst_hi (nat_lt_of_ble rfl)
  have hne_s24 : srcSlot ≠ 24 := Nat.ne_of_lt hsrc_hi
  have hne_s29 : srcSlot ≠ 29 := Nat.ne_of_lt (Nat.lt_of_lt_of_le hsrc_hi (nat_le_of_ble rfl))
  have hne_d24 : dst ≠ 24 := Nat.ne_of_lt hdst_hi
  have ht24 : u.getD 24 0 = 0 := hc.getD_zero_b rfl rfl
  have ht29 : u.getD 29 0 = 0 := hc.getD_zero_b rfl rfl
  have hc1 := sCopy_runs (U := 32) (dst := 24) (src := srcSlot) (tmp := 29)
    (x := x) (u := u) (out := out) (peak := peak)
    hc.1 (nat_lt_of_ble rfl) hsrc32 (nat_lt_of_ble rfl) hne_s24.symm (nat_ne_of_beq rfl) hne_s29 ht29 (by omega)
  have hu0_sum : (u.set 24 s).sum ≤ u.sum + s := sum_set_le_add u 24 s
  have hc2 := sInc32_b (j := 24) (x := x) (u := u.set 24 s) (out := out)
    (peak := peak) hc1.len_out rfl (by omega)
  rw [getD_set_same32 hc.1 rfl, List.set_set] at hc2
  set u1 := u.set 24 (s + 1)
  have hu1_len : u1.length = 32 := by simp [u1, hc.1]
  have hu1_sum : u1.sum ≤ u.sum + (s + 1) := sum_set_le_add u 24 (s + 1)
  have hp1 : RepParams x W T u1 := hp.set_ne_b rfl _
  by_cases hsB : s + 1 < boundVal
  · have hsB' : u1.getD 24 0 < u1.getD boundReg 0 := by
      dsimp [u1]; rw [getD_set_same32 hc.1 rfl, hbReg_val u1 hp1]; exact hsB
    simp only [hsB, ↓reduceIte]
    obtain ⟨hld, hv_le⟩ := bLoadOrigTapeSymBit_runs isQ sndBit (B := B) (Q := Q)
      (srcSlot := 24) (nat_lt_of_ble rfl) hdst_lo (Nat.lt_trans hdst_hi (nat_lt_of_ble rfl)) hne_d24.symm
      (u := u1) (out := out) (peak := peak)
      ((hc.mono_b rfl).set_lt_b rfl _) hp1 (hw.set_ne_b rfl _)
      (by dsimp [u1]; rw [getD_set_same32 hc.1 rfl]; dsimp [M] at *; omega) (by omega)
    dsimp only [u1] at hld hv_le
    rw [getD_set_same32 hc.1 rfl, list_set_comm_ne u hne_d24.symm _ _] at hld
    rw [getD_set_same32 hc.1 rfl] at hv_le
    have hif2 := sIfLt_true (clearSlot 35 dst) hu1_len (nat_lt_of_ble rfl) hbReg_lt (by omega) hsB' hld
    have hclr := sClear32_b (j := 24) (x := x)
      (u := (u.set dst (symBit sndBit (tapeSlot M (if isQ then wst.2.2 else wst.2.1) (s + 1)))).set 24 (s + 1))
      (out := out) (peak := peak) hif2.len_out rfl hif2.sum_out
    rw [set_clear_other hne_d24 (hc.1 ▸ nat_lt_of_ble rfl) ht24] at hclr
    have hseq := sSeq_runs hc1 (sSeq_runs hc2 (sSeq_runs hif2 hclr))
    exact ⟨sSeq_runs hc1 (sSeq_runs hc2 (sSeq_runs hif2 hclr)), hv_le⟩
  · have hsB' : ¬(u1.getD 24 0 < u1.getD boundReg 0) := by
      dsimp [u1]; rw [getD_set_same32 hc.1 rfl, hbReg_val u1 hp1]; exact hsB
    simp only [hsB, ↓reduceIte]
    have hv0 : symBit sndBit (0, 0) = 0 := by cases sndBit <;> rfl
    rw [hv0]
    have hcd := sClear_runs (U := 32) (j := dst) (x := x) (u := u1) (out := out)
      (peak := peak) hu1_len hdst32 (by omega)
    rw [list_set_comm_ne u hne_d24.symm _ _] at hcd
    have hif2 := sIfLt_false (bLoadOrigTapeSymBit isQ sndBit 24 dst)
      hu1_len (nat_lt_of_ble rfl) hbReg_lt (by omega) hsB' hcd
    have hclr := sClear32_b (j := 24) (x := x)
      (u := (u.set dst 0).set 24 (s + 1)) (out := out) (peak := peak) hif2.len_out rfl hif2.sum_out
    rw [set_clear_other hne_d24 (hc.1 ▸ nat_lt_of_ble rfl) ht24] at hclr
    have hseq := sSeq_runs hc1 (sSeq_runs hc2 (sSeq_runs hif2 hclr))
    exact ⟨hseq.mono_s (by unfold GateStep; omega), Nat.zero_le B⟩

private theorem bLoadMutTapeSymBit_runs (isQ sndBit : Bool) {B Q opKind srcSlot dst : Nat}
    (hop : opKind < 5)
    (hsrc_hi : srcSlot < 24) (hdst_lo : 18 ≤ dst) (hdst_hi : dst < 24) (hne_sd : srcSlot ≠ dst)
    {x : Word} {W T : Nat} {wst : sWireState} {u : List Nat} {out : Word} {peak : Nat}
    (hc : CleanFrom 24 u) (hp : RepParams x W T u) (hw : RepWst B Q x W T wst u)
    (hs_lt : u.getD srcSlot 0 < 2 * ((2 * x.length + 1) + W + T + 1) + 1)
    (hsum : u.sum + 22 * B + 24 ≤ peak) :
    let M := (2 * x.length + 1) + W + T + 1
    let wt := if isQ then wst.2.2 else wst.2.1
    let v := symBit sndBit (tapeSlot M (mutTapeOfKind opKind wt) (u.getD srcSlot 0))
    SRuns 32 x (bLoadMutTapeSymBit isQ sndBit opKind srcSlot dst) u out (2 * GateStep B) peak
      (u.set dst v) out ∧ v ≤ B := by
  set M := (2 * x.length + 1) + W + T + 1
  have hM1 : 1 ≤ M := by dsimp [M]; omega
  set wt := if isQ then wst.2.2 else wst.2.1
  have hwt_sz : WellSizedTape M wt := by dsimp [wt]; cases isQ; exact hw.wt_sz; exact hw.qt_sz
  set s := u.getD srcSlot 0
  have hs_le_B : s ≤ B := by have := hw.bnd_basic.2; dsimp [M] at *; omega
  have hsrc32 : srcSlot < 32 := Nat.lt_trans hsrc_hi (nat_lt_of_ble rfl)
  have hdst32 : dst < 32 := Nat.lt_trans hdst_hi (nat_lt_of_ble rfl)
  have hdst25 : dst < 25 := Nat.lt_trans hdst_hi (nat_lt_of_ble rfl)
  have h5_32 : 5 < 32 := nat_lt_of_ble rfl
  have h7_32 : 7 < 32 := nat_lt_of_ble rfl
  have h10_32 : 10 < 32 := nat_lt_of_ble rfl
  have hc25 : CleanFrom 25 u := hc.mono_b rfl
  have ht24 : u.getD 24 0 = 0 := hc.getD_zero_b rfl rfl
  by_cases hop3 : opKind < 3
  · let ws : sWireSym := if opKind = 0 then (1, 1) else if opKind = 1 then (1, 0) else (0, 0)
    have hmut_eq : mutTapeOfKind opKind wt = sWireTapeWrite ws wt := by
      unfold mutTapeOfKind; dsimp [ws]
      rcases (by omega : opKind = 0 ∨ opKind = 1 ∨ opKind = 2) with rfl | rfl | rfl <;> rfl
    simp only [bLoadMutTapeSymBit, hop3, ↓reduceIte, hmut_eq, tapeSlot_write]
    by_cases hsM : s < M
    · have hsM' : u.getD srcSlot 0 < u.getD 5 0 := by rw [hp.r5]; exact hsM
      have hneM : s ≠ M := by omega
      simp only [hneM, ↓reduceIte]
      obtain ⟨hld, hv_le⟩ := bLoadOrigTapeSymBit_runs isQ sndBit (B := B) (Q := Q)
        (Nat.lt_trans hsrc_hi (nat_lt_of_ble rfl)) hdst_lo hdst25 hne_sd (out := out) (peak := peak) hc25 hp hw hs_lt (by omega)
      exact ⟨(sIfLt_true _ hc.1 hsrc32 h5_32 (by omega) hsM' hld).mono_s (gs_1_add_gs B), hv_le⟩
    · have hsM' : ¬(u.getD srcSlot 0 < u.getD 5 0) := by rw [hp.r5]; exact hsM
      by_cases hgtM : M < s
      · have hgtM' : u.getD 5 0 < u.getD srcSlot 0 := by rw [hp.r5]; exact hgtM
        have hneM : s ≠ M := by omega
        simp only [hneM, ↓reduceIte]
        obtain ⟨hld, hv_le⟩ := bLoadOrigTapeSymBit_runs isQ sndBit (B := B) (Q := Q)
          (Nat.lt_trans hsrc_hi (nat_lt_of_ble rfl)) hdst_lo hdst25 hne_sd (out := out) (peak := peak) hc25 hp hw hs_lt (by omega)
        exact ⟨(sIfLt_false _ hc.1 hsrc32 h5_32 (by omega) hsM'
          (sIfLt_true _ hc.1 h5_32 hsrc32 (by omega) hgtM' hld)).mono_s (gs_2_add_gs B), hv_le⟩
      · have heqM : s = M := by omega
        have hgtM' : ¬(u.getD 5 0 < u.getD srcSlot 0) := by rw [hp.r5]; omega
        simp only [heqM, ↓reduceIte]
        have hws_le : symBit sndBit ws ≤ 1 := by dsimp [ws, symBit]; split_ifs <;> omega
        have hsc := sSetConst_runs (symBit sndBit ws) (U := 32) (dst := dst) (x := x) (u := u)
          (out := out) (peak := peak) hc.1 hdst32 (by omega)
        exact ⟨(sIfLt_false _ hc.1 hsrc32 h5_32 (by omega) hsM'
          (sIfLt_false _ hc.1 h5_32 hsrc32 (by omega) hgtM' hsc)).mono_s
          (gs_const (c := 2) (by omega)),
          by have := hw.bnd_basic.1; omega⟩
  · by_cases hop_eq3 : opKind = 3
    · subst hop_eq3
      have hmut_eq : mutTapeOfKind 3 wt = sWireTapeRight wt := rfl
      simp only [bLoadMutTapeSymBit, hop3, ↓reduceIte, hmut_eq, tapeSlot_right hM1 hwt_sz hs_lt]
      by_cases hsM : s < M
      · have hsM' : u.getD srcSlot 0 < u.getD 5 0 := by rw [hp.r5]; exact hsM
        simp only [hsM, ↓reduceIte]
        by_cases hs1 : s < 1
        · have hs1' : u.getD srcSlot 0 < u.getD 10 0 := by rw [hp.r10]; exact hs1
          simp only [hs1, ↓reduceIte]
          obtain ⟨hld, hv_le⟩ := bLoadOrigTapeSymBit_runs isQ sndBit (B := B) (Q := Q)
            (srcSlot := 5) (nat_lt_of_ble rfl) hdst_lo hdst25 (by omega) (out := out) (peak := peak)
            hc25 hp hw (by rw [hp.r5]; dsimp [M] at *; omega) (by omega)
          rw [hp.r5] at hld hv_le
          exact ⟨(sIfLt_true _ hc.1 hsrc32 h5_32 (by omega) hsM'
            (sIfLt_true _ hc.1 hsrc32 h10_32 (by omega) hs1' hld)).mono_s (gs_2_add_gs B), hv_le⟩
        · have hs1' : ¬(u.getD srcSlot 0 < u.getD 10 0) := by rw [hp.r10]; exact hs1
          simp only [hs1, ↓reduceIte]
          obtain ⟨hseq, hv_le⟩ := bLoadMut_decStep isQ sndBit hsrc_hi hdst_lo hdst_hi hc hp hw (by omega) hs_lt hsum
          exact ⟨(sIfLt_true _ hc.1 hsrc32 h5_32 (by omega) hsM'
            (sIfLt_false _ hc.1 hsrc32 h10_32 (by omega) hs1' hseq)).mono_s (gs_mut_b hs_le_B), hv_le⟩
      · have hsM' : ¬(u.getD srcSlot 0 < u.getD 5 0) := by rw [hp.r5]; exact hsM
        simp only [hsM, ↓reduceIte]
        obtain ⟨hseq, hv_le⟩ := bLoadMut_incIfStep isQ sndBit hsrc_hi hdst_lo hdst_hi h7_32
          (fun _ hp' => hp'.r7) (Nat.le_refl _) hc hp hw hs_lt hsum
        rw [← apply_ite (symBit sndBit)] at hseq hv_le
        exact ⟨(sIfLt_false _ hc.1 hsrc32 h5_32 (by omega) hsM' hseq).mono_s (gs_mut_d hs_le_B), hv_le⟩
    · have hop4 : opKind = 4 := by omega
      subst hop4
      have hmut_eq : mutTapeOfKind 4 wt = sWireTapeLeft wt := rfl
      simp only [bLoadMutTapeSymBit, show ¬(4 < 3) from Nat.not_lt.mpr (nat_le_of_ble rfl), show ¬(4 = 3) from nat_ne_of_beq rfl,
        ↓reduceIte, hmut_eq, tapeSlot_left hM1 hwt_sz hs_lt]
      by_cases hsM : s < M
      · have hsM' : u.getD srcSlot 0 < u.getD 5 0 := by rw [hp.r5]; exact hsM
        simp only [hsM, ↓reduceIte]
        obtain ⟨hseq, hv_le⟩ := bLoadMut_incIfStep isQ sndBit hsrc_hi hdst_lo hdst_hi h5_32
          (fun _ hp' => hp'.r5) (by omega) hc hp hw hs_lt hsum
        rw [← apply_ite (symBit sndBit)] at hseq hv_le
        exact ⟨(sIfLt_true _ hc.1 hsrc32 h5_32 (by omega) hsM' hseq).mono_s (gs_mut_d hs_le_B), hv_le⟩
      · have hsM' : ¬(u.getD srcSlot 0 < u.getD 5 0) := by rw [hp.r5]; exact hsM
        simp only [hsM, ↓reduceIte]
        by_cases hgtM : M < s
        · have hgtM' : u.getD 5 0 < u.getD srcSlot 0 := by rw [hp.r5]; exact hgtM
          simp only [hgtM, ↓reduceIte]
          obtain ⟨hseq, hv_le⟩ := bLoadMut_decStep isQ sndBit hsrc_hi hdst_lo hdst_hi hc hp hw (by omega) hs_lt hsum
          exact ⟨(sIfLt_false _ hc.1 hsrc32 h5_32 (by omega) hsM'
            (sIfLt_true _ hc.1 h5_32 hsrc32 (by omega) hgtM' hseq)).mono_s (gs_mut_b hs_le_B), hv_le⟩
        · have hgtM' : ¬(u.getD 5 0 < u.getD srcSlot 0) := by rw [hp.r5]; exact hgtM
          simp only [hgtM, ↓reduceIte]
          obtain ⟨hld, hv_le⟩ := bLoadOrigTapeSymBit_runs isQ sndBit (B := B) (Q := Q)
            (srcSlot := 24) (nat_lt_of_ble rfl) hdst_lo hdst25 (by omega) (u := u) (out := out)
            (peak := peak) hc25 hp hw (by rw [ht24]; dsimp [M] at *; omega) (by omega)
          rw [ht24] at hld hv_le
          exact ⟨(sIfLt_false _ hc.1 hsrc32 h5_32 (by omega) hsM'
            (sIfLt_false _ hc.1 h5_32 hsrc32 (by omega) hgtM' hld)).mono_s (gs_2_add_gs B), hv_le⟩

attribute [irreducible] bLoadMutTapeSymBit

/-! ### Section 3D: Composite and Tableau Streaming Blocks -/

private theorem builderOut_false (hdr : Word) (gs : List sGateT) :
    BuilderOut false hdr gs = hdr := rfl

private theorem builderOut_nil (emit : Bool) (hdr : Word) :
    BuilderOut emit hdr [] = hdr := by cases emit <;> simp [BuilderOut]

private theorem oListSeq_range_runs {U : Nat} {x : Word} (N : Nat) (f : Nat → OBlock 1)
    (st : Nat → List Nat × Word) (c_step peak : Nat)
    (hl0 : (st 0).1.length = U) (hs0 : (st 0).1.sum ≤ peak)
    (hstep : ∀ i < N, SRuns U x (f i) (st i).1 (st i).2 c_step peak (st (i + 1)).1 (st (i + 1)).2) :
    SRuns U x (oListSeq ((List.range N).map f)) (st 0).1 (st 0).2 (N * c_step) peak
      (st N).1 (st N).2 := by
  have h := oListSeq_runs (List.range N) f st c_step peak hl0 hs0
    (fun i hi => by
      have hiN : i < N := by simpa using hi
      simpa using hstep i hiN)
  simpa using h

attribute [irreducible] BuilderOut OBlock.seq OBlock.nop sIfLt sForRange clearSlot regInc sDecOne
  readXBlock oListSeq bEmitMaybeWord bEmitMaybeClamped bEmitMaybeUnary sEmitAll sEmitAny

private def bEmitSymCodeMatches (emit : Bool) (eu1 eu2 : WireExpr) : OBlock 1 :=
  (sCopy 32 26 1 29).seq
    ((bEmitNot emit eu1).seq
      ((bEmitNot emit eu2).seq
        ((bEmitAnd emit eu1 (.regAdd 26 1)).seq
          ((bEmitAnd emit eu1 eu2).seq (clearSlot 35 26)))))

private theorem bEmitSymCodeMatches_runs (emit : Bool) {B : Nat} (eu1 eu2 : WireExpr)
    (hs1 : eu1.Safe 26) (hs2 : eu2.Safe 26)
    {x hdr : Word} {gs : List sGateT} {u : List Nat} {peak : Nat}
    (hc : CleanFrom 26 u) (hg : u.getD 1 0 = gs.length)
    (hg_le : gs.length + 4 ≤ B) (h1_le : eu1.eval u ≤ B) (h2_le : eu2.eval u ≤ B)
    (hsum : u.sum + 4 * B + 8 ≤ peak) :
    let r := sEmitSymCodeMatches gs (eu1.eval u, eu2.eval u)
    SRuns 32 x (bEmitSymCodeMatches emit eu1 eu2) u (BuilderOut emit hdr gs) (6 * GateStep B) peak
      (u.set 1 r.1.length) (BuilderOut emit hdr r.1) := by
  set g0 := gs.length
  have hg0_le : g0 + 4 ≤ B := hg_le
  have hcopy := sCopy32_b (dst := 26) (src := 1) (tmp := 29) (x := x) (u := u)
    (out := BuilderOut emit hdr gs) (peak := peak) hc.1 rfl (hc.getD_zero_b rfl rfl) (by rw [hg]; omega)
  rw [hg] at hcopy
  set u0 := u.set 26 g0
  have hc0 : CleanFrom 27 u0 := (hc.mono_b rfl).set_lt_b rfl g0
  have hu0_sum : u0.sum ≤ u.sum + g0 := sum_set_le_add u 26 g0
  have hu0_g : u0.getD 1 0 = g0 := by rw [getD_set_ne_b rfl]; exact hg
  have he1_0 : eu1.eval u0 = eu1.eval u := eu1.eval_set_ge hs1 (nat_le_of_ble rfl) g0
  have h1 := bEmitNot_runs emit (B := B) eu1 (hs1.mono_b rfl) (x := x) (hdr := hdr)
    (gs := gs) (u := u0) (peak := peak) hc0 hu0_g (by rw [he1_0]; exact h1_le) (by omega)
  rw [he1_0] at h1
  set r1 := sEmitNot gs (eu1.eval u)
  have hr1_len : r1.1.length = g0 + 1 ∧ r1.2 = g0 := ⟨by simp [r1, sEmitNot, g0], rfl⟩
  set u1 := u0.set 1 r1.1.length
  have hc1 : CleanFrom 27 u1 := hc0.set_lt_b rfl _
  have hu1_g : u1.getD 1 0 = r1.1.length := getD_set_same32 hc0.1 rfl _
  have hu1_sum : u1.sum ≤ u0.sum + 1 := sum_set1_add hc0 hu0_g hr1_len.1
  have he2_1 : eu2.eval u1 = eu2.eval u :=
    (eu2.eval_set_g hs2 _).trans (eu2.eval_set_ge hs2 (nat_le_of_ble rfl) g0)
  have h2 := bEmitNot_runs emit (B := B) eu2 (hs2.mono_b rfl) (x := x) (hdr := hdr)
    (gs := r1.1) (u := u1) (peak := peak) hc1 hu1_g (by rw [he2_1]; exact h2_le) (by omega)
  rw [he2_1] at h2
  set r2 := sEmitNot r1.1 (eu2.eval u)
  have hr2_len : r2.1.length = g0 + 2 ∧ r2.2 = g0 + 1 :=
    ⟨by simp [r2, sEmitNot, hr1_len.1], hr1_len.1⟩
  set u2 := u1.set 1 r2.1.length
  have hc2 : CleanFrom 27 u2 := hc1.set_lt_b rfl _
  have hu2_g : u2.getD 1 0 = r2.1.length := getD_set_same32 hc1.1 rfl _
  have hu2_sum : u2.sum ≤ u1.sum + 1 := sum_set1_add hc1 (hu1_g.trans hr1_len.1) hr2_len.1
  have hu2_26 : u2.getD 26 0 = g0 := by
    dsimp [u2, u1, u0]
    rw [getD_set_ne_b rfl, getD_set_ne_b rfl, getD_set_same32 hc.1 rfl]
  have he1_2 : eu1.eval u2 = eu1.eval u :=
    (eu1.eval_set_g hs1 _).trans ((eu1.eval_set_g hs1 _).trans he1_0)
  have h3 := bEmitAnd_runs emit (B := B) eu1 (.regAdd 26 1)
    (hs1.mono_b rfl) (safe_regAdd_b rfl) (x := x) (hdr := hdr) (gs := r2.1)
    (u := u2) (peak := peak) hc2 hu2_g (by rw [he1_2]; exact h1_le)
    (by dsimp [WireExpr.eval]; rw [hu2_26]; omega) (by omega)
  have he3b : (WireExpr.regAdd 26 1).eval u2 = r2.2 := by
    dsimp [WireExpr.eval]; rw [hu2_26, ← hr2_len.2]
  rw [he1_2, he3b] at h3
  set r3 := sEmitAnd r2.1 (eu1.eval u) r2.2
  have hr3_len : r3.1.length = g0 + 3 := by simp [r3, sEmitAnd, hr2_len.1]
  set u3 := u2.set 1 r3.1.length
  have hc3 : CleanFrom 27 u3 := hc2.set_lt_b rfl _
  have hu3_g : u3.getD 1 0 = r3.1.length := getD_set_same32 hc2.1 rfl _
  have hu3_sum : u3.sum ≤ u2.sum + 1 := sum_set1_add hc2 (hu2_g.trans hr2_len.1) hr3_len
  have he1_3 : eu1.eval u3 = eu1.eval u := (eu1.eval_set_g hs1 _).trans he1_2
  have he2_3 : eu2.eval u3 = eu2.eval u :=
    (eu2.eval_set_g hs2 _).trans ((eu2.eval_set_g hs2 _).trans he2_1)
  have h4 := bEmitAnd_runs emit (B := B) eu1 eu2 (hs1.mono_b rfl) (hs2.mono_b rfl)
    (x := x) (hdr := hdr) (gs := r3.1) (u := u3) (peak := peak) hc3 hu3_g
    (by rw [he1_3]; exact h1_le) (by rw [he2_3]; exact h2_le) (by omega)
  rw [he1_3, he2_3] at h4
  set r4 := sEmitAnd r3.1 (eu1.eval u) (eu2.eval u)
  have hclr := sClear32_b (j := 26) (x := x) (u := u3.set 1 r4.1.length)
    (out := BuilderOut emit hdr r4.1) (peak := peak) h4.len_out rfl h4.sum_out
  have hfin : (u3.set 1 r4.1.length).set 26 0 = u.set 1 r4.1.length := by
    dsimp only [u3, u2, u1, u0]
    rw [List.set_set, List.set_set, List.set_set]
    exact cf_set1_b hc _ _ rfl
  rw [hfin] at hclr
  have hall := sSeq_runs hcopy (sSeq_runs h1 (sSeq_runs h2 (sSeq_runs h3 (sSeq_runs h4 hclr))))
  exact hall.mono_s ((gs_4g (by omega)).trans (Nat.mul_le_mul_right _ (nat_le_of_ble rfl)))

attribute [irreducible] bEmitSymCodeMatches sEmitSymCodeMatches

private def codeOff (c : Nat) : Nat := if c = 0 then 0 else c + 1

private theorem symCodes_getD_eq (g0 c : Nat) (hc : c < 3) :
    [g0, g0 + 2, g0 + 3].getD c 0 = g0 + codeOff c := by
  rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl <;> rfl

private def bEmitCellGrid (Q : Nat) (emit : Bool) (baseReg : Nat) : OBlock 1 :=
  oListSeq ((List.range ((Q + 1) * 9)).map fun idx =>
    (bLoadStateWire Q (idx / 9) 24).seq
      ((bEmitAnd emit (.regAdd 24 0) (.regAdd baseReg (codeOff ((idx % 9) / 3)))).seq
        ((bEmitAnd emit (.regAdd baseReg (8 + 2 * idx))
          (.regAdd baseReg (4 + codeOff (idx % 3)))).seq
          (clearSlot 35 24))))

private theorem bEmitCellGrid_runs (Q : Nat) (emit : Bool) {B baseReg : Nat}
    (hb_lo : 18 ≤ baseReg) (hb_hi : baseReg < 24)
    {x hdr : Word} {W T : Nat} {wst : sWireState} {gs : List sGateT} {u : List Nat} {peak : Nat}
    (hc : CleanFrom 24 u) (hp : RepParams x W T u) (hw : RepWst B Q x W T wst u)
    (hg : u.getD 1 0 = gs.length)
    (hbase : gs.length = u.getD baseReg 0 + 8)
    (hg_le : gs.length + 2 * ((Q + 1) * 9) ≤ B)
    (hsum : u.sum + 6 * B + 16 ≤ peak) :
    let g0 := u.getD baseReg 0
    let wCodes := [g0, g0 + 2, g0 + 3]
    let qCodes := [g0 + 4, g0 + 6, g0 + 7]
    let r := sEmitCellGrid Q gs wst.1 wCodes qCodes
    SRuns 32 x (bEmitCellGrid Q emit baseReg) u (BuilderOut emit hdr gs)
      (((Q + 1) * 9) * (4 * GateStep B)) peak
      (u.set 1 r.1.length) (BuilderOut emit hdr r.1) := by
  set g0 := u.getD baseReg 0
  set wCodes := [g0, g0 + 2, g0 + 3]
  set qCodes := [g0 + 4, g0 + 6, g0 + 7]
  set nCells := (Q + 1) * 9
  let cellStep := fun (g : List sGateT) (idx : Nat) =>
    let r1 := sEmitAnd g (wst.1.getD (idx / 9) 0) (wCodes.getD ((idx % 9) / 3) 0)
    sEmitAnd r1.1 r1.2 (qCodes.getD (idx % 3) 0)
  let gsAt : Nat → List sGateT := fun k => (List.range k).foldl (fun g idx => (cellStep g idx).1) gs
  have hgsAt_len : ∀ k, (gsAt k).length = gs.length + 2 * k := by
    intro k; induction k with
    | zero => simp [gsAt]
    | succ k ih =>
        have hstep_eq : gsAt (k + 1) = (cellStep (gsAt k) k).1 := by
          dsimp [gsAt]; rw [List.range_succ, List.foldl_append]; rfl
        rw [hstep_eq]
        simp only [cellStep, sEmitAnd, List.length_append, List.length_singleton, ih]; omega
  let st : Nat → List Nat × Word := fun k =>
    (u.set 1 (gsAt k).length, BuilderOut emit hdr (gsAt k))
  have hst0 : st 0 = (u, BuilderOut emit hdr gs) := by
    dsimp [st, gsAt]; rw [set_eq_self_of_getD (hc.1 ▸ nat_lt_of_ble rfl) hg]
  have hstep : ∀ i < nCells,
      SRuns 32 x
        ((bLoadStateWire Q (i / 9) 24).seq
          ((bEmitAnd emit (.regAdd 24 0) (.regAdd baseReg (codeOff ((i % 9) / 3)))).seq
            ((bEmitAnd emit (.regAdd baseReg (8 + 2 * i))
              (.regAdd baseReg (4 + codeOff (i % 3)))).seq
              (clearSlot 35 24))))
        (st i).1 (st i).2 (4 * GateStep B) peak (st (i + 1)).1 (st (i + 1)).2 := by
    intro i hi
    set ui := u.set 1 (gsAt i).length
    have hui_c24 : CleanFrom 24 ui := hc.set_lt_b rfl _
    have hui_c25 : CleanFrom 25 ui := hui_c24.mono_b rfl
    have hui_sum : ui.sum ≤ u.sum + (gsAt i).length := sum_set_le_add u 1 _
    have hui_len_le : (gsAt i).length + 2 ≤ B := by rw [hgsAt_len]; omega
    have hui_b : ui.getD baseReg 0 = g0 := getD_set_ne (by omega) _
    have hq_lt : i / 9 < Q + 1 := by omega
    obtain ⟨hld, hsh_le⟩ := bLoadStateWire_runs (dst := 24) hq_lt (nat_le_of_ble rfl) (nat_lt_of_ble rfl)
      (u := ui) (out := BuilderOut emit hdr (gsAt i)) (peak := peak)
      hui_c25 (hp.set_ne_b rfl _) (hw.set_ne_b rfl _) (by omega)
    set u_a := ui.set 24 (wst.1.getD (i / 9) 0)
    have hua_c27 : CleanFrom 27 u_a := (hui_c25.mono_b rfl).set_lt_b rfl _
    have hua_sum : u_a.sum ≤ ui.sum + wst.1.getD (i / 9) 0 := sum_set_le_add ui 24 _
    have hua_g : u_a.getD 1 0 = (gsAt i).length :=
      (getD_set_ne_b rfl _).trans (getD_set_same32 hc.1 rfl _)
    have hua_24 : u_a.getD 24 0 = wst.1.getD (i / 9) 0 := getD_set_same32 hui_c24.1 rfl _
    have hua_b : u_a.getD baseReg 0 = g0 := (getD_set_ne (by omega) _).trans hui_b
    have hwc_eq : wCodes.getD ((i % 9) / 3) 0 = g0 + codeOff ((i % 9) / 3) :=
      symCodes_getD_eq g0 _ (by omega)
    have hwc_le : g0 + codeOff ((i % 9) / 3) ≤ B := by dsimp [codeOff]; split_ifs <;> omega
    have ha1 := bEmitAnd_runs emit (B := B) (.regAdd 24 0) (.regAdd baseReg (codeOff ((i % 9) / 3)))
      (safe_regAdd_b rfl) ⟨by omega, by omega⟩ (x := x) (hdr := hdr) (gs := gsAt i)
      (u := u_a) (peak := peak) hua_c27 hua_g
      (by dsimp [WireExpr.eval]; rw [hua_24]; exact hsh_le)
      (by dsimp [WireExpr.eval]; rw [hua_b]; exact hwc_le) (by omega)
    dsimp only [WireExpr.eval] at ha1
    rw [hua_24, hua_b, ← hwc_eq] at ha1
    set r1 := sEmitAnd (gsAt i) (wst.1.getD (i / 9) 0) (wCodes.getD ((i % 9) / 3) 0)
    have hr1_len : r1.1.length = (gsAt i).length + 1 ∧ r1.2 = g0 + (8 + 2 * i) :=
      ⟨by simp [r1, sEmitAnd], by change (gsAt i).length = _; rw [hgsAt_len, hbase]; omega⟩
    set u_b := u_a.set 1 r1.1.length
    have hub_c27 : CleanFrom 27 u_b := hua_c27.set_lt_b rfl _
    have hub_g : u_b.getD 1 0 = r1.1.length := getD_set_same32 hua_c27.1 rfl _
    have hub_sum : u_b.sum ≤ u_a.sum + 1 := sum_set1_add hua_c27 hua_g hr1_len.1
    have hub_b : u_b.getD baseReg 0 = g0 := (getD_set_ne (by omega) _).trans hua_b
    have hqc_eq : qCodes.getD (i % 3) 0 = g0 + (4 + codeOff (i % 3)) := by
      rcases (by omega : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2) with h | h | h <;>
        simp [qCodes, h, codeOff, Nat.add_assoc]
    have hqc_le : g0 + (4 + codeOff (i % 3)) ≤ B := by dsimp [codeOff]; split_ifs <;> omega
    have ha2 := bEmitAnd_runs emit (B := B) (.regAdd baseReg (8 + 2 * i))
      (.regAdd baseReg (4 + codeOff (i % 3)))
      ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (x := x) (hdr := hdr) (gs := r1.1)
      (u := u_b) (peak := peak) hub_c27 hub_g
      (by dsimp [WireExpr.eval]; rw [hub_b]; omega)
      (by dsimp [WireExpr.eval]; rw [hub_b]; exact hqc_le) (by omega)
    dsimp only [WireExpr.eval] at ha2
    rw [hub_b, ← hr1_len.2, ← hqc_eq] at ha2
    have hgs_next : (sEmitAnd r1.1 r1.2 (qCodes.getD (i % 3) 0)).1 = gsAt (i + 1) := by
      dsimp [gsAt]; rw [List.range_succ, List.foldl_append]; rfl
    rw [hgs_next] at ha2
    have hclr := sClear32_b (j := 24) (x := x) (u := u_b.set 1 (gsAt (i + 1)).length)
      (out := BuilderOut emit hdr (gsAt (i + 1))) (peak := peak) ha2.len_out rfl ha2.sum_out
    rw [show (u_b.set 1 (gsAt (i + 1)).length).set 24 0 = u.set 1 (gsAt (i + 1)).length from by
      dsimp only [u_b, u_a, ui]; rw [List.set_set]
      exact cf_set1_ow hc _ _ _ ⟨nat_le_of_ble rfl, nat_lt_of_ble rfl, nat_ne_of_beq rfl⟩] at hclr
    exact (sSeq_runs hld (sSeq_runs ha1 (sSeq_runs ha2 hclr))).mono_s (by unfold GateStep; omega)
  have hol := oListSeq_range_runs nCells
    (fun idx =>
      (bLoadStateWire Q (idx / 9) 24).seq
        ((bEmitAnd emit (.regAdd 24 0) (.regAdd baseReg (codeOff ((idx % 9) / 3)))).seq
          ((bEmitAnd emit (.regAdd baseReg (8 + 2 * idx))
            (.regAdd baseReg (4 + codeOff (idx % 3)))).seq
            (clearSlot 35 24))))
    st (4 * GateStep B) peak (by rw [hst0]; exact hc.1) (by rw [hst0]; dsimp only; omega) hstep
  rw [hst0] at hol
  dsimp only [st] at hol
  have hspec := (sEmitList_range_fixed gs nCells 2 1 cellStep
    (fun g idx _ => by simp [cellStep, sEmitAnd])).1
  have hcg_eq : (sEmitCellGrid Q gs wst.1 wCodes qCodes).1 = gsAt nCells := by
    unfold sEmitCellGrid; change (sEmitList gs (List.range nCells) cellStep).1 = _
    rw [hspec]
  rw [← hcg_eq] at hol
  exact hol

attribute [irreducible] bEmitCellGrid sEmitCellGrid

private def bEmitStaticAny (emit : Bool) (baseReg startOff : Nat) (elemOff : Nat → Nat) (N : Nat) :
    OBlock 1 :=
  oListSeq ((List.range N).map fun idx =>
    bEmitOr emit
      (if idx = 0 then .const 0 else .regAdd baseReg (startOff + 4 * idx - 1))
      (.regAdd baseReg (elemOff idx)))

private theorem bEmitStaticAny_runs (emit : Bool) {B baseReg startOff : Nat}
    (elemOff : Nat → Nat) (N : Nat)
    (hb_hi : baseReg < 26) (hb_ne1 : baseReg ≠ 1)
    {x hdr : Word} {gs : List sGateT} {u : List Nat} {peak : Nat}
    (hc : CleanFrom 26 u) (hg : u.getD 1 0 = gs.length)
    (hstart : gs.length = u.getD baseReg 0 + startOff)
    (hg_le : gs.length + 4 * N ≤ B)
    (helem_le : ∀ idx < N, u.getD baseReg 0 + elemOff idx ≤ B)
    (hsum : u.sum + 5 * B + 16 ≤ peak) :
    let us := (List.range N).map (fun idx => u.getD baseReg 0 + elemOff idx)
    let r := sEmitAny gs us
    SRuns 32 x (bEmitStaticAny emit baseReg startOff elemOff N) u (BuilderOut emit hdr gs)
      (N * (5 * GateStep B)) peak
      (u.set 1 r.1.length) (BuilderOut emit hdr r.1) := by
  set bval := u.getD baseReg 0
  let f := fun idx => bval + elemOff idx
  let gsAt : Nat → List sGateT := fun k =>
    (List.range k).foldl (fun g i => (sEmitOr g (if i = 0 then 0 else gs.length + 4 * i - 1) (f i)).1) gs
  have hgsAt_len : ∀ k, (gsAt k).length = gs.length + 4 * k := by
    intro k; induction k with
    | zero => simp [gsAt]
    | succ k ih =>
        have hstep_eq : gsAt (k + 1) = (sEmitOr (gsAt k) (if k = 0 then 0 else gs.length + 4 * k - 1) (f k)).1 := by
          dsimp [gsAt]; rw [List.range_succ, List.foldl_append]; rfl
        rw [hstep_eq, (sEmitOr_len _ _ _).1, ih]; omega
  let st : Nat → List Nat × Word := fun k =>
    (u.set 1 (gsAt k).length, BuilderOut emit hdr (gsAt k))
  have hst0 : st 0 = (u, BuilderOut emit hdr gs) := by
    dsimp [st, gsAt]; rw [set_eq_self_of_getD (hc.1 ▸ nat_lt_of_ble rfl) hg]
  have hstep : ∀ i < N,
      SRuns 32 x
        (bEmitOr emit
          (if i = 0 then .const 0 else .regAdd baseReg (startOff + 4 * i - 1))
          (.regAdd baseReg (elemOff i)))
        (st i).1 (st i).2 (5 * GateStep B) peak (st (i + 1)).1 (st (i + 1)).2 := by
    intro i hi
    set ui := u.set 1 (gsAt i).length
    have hui_c26 : CleanFrom 26 ui := hc.set_lt_b rfl _
    have hui_sum : ui.sum ≤ u.sum + (gsAt i).length := sum_set_le_add u 1 _
    have hui_g : ui.getD 1 0 = (gsAt i).length := getD_set_same32 hc.1 rfl _
    have hui_b : ui.getD baseReg 0 = bval := getD_set_ne hb_ne1 _
    have hgs_le : (gsAt i).length + 4 ≤ B := by rw [hgsAt_len]; omega
    let eu : WireExpr := if i = 0 then .const 0 else .regAdd baseReg (startOff + 4 * i - 1)
    have hsu : eu.Safe 26 := by dsimp [eu]; split_ifs <;> [trivial; exact ⟨hb_hi, hb_ne1⟩]
    have heu_eq : eu.eval ui = (if i = 0 then 0 else gs.length + 4 * i - 1) := by
      dsimp [eu]; split_ifs with hi0
      · rfl
      · dsimp [WireExpr.eval]; rw [hui_b, hstart]; omega
    have hev_eq : (WireExpr.regAdd baseReg (elemOff i)).eval ui = f i := by
      dsimp [WireExpr.eval, f]; rw [hui_b]
    have hor := bEmitOr_runs emit (B := B) eu (.regAdd baseReg (elemOff i))
      hsu ⟨hb_hi, hb_ne1⟩ (x := x) (hdr := hdr) (gs := gsAt i) (u := ui) (peak := peak)
      hui_c26 hui_g hgs_le (by rw [heu_eq]; split_ifs <;> omega)
      (by rw [hev_eq]; exact helem_le i hi) (by omega)
    rw [heu_eq, hev_eq] at hor
    have hnext : (sEmitOr (gsAt i) (if i = 0 then 0 else gs.length + 4 * i - 1) (f i)).1 =
        gsAt (i + 1) := by
      dsimp [gsAt]; rw [List.range_succ, List.foldl_append]; rfl
    have hu_set : ui.set 1 (gsAt (i + 1)).length = u.set 1 (gsAt (i + 1)).length := by
      dsimp [ui]; rw [List.set_set]
    dsimp only at hor
    rw [hnext, hu_set] at hor
    exact hor
  have hol := oListSeq_range_runs N
    (fun idx => bEmitOr emit
      (if idx = 0 then .const 0 else .regAdd baseReg (startOff + 4 * idx - 1))
      (.regAdd baseReg (elemOff idx)))
    st (5 * GateStep B) peak (by rw [hst0]; exact hc.1) (by rw [hst0]; dsimp only; omega) hstep
  rw [hst0] at hol
  dsimp only [st, gsAt] at hol
  have hany_eq := (sEmitAny_map_range gs N f).1
  rw [← hany_eq] at hol
  exact hol

attribute [irreducible] bEmitStaticAny

private theorem sEmitInput_len (vc : Nat) (gs : List sGateT) (i : Nat) :
    (sEmitInput vc gs i).1.length = gs.length + 1 ∧ (sEmitInput vc gs i).2 = gs.length := by
  unfold sEmitInput; split_ifs <;> simp

private theorem sEmitNot_len (gs : List sGateT) (u : Nat) :
    (sEmitNot gs u).1.length = gs.length + 1 ∧ (sEmitNot gs u).2 = gs.length := by
  simp [sEmitNot]

private theorem sEmitAnd_len (gs : List sGateT) (u v : Nat) :
    (sEmitAnd gs u v).1.length = gs.length + 1 ∧ (sEmitAnd gs u v).2 = gs.length := by
  simp [sEmitAnd]

private theorem sEmitOracle_eq (gs : List sGateT) (us : List Nat) :
    sEmitOracle gs us = (gs ++ [(5, 0, 0, us.map (sClampIdx gs.length))], gs.length) := rfl

private theorem sEmitOracle_len (gs : List sGateT) (us : List Nat) :
    (sEmitOracle gs us).1.length = gs.length + 1 ∧ (sEmitOracle gs us).2 = gs.length := by
  simp [sEmitOracle]

private theorem sEmitList_fst_eq_foldl {α β : Type*} (gs : List sGateT) (xs : List α)
    (step : List sGateT → α → List sGateT × β) :
    (sEmitList gs xs step).1 = xs.foldl (fun g a => (step g a).1) gs := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton ys y ih =>
      rw [sEmitList_snoc]; dsimp only
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ih]

private theorem bEmitStaticList_runs (N stride off costStep : Nat)
    (blk : Nat → OBlock 1)
    (step : List sGateT → Nat → List sGateT × Nat)
    {emit : Bool} {x hdr : Word} {gs : List sGateT} {u : List Nat} {peak : Nat}
    (hlen : u.length = 32) (hg : u.getD 1 0 = gs.length) (hsum0 : u.sum ≤ peak)
    (hstride : ∀ g i, i < N → (step g i).1.length = g.length + stride ∧ (step g i).2 = g.length + off)
    (hblk : ∀ g i, i < N → g.length = gs.length + stride * i →
      SRuns 32 x (blk i) (u.set 1 g.length) (BuilderOut emit hdr g) costStep peak
        (u.set 1 (step g i).1.length) (BuilderOut emit hdr (step g i).1)) :
    let r := sEmitList gs (List.range N) step
    SRuns 32 x (oListSeq ((List.range N).map blk)) u (BuilderOut emit hdr gs) (N * costStep) peak
      (u.set 1 r.1.length) (BuilderOut emit hdr r.1) ∧
    r.1.length = gs.length + stride * N ∧
    r.2 = (List.range N).map (fun i => gs.length + stride * i + off) := by
  let gsAt : Nat → List sGateT := fun k => (List.range k).foldl (fun g i => (step g i).1) gs
  have hgsAt_len : ∀ k ≤ N, (gsAt k).length = gs.length + stride * k := by
    intro k hk; induction k with
    | zero => simp [gsAt]
    | succ k ih =>
        have hstep_eq : gsAt (k + 1) = (step (gsAt k) k).1 := by
          dsimp [gsAt]; rw [List.range_succ, List.foldl_append]; rfl
        rw [hstep_eq, (hstride (gsAt k) k (by omega)).1, ih (by omega), Nat.mul_succ]; omega
  let st : Nat → List Nat × Word := fun k =>
    (u.set 1 (gsAt k).length, BuilderOut emit hdr (gsAt k))
  have hst0 : st 0 = (u, BuilderOut emit hdr gs) := by
    dsimp [st, gsAt]; rw [set_eq_self_of_getD (hlen ▸ by decide) hg]
  have hstep : ∀ i < N,
      SRuns 32 x (blk i) (st i).1 (st i).2 costStep peak (st (i + 1)).1 (st (i + 1)).2 := by
    intro i hi
    have hb := hblk (gsAt i) i hi (hgsAt_len i (by omega))
    have hnext : (step (gsAt i) i).1 = gsAt (i + 1) := by
      dsimp [gsAt]; rw [List.range_succ, List.foldl_append]; rfl
    rw [hnext] at hb; exact hb
  have hol := oListSeq_range_runs N blk st costStep peak
    (by rw [hst0]; exact hlen) (by rw [hst0]; exact hsum0) hstep
  rw [hst0] at hol
  dsimp only [st] at hol
  have hspec := sEmitList_range_fixed gs N stride off step hstride
  have hr1_eq : (sEmitList gs (List.range N) step).1 = gsAt N := by rw [hspec.1]
  have hr2_eq : (sEmitList gs (List.range N) step).2 =
      (List.range N).map (fun i => gs.length + stride * i + off) := by rw [hspec.1]
  rw [← hr1_eq] at hol
  exact ⟨hol, by rw [hr1_eq, hgsAt_len N (Nat.le_refl N)], hr2_eq⟩

private theorem sEmitSymMux_eq (gs : List sGateT) (c : Nat) (wt wf : sWireSym) :
    sEmitSymMux gs c wt wf =
      let r1 := sEmitMux gs c wt.1 wf.1
      let r2 := sEmitMux r1.1 c wt.2 wf.2
      (r2.1, (r1.2, r2.2)) := rfl

attribute [irreducible] sEmitInput sEmitNot sEmitAnd sEmitOracle sEmitList sEmitSymMux

private def bEmitStaticMuxMask (emit : Bool) (accTable : List Bool) (baseReg N : Nat) : OBlock 1 :=
  oListSeq ((List.range N).map fun idx =>
    bEmitMux emit (.const (if accTable.getD idx false then 1 else 0))
      (.regAdd baseReg (9 + 2 * idx)) (.const 0))

private theorem bEmitStaticMuxMask_runs (emit : Bool) (accTable : List Bool)
    {B baseReg N g0 : Nat} (hb_lo : 18 ≤ baseReg) (hb_hi : baseReg < 25)
    {x hdr : Word} {gs : List sGateT} {cellWires : List Nat} {u : List Nat} {peak : Nat}
    (hc : CleanFrom 25 u) (hg : u.getD 1 0 = gs.length) (hb : u.getD baseReg 0 = g0)
    (hg_len : gs.length = g0 + 8 + 2 * N)
    (hg_le : gs.length + 7 * N ≤ B)
    (hcw : ∀ i < N, cellWires.getD i 0 = g0 + (9 + 2 * i))
    (hsum : u.sum + 6 * B + 16 ≤ peak) :
    let r := sEmitList gs (List.range N) fun g idx =>
      sEmitMux g (if accTable.getD idx false then 1 else 0) (cellWires.getD idx 0) 0
    SRuns 32 x (bEmitStaticMuxMask emit accTable baseReg N) u (BuilderOut emit hdr gs)
      (N * (10 * GateStep B)) peak (u.set 1 r.1.length) (BuilderOut emit hdr r.1) ∧
    r.1.length = g0 + 8 + 9 * N ∧
    r.2 = (List.range N).map (fun idx => g0 + (8 + 2 * N + 7 * idx + 6)) := by
  obtain ⟨hruns, h1, h2⟩ := bEmitStaticList_runs N 7 6 (10 * GateStep B)
    (fun idx => bEmitMux emit (.const (if accTable.getD idx false then 1 else 0))
      (.regAdd baseReg (9 + 2 * idx)) (.const 0))
    (fun g idx => sEmitMux g (if accTable.getD idx false then 1 else 0) (cellWires.getD idx 0) 0)
    (emit := emit) (x := x) (hdr := hdr) (gs := gs) (u := u) (peak := peak)
    hc.1 hg (by omega)
    (fun g _ _ => sEmitMux_len g _ _ _)
    (fun g i hi hglen => by
      set ui := u.set 1 g.length
      have hui_c25 : CleanFrom 25 ui := hc.set_lt (by decide) _
      have hui_g : ui.getD 1 0 = g.length := getD_set_same (hc.1 ▸ by decide) _
      have hui_b : ui.getD baseReg 0 = g0 := by
        dsimp [ui]; rw [getD_set_ne (by omega)]; exact hb
      have hui_sum : ui.sum ≤ u.sum + g.length := sum_set_le_add u 1 _
      have hm := bEmitMux_runs emit (B := B)
        (.const (if accTable.getD i false then 1 else 0)) (.regAdd baseReg (9 + 2 * i)) (.const 0)
        trivial ⟨by omega, by omega⟩ trivial (x := x) (hdr := hdr) (gs := g)
        (u := ui) (peak := peak) hui_c25 hui_g (by rw [hglen]; omega)
        (by dsimp [WireExpr.eval]; split_ifs <;> omega)
        (by dsimp [WireExpr.eval]; rw [hui_b, hg_len] at *; omega)
        (by dsimp [WireExpr.eval]; omega) (by rw [hglen] at hui_sum; omega)
      have het : (WireExpr.regAdd baseReg (9 + 2 * i)).eval ui = cellWires.getD i 0 := by
        dsimp [WireExpr.eval]; rw [hui_b, hcw i hi]
      rw [het] at hm
      dsimp only [WireExpr.eval] at hm
      have hus : ui.set 1 (sEmitMux g (if accTable.getD i false then 1 else 0) (cellWires.getD i 0) 0).1.length =
          u.set 1 (sEmitMux g (if accTable.getD i false then 1 else 0) (cellWires.getD i 0) 0).1.length := by
        dsimp [ui]; rw [List.set_set]
      rw [hus] at hm; exact hm)
  refine ⟨hruns, by rw [h1, hg_len]; omega, ?_⟩
  rw [h2]; refine List.map_congr_left fun idx _ => ?_; rw [hg_len]; omega

attribute [irreducible] bEmitStaticMuxMask

private def bEmitStepPreamble (Q : Nat) (emit : Bool) : OBlock 1 :=
  (sCopy 32 19 1 29).seq
    (((bLoadOrigTapeSymBit false false 5 20).seq
      ((bLoadOrigTapeSymBit false true 5 21).seq
        (bEmitSymCodeMatches emit (.regAdd 20 0) (.regAdd 21 0)))).seq
      (((bLoadOrigTapeSymBit true false 5 22).seq
        ((bLoadOrigTapeSymBit true true 5 23).seq
          (bEmitSymCodeMatches emit (.regAdd 22 0) (.regAdd 23 0)))).seq
        ((clearSlot 35 22).seq
          ((clearSlot 35 23).seq
            (bEmitCellGrid Q emit 19)))))

private theorem preamble_load_match_sym (isQ emit : Bool) {B Q dst1 dst2 : Nat}
    {x hdr : Word} {W T : Nat} {wst : sWireState} {gs : List sGateT} {u : List Nat} {peak : Nat}
    (hc : CleanFrom dst1 u) (hp : RepParams x W T u) (hw : RepWst B Q x W T wst u)
    (h18_1 : 18 ≤ dst1) (h1_25 : dst1 < 25) (h18_2 : 18 ≤ dst2) (h2_25 : dst2 < 25)
    (h12 : dst1 < dst2) (h1_26 : dst2 < 26)
    (hg : u.getD 1 0 = gs.length)
    (hg_le : gs.length + 4 ≤ B) (hsum : u.sum + 21 * B + 20 ≤ peak) :
    let sym := if isQ then wst.2.2.2.1 else wst.2.1.2.1
    let r := sEmitSymCodeMatches gs sym
    SRuns 32 x
      ((bLoadOrigTapeSymBit isQ false 5 dst1).seq
        ((bLoadOrigTapeSymBit isQ true 5 dst2).seq
          (bEmitSymCodeMatches emit (.regAdd dst1 0) (.regAdd dst2 0))))
      u (BuilderOut emit hdr gs) (8 * GateStep B) peak
      (((u.set dst1 sym.1).set dst2 sym.2).set 1 r.1.length) (BuilderOut emit hdr r.1) ∧
    sym.1 ≤ B ∧ sym.2 ≤ B := by
  have hM_lt : (2 * x.length + 1) + W + T + 1 < 2 * ((2 * x.length + 1) + W + T + 1) + 1 := by omega
  have ht_eq : ∀ K, tapeSlot K (if isQ then wst.2.2 else wst.2.1) K =
      (if isQ then wst.2.2.2.1 else wst.2.1.2.1) := fun _ => by cases isQ <;> simp [tapeSlot]
  have hd1_32 : dst1 < 32 := Nat.lt_trans h1_25 (nat_lt_of_ble rfl)
  have hd2_32 : dst2 < 32 := Nat.lt_trans h2_25 (nat_lt_of_ble rfl)
  obtain ⟨hl1, hw1⟩ := bLoadOrigTapeSymBit_runs isQ false (B := B) (Q := Q)
    (srcSlot := 5) (dst := dst1) (nat_lt_of_ble rfl) h18_1 h1_25 (by omega)
    (u := u) (out := BuilderOut emit hdr gs) (peak := peak)
    (hc.mono (by omega)) hp hw (by rw [hp.r5]; exact hM_lt) (by omega)
  rw [hp.r5, ht_eq] at hl1 hw1
  set s1 := (if isQ then wst.2.2.2.1 else wst.2.1.2.1).1
  set s2 := (if isQ then wst.2.2.2.1 else wst.2.1.2.1).2
  have hs1_B : s1 ≤ B := by dsimp only [symBit] at hw1; exact hw1
  change SRuns 32 x _ u _ _ _ (u.set dst1 s1) _ at hl1
  have hu1_sum : (u.set dst1 s1).sum ≤ u.sum + s1 := sum_set_le_add u dst1 s1
  obtain ⟨hl2, hw2⟩ := bLoadOrigTapeSymBit_runs isQ true (B := B) (Q := Q)
    (srcSlot := 5) (dst := dst2) (nat_lt_of_ble rfl) h18_2 h2_25 (by omega)
    (u := u.set dst1 s1) (out := BuilderOut emit hdr gs) (peak := peak)
    ((hc.mono (by omega)).set_lt (by omega) _) (hp.set_ne (by omega) _) (hw.set_ne (by omega) _)
    (by rw [getD_set_ne (by omega), hp.r5]; exact hM_lt) (by omega)
  rw [getD_set_ne (by omega), hp.r5, ht_eq] at hl2 hw2
  have hs2_B : s2 ≤ B := by dsimp only [symBit] at hw2; exact hw2
  change SRuns 32 x _ (u.set dst1 s1) _ _ _ ((u.set dst1 s1).set dst2 s2) _ at hl2
  set u2 := (u.set dst1 s1).set dst2 s2
  have hu2_sum : u2.sum ≤ u.sum + s1 + s2 := by
    have := sum_set_le_add (u.set dst1 s1) dst2 s2; dsimp only [u2]; omega
  have hu2_g : u2.getD 1 0 = gs.length := by dsimp [u2]; rw [getD_set_ne (by omega), getD_set_ne (by omega), hg]
  have hu2_d1 : u2.getD dst1 0 = s1 := by
    dsimp [u2]; rw [getD_set_ne (by omega), getD_set_same (hc.1 ▸ hd1_32)]
  have hu2_d2 : u2.getD dst2 0 = s2 := getD_set_same ((List.length_set ..).trans hc.1 ▸ hd2_32) s2
  have hscm := bEmitSymCodeMatches_runs emit (B := B) (.regAdd dst1 0) (.regAdd dst2 0)
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (x := x) (hdr := hdr) (gs := gs)
    (u := u2) (peak := peak)
    (((hc.mono (by omega : dst1 ≤ 26)).set_lt (Nat.lt_trans h1_25 (by decide)) s1).set_lt h1_26 s2)
    hu2_g hg_le (by dsimp [WireExpr.eval]; rw [hu2_d1]; exact hs1_B) (by dsimp [WireExpr.eval]; rw [hu2_d2]; exact hs2_B)
    (by omega)
  have he_p : ((WireExpr.regAdd dst1 0).eval u2, (WireExpr.regAdd dst2 0).eval u2) =
      (if isQ then wst.2.2.2.1 else wst.2.1.2.1) := by
    dsimp [WireExpr.eval]; rw [hu2_d1, hu2_d2]
  rw [he_p] at hscm
  exact ⟨(sSeq_runs hl1 (sSeq_runs hl2 hscm)).mono_s (by omega), hw1, hw2⟩

private theorem bEmitStepPreamble_runs (Q : Nat) (emit : Bool)
    {B : Nat} {x hdr : Word} {W T : Nat} {wst : sWireState} {gs : List sGateT}
    {u : List Nat} {peak : Nat}
    (hc : CleanFrom 19 u) (hp : RepParams x W T u) (hw : RepWst B Q x W T wst u)
    (hg : u.getD 1 0 = gs.length)
    (hg_le : gs.length + 8 + 2 * ((Q + 1) * 9) ≤ B)
    (hsum : u.sum + 26 * B + 32 ≤ peak) :
    let r1 := sEmitSymCodeMatches gs wst.2.1.2.1
    let r2 := sEmitSymCodeMatches r1.1 wst.2.2.2.1
    let r3 := sEmitCellGrid Q r2.1 wst.1 r1.2 r2.2
    let u_out := (((u.set 19 gs.length).set 20 wst.2.1.2.1.1).set 21 wst.2.1.2.1.2).set 1 r3.1.length
    SRuns 32 x (bEmitStepPreamble Q emit) u (BuilderOut emit hdr gs)
      ((20 + 4 * ((Q + 1) * 9)) * GateStep B) peak u_out (BuilderOut emit hdr r3.1) ∧
    wst.2.1.2.1.1 ≤ B ∧ wst.2.1.2.1.2 ≤ B ∧
    r3.1.length = gs.length + 8 + 2 * ((Q + 1) * 9) ∧
    (∀ i < (Q + 1) * 9, r3.2.getD i 0 = gs.length + (9 + 2 * i)) := by
  set g0 := gs.length
  have hcp := sCopy32_b (dst := 19) (src := 1) (tmp := 29) (x := x) (u := u)
    (out := BuilderOut emit hdr gs) (peak := peak) hc.1 rfl (hc.getD_zero_b rfl rfl) (by rw [hg]; omega)
  rw [hg] at hcp
  set u0 := u.set 19 g0
  have hu0_sum : u0.sum ≤ u.sum + g0 := sum_set_le_add u 19 g0
  obtain ⟨hpartW, hw1_le, hw2_le⟩ := preamble_load_match_sym false emit (B := B) (Q := Q) (dst1 := 20) (dst2 := 21)
    ((hc.mono_b rfl).set_lt_b rfl _) (hp.set_ne_b rfl _) (hw.set_ne_b rfl _)
    (nat_le_of_ble rfl) (nat_lt_of_ble rfl) (nat_le_of_ble rfl) (nat_lt_of_ble rfl)
    (nat_lt_of_ble rfl) (nat_lt_of_ble rfl) (u := u0) (peak := peak)
    ((getD_set_ne_b rfl _).trans hg) (by omega) (by dsimp [g0] at *; omega)
  simp only [Bool.false_eq_true, ↓reduceIte] at hpartW hw1_le hw2_le
  set r1 := sEmitSymCodeMatches gs wst.2.1.2.1
  have hr1_spec := sEmitSymCodeMatches_spec gs wst.2.1.2.1
  have hr1_len : r1.1.length = gs.length + 4 := hr1_spec.1
  have hr1_B : r1.1.length ≤ B := by dsimp [g0] at hg_le; rw [hr1_len]; omega
  set u2 := ((u0.set 20 wst.2.1.2.1.1).set 21 wst.2.1.2.1.2)
  set u3 := u2.set 1 r1.1.length
  have hu2_c22 : CleanFrom 22 u2 := (((hc.mono_b rfl).set_lt_b rfl _).set_lt_b rfl _).set_lt_b rfl _
  have hu2_sum : u2.sum ≤ u.sum + 3 * B := by
    have s1 := sum_set_le_add u0 20 wst.2.1.2.1.1
    have s2 := sum_set_le_add (u0.set 20 wst.2.1.2.1.1) 21 wst.2.1.2.1.2
    dsimp [u2]; omega
  have hu3_sum : u3.sum ≤ u.sum + 4 * B := by
    have := sum_set_le_add u2 1 r1.1.length; dsimp [u3]; omega
  have hp3 : RepParams x W T u3 := (((hp.set_ne_b rfl _).set_ne_b rfl _).set_ne_b rfl _).set_ne_b rfl _
  have hw3 : RepWst B Q x W T wst u3 := (((hw.set_ne_b rfl _).set_ne_b rfl _).set_ne_b rfl _).set_ne_b rfl _
  obtain ⟨hpartQ, _, _⟩ := preamble_load_match_sym true emit (B := B) (Q := Q) (dst1 := 22) (dst2 := 23)
    (hu2_c22.set_lt_b rfl _) hp3 hw3
    (nat_le_of_ble rfl) (nat_lt_of_ble rfl) (nat_le_of_ble rfl) (nat_lt_of_ble rfl)
    (nat_lt_of_ble rfl) (nat_lt_of_ble rfl) (u := u3) (peak := peak)
    (getD_set_same32 hu2_c22.1 rfl _) (by rw [hr1_len]; omega) (by omega)
  simp only [↓reduceIte] at hpartQ
  set r2 := sEmitSymCodeMatches r1.1 wst.2.2.2.1
  have hr2_spec := sEmitSymCodeMatches_spec r1.1 wst.2.2.2.1
  set u5 := (u3.set 22 wst.2.2.2.1.1).set 23 wst.2.2.2.1.2
  have hc22 := sClear32_b (j := 22) (x := x) (u := u5.set 1 r2.1.length)
    (out := BuilderOut emit hdr r2.1) (peak := peak) hpartQ.len_out rfl hpartQ.sum_out
  have hc23 := sClear32_b (j := 23) (x := x) (u := (u5.set 1 r2.1.length).set 22 0)
    (out := BuilderOut emit hdr r2.1) (peak := peak) hc22.len_out rfl hc22.sum_out
  have hu6_eq : ((u5.set 1 r2.1.length).set 22 0).set 23 0 = u2.set 1 r2.1.length :=
    cf_set2_ow hu2_c22 r1.1.length _ _ r2.1.length
      ⟨nat_le_of_ble rfl, nat_le_of_ble rfl, nat_lt_of_ble rfl, nat_lt_of_ble rfl,
       nat_ne_of_beq rfl, nat_ne_of_beq rfl, nat_ne_of_beq rfl⟩
  rw [hu6_eq] at hc23
  set u6 := u2.set 1 r2.1.length
  have hu6_19 : u6.getD 19 0 = g0 := by
    dsimp [u6, u2, u0]; rw [getD_set3_ne_b rfl rfl rfl, getD_set_same32 hc.1 rfl]
  have h2len : r2.1.length = gs.length + 8 := by rw [hr2_spec.1, hr1_spec.1, Nat.add_assoc]
  have hr2_B : r2.1.length ≤ B := by dsimp [g0] at hg_le; rw [h2len]; omega
  have hu6_sum : u6.sum ≤ u.sum + 4 * B := by have := sum_set_le_add u2 1 r2.1.length; dsimp [u6]; omega
  have hcg := bEmitCellGrid_runs Q emit (B := B) (baseReg := 19) (nat_le_of_ble rfl) (nat_lt_of_ble rfl)
    (hdr := hdr) (gs := r2.1) (u := u6) (peak := peak) ((hu2_c22.set_lt_b rfl _).mono_b rfl)
    (((hp.set_ne_b rfl _).set_ne_b rfl _).set_ne_b rfl _ |>.set_ne_b rfl _)
    (((hw.set_ne_b rfl _).set_ne_b rfl _).set_ne_b rfl _ |>.set_ne_b rfl _)
    (getD_set_same32 hu2_c22.1 rfl _) (by rw [hu6_19, h2len]) (by rw [h2len]; exact hg_le) (by omega)
  have hcodes_eq : [u6.getD 19 0, u6.getD 19 0 + 2, u6.getD 19 0 + 3] = r1.2 ∧
      [u6.getD 19 0 + 4, u6.getD 19 0 + 6, u6.getD 19 0 + 7] = r2.2 := by
    rw [hu6_19, hr1_spec.2, hr2_spec.2, hr1_spec.1]; dsimp only [g0]; exact ⟨rfl, by simp [Nat.add_assoc]⟩
  dsimp only at hcg; rw [hcodes_eq.1, hcodes_eq.2] at hcg
  set r3 := sEmitCellGrid Q r2.1 wst.1 r1.2 r2.2
  rw [show u6.set 1 r3.1.length = u2.set 1 r3.1.length from by dsimp [u6]; rw [List.set_set]] at hcg
  have hr3_spec := sEmitCellGrid_spec Q r2.1 wst.1 r1.2 r2.2
  have hall := sSeq_runs hcp (sSeq_runs hpartW (sSeq_runs hpartQ (sSeq_runs hc22 (sSeq_runs hc23 hcg))))
  refine ⟨hall.mono_s ?_, hw1_le, hw2_le, by rw [hr3_spec.1, h2len], fun i hi => ?_⟩
  · have hg0_B : g0 ≤ B := by dsimp [g0]; omega
    have h_lin : (4 + 3 * g0) + (8 * GateStep B + (8 * GateStep B + (1 + 1))) ≤ 20 * GateStep B := by
      unfold GateStep; omega
    have h_eq : (20 + 4 * ((Q + 1) * 9)) * GateStep B = 20 * GateStep B + ((Q + 1) * 9) * (4 * GateStep B) := by
      rw [Nat.add_mul, Nat.mul_comm 4 ((Q + 1) * 9), Nat.mul_assoc]
    rw [h_eq]; omega
  · rw [hr3_spec.2, h2len]; simp [List.getD_eq_getElem?_getD, List.getElem?_range hi]; omega

attribute [irreducible] bEmitStepPreamble

private def bEmitAcceptFromTable (Q : Nat) (accTable : List Bool) (emit : Bool) : OBlock 1 :=
  let nCells := (Q + 1) * 9
  (bEmitStepPreamble Q emit).seq
    ((bEmitStaticMuxMask emit accTable 19 nCells).seq
      ((bEmitStaticAny emit 19 (8 + 9 * nCells)
        (fun idx => 8 + 2 * nCells + 7 * idx + 6) nCells).seq
        ((bEmitAnd emit (.regAdd 20 0) (.regAdd 21 0)).seq
          ((bEmitAnd emit (.regAdd 19 (7 + 13 * nCells))
            (.regAdd 19 (8 + 13 * nCells))).seq
            ((clearSlot 35 19).seq ((clearSlot 35 20).seq (clearSlot 35 21)))))))

private theorem sum_set1_u4B {ub u : List Nat} {v B : Nat}
    (hub : ub.sum ≤ u.sum + 3 * B) (hv : v ≤ B) : (ub.set 1 v).sum ≤ u.sum + 4 * B :=
  Nat.le_trans (sum_set_le_add ub 1 v) (by omega)

private theorem peak_sub30_4B {s u B peak : Nat} (h1 : s ≤ u + 4 * B) (h2 : u + 30 * B + 40 ≤ peak) :
    s + 3 * B + 4 ≤ peak := by omega

private theorem acc_off_le {g a b n B : Nat} (hle : g + (b + 13 * n) ≤ B) (hab : a ≤ b) :
    g + (a + 13 * n) ≤ B := by omega

private theorem bEmitAcceptFromTable_runs (Q : Nat) (accTable : List Bool) (emit : Bool)
    {B : Nat} {x hdr : Word} {W T : Nat} {wst : sWireState} {gs : List sGateT}
    {u : List Nat} {peak : Nat}
    (hc : CleanFrom 19 u) (hp : RepParams x W T u) (hw : RepWst B Q x W T wst u)
    (hg : u.getD 1 0 = gs.length)
    (hg_le : gs.length + accGates Q ≤ B)
    (hsum : u.sum + 30 * B + 40 ≤ peak) :
    let r := sEmitAcceptFromTable Q accTable gs wst.1 wst.2.1.2.1 wst.2.2.2.1
    SRuns 32 x (bEmitAcceptFromTable Q accTable emit) u (BuilderOut emit hdr gs)
      ((30 + 20 * ((Q + 1) * 9)) * GateStep B) peak
      (u.set 1 r.1.length) (BuilderOut emit hdr r.1) := by
  have hg0_acc : gs.length + (10 + 13 * ((Q + 1) * 9)) ≤ B := hg_le
  obtain ⟨hpre, hw1_le, hw2_le, hr3_len, hr3_getD⟩ :=
    bEmitStepPreamble_runs Q emit (B := B) (hdr := hdr) (gs := gs) (u := u) (peak := peak)
      hc hp hw hg (by omega) (by omega)
  set r1 := sEmitSymCodeMatches gs wst.2.1.2.1
  set r2 := sEmitSymCodeMatches r1.1 wst.2.2.2.1
  set r3 := sEmitCellGrid Q r2.1 wst.1 r1.2 r2.2
  set ub := ((u.set 19 gs.length).set 20 wst.2.1.2.1.1).set 21 wst.2.1.2.1.2
  have hub_c22 : CleanFrom 22 ub :=
    (((hc.mono_b rfl).set_lt_b rfl _).set_lt_b rfl _).set_lt_b rfl _
  have hub_19 : ub.getD 19 0 = gs.length := (getD_set2_ne_b rfl rfl ..).trans (getD_set_same32 hc.1 rfl _)
  have hub_20 : ub.getD 20 0 = wst.2.1.2.1.1 :=
    (getD_set_ne_b rfl _).trans (getD_set_same32 ((List.length_set ..).trans hc.1) rfl _)
  have hub_21 : ub.getD 21 0 = wst.2.1.2.1.2 := getD_set_same32 (by simp [ub, hc.1]) rfl _
  have hub_sum : ub.sum ≤ u.sum + 3 * B := by
    have := sum_set3_le_of 19 20 21 (le_refl u.sum) (by omega : gs.length ≤ B) hw1_le hw2_le
    dsimp only [ub]; omega
  have hstep_c22 : ∀ l, CleanFrom 22 (ub.set 1 l) := fun _ => hub_c22.set_lt_b rfl _
  have hstep_g : ∀ l, (ub.set 1 l).getD 1 0 = l := fun l => getD_set_same32 hub_c22.1 rfl l
  have hstep_19 : ∀ l, (ub.set 1 l).getD 19 0 = gs.length := fun _ => (getD_set_ne_b rfl _).trans hub_19
  have hstep_sum : ∀ l, l ≤ B → (ub.set 1 l).sum ≤ u.sum + 4 * B := fun _ hl => sum_set1_u4B hub_sum hl
  obtain ⟨hr4_runs, hr4_len, hr4_2_eq⟩ := bEmitStaticMuxMask_runs emit accTable
    (B := B) (baseReg := 19) (N := (Q + 1) * 9) (g0 := gs.length) (nat_le_of_ble rfl) (nat_lt_of_ble rfl)
    (x := x) (hdr := hdr) (gs := r3.1) (cellWires := r3.2) (u := ub.set 1 r3.1.length) (peak := peak)
    ((hstep_c22 _).mono_b rfl) (hstep_g _) (hstep_19 _) hr3_len (by rw [hr3_len]; omega) hr3_getD
    (by have := hstep_sum r3.1.length (by rw [hr3_len]; omega); omega)
  set r4 := sEmitList r3.1 (List.range ((Q + 1) * 9))
    (fun g idx => sEmitMux g (if accTable.getD idx false then 1 else 0) (r3.2.getD idx 0) 0)
  rw [List.set_set] at hr4_runs
  have hr5_runs := bEmitStaticAny_runs emit (B := B) (baseReg := 19)
    (startOff := 8 + 9 * ((Q + 1) * 9))
    (fun idx => 8 + 2 * ((Q + 1) * 9) + 7 * idx + 6) ((Q + 1) * 9) (nat_lt_of_ble rfl) (nat_ne_of_beq rfl)
    (x := x) (hdr := hdr) (gs := r4.1) (u := ub.set 1 r4.1.length) (peak := peak)
    ((hstep_c22 _).mono_b rfl) (hstep_g _)
    (by rw [hstep_19 _, hr4_len]; omega) (by rw [hr4_len]; omega)
    (fun idx hidx => by
      rw [hstep_19 _]
      have : 7 * (idx + 1) ≤ 7 * ((Q + 1) * 9) := Nat.mul_le_mul_left 7 hidx
      omega)
    (by have := hstep_sum r4.1.length (by rw [hr4_len]; omega); omega)
  dsimp only at hr5_runs
  rw [hstep_19 _, ← hr4_2_eq, List.set_set] at hr5_runs
  set r5 := sEmitAny r4.1 r4.2
  have hr5_spec := sEmitAny_len r4.1 r4.2
  have hr4_2_len : r4.2.length = (Q + 1) * 9 := by rw [hr4_2_eq]; simp
  have hnc_ne : (Q + 1) * 9 ≠ 0 := by omega
  simp only [hr4_2_len, hnc_ne, ↓reduceIte] at hr5_spec
  have hr5_len : r5.1.length = gs.length + (8 + 13 * ((Q + 1) * 9)) ∧
      r5.2 = gs.length + (7 + 13 * ((Q + 1) * 9)) :=
    ⟨by rw [hr5_spec.1, hr4_len]; omega, by rw [hr5_spec.2, hr4_len]; omega⟩
  have hr6_runs := bEmitAnd_runs emit (B := B) (.regAdd 20 0) (.regAdd 21 0)
    (safe_regAdd_b rfl) (safe_regAdd_b rfl) (x := x) (hdr := hdr) (gs := r5.1)
    (u := ub.set 1 r5.1.length) (peak := peak) ((hstep_c22 _).mono_b rfl) (hstep_g _)
    (by dsimp [WireExpr.eval]; rw [getD_set_ne_b rfl, hub_20]; exact hw1_le)
    (by dsimp [WireExpr.eval]; rw [getD_set_ne_b rfl, hub_21]; exact hw2_le)
    (peak_sub30_4B (hstep_sum _ (hr5_len.1.symm ▸ acc_off_le hg0_acc (nat_le_of_ble rfl))) hsum)
  dsimp only [WireExpr.eval] at hr6_runs
  rw [getD_set_ne_b (i := 20) (j := 1) rfl, getD_set_ne_b (i := 21) (j := 1) rfl,
    hub_20, hub_21, Nat.add_zero, Nat.add_zero, List.set_set] at hr6_runs
  set r6 := sEmitAnd r5.1 wst.2.1.2.1.1 wst.2.1.2.1.2
  have hr6_len : r6.1.length = gs.length + (9 + 13 * ((Q + 1) * 9)) ∧
      r6.2 = gs.length + (8 + 13 * ((Q + 1) * 9)) := by
    have h6s := sEmitAnd_len r5.1 wst.2.1.2.1.1 wst.2.1.2.1.2
    exact ⟨by rw [h6s.1, hr5_len.1]; omega, by rw [h6s.2, hr5_len.1]⟩
  have hr7_runs := bEmitAnd_runs emit (B := B) (.regAdd 19 (7 + 13 * ((Q + 1) * 9)))
    (.regAdd 19 (8 + 13 * ((Q + 1) * 9))) (safe_regAdd_b rfl) (safe_regAdd_b rfl)
    (x := x) (hdr := hdr) (gs := r6.1) (u := ub.set 1 r6.1.length) (peak := peak) ((hstep_c22 _).mono_b rfl) (hstep_g _)
    (by dsimp [WireExpr.eval]; rw [hstep_19 _]; exact acc_off_le hg0_acc (nat_le_of_ble rfl))
    (by dsimp [WireExpr.eval]; rw [hstep_19 _]; exact acc_off_le hg0_acc (nat_le_of_ble rfl))
    (peak_sub30_4B (hstep_sum _ (hr6_len.1.symm ▸ acc_off_le hg0_acc (nat_le_of_ble rfl))) hsum)
  dsimp only [WireExpr.eval] at hr7_runs
  rw [hstep_19 _, ← hr5_len.2, ← hr6_len.2, List.set_set] at hr7_runs
  set r7 := sEmitAnd r6.1 r5.2 r6.2
  have hc19 := sClear32_b (j := 19) (x := x) (u := ub.set 1 r7.1.length)
    (out := BuilderOut emit hdr r7.1) (peak := peak) hr7_runs.len_out rfl hr7_runs.sum_out
  have hc20 := sClear32_b (j := 20) (x := x) (u := (ub.set 1 r7.1.length).set 19 0)
    (out := BuilderOut emit hdr r7.1) (peak := peak) hc19.len_out rfl hc19.sum_out
  have hc21 := sClear32_b (j := 21) (x := x)
    (u := ((ub.set 1 r7.1.length).set 19 0).set 20 0)
    (out := BuilderOut emit hdr r7.1) (peak := peak) hc20.len_out rfl hc20.sum_out
  have hfin : (((ub.set 1 r7.1.length).set 19 0).set 20 0).set 21 0 = u.set 1 r7.1.length :=
    set_3clear_comm hc r7.1.length gs.length wst.2.1.2.1.1 wst.2.1.2.1.2 (by decide)
  rw [hfin] at hc21
  exact (sSeq_runs hpre (sSeq_runs hr4_runs (sSeq_runs hr5_runs (sSeq_runs hr6_runs
    (sSeq_runs hr7_runs (sSeq_runs hc19 (sSeq_runs hc20 hc21))))))).mono_s
    (acceptTable_cost_mono ((Q + 1) * 9) B)

attribute [irreducible] bEmitAcceptFromTable sEmitAcceptFromTable

private def bForRangeClean (idx bound : Nat) (Bbody : OBlock 1) : OBlock 1 :=
  (sForRange 32 idx bound Bbody).seq (clearSlot 35 idx)

private theorem bForRangeClean_runs {idx bound : Nat} {x : Word} {Bbody : OBlock 1}
    {u : List Nat} {c_step peak : Nat}
    (hidx : idx < 32) (hbound : bound < 32) (hne : idx ≠ bound)
    (uAt : Nat → List Nat) (outAt : Nat → Word)
    (hu0 : uAt 0 = u)
    (hinv_u : ∀ i ≤ u.getD bound 0,
      (uAt i).length = 32 ∧ (uAt i).getD idx 0 = 0 ∧ (uAt i).getD bound 0 = u.getD bound 0)
    (hs0 : u.sum ≤ peak)
    (hstep : ∀ i < u.getD bound 0,
      SRuns 32 x Bbody ((uAt i).set idx i) (outAt i) c_step peak
        ((uAt (i + 1)).set idx i) (outAt (i + 1)) ∧
      ((uAt (i + 1)).set idx i).sum + 1 ≤ peak) :
    let N := u.getD bound 0
    SRuns 32 x (bForRangeClean idx bound Bbody) u (outAt 0)
      (3 + N * (c_step + 2)) peak (uAt N) (outAt N) := by
  set N := u.getD bound 0
  have hlen0 : u.length = 32 := by rw [← hu0]; exact (hinv_u 0 (Nat.zero_le N)).1
  let st : Nat → List Nat × Word := fun i => ((uAt i).set idx i, outAt i)
  have hst0 : st 0 = (u.set idx 0, outAt 0) := by dsimp [st]; rw [hu0]
  have hfr := sForRange_runs (U := 32) (idx := idx) (bound := bound) (x := x) (Bbody := Bbody)
    (u := u) (out := outAt 0) (c_step := c_step) (peak := peak)
    hlen0 hidx hbound hne hs0 st hst0
    (fun i hi => by
      obtain ⟨hli, _, hbi⟩ := hinv_u i (by omega)
      obtain ⟨hli1, _, hbi1⟩ := hinv_u (i + 1) (by omega)
      obtain ⟨hrun, hsum1⟩ := hstep i hi
      refine ⟨getD_set_same (hli ▸ hidx) i, ?_, (uAt (i + 1)).set idx i, hrun,
        getD_set_same (hli1 ▸ hidx) i, ?_, hsum1, ?_⟩
      · rw [getD_set_ne hne.symm]; exact hbi
      · rw [getD_set_ne hne.symm]; exact hbi1
      · dsimp [st]; rw [List.set_set])
  obtain ⟨hlN, hidxN, _⟩ := hinv_u N (Nat.le_refl N)
  have hclr := sClear_runs (U := 32) (j := idx) (x := x) (u := (st N).1) (out := (st N).2)
    (peak := peak) hfr.len_out hidx hfr.sum_out
  have hfin : ((uAt N).set idx N).set idx 0 = uAt N := by
    rw [List.set_set]; exact set_eq_self_of_getD (hlN ▸ hidx) hidxN
  dsimp [st] at hfr hclr
  rw [hfin] at hclr
  exact (sSeq_runs hfr hclr).mono_s (by dsimp only [N]; omega)

attribute [irreducible] bForRangeClean

private theorem wellSizedTape_mutTapeOfKind {M : Nat} (hM : 1 ≤ M) (opKind : Nat)
    {wt : sWireTape} (hwt : WellSizedTape M wt) :
    WellSizedTape M (mutTapeOfKind opKind wt) := by
  unfold mutTapeOfKind
  split_ifs
  · exact wellSizedTape_write _ hwt
  · exact wellSizedTape_write _ hwt
  · exact wellSizedTape_write _ hwt
  · exact wellSizedTape_right hM hwt
  · exact wellSizedTape_left hM hwt

private def bEmitTapeSlotBitMux (isQ sndBit emit : Bool) (opKind : Nat)
    (useOrigFalse : Bool) (ec : WireExpr) : OBlock 1 :=
  (bLoadMutTapeSymBit isQ sndBit opKind 22 23).seq
    ((if useOrigFalse then bLoadOrigTapeSymBit isQ sndBit 22 24
      else (sCopy 32 24 21 29).seq
        ((sAddScaledConst 32 24 22 14 29).seq
          (sIncConst 32 24 (if sndBit then 13 else 6)))).seq
      ((bEmitMux emit ec (.regAdd 23 0) (.regAdd 24 0)).seq
        ((clearSlot 35 23).seq (clearSlot 35 24))))

private theorem bEmitTapeSlotBitMux_runs (isQ sndBit emit : Bool) {B Q opKind : Nat}
    (hop : opKind < 5) (useOrigFalse : Bool) (ec : WireExpr) (hs_ec : ec.Safe 21)
    {x hdr : Word} {W T : Nat} {wst : sWireState} {gs : List sGateT} {u : List Nat} {peak : Nat}
    (hc : CleanFrom 23 u) (hp : RepParams x W T u) (hw : RepWst B Q x W T wst u)
    (hg : u.getD 1 0 = gs.length)
    (hs_lt : u.getD 22 0 < 2 * ((2 * x.length + 1) + W + T + 1) + 1)
    (hg_le : gs.length + 7 ≤ B)
    (hec_le : ec.eval u ≤ B)
    (hprev_le : ¬useOrigFalse → u.getD 21 0 + 14 * (2 * ((2 * x.length + 1) + W + T + 1) + 1) ≤ B)
    (hsum : u.sum + 30 * B + 40 ≤ peak) :
    let M := (2 * x.length + 1) + W + T + 1
    let wt := if isQ then wst.2.2 else wst.2.1
    let wf := if useOrigFalse then wt else contigTape M (u.getD 21 0)
    let s := u.getD 22 0
    let vt := symBit sndBit (tapeSlot M (mutTapeOfKind opKind wt) s)
    let vf := symBit sndBit (tapeSlot M wf s)
    let r := sEmitMux gs (ec.eval u) vt vf
    SRuns 32 x (bEmitTapeSlotBitMux isQ sndBit emit opKind useOrigFalse ec) u (BuilderOut emit hdr gs)
      (14 * GateStep B) peak (u.set 1 r.1.length) (BuilderOut emit hdr r.1) := by
  set M := (2 * x.length + 1) + W + T + 1
  set wt := if isQ then wst.2.2 else wst.2.1
  set wf := if useOrigFalse then wt else contigTape M (u.getD 21 0)
  set s := u.getD 22 0
  set vt := symBit sndBit (tapeSlot M (mutTapeOfKind opKind wt) s)
  set vf := symBit sndBit (tapeSlot M wf s)
  obtain ⟨hld_t, hvt_le⟩ := bLoadMutTapeSymBit_runs isQ sndBit (B := B) (Q := Q)
    (opKind := opKind) (srcSlot := 22) (dst := 23) hop (nat_lt_of_ble rfl) (nat_le_of_ble rfl) (nat_lt_of_ble rfl) (nat_ne_of_beq rfl)
    (u := u) (out := BuilderOut emit hdr gs) (peak := peak)
    (hc.mono_b rfl) hp hw hs_lt (by omega)
  have hvt_le' : vt ≤ B := hvt_le
  set u1 := u.set 23 vt
  have hu1_c24 : CleanFrom 24 u1 := (hc.mono_b rfl).set_lt_b rfl vt
  have hu1_c25 : CleanFrom 25 u1 := hu1_c24.mono_b rfl
  have hu1_sum : u1.sum ≤ u.sum + vt := sum_set_le_add u 23 vt
  have hu1_22 : u1.getD 22 0 = s := getD_set_ne_b rfl vt
  have hld_f : SRuns 32 x
      (if useOrigFalse then bLoadOrigTapeSymBit isQ sndBit 22 24
       else (sCopy 32 24 21 29).seq
         ((sAddScaledConst 32 24 22 14 29).seq (sIncConst 32 24 (if sndBit then 13 else 6))))
      u1 (BuilderOut emit hdr gs) (GateStep B) peak (u1.set 24 vf) (BuilderOut emit hdr gs) ∧
      vf ≤ B := by
    cases useOrigFalse
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hb21 : u.getD 21 0 + 14 * (2 * M + 1) ≤ B := hprev_le Bool.false_ne_true
      have hu1_21 : u1.getD 21 0 = u.getD 21 0 := getD_set_ne_b rfl vt
      have ht29 : u1.getD 29 0 = 0 := hu1_c25.getD_zero_b (j := 29) rfl rfl
      have hvf_eq : vf = u.getD 21 0 + 14 * s + (if sndBit then 13 else 6) := by
        dsimp [vf, wf]; rw [tapeSlot_contigTape hs_lt]
        cases sndBit <;> rfl
      have hs_le_B : 15 * s ≤ 2 * B := by
        have : 14 * (s + 1) ≤ 14 * (2 * M + 1) := Nat.mul_le_mul_left 14 hs_lt
        have := hw.bnd_basic.2; dsimp [M] at *; omega
      have h1 := sCopy32_b (dst := 24) (src := 21) (tmp := 29)
        (x := x) (u := u1) (out := BuilderOut emit hdr gs) (peak := peak)
        hu1_c25.1 rfl ht29 (by rw [hu1_21]; omega)
      rw [hu1_21] at h1
      have hs1 := sum_set_le_add u1 24 (u.getD 21 0)
      have h2 := sAddScaledConst32_b 14 (dst := 24) (src := 22) (tmp := 29)
        (x := x) (u := u1.set 24 (u.getD 21 0)) (out := BuilderOut emit hdr gs) (peak := peak)
        h1.len_out rfl
        (by rw [getD_set_ne_b rfl]; exact ht29)
        (by rw [getD_set_ne_b rfl, hu1_22]; omega)
      rw [getD_set_same32 hu1_c25.1 rfl, getD_set_ne_b rfl, hu1_22, List.set_set] at h2
      have hs2 := sum_set_le_add u1 24 (u.getD 21 0 + 14 * s)
      have h3 := sIncConst32_b (if sndBit then 13 else 6) (dst := 24)
        (x := x) (u := u1.set 24 (u.getD 21 0 + 14 * s)) (out := BuilderOut emit hdr gs) (peak := peak)
        h2.len_out rfl (by split_ifs <;> omega)
      rw [getD_set_same32 hu1_c25.1 rfl, List.set_set, ← hvf_eq] at h3
      have hvf_le : vf ≤ B := by
        rw [hvf_eq]
        have : 14 * (s + 1) ≤ 14 * (2 * M + 1) := Nat.mul_le_mul_left 14 hs_lt
        split_ifs <;> omega
      exact ⟨(sSeq_runs h1 (sSeq_runs h2 h3)).mono_s
        (by unfold GateStep; split_ifs <;> omega), hvf_le⟩
    · simp only [↓reduceIte]
      obtain ⟨hld, hvf_le⟩ := bLoadOrigTapeSymBit_runs isQ sndBit (B := B) (Q := Q)
        (srcSlot := 22) (dst := 24) (nat_lt_of_ble rfl) (nat_le_of_ble rfl) (nat_lt_of_ble rfl) (nat_ne_of_beq rfl)
        (u := u1) (out := BuilderOut emit hdr gs) (peak := peak)
        hu1_c25 (hp.set_ne_b rfl vt) (hw.set_ne_b rfl vt)
        (by rw [hu1_22]; exact hs_lt) (by omega)
      rw [hu1_22] at hld hvf_le
      exact ⟨hld, hvf_le⟩
  obtain ⟨hld_f_runs, hvf_le⟩ := hld_f
  set u2 := u1.set 24 vf
  have hu2_c25 : CleanFrom 25 u2 := hu1_c25.set_lt_b rfl vf
  have hu2_sum : u2.sum ≤ u1.sum + vf := sum_set_le_add u1 24 vf
  have hu2_g : u2.getD 1 0 = gs.length := by
    dsimp [u2, u1]; rw [getD_set_ne_b rfl, getD_set_ne_b rfl, hg]
  have hu2_23 : u2.getD 23 0 = vt := by
    dsimp [u2, u1]; rw [getD_set_ne_b rfl, getD_set_same32 hc.1 rfl]
  have hu2_24 : u2.getD 24 0 = vf := getD_set_same32 hu1_c25.1 rfl vf
  have hec2 : ec.eval u2 = ec.eval u :=
    (ec.eval_set_ge hs_ec (nat_le_of_ble rfl) vf).trans
      (ec.eval_set_ge hs_ec (nat_le_of_ble rfl) vt)
  have hm := bEmitMux_runs emit (B := B) ec (.regAdd 23 0) (.regAdd 24 0)
    (hs_ec.mono_b rfl) (safe_regAdd_b rfl) (safe_regAdd_b rfl)
    (x := x) (hdr := hdr) (gs := gs) (u := u2) (peak := peak)
    hu2_c25 hu2_g hg_le (by rw [hec2]; exact hec_le)
    (by dsimp [WireExpr.eval]; rw [hu2_23]; exact hvt_le')
    (by dsimp [WireExpr.eval]; rw [hu2_24]; exact hvf_le) (by omega)
  have het : (WireExpr.regAdd 23 0).eval u2 = vt := hu2_23
  have hef : (WireExpr.regAdd 24 0).eval u2 = vf := hu2_24
  rw [hec2, het, hef] at hm
  set r := sEmitMux gs (ec.eval u) vt vf
  dsimp only at hm
  have hcl := sClear2_cf_b (x := x) (out := BuilderOut emit hdr r.1) hc r.1.length vt vf rfl hm.sum_out
  have hall := sSeq_runs hld_t (sSeq_runs hld_f_runs (sSeq_runs hm hcl))
  exact hall.mono_s (by unfold GateStep; omega)

attribute [irreducible] bEmitTapeSlotBitMux

private def bEmitTapeMuxOp (isQ emit : Bool) (opKind : Nat) (useOrigFalse : Bool)
    (ec : WireExpr) : OBlock 1 :=
  bForRangeClean 22 7
    ((bEmitTapeSlotBitMux isQ false emit opKind useOrigFalse ec).seq
      (bEmitTapeSlotBitMux isQ true emit opKind useOrigFalse ec))

private theorem bEmitTapeMuxOp_runs (isQ emit : Bool) {B Q opKind : Nat}
    (hop : opKind < 5) (useOrigFalse : Bool) (ec : WireExpr) (hs_ec : ec.Safe 21)
    {x hdr : Word} {W T : Nat} {wst : sWireState} {gs : List sGateT} {u : List Nat} {peak : Nat}
    (hc : CleanFrom 22 u) (hp : RepParams x W T u) (hw : RepWst B Q x W T wst u)
    (hg : u.getD 1 0 = gs.length)
    (hg_le : gs.length + 14 * (2 * ((2 * x.length + 1) + W + T + 1) + 1) ≤ B)
    (hec_le : ec.eval u ≤ B)
    (hprev_le : ¬useOrigFalse → u.getD 21 0 + 14 * (2 * ((2 * x.length + 1) + W + T + 1) + 1) ≤ B)
    (hsum : u.sum + 32 * B + 44 ≤ peak) :
    let M := (2 * x.length + 1) + W + T + 1
    let wt := if isQ then wst.2.2 else wst.2.1
    let wf := if useOrigFalse then wt else contigTape M (u.getD 21 0)
    let r := sEmitTapeMux gs (ec.eval u) (mutTapeOfKind opKind wt) wf
    SRuns 32 x (bEmitTapeMuxOp isQ emit opKind useOrigFalse ec) u (BuilderOut emit hdr gs)
      ((30 * (2 * M + 1) + 4) * GateStep B) peak
      (u.set 1 r.1.length) (BuilderOut emit hdr r.1) := by
  set M := (2 * x.length + 1) + W + T + 1
  have hM1 : 1 ≤ M := by dsimp [M]; omega
  set wt := if isQ then wst.2.2 else wst.2.1
  have hwt_sz : WellSizedTape M wt := by dsimp [wt]; cases isQ; exact hw.wt_sz; exact hw.qt_sz
  set wf := if useOrigFalse then wt else contigTape M (u.getD 21 0)
  set c := ec.eval u
  let gsAt : Nat → List sGateT := fun k => sTapeMuxIter M c (mutTapeOfKind opKind wt) wf gs k
  let uAt : Nat → List Nat := fun k => u.set 1 (gsAt k).length
  let outAt : Nat → Word := fun k => BuilderOut emit hdr (gsAt k)
  have hu0 : uAt 0 = u := by dsimp [uAt, gsAt, sTapeMuxIter_zero]; exact set_eq_self_of_getD (hc.1 ▸ nat_lt_of_ble rfl) hg
  have hr7 : u.getD 7 0 = 2 * M + 1 := hp.r7
  have hinv_u : ∀ i ≤ u.getD 7 0,
      (uAt i).length = 32 ∧ (uAt i).getD 22 0 = 0 ∧ (uAt i).getD 7 0 = u.getD 7 0 := fun i _ =>
    ⟨by simp [uAt, hc.1],
      by dsimp [uAt]; rw [getD_set_ne_b rfl]; exact hc.getD_zero_b (j := 22) rfl rfl,
      by dsimp [uAt]; rw [getD_set_ne_b rfl]⟩
  have hstep : ∀ i < u.getD 7 0,
      SRuns 32 x
        ((bEmitTapeSlotBitMux isQ false emit opKind useOrigFalse ec).seq
          (bEmitTapeSlotBitMux isQ true emit opKind useOrigFalse ec))
        ((uAt i).set 22 i) (outAt i) (28 * GateStep B) peak
        ((uAt (i + 1)).set 22 i) (outAt (i + 1)) ∧
      ((uAt (i + 1)).set 22 i).sum + 1 ≤ peak := by
    intro i hi
    rw [hr7] at hi
    have hgsi_len : (gsAt i).length = gs.length + 14 * i := sTapeMuxIter_len ..
    have hi_le_B : i ≤ B := by have := hw.bnd_basic.2; dsimp [M] at *; omega
    have slotBit : ∀ (sndBit : Bool) (g' : List sGateT) (len1 : Nat),
        g'.length = len1 → len1 + 7 ≤ B →
        let u' := (u.set 1 len1).set 22 i
        let r' := sEmitMux g' c (symBit sndBit (tapeSlot M (mutTapeOfKind opKind wt) i))
          (symBit sndBit (tapeSlot M wf i))
        SRuns 32 x (bEmitTapeSlotBitMux isQ sndBit emit opKind useOrigFalse ec)
          u' (BuilderOut emit hdr g') (14 * GateStep B) peak
          ((u.set 1 r'.1.length).set 22 i) (BuilderOut emit hdr r'.1) := by
      intro sndBit g' len1 hlen1 hlen7
      set u' := (u.set 1 len1).set 22 i
      have hu'_c23 : CleanFrom 23 u' := ((hc.set_lt_b rfl _).mono_b rfl).set_lt_b rfl i
      have hu'_22 : u'.getD 22 0 = i := getD_set_same32 ((List.length_set ..).trans hc.1) rfl i
      have hu'_21 : u'.getD 21 0 = u.getD 21 0 := getD_set2_ne_b rfl rfl ..
      have hu'_sum : u'.sum ≤ u.sum + 2 * B := by
        have := sum_set2_le_of 1 22 (le_refl u.sum) (by omega : len1 ≤ B) hi_le_B; dsimp only [u']; omega
      have hec' : ec.eval u' = c := (ec.eval_set_ge hs_ec (nat_le_of_ble rfl) i).trans (ec.eval_set_g hs_ec _)
      have hb := bEmitTapeSlotBitMux_runs isQ sndBit emit hop useOrigFalse ec hs_ec
        (B := B) (Q := Q) (hdr := hdr) (gs := g') (u := u') (peak := peak)
        hu'_c23 ((hp.set_ne_b rfl _).set_ne_b rfl i) ((hw.set_ne_b rfl _).set_ne_b rfl i)
        ((getD_set_ne_b rfl _).trans ((getD_set_same32 hc.1 rfl _).trans hlen1.symm))
        (by rw [hu'_22]; exact hi) (by omega)
        (by rw [hec']; exact hec_le) (by rw [hu'_21]; exact hprev_le) (by omega)
      dsimp only at hb
      rw [hec', hu'_22, hu'_21, list_set_comm_ne_b _ (i := 22) (j := 1) rfl, List.set_set] at hb
      exact hb
    have hb1 := slotBit false (gsAt i) (gsAt i).length rfl (by
      have : 14 * (i + 1) ≤ 14 * (2 * M + 1) := Nat.mul_le_mul_left 14 hi; omega)
    simp only [symBit, Bool.false_eq_true, ↓reduceIte] at hb1
    set r1 := sEmitMux (gsAt i) c (tapeSlot M (mutTapeOfKind opKind wt) i).1 (tapeSlot M wf i).1
    have hr1_len : r1.1.length = (gsAt i).length + 7 := (sEmitMux_len ..).1
    have hb2 := slotBit true r1.1 r1.1.length rfl (by
      have : 14 * (i + 1) ≤ 14 * (2 * M + 1) := Nat.mul_le_mul_left 14 hi; omega)
    simp only [symBit, ↓reduceIte] at hb2
    have hnext_gs : (sEmitMux r1.1 c (tapeSlot M (mutTapeOfKind opKind wt) i).2 (tapeSlot M wf i).2).1 =
        gsAt (i + 1) := by
      dsimp [gsAt]; rw [sTapeMuxIter_succ, sEmitSymMux_eq]
    rw [hnext_gs] at hb2
    have hsum_end : ((uAt (i + 1)).set 22 i).sum + 1 ≤ peak := by
      have h1 := sum_set_le_add u 1 (gsAt (i + 1)).length
      have h2 := sum_set_le_add (uAt (i + 1)) 22 i
      have hlen1 : (gsAt (i + 1)).length = gs.length + 14 * (i + 1) := sTapeMuxIter_len ..
      have : 14 * (i + 1) ≤ 14 * (2 * M + 1) := Nat.mul_le_mul_left 14 hi
      dsimp only [uAt] at *; omega
    exact ⟨(sSeq_runs hb1 hb2).mono_s (by omega), hsum_end⟩
  have hfr := bForRangeClean_runs (idx := 22) (bound := 7) (x := x)
    (nat_lt_of_ble rfl) (nat_lt_of_ble rfl) (nat_ne_of_beq rfl) uAt outAt hu0 hinv_u (by omega) hstep
  dsimp only [uAt, outAt, gsAt] at hfr
  rw [hr7] at hfr
  have hiter_eq := (sEmitTapeMux_eq_iter gs c (wf := wf)
    (wellSizedTape_mutTapeOfKind hM1 opKind hwt_sz))
  have h1_eq : (sEmitTapeMux gs c (mutTapeOfKind opKind wt) wf).1 =
      sTapeMuxIter M c (mutTapeOfKind opKind wt) wf gs (2 * M + 1) :=
    congrArg Prod.fst hiter_eq
  rw [← h1_eq] at hfr
  refine hfr.mono_s ?_
  calc 3 + (2 * M + 1) * (28 * GateStep B + 2)
      ≤ 4 * GateStep B + (2 * M + 1) * (30 * GateStep B) := by
        refine Nat.add_le_add (by unfold GateStep; omega)
          (Nat.mul_le_mul_left _ (by unfold GateStep; omega))
    _ = 4 * GateStep B + (30 * (2 * M + 1)) * GateStep B := by
        rw [← Nat.mul_assoc (2 * M + 1) 30 (GateStep B), Nat.mul_comm (2 * M + 1) 30]
    _ = (30 * (2 * M + 1) + 4) * GateStep B := by
        rw [← Nat.add_mul, Nat.add_comm]

attribute [irreducible] bEmitTapeMuxOp

private def bEmitApplyTapeOps (isQ emit : Bool) (efL efR efWN efWF efWT : WireExpr) : OBlock 1 :=
  (sCopy 32 21 1 29).seq
    ((bEmitTapeMuxOp isQ emit 0 true efWT).seq
      (((bEmitTapeMuxOp isQ emit 1 false efWF).seq (sAddScaledConst 32 21 7 14 29)).seq
        (((bEmitTapeMuxOp isQ emit 2 false efWN).seq (sAddScaledConst 32 21 7 14 29)).seq
          (((bEmitTapeMuxOp isQ emit 3 false efR).seq (sAddScaledConst 32 21 7 14 29)).seq
            ((bEmitTapeMuxOp isQ emit 4 false efL).seq (clearSlot 35 21))))))

private theorem tapeOp_le {g S B k : Nat} (hg : g + 5 * S ≤ B) (hk : k ≤ 5) : g + k * S ≤ B := by
  have : k * S ≤ 5 * S := Nat.mul_le_mul_right S hk; omega
private theorem tapeOp_rem {g S B k : Nat} (hg : g + 5 * S ≤ B) (hk : k ≤ 4) : (g + k * S) + S ≤ B := by
  have : (k + 1) * S ≤ 5 * S := Nat.mul_le_mul_right S (Nat.succ_le_of_lt (Nat.lt_succ_of_le hk))
  rw [Nat.add_one_mul] at this; omega
private theorem tapeOp_peak {m u B peak : Nat} (hm : m ≤ u + 2 * B) (hp : u + 36 * B + 48 ≤ peak) :
    m + 32 * B + 44 ≤ peak := by omega
private theorem tapeOp_add_peak {m u B x peak : Nat} (hm : m ≤ u + 2 * B) (hx : x ≤ 2 * B)
    (hp : u + 36 * B + 48 ≤ peak) : m + x ≤ peak := by omega

-- Helper state parameterized by (v21, v1)
private theorem applyTapeOp_base (isQ emit : Bool) (opKind : Nat) (hk : opKind < 5) (useOrigFalse : Bool)
    {B Q W T : Nat} {x hdr : Word} {wst : sWireState} {e : WireExpr} (hse : e.Safe 21)
    {gs_in : List sGateT} {wf_in : sWireTape} {prev21 : Nat} {u : List Nat} {peak : Nat}
    (hc : CleanFrom 21 u) (hp : RepParams x W T u) (hw : RepWst B Q x W T wst u)
    (hprev_B : prev21 ≤ B) (hgs_B : gs_in.length + 14 * (2 * ((2 * x.length + 1) + W + T + 1) + 1) ≤ B)
    (hprev_S : ¬useOrigFalse → prev21 + 14 * (2 * ((2 * x.length + 1) + W + T + 1) + 1) ≤ B)
    (hb : e.eval u ≤ B) (hwf_bnd : ¬useOrigFalse → wf_in = contigTape ((2 * x.length + 1) + W + T + 1) prev21)
    (hsum : u.sum + 36 * B + 48 ≤ peak) :
    let M := (2 * x.length + 1) + W + T + 1
    let wt := if isQ then wst.2.2 else wst.2.1
    let r := sEmitTapeMux gs_in (e.eval u) (mutTapeOfKind opKind wt) (if useOrigFalse then wt else wf_in)
    SRuns 32 x (bEmitTapeMuxOp isQ emit opKind useOrigFalse e)
      ((u.set 21 prev21).set 1 gs_in.length) (BuilderOut emit hdr gs_in)
      ((30 * (2 * M + 1) + 4) * GateStep B) peak
      ((u.set 21 prev21).set 1 r.1.length) (BuilderOut emit hdr r.1) := by
  set M := (2 * x.length + 1) + W + T + 1
  set wt := if isQ then wst.2.2 else wst.2.1
  set u0 := (u.set 21 prev21).set 1 gs_in.length
  have hu0_sum : u0.sum ≤ u.sum + 2 * B := by
    have := sum_set2_le_of 21 1 (le_refl u.sum) hprev_B (by omega : gs_in.length ≤ B); change u0.sum ≤ _ at this; omega
  have hu0_21 : u0.getD 21 0 = prev21 := (getD_set_ne_b rfl _).trans (getD_set_same32 hc.1 rfl _)
  have he_u0 : e.eval u0 = e.eval u := (e.eval_set_g hse _).trans (e.eval_set_ge hse (Nat.le_refl 21) _)
  have hop := bEmitTapeMuxOp_runs isQ emit (B := B) (Q := Q) (opKind := opKind) hk useOrigFalse e hse
    (hdr := hdr) (gs := gs_in) (u := u0) (peak := peak)
    (((hc.mono_b rfl).set_lt_b rfl _).set_lt_b rfl _) ((hp.set_ne_b rfl _).set_ne_b rfl _)
    ((hw.set_ne_b rfl _).set_ne_b rfl _) (getD_set_same32 (by simp [hc.1]) rfl _) hgs_B
    (he_u0.symm ▸ hb) (fun hf => by rw [hu0_21]; exact hprev_S hf) (by omega)
  dsimp only [u0] at hop
  rw [he_u0, hu0_21, List.set_set] at hop
  dsimp only at hop ⊢
  have hwf_if : (if useOrigFalse = true then wt else contigTape M prev21) =
      (if useOrigFalse = true then wt else wf_in) := by
    split_ifs with huf
    · rfl
    · exact (hwf_bnd huf).symm
  dsimp only [M, wt] at hwf_if
  rw [hwf_if] at hop
  exact hop

private theorem applyTapeOp_step (isQ emit : Bool) (opKind : Nat) (hk : opKind < 5)
    {B Q W T : Nat} {x hdr : Word} {wst : sWireState} {e : WireExpr} (hse : e.Safe 21)
    {gs_in : List sGateT} {wf_in : sWireTape} {prev21 : Nat} {u : List Nat} {peak : Nat}
    (hc : CleanFrom 21 u) (hp : RepParams x W T u) (hw : RepWst B Q x W T wst u)
    (hwf_eq : contigTape ((2 * x.length + 1) + W + T + 1) prev21 = wf_in)
    (hprev_B : prev21 + 14 * (2 * ((2 * x.length + 1) + W + T + 1) + 1) ≤ B)
    (hgs_B : gs_in.length + 14 * (2 * ((2 * x.length + 1) + W + T + 1) + 1) ≤ B)
    (h29 : u.getD 29 0 = 0) (hb : e.eval u ≤ B) (hsum : u.sum + 36 * B + 48 ≤ peak) :
    let M := (2 * x.length + 1) + W + T + 1
    let S := 14 * (2 * M + 1)
    let wt := if isQ then wst.2.2 else wst.2.1
    let r := sEmitTapeMux gs_in (e.eval u) (mutTapeOfKind opKind wt) wf_in
    SRuns 32 x ((bEmitTapeMuxOp isQ emit opKind false e).seq (sAddScaledConst 32 21 7 14 29))
      ((u.set 21 prev21).set 1 gs_in.length) (BuilderOut emit hdr gs_in)
      ((30 * (2 * M + 1) + 4) * GateStep B + (3 + (2 * M + 1) * (14 + 2))) peak
      ((u.set 21 (prev21 + S)).set 1 r.1.length) (BuilderOut emit hdr r.1) := by
  set M := (2 * x.length + 1) + W + T + 1
  set S := 14 * (2 * M + 1)
  set wt := if isQ then wst.2.2 else wst.2.1
  have hop := applyTapeOp_base isQ emit opKind hk false hse (hdr := hdr) hc hp hw (by omega) hgs_B
    (fun _ => hprev_B) hb (fun _ => hwf_eq.symm) hsum
  simp only [Bool.false_eq_true, ↓reduceIte] at hop
  set r := sEmitTapeMux gs_in (e.eval u) (mutTapeOfKind opKind wt) wf_in
  have hwt_sz : WellSizedTape M wt := by dsimp [wt]; cases isQ; exact hw.wt_sz; exact hw.qt_sz
  have hr_len_eq : r.1.length = gs_in.length + 14 * (2 * M + 1) :=
    (sEmitTapeMux_len gs_in (e.eval u) (wf := wf_in)
      (wellSizedTape_mutTapeOfKind (by dsimp [M]; omega) opKind hwt_sz)).1
  have hr_lenB : r.1.length ≤ B := by omega
  have hu1_sum : ((u.set 21 prev21).set 1 r.1.length).sum ≤ u.sum + 2 * B := by
    have := sum_set2_le_of 21 1 (le_refl u.sum) (v1 := prev21) (v2 := r.1.length) (V1 := B) (V2 := B)
      (by omega) hr_lenB
    omega
  have hadd := sAddScaledConst32_b 14 (dst := 21) (src := 7) (tmp := 29) (x := x)
    (u := (u.set 21 prev21).set 1 r.1.length) (out := BuilderOut emit hdr r.1) (peak := peak)
    ((List.length_set ..).trans ((List.length_set ..).trans hc.1)) rfl
    (by rw [getD_set2_ne_b (i := 29) (j1 := 21) (j2 := 1) rfl rfl]; exact h29)
    (by rw [getD_set2_ne_b (i := 7) (j1 := 21) (j2 := 1) rfl rfl, hp.r7]; omega)
  have hadd_21 : ((u.set 21 prev21).set 1 r.1.length).getD 21 0 = prev21 :=
    (getD_set_ne_b (i := 21) (j := 1) rfl _).trans (getD_set_same32 hc.1 rfl _)
  have hadd_7 : ((u.set 21 prev21).set 1 r.1.length).getD 7 0 = 2 * M + 1 :=
    (getD_set2_ne_b (i := 7) (j1 := 21) (j2 := 1) rfl rfl ..).trans hp.r7
  rw [hadd_21, hadd_7] at hadd
  rw [show ((u.set 21 prev21).set 1 r.1.length).set 21 (prev21 + 14 * (2 * M + 1)) =
      (u.set 21 (prev21 + S)).set 1 r.1.length from by
    dsimp [S]; rw [list_set_comm_ne_b _ (i := 1) (j := 21) rfl, List.set_set,
      list_set_comm_ne_b _ (i := 21) (j := 1) rfl]] at hadd
  exact sSeq_runs hop hadd

private theorem bEmitApplyTapeOps_runs (isQ emit : Bool) {B Q : Nat}
    (efL efR efWN efWF efWT : WireExpr)
    (hsL : efL.Safe 21) (hsR : efR.Safe 21) (hsWN : efWN.Safe 21)
    (hsWF : efWF.Safe 21) (hsWT : efWT.Safe 21)
    {x hdr : Word} {W T : Nat} {wst : sWireState} {gs : List sGateT} {u : List Nat} {peak : Nat}
    (hc : CleanFrom 21 u) (hp : RepParams x W T u) (hw : RepWst B Q x W T wst u)
    (hg : u.getD 1 0 = gs.length)
    (hg_le : gs.length + 5 * (14 * (2 * ((2 * x.length + 1) + W + T + 1) + 1)) ≤ B)
    (hbL : efL.eval u ≤ B) (hbR : efR.eval u ≤ B) (hbWN : efWN.eval u ≤ B)
    (hbWF : efWF.eval u ≤ B) (hbWT : efWT.eval u ≤ B)
    (hsum : u.sum + 36 * B + 48 ≤ peak) :
    let M := (2 * x.length + 1) + W + T + 1
    let wt := if isQ then wst.2.2 else wst.2.1
    let r := sEmitApplyTapeOps gs wt (efL.eval u) (efR.eval u) (efWN.eval u) (efWF.eval u) (efWT.eval u)
    SRuns 32 x (bEmitApplyTapeOps isQ emit efL efR efWN efWF efWT) u (BuilderOut emit hdr gs)
      ((150 * (2 * M + 1) + 30) * GateStep B) peak
      (u.set 1 r.1.length) (BuilderOut emit hdr r.1) := by
  set M := (2 * x.length + 1) + W + T + 1
  have hM1 : 1 ≤ M := by dsimp [M]; omega
  set S := 14 * (2 * M + 1)
  set wt := if isQ then wst.2.2 else wst.2.1
  have hwt_sz : WellSizedTape M wt := by dsimp [wt]; cases isQ; exact hw.wt_sz; exact hw.qt_sz
  have ht29 : u.getD 29 0 = 0 := hc.getD_zero_b (j := 29) rfl rfl
  -- 0. Copy reg 1 -> 21
  have hcp := sCopy32_b (dst := 21) (src := 1) (tmp := 29) (x := x) (u := u)
    (out := BuilderOut emit hdr gs) (peak := peak) hc.1 rfl ht29 (by rw [hg]; omega)
  rw [hg] at hcp
  rw [show u.set 21 gs.length = (u.set 21 gs.length).set 1 gs.length from by
    symm; exact set_eq_self_of_getD (by simp [hc.1]) (by rw [getD_set_ne_b rfl]; exact hg)] at hcp
  -- 1. opKind = 0 (WT, useOrigFalse = true)
  have hop0 := applyTapeOp_base isQ emit 0 (nat_lt_of_ble rfl) true hsWT (hdr := hdr) (gs_in := gs) (wf_in := wt)
    (prev21 := gs.length) hc hp hw (by omega)
    (by dsimp only [S] at hg_le; omega)
    (fun hf => absurd rfl hf) hbWT (fun hf => absurd rfl hf) hsum
  change SRuns 32 x (bEmitTapeMuxOp isQ emit 0 true efWT) ((u.set 21 gs.length).set 1 gs.length)
    (BuilderOut emit hdr gs) ((30 * (2 * M + 1) + 4) * GateStep B) peak
    ((u.set 21 gs.length).set 1 (sEmitTapeMux gs (efWT.eval u) (sWireTapeWrite (1, 1) wt) wt).1.length)
    (BuilderOut emit hdr (sEmitTapeMux gs (efWT.eval u) (sWireTapeWrite (1, 1) wt) wt).1) at hop0
  set r1 := sEmitTapeMux gs (efWT.eval u) (sWireTapeWrite (1, 1) wt) wt
  have hr1_spec := sEmitTapeMux_len gs (efWT.eval u) (wf := wt) (wellSizedTape_write (1, 1) hwt_sz)
  have hr1_len : r1.1.length = gs.length + S := hr1_spec.1
  have hr1_leB : r1.1.length ≤ B := by rw [hr1_len]; dsimp only [S] at hg_le; omega
  -- 2. opKind = 1 (WF, useOrigFalse = false, 21 = gs.length -> contigTape M gs.length = r1.2)
  have hst1 := applyTapeOp_step isQ emit 1 (nat_lt_of_ble rfl) hsWF (hdr := hdr) (gs_in := r1.1) hc hp hw
    hr1_spec.2.symm (by dsimp only [S] at hg_le; omega)
    (by rw [hr1_len]; dsimp only [S] at hg_le; omega) ht29 hbWF hsum
  -- Add S to reg 21 -> r1.1.length
  dsimp only at hst1
  rw [show mutTapeOfKind 1 (if isQ = true then wst.2.2 else wst.2.1) = sWireTapeWrite (1, 0) wt from rfl,
      show gs.length + 14 * (2 * (2 * x.length + 1 + W + T + 1) + 1) = r1.1.length from hr1_len.symm] at hst1
  set r2 := sEmitTapeMux r1.1 (efWF.eval u) (sWireTapeWrite (1, 0) wt) r1.2
  have hr2_spec := sEmitTapeMux_len r1.1 (efWF.eval u) (wf := r1.2) (wellSizedTape_write (1, 0) hwt_sz)
  have hr2_len : r2.1.length = gs.length + 2 * S := by rw [hr2_spec.1, hr1_len]; omega
  -- 3. opKind = 2 (WN, 21 = r1.1.length -> contigTape M r1.1.length = r2.2)
  have hst2 := applyTapeOp_step isQ emit 2 (nat_lt_of_ble rfl) hsWN (hdr := hdr) (gs_in := r2.1) hc hp hw
    hr2_spec.2.symm (by rw [hr1_len]; dsimp only [S] at hg_le; omega)
    (by rw [hr2_len]; dsimp only [S] at hg_le; omega) ht29 hbWN hsum
  -- Add S to reg 21 -> r2.1.length
  dsimp only at hst2
  rw [show mutTapeOfKind 2 (if isQ = true then wst.2.2 else wst.2.1) = sWireTapeWrite (0, 0) wt from rfl,
      show r1.1.length + 14 * (2 * (2 * x.length + 1 + W + T + 1) + 1) = r2.1.length from by
        rw [hr2_len, hr1_len]; dsimp only [S]; omega] at hst2
  set r3 := sEmitTapeMux r2.1 (efWN.eval u) (sWireTapeWrite (0, 0) wt) r2.2
  have hr3_spec := sEmitTapeMux_len r2.1 (efWN.eval u) (wf := r2.2) (wellSizedTape_write (0, 0) hwt_sz)
  have hr3_len : r3.1.length = gs.length + 3 * S := by rw [hr3_spec.1, hr2_len]; omega
  have hr2_leB : r2.1.length ≤ B := by rw [hr2_len]; dsimp only [S] at hg_le; omega
  have hr3_leB : r3.1.length ≤ B := by rw [hr3_len]; dsimp only [S] at hg_le; omega
  -- 4. opKind = 3 (R, 21 = r2.1.length -> contigTape M r2.1.length = r3.2)
  have hst3 := applyTapeOp_step isQ emit 3 (nat_lt_of_ble rfl) hsR (hdr := hdr) (gs_in := r3.1) hc hp hw
    hr3_spec.2.symm (by rw [hr2_len]; dsimp only [S] at hg_le; omega)
    (by rw [hr3_len]; dsimp only [S] at hg_le; omega) ht29 hbR hsum
  -- Add S to reg 21 -> r3.1.length
  dsimp only at hst3
  rw [show mutTapeOfKind 3 (if isQ = true then wst.2.2 else wst.2.1) = sWireTapeRight wt from rfl,
      show r2.1.length + 14 * (2 * (2 * x.length + 1 + W + T + 1) + 1) = r3.1.length from by
        rw [hr3_len, hr2_len]; dsimp only [S]; omega] at hst3
  set r4 := sEmitTapeMux r3.1 (efR.eval u) (sWireTapeRight wt) r3.2
  have hr4_spec := sEmitTapeMux_len r3.1 (efR.eval u) (wf := r3.2) (wellSizedTape_right hM1 hwt_sz)
  have hr4_len : r4.1.length = gs.length + 4 * S := by rw [hr4_spec.1, hr3_len]; omega
  have hr4_leB : r4.1.length ≤ B := by rw [hr4_len]; dsimp only [S] at hg_le; omega
  -- 5. opKind = 4 (L, 21 = r3.1.length -> contigTape M r3.1.length = r4.2)
  have hop4 := applyTapeOp_base isQ emit 4 (nat_lt_of_ble rfl) false hsL (hdr := hdr) (gs_in := r4.1) hc hp hw
    hr3_leB (by rw [hr4_len]; dsimp only [S] at hg_le; omega)
    (fun _ => by rw [hr3_len]; dsimp only [S] at hg_le; omega) hbL
    (fun _ => hr4_spec.2) hsum
  dsimp only at hop4
  rw [show (if false = true then (if isQ = true then wst.2.2 else wst.2.1) else r4.2) = r4.2 from rfl,
      show mutTapeOfKind 4 (if isQ = true then wst.2.2 else wst.2.1) = sWireTapeLeft wt from rfl] at hop4
  set r5 := sEmitTapeMux r4.1 (efL.eval u) (sWireTapeLeft wt) r4.2
  -- Clear reg 21
  have hclr21 := sClear32_b (j := 21) (x := x) (u := (u.set 21 r3.1.length).set 1 r5.1.length)
    (out := BuilderOut emit hdr r5.1) (peak := peak) hop4.len_out rfl hop4.sum_out
  rw [list_set_comm_ne_b _ (i := 1) (j := 21) rfl, List.set_set,
      set_eq_self_of_getD (hc.1 ▸ nat_lt_of_ble rfl) (hc.getD_zero_b (j := 21) rfl rfl)] at hclr21
  have hr_eq : sEmitApplyTapeOps gs wt (efL.eval u) (efR.eval u) (efWN.eval u) (efWF.eval u) (efWT.eval u) = r5 := by
    delta sEmitApplyTapeOps; rfl
  dsimp only; rw [hr_eq]
  have hall := sSeq_runs hcp (sSeq_runs hop0 (sSeq_runs hst1 (sSeq_runs hst2 (sSeq_runs hst3 (sSeq_runs hop4 hclr21)))))
  exact hall.mono_s (applyTapeOps_cost_mono (g0 := gs.length) (by omega) hw.bnd_basic.2)

attribute [irreducible] bEmitApplyTapeOps sEmitApplyTapeOps

private theorem qSeq_getD_eq_tapeSlot (M T : Nat) (qTape : sWireTape) {k : Nat} (hk : k < T) :
    ((qTape.2.1 :: qTape.2.2).take T).getD k (0, 0) = tapeSlot M qTape (M + k) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hk]
  cases k with
  | zero => simp [tapeSlot]
  | succ k' =>
      have h1 : ¬(M + (k' + 1) < M) := by omega
      have h2 : M + (k' + 1) ≠ M := by omega
      have h3 : M + (k' + 1) - (M + 1) = k' := by omega
      simp [tapeSlot, h1, h2, h3, List.getD_eq_getElem?_getD]

private def bLoadQSeqBit (sndBit : Bool) (idxReg : Nat) : OBlock 1 :=
  (sCopy 32 23 5 29).seq
    ((sAddReg 32 23 idxReg 29).seq
      ((bLoadOrigTapeSymBit true sndBit 23 24).seq (clearSlot 35 23)))

private theorem bLoadQSeqBit_runs (sndBit : Bool) {B Q idxReg : Nat}
    (hidx_lo : 18 ≤ idxReg) (hidx_hi : idxReg < 23)
    {x : Word} {W T : Nat} {wst : sWireState} {u : List Nat} {out : Word} {peak : Nat}
    (hc : CleanFrom 23 u) (hp : RepParams x W T u) (hw : RepWst B Q x W T wst u)
    (hk_lt : u.getD idxReg 0 < T)
    (hsum : u.sum + 24 * B + 28 ≤ peak) :
    let qSeq := (wst.2.2.2.1 :: wst.2.2.2.2).take T
    let v := symBit sndBit (qSeq.getD (u.getD idxReg 0) (0, 0))
    SRuns 32 x (bLoadQSeqBit sndBit idxReg) u out (2 * GateStep B) peak (u.set 24 v) out ∧
    v ≤ B := by
  set M := (2 * x.length + 1) + W + T + 1
  set k := u.getD idxReg 0
  have hM_le_B : M + k ≤ B := by have := hw.bnd_basic.2; dsimp [M] at *; omega
  have ht29 : u.getD 29 0 = 0 := hc.getD_zero_b (j := 29) rfl rfl
  have h1 := sCopy32_b (dst := 23) (src := 5) (tmp := 29)
    (x := x) (u := u) (out := out) (peak := peak)
    hc.1 rfl ht29 (by rw [hp.r5]; have := hw.bnd_basic.2; dsimp [M] at *; omega)
  rw [hp.r5] at h1
  have hs1 := sum_set_le_add u 23 M
  have h2 := sAddReg_runs (U := 32) (dst := 23) (src := idxReg) (tmp := 29)
    (x := x) (u := u.set 23 M) (out := out) (peak := peak)
    h1.len_out (nat_lt_of_ble rfl) (Nat.lt_trans hidx_hi (nat_lt_of_ble rfl)) (nat_lt_of_ble rfl)
    (Nat.ne_of_gt hidx_hi) (nat_ne_of_beq rfl) (Nat.ne_of_lt (Nat.lt_trans hidx_hi (nat_lt_of_ble rfl)))
    (by rw [getD_set_ne_b rfl]; exact ht29)
    (by rw [getD_set_ne (by omega)]; dsimp [k] at *; omega)
  rw [getD_set_same32 hc.1 rfl, getD_set_ne (by omega), List.set_set] at h2
  set u1 := u.set 23 (M + k)
  have hu1_c25 : CleanFrom 25 u1 := ((hc.mono_b (k₂ := 24) rfl).set_lt_b rfl (M + k)).mono_b rfl
  have hu1_sum : u1.sum ≤ u.sum + (M + k) := sum_set_le_add u 23 (M + k)
  have hu1_23 : u1.getD 23 0 = M + k := getD_set_same32 hc.1 rfl (M + k)
  obtain ⟨hld, hv_le⟩ := bLoadOrigTapeSymBit_runs true sndBit (B := B) (Q := Q)
    (srcSlot := 23) (dst := 24) (nat_lt_of_ble rfl) (nat_le_of_ble rfl) (nat_lt_of_ble rfl) (nat_ne_of_beq rfl)
    (u := u1) (out := out) (peak := peak)
    hu1_c25 (hp.set_ne_b rfl _) (hw.set_ne_b rfl _)
    (by rw [hu1_23]; dsimp [M]; omega) (by omega)
  simp only [↓reduceIte] at hld hv_le
  rw [hu1_23, ← qSeq_getD_eq_tapeSlot M T wst.2.2 hk_lt] at hld hv_le
  set v := symBit sndBit (((wst.2.2.2.1 :: wst.2.2.2.2).take T).getD k (0, 0))
  have hc23 := sClear32_b (j := 23) (x := x) (u := u1.set 24 v)
    (out := out) (peak := peak) hld.len_out rfl hld.sum_out
  have hfin : (u1.set 24 v).set 23 0 = u.set 24 v := cf_set1_b hc v _ rfl
  rw [hfin] at hc23
  have hall := sSeq_runs h1 (sSeq_runs h2 (sSeq_runs hld hc23))
  exact ⟨hall.mono_s (by have := hw.bnd_basic.2; dsimp [M, k] at *; unfold GateStep; omega), hv_le⟩

attribute [irreducible] bLoadQSeqBit

private def bEmitOracleQSeq (emit : Bool) : OBlock 1 :=
  (bEmitMaybeWord emit [true, false, true]).seq
    ((bEmitMaybeUnary emit 21).seq
      ((bForRangeClean 22 21
        ((bLoadQSeqBit true 22).seq
          ((bEmitMaybeClamped emit 24).seq (clearSlot 35 24)))).seq
        (regInc 35 1)))

private theorem bEmitOracleQSeq_runs (emit : Bool) {B Q : Nat}
    {x hdr : Word} {W T : Nat} {wst : sWireState} {gs : List sGateT} {u : List Nat} {peak : Nat}
    (hc : CleanFrom 22 u) (hp : RepParams x W T u) (hw : RepWst B Q x W T wst u)
    (hg : u.getD 1 0 = gs.length)
    (hm_lt : u.getD 21 0 < T)
    (hg_le : gs.length + 1 ≤ B)
    (hsum : u.sum + 26 * B + 32 ≤ peak) :
    let qSeq := (wst.2.2.2.1 :: wst.2.2.2.2).take T
    let m := u.getD 21 0
    let r := sEmitOracle gs ((List.range m).map fun j => (qSeq.getD j (0, 0)).2)
    SRuns 32 x (bEmitOracleQSeq emit) u (BuilderOut emit hdr gs)
      ((4 * m + 4) * GateStep B) peak (u.set 1 r.1.length) (BuilderOut emit hdr r.1) := by
  set qSeq := (wst.2.2.2.1 :: wst.2.2.2.2).take T
  set m := u.getD 21 0
  have hm_le_B : m ≤ B := by have := hw.bnd_basic.2; omega
  set out0 := BuilderOut emit hdr gs
  have hw_tag := bEmitMaybeWord_runs emit [true, false, true] (x := x) (u := u) (out := out0)
    (peak := peak) hc.1 (by omega)
  set out1 := out0 ++ (if emit then [true, false, true] else [])
  have hw_len := bEmitMaybeUnary_runs emit (src := 21) (nat_lt_of_ble rfl) (x := x) (u := u)
    (out := out1) (peak := peak) (hc.mono_b rfl) (by omega)
  set out2 := out1 ++ (if emit then OracleCircuit.unary m else [])
  let usAt : Nat → List Nat := fun k => (List.range k).map fun j => (qSeq.getD j (0, 0)).2
  let uAt : Nat → List Nat := fun _ => u
  let outAt : Nat → Word := fun k =>
    out2 ++ (if emit then OracleCircuit.fields ((usAt k).map (sClampIdx gs.length)) else [])
  have hout0_eq : outAt 0 = out2 := by
    dsimp [outAt, usAt]; cases emit <;> simp [OracleCircuit.fields]
  have hinv_u : ∀ j ≤ u.getD 21 0,
      (uAt j).length = 32 ∧ (uAt j).getD 22 0 = 0 ∧ (uAt j).getD 21 0 = u.getD 21 0 :=
    fun _ _ => ⟨hc.1, hc.getD_zero_b (j := 22) rfl rfl, rfl⟩
  have hstep : ∀ j < u.getD 21 0,
      SRuns 32 x ((bLoadQSeqBit true 22).seq ((bEmitMaybeClamped emit 24).seq (clearSlot 35 24)))
        (u.set 22 j) (outAt j) (3 * GateStep B) peak (u.set 22 j) (outAt (j + 1)) ∧
      (u.set 22 j).sum + 1 ≤ peak := by
    intro j hj
    have hjm : j < m := hj
    have hjT : j < T := Nat.lt_trans hjm hm_lt
    set uj := u.set 22 j
    have huj_c23 : CleanFrom 23 uj := (hc.mono_b rfl).set_lt_b rfl j
    have huj_22 : uj.getD 22 0 = j := getD_set_same32 hc.1 rfl j
    have huj_sum : uj.sum ≤ u.sum + j := sum_set_le_add u 22 j
    obtain ⟨hld, hv_le⟩ := bLoadQSeqBit_runs true (B := B) (Q := Q) (idxReg := 22)
      (nat_le_of_ble rfl) (nat_lt_of_ble rfl) (u := uj) (out := outAt j) (peak := peak)
      huj_c23 (hp.set_ne_b rfl j) (hw.set_ne_b rfl j) (by rw [huj_22]; exact hjT) (by omega)
    simp only [symBit, ↓reduceIte, huj_22] at hld hv_le
    set vj := (qSeq.getD j (0, 0)).2
    set uj1 := uj.set 24 vj
    have huj1_c31 : CleanFrom 31 uj1 := ((huj_c23.mono_b (k₂ := 25) rfl).set_lt_b rfl vj).mono_b rfl
    have huj1_sum : uj1.sum ≤ uj.sum + vj := sum_set_le_add uj 24 vj
    have huj1_1 : uj1.getD 1 0 = gs.length := by
      dsimp [uj1, uj]; rw [getD_set_ne_b rfl, getD_set_ne_b rfl, hg]
    have huj1_24 : uj1.getD 24 0 = vj := getD_set_same32 huj_c23.1 rfl vj
    have hclmp := bEmitMaybeClamped_runs emit (src := 24) (nat_lt_of_ble rfl) (x := x)
      (u := uj1) (out := outAt j) (peak := peak) huj1_c31 (by rw [huj1_24]; omega)
    rw [huj1_1, huj1_24] at hclmp
    have hout_next : outAt j ++ (if emit then OracleCircuit.unary (sClampIdx gs.length vj) else []) =
        outAt (j + 1) := by
      dsimp [outAt, usAt]
      rw [List.range_succ, List.map_append, List.map_cons, List.map_nil,
          List.map_append, List.map_cons, List.map_nil]
      cases emit <;> simp [OracleCircuit.fields, List.append_assoc, vj]
    rw [hout_next] at hclmp
    have hc24 := sClear32_b (j := 24) (x := x) (u := uj1) (out := outAt (j + 1))
      (peak := peak) hclmp.len_out rfl hclmp.sum_out
    rw [show uj1.set 24 0 = uj from by
      dsimp [uj1]; rw [List.set_set]
      exact set_eq_self_of_getD (huj_c23.1 ▸ nat_lt_of_ble rfl) (huj_c23.getD_zero_b (j := 24) rfl rfl)] at hc24
    exact ⟨(sSeq_runs hld (sSeq_runs hclmp hc24)).mono_s (steps' := 3 * GateStep B) (by unfold GateStep; omega),
      by omega⟩
  have hfr := bForRangeClean_runs (idx := 22) (bound := 21) (x := x) (u := u)
    (nat_lt_of_ble rfl) (nat_lt_of_ble rfl) (nat_ne_of_beq rfl) uAt outAt rfl hinv_u (by omega) hstep
  dsimp only [uAt] at hfr
  rw [hout0_eq] at hfr
  have hinc := sInc32_b (j := 1) (x := x) (u := u) (out := outAt m) (peak := peak) hc.1 rfl (by omega)
  rw [hg] at hinc
  set r := sEmitOracle gs (usAt m)
  have hr_out : outAt m = BuilderOut emit hdr r.1 := by
    dsimp [r]; rw [sEmitOracle_eq]; dsimp only
    rw [builderOut_snoc]
    have hlen_us : ((usAt m).map (sClampIdx gs.length)).length = m := by simp [usAt]
    dsimp [outAt, out2, out1, out0, sEncodeGateT]; rw [hlen_us]
    cases emit <;> simp [List.append_assoc]
  rw [(sEmitOracle_len gs (usAt m)).1.symm] at hinc
  have hall := sSeq_runs hw_tag (sSeq_runs hw_len (sSeq_runs hfr hinc))
  rw [hr_out] at hall
  refine hall.mono_s ?_
  have hc_aux : 3 + (4 + 3 * m) + 3 + 1 ≤ 4 * GateStep B := by unfold GateStep; omega
  have hmg : u.getD 21 0 * (3 * GateStep B + 2) ≤ (4 * m) * GateStep B := by
    rw [show u.getD 21 0 = m from rfl, Nat.mul_comm 4 m, Nat.mul_assoc]
    exact Nat.mul_le_mul_left m (by unfold GateStep; omega)
  simp only [List.length_cons, List.length_nil]
  rw [Nat.add_mul (4 * m) 4 (GateStep B)]
  omega

attribute [irreducible] bEmitOracleQSeq

private def bEmitOracleMuxS1 (emit : Bool) : OBlock 1 :=
  bForRangeClean 22 21
    ((bLoadQSeqBit false 22).seq
      ((sIfLt 32 22 10
        (bEmitAnd emit (.const 1) (.regAdd 24 0))
        ((sCopy 32 23 1 29).seq
          ((sDecOne 32 23).seq
            ((bEmitAnd emit (.regAdd 23 0) (.regAdd 24 0)).seq (clearSlot 35 23))))).seq
        (clearSlot 35 24)))

private theorem bEmitOracleMuxS1_runs (emit : Bool) {B Q : Nat}
    {x hdr : Word} {W T : Nat} {wst : sWireState} {gs : List sGateT} {u : List Nat} {peak : Nat}
    (hc : CleanFrom 22 u) (hp : RepParams x W T u) (hw : RepWst B Q x W T wst u)
    (hg : u.getD 1 0 = gs.length)
    (hm_lt : u.getD 21 0 < T)
    (hg_le : gs.length + u.getD 21 0 ≤ B)
    (hsum : u.sum + 28 * B + 36 ≤ peak) :
    let qSeq := (wst.2.2.2.1 :: wst.2.2.2.2).take T
    let m := u.getD 21 0
    let r := sEmitAll gs ((List.range m).map fun j => (qSeq.getD j (0, 0)).1)
    SRuns 32 x (bEmitOracleMuxS1 emit) u (BuilderOut emit hdr gs)
      ((6 * m + 4) * GateStep B) peak (u.set 1 r.1.length) (BuilderOut emit hdr r.1) := by
  set qSeq := (wst.2.2.2.1 :: wst.2.2.2.2).take T
  set m := u.getD 21 0
  have hm_le_B : m ≤ B := by have := hw.bnd_basic.2; omega
  let gsAt : Nat → List sGateT := fun k =>
    (List.range k).foldl
      (fun g j => (sEmitAnd g (if j = 0 then 1 else gs.length + j - 1) (qSeq.getD j (0, 0)).1).1) gs
  have hgsAt_len : ∀ k, (gsAt k).length = gs.length + k := by
    intro k; induction k with
    | zero => simp [gsAt]
    | succ k ih =>
        have hstep_eq : gsAt (k + 1) =
            (sEmitAnd (gsAt k) (if k = 0 then 1 else gs.length + k - 1) (qSeq.getD k (0, 0)).1).1 := by
          dsimp [gsAt]; rw [List.range_succ, List.foldl_append]; rfl
        rw [hstep_eq, (sEmitAnd_len ..).1, ih]; omega
  let uAt : Nat → List Nat := fun k => u.set 1 (gsAt k).length
  let outAt : Nat → Word := fun k => BuilderOut emit hdr (gsAt k)
  have hu0 : uAt 0 = u := by dsimp [uAt, gsAt]; exact set_eq_self_of_getD (hc.1 ▸ nat_lt_of_ble rfl) hg
  have hinv_u : ∀ j ≤ u.getD 21 0,
      (uAt j).length = 32 ∧ (uAt j).getD 22 0 = 0 ∧ (uAt j).getD 21 0 = u.getD 21 0 := fun j _ =>
    ⟨by simp [uAt, hc.1],
      by dsimp [uAt]; rw [getD_set_ne_b rfl]; exact hc.getD_zero_b (j := 22) rfl rfl,
      by dsimp [uAt]; rw [getD_set_ne_b rfl]⟩
  have hstep : ∀ j < u.getD 21 0,
      SRuns 32 x
        ((bLoadQSeqBit false 22).seq
          ((sIfLt 32 22 10
            (bEmitAnd emit (.const 1) (.regAdd 24 0))
            ((sCopy 32 23 1 29).seq
              ((sDecOne 32 23).seq
                ((bEmitAnd emit (.regAdd 23 0) (.regAdd 24 0)).seq (clearSlot 35 23))))).seq
            (clearSlot 35 24)))
        ((uAt j).set 22 j) (outAt j) (5 * GateStep B) peak
        ((uAt (j + 1)).set 22 j) (outAt (j + 1)) ∧
      ((uAt (j + 1)).set 22 j).sum + 1 ≤ peak := by
    intro j hj
    have hjm : j < m := hj
    have hjT : j < T := Nat.lt_trans hjm hm_lt
    set uj := (uAt j).set 22 j
    have huj_c23 : CleanFrom 23 uj := ((hc.set_lt_b rfl _).mono_b rfl).set_lt_b rfl j
    have huj_p : RepParams x W T uj := (hp.set_ne_b rfl _).set_ne_b rfl j
    have huj_w : RepWst B Q x W T wst uj := (hw.set_ne_b rfl _).set_ne_b rfl j
    have huj_22 : uj.getD 22 0 = j := getD_set_same32 (by simp [uAt, hc.1]) rfl j
    have huj_sum : uj.sum ≤ u.sum + 2 * B := by
      have s1 := sum_set_le_add u 1 (gsAt j).length
      have s2 := sum_set_le_add (uAt j) 22 j
      have hl := hgsAt_len j; dsimp only [uj, uAt] at *; omega
    obtain ⟨hld, hv_le⟩ := bLoadQSeqBit_runs false (B := B) (Q := Q) (idxReg := 22)
      (nat_le_of_ble rfl) (nat_lt_of_ble rfl) (u := uj) (out := outAt j) (peak := peak)
      huj_c23 huj_p huj_w (by rw [huj_22]; exact hjT) (by omega)
    simp only [symBit, Bool.false_eq_true, ↓reduceIte, huj_22] at hld hv_le
    set vj := (qSeq.getD j (0, 0)).1
    have hvj_le : vj ≤ B := hv_le
    set uj1 := uj.set 24 vj
    have huj1_c25 : CleanFrom 25 uj1 := (huj_c23.mono_b rfl).set_lt_b rfl vj
    have huj1_sum : uj1.sum ≤ uj.sum + vj := sum_set_le_add uj 24 vj
    have huj1_1 : uj1.getD 1 0 = (gsAt j).length := by
      dsimp [uj1, uj, uAt]; rw [getD_set_ne_b rfl, getD_set_ne_b rfl, getD_set_same32 hc.1 rfl]
    have huj1_22 : uj1.getD 22 0 = j := by rw [getD_set_ne_b rfl]; exact huj_22
    have huj1_10 : uj1.getD 10 0 = 1 := by
      dsimp [uj1]; rw [getD_set_ne_b rfl]; exact huj_p.r10
    have huj1_24 : uj1.getD 24 0 = vj := getD_set_same32 huj_c23.1 rfl vj
    have hnext_gs : (sEmitAnd (gsAt j) (if j = 0 then 1 else gs.length + j - 1) vj).1 = gsAt (j + 1) := by
      dsimp [gsAt]; rw [List.range_succ, List.foldl_append]; rfl
    have hbr : SRuns 32 x
        (sIfLt 32 22 10
          (bEmitAnd emit (.const 1) (.regAdd 24 0))
          ((sCopy 32 23 1 29).seq
            ((sDecOne 32 23).seq
              ((bEmitAnd emit (.regAdd 23 0) (.regAdd 24 0)).seq (clearSlot 35 23)))))
        uj1 (outAt j) (2 * GateStep B) peak
        (uj1.set 1 (gsAt (j + 1)).length) (outAt (j + 1)) := by
      by_cases hj0 : j = 0
      · subst hj0
        have hlt10 : uj1.getD 22 0 < uj1.getD 10 0 := by rw [huj1_22, huj1_10]; exact Nat.zero_lt_one
        have ha := bEmitAnd_runs emit (B := B) (.const 1) (.regAdd 24 0)
          trivial (safe_regAdd_b rfl) (x := x) (hdr := hdr) (gs := gsAt 0)
          (u := uj1) (peak := peak) (huj1_c25.mono_b rfl) huj1_1
          (by have := hw.bnd_basic.1; dsimp [WireExpr.eval]; omega)
          (by dsimp [WireExpr.eval]; rw [huj1_24]; exact hvj_le) (by omega)
        dsimp only [WireExpr.eval] at ha
        rw [huj1_24, Nat.add_zero] at ha
        simp only [↓reduceIte] at hnext_gs
        rw [hnext_gs] at ha
        exact (sIfLt32_true ((sCopy 32 23 1 29).seq
            ((sDecOne 32 23).seq
              ((bEmitAnd emit (.regAdd 23 0) (.regAdd 24 0)).seq (clearSlot 35 23))))
          huj1_c25.1 rfl (by omega) hlt10 ha).mono_s
          (by unfold GateStep; omega)
      · have hlt10 : ¬(uj1.getD 22 0 < uj1.getD 10 0) := by rw [huj1_22, huj1_10]; omega
        have ht29 : uj1.getD 29 0 = 0 := huj1_c25.getD_zero_b (j := 29) rfl rfl
        have hc1 := sCopy32_b (dst := 23) (src := 1) (tmp := 29) (x := x) (u := uj1) (out := outAt j)
          (peak := peak) huj1_c25.1 rfl ht29 (by rw [huj1_1, hgsAt_len]; omega)
        rw [huj1_1] at hc1
        have hs_c1 := sum_set_le_add uj1 23 (gsAt j).length
        have hgsj_le : (gsAt j).length ≤ B := by have := hgsAt_len j; omega
        have hd1 := sDecOne32_b (j := 23) (x := x) (u := uj1.set 23 (gsAt j).length)
          (out := outAt j) (peak := peak) hc1.len_out rfl (by omega)
        rw [getD_set_same32 huj1_c25.1 rfl, List.set_set] at hd1
        set wprev := (gsAt j).length - 1
        have hwprev_eq : wprev = (if j = 0 then 1 else gs.length + j - 1) := by
          dsimp [wprev]; rw [hgsAt_len]; simp [hj0]
        set uj2 := uj1.set 23 wprev
        have huj2_c27 : CleanFrom 27 uj2 := ((huj1_c25.set_lt_b rfl wprev).mono_b rfl)
        have huj2_sum : uj2.sum ≤ uj1.sum + wprev := sum_set_le_add uj1 23 wprev
        have ha := bEmitAnd_runs emit (B := B) (.regAdd 23 0) (.regAdd 24 0)
          (safe_regAdd_b rfl) (safe_regAdd_b rfl) (x := x) (hdr := hdr) (gs := gsAt j)
          (u := uj2) (peak := peak) huj2_c27 ((getD_set_ne_b rfl _).trans huj1_1)
          (by dsimp [WireExpr.eval]; rw [getD_set_same32 huj1_c25.1 rfl]; dsimp [wprev]; omega)
          (by dsimp [WireExpr.eval]; rw [getD_set_ne_b rfl, huj1_24]; exact hvj_le)
          (by dsimp [wprev] at huj2_sum; omega)
        dsimp only [WireExpr.eval] at ha
        rw [getD_set_same32 huj1_c25.1 rfl, getD_set_ne_b rfl, huj1_24,
          Nat.add_zero, Nat.add_zero, hwprev_eq, hnext_gs] at ha
        have hc23 := sClear32_b (j := 23) (x := x) (u := uj2.set 1 (gsAt (j + 1)).length)
          (out := outAt (j + 1)) (peak := peak) ha.len_out rfl ha.sum_out
        rw [set_1clear_comm (by simp [uj1, huj_c23.1])
          (by dsimp only [uj1]; rw [getD_set_ne_b rfl]; exact huj_c23.getD_zero_b rfl rfl)
          _ _ (nat_ne_of_beq rfl)] at hc23
        exact (sIfLt32_false _ huj1_c25.1 rfl (by omega) hlt10
          (sSeq_runs hc1 (sSeq_runs hd1 (sSeq_runs ha hc23)))).mono_s (by rw [hgsAt_len]; unfold GateStep; omega)
    have hc24 := sClear32_b (j := 24) (x := x) (u := uj1.set 1 (gsAt (j + 1)).length)
      (out := outAt (j + 1)) (peak := peak) hbr.len_out rfl hbr.sum_out
    have hfin24 : (uj1.set 1 (gsAt (j + 1)).length).set 24 0 = (uAt (j + 1)).set 22 j := by
      dsimp only [uj1, uj, uAt]
      rw [set_1clear_comm (by simp [hc.1]) (by rw [getD_set_ne_b rfl, getD_set_ne_b rfl]; exact hc.getD_zero_b rfl rfl) _ _ (nat_ne_of_beq rfl),
        list_set_comm_ne_b _ (i := 22) (j := 1) rfl, List.set_set]
    rw [hfin24] at hc24
    have hsum_end : ((uAt (j + 1)).set 22 j).sum + 1 ≤ peak := by
      have s1 := sum_set_le_add u 1 (gsAt (j + 1)).length
      have s2 := sum_set_le_add (uAt (j + 1)) 22 j
      have hl : (gsAt (j + 1)).length = gs.length + (j + 1) := hgsAt_len (j + 1)
      have hj_le : j < m := hjm
      dsimp only [uAt] at s2 ⊢; omega
    exact ⟨(sSeq_runs hld (sSeq_runs hbr hc24)).mono_s (by unfold GateStep; omega), hsum_end⟩
  have hfr := bForRangeClean_runs (idx := 22) (bound := 21) (x := x)
    (nat_lt_of_ble rfl) (nat_lt_of_ble rfl) (nat_ne_of_beq rfl) uAt outAt hu0 hinv_u (by omega) hstep
  dsimp only [uAt, outAt] at hfr
  have hall_eq := (sEmitAll_map_range gs m (fun j => (qSeq.getD j (0, 0)).1)).1
  have hgs_m : gsAt m = (sEmitAll gs ((List.range m).map fun j => (qSeq.getD j (0, 0)).1)).1 :=
    hall_eq.symm
  rw [hgs_m] at hfr
  refine hfr.mono_s ?_
  calc 3 + m * (5 * GateStep B + 2)
      ≤ 4 * GateStep B + m * (6 * GateStep B) :=
        Nat.add_le_add (by unfold GateStep; omega) (Nat.mul_le_mul_left m (by unfold GateStep; omega))
    _ = 4 * GateStep B + (6 * m) * GateStep B := by
        rw [← Nat.mul_assoc m 6 (GateStep B), Nat.mul_comm m 6]
    _ = (6 * m + 4) * GateStep B := by rw [← Nat.add_mul, Nat.add_comm]

attribute [irreducible] bEmitOracleMuxS1

private def bEmitAndRecent (emit guardM0 : Bool) : OBlock 1 :=
  (if guardM0 then
    sIfLt 32 21 10
      (sSetConst 32 22 1)
      ((sCopy 32 22 1 29).seq ((sDecOne 32 22).seq (sDecOne 32 22)))
   else
    (sCopy 32 22 1 29).seq ((sDecOne 32 22).seq (sDecOne 32 22))).seq
    ((sCopy 32 23 1 29).seq
      ((sDecOne 32 23).seq
        ((bEmitAnd emit (.regAdd 22 0) (.regAdd 23 0)).seq
          ((clearSlot 35 22).seq (clearSlot 35 23)))))

private theorem bEmitAndRecent_runs (emit guardM0 : Bool) {B w1 w2 : Nat}
    {x hdr : Word} {gs : List sGateT} {u : List Nat} {peak : Nat}
    (hc : CleanFrom 22 u) (hg : u.getD 1 0 = gs.length) (hr10 : u.getD 10 0 = 1)
    (h1_le : 1 ≤ B) (hg_le : gs.length + 1 ≤ B)
    (hw1 : w1 = if guardM0 ∧ u.getD 21 0 = 0 then 1 else gs.length - 2)
    (hw2 : w2 = gs.length - 1)
    (hsum : u.sum + 6 * B + 16 ≤ peak) :
    let r := sEmitAnd gs w1 w2
    SRuns 32 x (bEmitAndRecent emit guardM0) u (BuilderOut emit hdr gs)
      (4 * GateStep B) peak (u.set 1 r.1.length) (BuilderOut emit hdr r.1) := by
  have ht29 : u.getD 29 0 = 0 := hc.getD_zero_b (j := 29) rfl rfl
  have hw1_le : w1 ≤ B := by rw [hw1]; split_ifs <;> omega
  have hw2_le : w2 ≤ B := by rw [hw2]; omega
  have hsub2 : SRuns 32 x ((sCopy 32 22 1 29).seq ((sDecOne 32 22).seq (sDecOne 32 22)))
      u (BuilderOut emit hdr gs) (6 + 3 * gs.length) peak
      (u.set 22 (gs.length - 2)) (BuilderOut emit hdr gs) := by
    have c1 := sCopy32_b (dst := 22) (src := 1) (tmp := 29)
      (x := x) (u := u) (out := BuilderOut emit hdr gs) (peak := peak)
      hc.1 rfl ht29 (by rw [hg]; omega)
    rw [hg] at c1
    have s1 := sum_set_le_add u 22 gs.length
    have d1 := sDecOne32_b (j := 22) (x := x) (u := u.set 22 gs.length)
      (out := BuilderOut emit hdr gs) (peak := peak) c1.len_out rfl (by omega)
    rw [getD_set_same32 hc.1 rfl, List.set_set] at d1
    have s2 := sum_set_le_add u 22 (gs.length - 1)
    have d2 := sDecOne32_b (j := 22) (x := x) (u := u.set 22 (gs.length - 1))
      (out := BuilderOut emit hdr gs) (peak := peak) d1.len_out rfl (by omega)
    rw [getD_set_same32 hc.1 rfl, List.set_set, Nat.sub_sub] at d2
    exact (sSeq_runs c1 (sSeq_runs d1 d2)).mono_s (by omega)
  have hld1 : SRuns 32 x
      (if guardM0 then
        sIfLt 32 21 10 (sSetConst 32 22 1) ((sCopy 32 22 1 29).seq ((sDecOne 32 22).seq (sDecOne 32 22)))
       else
        (sCopy 32 22 1 29).seq ((sDecOne 32 22).seq (sDecOne 32 22)))
      u (BuilderOut emit hdr gs) (GateStep B) peak (u.set 22 w1) (BuilderOut emit hdr gs) := by
    cases guardM0
    · simp only [Bool.false_eq_true, false_and, ↓reduceIte] at hw1 ⊢
      rw [hw1]; exact hsub2.mono_s (by unfold GateStep; omega)
    · simp only [true_and, ↓reduceIte] at hw1 ⊢
      by_cases hm0 : u.getD 21 0 = 0
      · have hlt : u.getD 21 0 < u.getD 10 0 := by rw [hm0, hr10]; exact Nat.zero_lt_one
        have hw1' : w1 = 1 := by rw [hw1]; simp only [hm0, ↓reduceIte]
        rw [hw1']
        have hsc := sSetConst32_b 1 (dst := 22) (x := x) (u := u)
          (out := BuilderOut emit hdr gs) (peak := peak) hc.1 rfl (by omega)
        exact (sIfLt32_true ((sCopy 32 22 1 29).seq ((sDecOne 32 22).seq (sDecOne 32 22)))
          hc.1 rfl (by omega) hlt hsc).mono_s
          (by unfold GateStep; omega)
      · have hlt : ¬(u.getD 21 0 < u.getD 10 0) := by rw [hr10]; omega
        have hw1' : w1 = gs.length - 2 := by rw [hw1]; simp only [hm0, ↓reduceIte]
        rw [hw1']
        exact (sIfLt32_false _ hc.1 rfl (by omega) hlt hsub2).mono_s
          (by unfold GateStep; omega)
  set ua := u.set 22 w1
  have hua_sum : ua.sum ≤ u.sum + w1 := sum_set_le_add u 22 w1
  have hua_1 : ua.getD 1 0 = gs.length := by rw [getD_set_ne_b rfl]; exact hg
  have hc2 := sCopy32_b (dst := 23) (src := 1) (tmp := 29)
    (x := x) (u := ua) (out := BuilderOut emit hdr gs) (peak := peak)
    (by simp [ua, hc.1]) rfl
    (by dsimp [ua]; rw [getD_set_ne_b rfl]; exact ht29)
    (by rw [hua_1]; omega)
  rw [hua_1] at hc2
  have hs_a := sum_set_le_add ua 23 gs.length
  have hd2 := sDecOne32_b (j := 23) (x := x) (u := ua.set 23 gs.length)
    (out := BuilderOut emit hdr gs) (peak := peak) hc2.len_out rfl (by omega)
  rw [getD_set_same32 (by simp [ua, hc.1]) rfl, List.set_set, ← hw2] at hd2
  set ub := ua.set 23 w2
  have hub_c27 : CleanFrom 27 ub :=
    (((hc.mono_b (k₂ := 23) rfl).set_lt_b rfl w1).mono_b (k₂ := 24) rfl).set_lt_b rfl w2
      |>.mono_b rfl
  have hub_sum : ub.sum ≤ ua.sum + w2 := sum_set_le_add ua 23 w2
  have hub_1 : ub.getD 1 0 = gs.length := by rw [getD_set_ne_b rfl]; exact hua_1
  have hub_22 : ub.getD 22 0 = w1 := by
    dsimp [ub, ua]; rw [getD_set_ne_b rfl, getD_set_same32 hc.1 rfl]
  have hub_23 : ub.getD 23 0 = w2 := getD_set_same32 (by simp [ua, hc.1]) rfl w2
  have hand := bEmitAnd_runs emit (B := B) (.regAdd 22 0) (.regAdd 23 0)
    (safe_regAdd_b rfl) (safe_regAdd_b rfl) (x := x) (hdr := hdr) (gs := gs)
    (u := ub) (peak := peak) hub_c27 hub_1
    (by dsimp [WireExpr.eval]; rw [hub_22]; exact hw1_le)
    (by dsimp [WireExpr.eval]; rw [hub_23]; exact hw2_le) (by omega)
  dsimp only [WireExpr.eval] at hand
  rw [hub_22, hub_23, Nat.add_zero, Nat.add_zero] at hand
  set r := sEmitAnd gs w1 w2
  have hclr := sClear2_cf_b (x := x) (out := BuilderOut emit hdr r.1) hc r.1.length w1 w2 rfl hand.sum_out
  have hall := sSeq_runs hld1 (sSeq_runs hc2 (sSeq_runs hd2 (sSeq_runs hand hclr)))
  exact hall.mono_s (by unfold GateStep; omega)

attribute [irreducible] bEmitAndRecent

private def bEmitOracleMuxBody (emit : Bool) : OBlock 1 :=
  (bEmitOracleMuxS1 emit).seq
    (((bLoadQSeqBit false 21).seq ((bEmitNot emit (.regAdd 24 0)).seq (clearSlot 35 24))).seq
      ((bEmitAndRecent emit true).seq
        ((bEmitOracleQSeq emit).seq
          (bEmitAndRecent emit false))))

private theorem peak_sub30 {u4 u B peak : Nat} (h1 : u4 ≤ u + B) (h2 : u + 30 * B + 40 ≤ peak) :
    u4 + 6 * B + 16 ≤ peak := by omega

private theorem bEmitOracleMuxBody_runs (emit : Bool) {B Q : Nat}
    {x hdr : Word} {W T : Nat} {wst : sWireState} {gs : List sGateT} {u : List Nat} {peak : Nat}
    (hc : CleanFrom 22 u) (hp : RepParams x W T u) (hw : RepWst B Q x W T wst u)
    (hg : u.getD 1 0 = gs.length)
    (hm_lt : u.getD 21 0 < T)
    (hg_le : gs.length + (u.getD 21 0 + 4) ≤ B)
    (hsum : u.sum + 30 * B + 40 ≤ peak) :
    let qSeq := (wst.2.2.2.1 :: wst.2.2.2.2).take T
    let m := u.getD 21 0
    let s1 := sEmitAll gs ((List.range m).map fun j => (qSeq.getD j (0, 0)).1)
    let s2 := sEmitNot s1.1 (qSeq.getD m (0, 0)).1
    let s3 := sEmitAnd s2.1 s1.2 s2.2
    let s4 := sEmitOracle s3.1 ((List.range m).map fun j => (qSeq.getD j (0, 0)).2)
    let s5 := sEmitAnd s4.1 s3.2 s4.2
    SRuns 32 x (bEmitOracleMuxBody emit) u (BuilderOut emit hdr gs)
      ((10 * T + 20) * GateStep B) peak (u.set 1 s5.1.length) (BuilderOut emit hdr s5.1) := by
  set qSeq := (wst.2.2.2.1 :: wst.2.2.2.2).take T
  set m := u.getD 21 0
  have h1_le_B : 1 ≤ B := by have := hw.bnd_basic.1; omega
  -- 1. s1
  have hs1_runs := bEmitOracleMuxS1_runs emit (B := B) (Q := Q) (hdr := hdr) (gs := gs)
    (u := u) (peak := peak) hc hp hw hg hm_lt (by omega) (by omega)
  set s1 := sEmitAll gs ((List.range m).map fun j => (qSeq.getD j (0, 0)).1)
  have hs1_spec := sEmitAll_len gs ((List.range m).map fun j => (qSeq.getD j (0, 0)).1)
  simp only [List.length_map, List.length_range] at hs1_spec
  have hs1_len1 : s1.1.length = gs.length + m := hs1_spec.1
  set u1 := u.set 1 s1.1.length
  have hu1_c22 : CleanFrom 22 u1 := hc.set_lt_b rfl _
  have hu1_21 : u1.getD 21 0 = m := getD_set_ne_b rfl _
  have hu1_sum : u1.sum ≤ u.sum + B := by
    have := sum_set_le_add u 1 s1.1.length; dsimp only [u1]; omega
  -- 2. s2
  obtain ⟨hld_m, hvm_le⟩ := bLoadQSeqBit_runs false (B := B) (Q := Q) (idxReg := 21)
    (nat_le_of_ble rfl) (nat_lt_of_ble rfl) (u := u1) (out := BuilderOut emit hdr s1.1) (peak := peak)
    (hu1_c22.mono_b rfl) (hp.set_ne_b rfl _) (hw.set_ne_b rfl _) (by rw [hu1_21]; exact hm_lt) (by omega)
  simp only [symBit, Bool.false_eq_true, ↓reduceIte, hu1_21] at hld_m hvm_le
  set vm := (qSeq.getD m (0, 0)).1
  have hvm_le' : vm ≤ B := hvm_le
  set u1' := u1.set 24 vm
  have hu1'_sum : u1'.sum ≤ u1.sum + vm := sum_set_le_add u1 24 vm
  have hn2 := bEmitNot_runs emit (B := B) (.regAdd 24 0) (safe_regAdd_b rfl)
    (x := x) (hdr := hdr) (gs := s1.1) (u := u1') (peak := peak)
    ((hu1_c22.mono_b (k₂ := 25) rfl).set_lt_b rfl vm |>.mono_b rfl)
    ((getD_set_ne_b rfl _).trans (getD_set_same32 hc.1 rfl _))
    (by dsimp [WireExpr.eval]; rw [getD_set_same32 hu1_c22.1 rfl vm]; exact hvm_le') (by omega)
  dsimp only [WireExpr.eval] at hn2
  rw [getD_set_same32 hu1_c22.1 rfl vm, Nat.add_zero] at hn2
  set s2 := sEmitNot s1.1 vm
  have hs2_spec := sEmitNot_len s1.1 vm
  have hs2_len : s2.1.length = gs.length + m + 1 ∧ s2.2 = gs.length + m :=
    ⟨by rw [hs2_spec.1, hs1_len1], by rw [hs2_spec.2, hs1_len1]⟩
  have hc24_s2 := sClear32_b (j := 24) (x := x) (u := u1'.set 1 s2.1.length)
    (out := BuilderOut emit hdr s2.1) (peak := peak) hn2.len_out rfl hn2.sum_out
  rw [show (u1'.set 1 s2.1.length).set 24 0 = u.set 1 s2.1.length from cf_set1_ow hc _ _ _ (by decide)] at hc24_s2
  have hs2_runs := sSeq_runs hld_m (sSeq_runs hn2 hc24_s2)
  -- 3. s3 via bEmitAndRecent emit true
  set u2 := u.set 1 s2.1.length
  have hu2_sum : u2.sum ≤ u.sum + B := by
    have := sum_set_le_add u 1 s2.1.length; have := hs2_len.1; dsimp only [u2]; omega
  have hs3_runs := bEmitAndRecent_runs emit true (B := B) (w1 := s1.2) (w2 := s2.2)
    (x := x) (hdr := hdr) (gs := s2.1) (u := u2) (peak := peak)
    (hc.set_lt_b rfl _) (getD_set_same32 hc.1 rfl _)
    (by rw [getD_set_ne_b rfl]; exact hp.r10) h1_le_B (by rw [hs2_len.1]; omega)
    (by dsimp [u2]; rw [getD_set_ne_b rfl, hs1_spec.2, hs2_len.1]; simp only [true_and]; dsimp [m]; split_ifs <;> omega)
    (by rw [hs2_len.1, hs2_len.2]; omega) (by omega)
  dsimp only at hs3_runs
  set s3 := sEmitAnd s2.1 s1.2 s2.2
  rw [show u2.set 1 s3.1.length = u.set 1 s3.1.length from List.set_set ..] at hs3_runs
  have hs3_spec := sEmitAnd_len s2.1 s1.2 s2.2
  have hs3_len : s3.1.length = gs.length + m + 2 ∧ s3.2 = gs.length + m + 1 :=
    ⟨by rw [hs3_spec.1, hs2_len.1], by rw [hs3_spec.2, hs2_len.1]⟩
  -- 4. s4
  set u3 := u.set 1 s3.1.length
  have hu3_sum : u3.sum ≤ u.sum + B := by
    have := sum_set_le_add u 1 s3.1.length; have := hs3_len.1; dsimp only [u3]; omega
  have hs4_runs := bEmitOracleQSeq_runs emit (B := B) (Q := Q) (hdr := hdr) (gs := s3.1)
    (u := u3) (peak := peak) (hc.set_lt_b rfl _) (hp.set_ne_b rfl _)
    (hw.set_ne_b rfl _) (getD_set_same32 hc.1 rfl _)
    (by rw [getD_set_ne_b rfl]; exact hm_lt) (by rw [hs3_len.1]; omega) (by omega)
  dsimp only [u3] at hs4_runs
  rw [getD_set_ne_b rfl, List.set_set] at hs4_runs
  set s4 := sEmitOracle s3.1 ((List.range m).map fun j => (qSeq.getD j (0, 0)).2)
  have hs4_spec := sEmitOracle_len s3.1 ((List.range m).map fun j => (qSeq.getD j (0, 0)).2)
  have hs4_len : s4.1.length = gs.length + m + 3 ∧ s4.2 = gs.length + m + 2 :=
    ⟨by rw [hs4_spec.1, hs3_len.1], by rw [hs4_spec.2, hs3_len.1]⟩
  -- 5. s5 via bEmitAndRecent emit false
  set u4 := u.set 1 s4.1.length
  have hs4_le : s4.1.length + 1 ≤ B := hs4_len.1.symm ▸ (Nat.add_assoc gs.length m 4 ▸ hg_le : gs.length + m + 3 + 1 ≤ B)
  have hu4_sum : u4.sum ≤ u.sum + B :=
    Nat.le_trans (sum_set_le_add u 1 s4.1.length) (Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right _ 1) hs4_le) _)
  have hs5_runs := bEmitAndRecent_runs emit false (B := B) (w1 := s3.2) (w2 := s4.2)
    (x := x) (hdr := hdr) (gs := s4.1) (u := u4) (peak := peak)
    (hc.set_lt (by decide) _) (getD_set_same (hc.1 ▸ by decide) _)
    (by rw [getD_set_ne (by decide)]; exact hp.r10) h1_le_B hs4_le
    (by rw [hs4_len.1, hs3_len.2]; simp only [Bool.false_eq_true, false_and, ↓reduceIte]
        exact (Nat.add_sub_cancel (gs.length + m + 1) 2).symm)
    (hs4_len.1.symm ▸ hs4_len.2.symm ▸ (Nat.add_sub_cancel (gs.length + m + 2) 1).symm)
    (peak_sub30 hu4_sum hsum)
  dsimp only at hs5_runs
  set s5 := sEmitAnd s4.1 s3.2 s4.2
  rw [show u4.set 1 s5.1.length = u.set 1 s5.1.length from List.set_set ..] at hs5_runs
  have hall := sSeq_runs hs1_runs (sSeq_runs hs2_runs (sSeq_runs hs3_runs (sSeq_runs hs4_runs hs5_runs)))
  refine hall.mono_s ?_
  have hc2_bnd : 2 * GateStep B + (GateStep B + 1) ≤ 4 * GateStep B := by unfold GateStep; omega
  calc (6 * m + 4) * GateStep B +
        ((2 * GateStep B + (GateStep B + 1)) +
          (4 * GateStep B + ((4 * m + 4) * GateStep B + 4 * GateStep B)))
      ≤ (6 * m + 4) * GateStep B + (4 * GateStep B + (4 * GateStep B + ((4 * m + 4) * GateStep B + 4 * GateStep B))) :=
        Nat.add_le_add_left (Nat.add_le_add_right hc2_bnd _) _
    _ = (10 * m + 20) * GateStep B := by simp only [← Nat.add_mul]; apply congrArg (· * GateStep B); omega
    _ ≤ (10 * T + 20) * GateStep B := Nat.mul_le_mul_right _ (by omega)

attribute [irreducible] bEmitOracleMuxBody

private def bEmitOracleMux (emit : Bool) : OBlock 1 :=
  (sCopy 32 20 1 29).seq
    ((bForRangeClean 21 4 (bEmitOracleMuxBody emit)).seq
      ((sCopy 32 22 20 29).seq
        ((clearSlot 35 20).seq
          ((bForRangeClean 21 4
            ((bEmitOr emit (.regAdd 20 0) (.reg2Add 22 21 3)).seq
              (((sCopy 32 20 1 29).seq (sDecOne 32 20)).seq
                ((sAddReg 32 22 21 29).seq (sIncConst 32 22 4))))).seq
            (clearSlot 35 22)))))

private theorem oracleMuxPrefix_mono {a b : Nat} (hab : a ≤ b) :
    oracleMuxPrefix a ≤ oracleMuxPrefix b := by
  induction hab with
  | refl => exact Nat.le_refl _
  | step _ ih => simp [oracleMuxPrefix]; omega

private structure OracleMuxBounds (g0 T B : Nat) : Prop where
  g0_B : g0 ≤ B
  T_B : T ≤ B
  r1_len_B : g0 + oracleMuxPrefix T ≤ B
  r2_le_B : g0 + oracleMuxPrefix T + 4 * T - 1 ≤ B
  s1_gsm_le : ∀ {m}, m < T → (g0 + oracleMuxPrefix m) + (m + 4) ≤ B
  s2_anym_1_le : ∀ {m}, m < T → (g0 + oracleMuxPrefix T + 4 * m) + 4 ≤ B
  s2_anym_2_le : ∀ {m}, m < T → g0 + oracleMuxPrefix T + 4 * m - 1 ≤ B
  s2_ev_le : ∀ {m}, m < T → g0 + oracleMuxPrefix m + m + 3 ≤ B
  s2_anym1_le : ∀ {m}, m < T → g0 + oracleMuxPrefix T + 4 * (m + 1) ≤ B

private theorem mk_oracleMuxBounds {g0 T B : Nat}
    (hT : T ≤ B) (hg_le : g0 + oracleMuxGates T ≤ B) :
    OracleMuxBounds g0 T B := by
  unfold oracleMuxGates at hg_le
  have hm_bnd : ∀ m < T, oracleMuxPrefix (m + 1) ≤ oracleMuxPrefix T ∧
      oracleMuxPrefix m ≤ oracleMuxPrefix T ∧ 4 * (m + 1) ≤ 4 * T := fun m hm =>
    ⟨oracleMuxPrefix_mono hm, oracleMuxPrefix_mono (Nat.le_of_lt hm), Nat.mul_le_mul_left 4 hm⟩
  refine ⟨?_, hT, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    try (intro m hm'; obtain ⟨h1, h2, h3⟩ := hm_bnd m hm'; simp only [oracleMuxPrefix] at h1 h2)
    omega

private theorem oracleMux_step1 (emit : Bool) {B Q : Nat}
    {x hdr : Word} {W T : Nat} {wst : sWireState} {gs : List sGateT} {u : List Nat} {peak : Nat}
    (Bnd : OracleMuxBounds gs.length T B) (hsum : u.sum + 34 * B + 48 ≤ peak)
    (hc : CleanFrom 20 u) (hp : RepParams x W T u) (hw : RepWst B Q x W T wst u)
    (hu0_sum : (u.set 20 gs.length).sum ≤ u.sum + gs.length) :
    let u0 := u.set 20 gs.length
    let qSeq := (wst.2.2.2.1 :: wst.2.2.2.2).take T
    let step := fun (g : List sGateT) (m : Nat) =>
      let s1 := sEmitAll g ((List.range m).map fun j => (qSeq.getD j (0, 0)).1)
      let s2 := sEmitNot s1.1 (qSeq.getD m (0, 0)).1
      let s3 := sEmitAnd s2.1 s1.2 s2.2
      let s4 := sEmitOracle s3.1 ((List.range m).map fun j => (qSeq.getD j (0, 0)).2)
      sEmitAnd s4.1 s3.2 s4.2
    let gs1At : Nat → List sGateT := fun k => (List.range k).foldl (fun g m => (step g m).1) gs
    let u1At : Nat → List Nat := fun k => u0.set 1 (gs1At k).length
    let out1At : Nat → Word := fun k => BuilderOut emit hdr (gs1At k)
    (hgs1_len : ∀ k, (gs1At k).length = gs.length + oracleMuxPrefix k) →
    ∀ m < u0.getD 4 0,
      SRuns 32 x (bEmitOracleMuxBody emit) ((u1At m).set 21 m) (out1At m)
        ((10 * T + 20) * GateStep B) peak ((u1At (m + 1)).set 21 m) (out1At (m + 1)) ∧
      ((u1At (m + 1)).set 21 m).sum + 1 ≤ peak := by
  intro u0 qSeq step gs1At u1At out1At hgs1_len m hm
  have hu0_c21 : CleanFrom 21 u0 := (hc.mono_b rfl).set_lt_b rfl gs.length
  have hu0_p : RepParams x W T u0 := hp.set_ne_b rfl gs.length
  have hu0_w : RepWst B Q x W T wst u0 := hw.set_ne_b rfl gs.length
  rw [hu0_p.r4] at hm
  set um := (u1At m).set 21 m
  have hum_c22 : CleanFrom 22 um := ((hu0_c21.set_lt_b rfl _).mono_b rfl).set_lt_b rfl m
  have hum_p : RepParams x W T um := (hu0_p.set_ne_b rfl _).set_ne_b rfl m
  have hum_w : RepWst B Q x W T wst um := (hu0_w.set_ne_b rfl _).set_ne_b rfl m
  have hum_1 : um.getD 1 0 = (gs1At m).length :=
    (getD_set_ne_b rfl _).trans (getD_set_same32 hu0_c21.1 rfl _)
  have hum_21 : um.getD 21 0 = m := getD_set_same32 ((List.length_set ..).trans hu0_c21.1) rfl m
  have hgm_B : (gs1At m).length ≤ B :=
    (hgs1_len m).symm ▸ le_trans (Nat.le_add_right _ (m + 4)) (Bnd.s1_gsm_le hm)
  have hum_sum : um.sum ≤ u.sum + 3 * B := by
    have hs := sum_set2_le_of 1 21 hu0_sum hgm_B (le_of_lt hm)
    have _ := Bnd.g0_B; have _ := Bnd.T_B; dsimp only [um, u1At, u0]; omega
  have hb := bEmitOracleMuxBody_runs emit (B := B) (Q := Q) (hdr := hdr) (gs := gs1At m)
    (u := um) (peak := peak) hum_c22 hum_p hum_w hum_1 (hum_21.symm ▸ hm)
    (by rw [hum_21, hgs1_len m]; exact Bnd.s1_gsm_le hm)
    (Nat.add_le_add_right (Nat.add_le_add_right hum_sum _) _ |>.trans
      (peak_mk (nat_le_of_ble rfl) (nat_le_of_ble rfl) hsum))
  dsimp only at hb
  rw [hum_21] at hb
  have hnext_gs : (step (gs1At m) m).1 = gs1At (m + 1) := by
    dsimp [gs1At]; rw [List.range_succ, List.foldl_append]; rfl
  change SRuns 32 x _ um _ _ _ (um.set 1 (step (gs1At m) m).1.length)
    (BuilderOut emit hdr (step (gs1At m) m).1) at hb
  rw [hnext_gs] at hb
  have hnext_u : um.set 1 (gs1At (m + 1)).length = (u1At (m + 1)).set 21 m := by
    dsimp only [um, u1At]; rw [list_set_comm_ne_b _ (i := 21) (j := 1) rfl, List.set_set]
  rw [hnext_u] at hb
  have hlen1 := hgs1_len (m + 1)
  have hsm1 : (gs1At (m + 1)).length ≤ B :=
    hlen1 ▸ (by simpa [oracleMuxPrefix, Nat.add_assoc] using Bnd.s1_gsm_le hm)
  have hs_end := sum_set2_le_of 1 21 hu0_sum hsm1 (le_of_lt hm)
  have _ := Bnd.g0_B; have _ := Bnd.T_B
  exact ⟨hb, by dsimp only [u1At, u0]; omega⟩

private theorem oracleMux_step2 (emit : Bool) {B : Nat}
    {x hdr : Word} {W T : Nat} {gs r1_1 : List sGateT} {u : List Nat} {peak : Nat}
    (Bnd : OracleMuxBounds gs.length T B) (hsum : u.sum + 34 * B + 48 ≤ peak)
    (hc : CleanFrom 20 u) (hp : RepParams x W T u)
    (hr1_len : r1_1.length = gs.length + oracleMuxPrefix T) :
    let anyAt : Nat → List sGateT × Nat := fun k =>
      sEmitAny r1_1 ((List.range k).map (fun m => gs.length + oracleMuxPrefix m + m + 3))
    let u2At : Nat → List Nat := fun k =>
      (((u.set 20 (anyAt k).2).set 1 (anyAt k).1.length).set 22 (gs.length + oracleMuxPrefix k))
    let out2At : Nat → Word := fun k => BuilderOut emit hdr (anyAt k).1
    ∀ m < (u2At 0).getD 4 0,
      SRuns 32 x
        ((bEmitOr emit (.regAdd 20 0) (.reg2Add 22 21 3)).seq
          (((sCopy 32 20 1 29).seq (sDecOne 32 20)).seq
            ((sAddReg 32 22 21 29).seq (sIncConst 32 22 4))))
        ((u2At m).set 21 m) (out2At m) (7 * GateStep B) peak
        ((u2At (m + 1)).set 21 m) (out2At (m + 1)) ∧
      ((u2At (m + 1)).set 21 m).sum + 1 ≤ peak := by
  intro anyAt u2At out2At m hm
  have hu4_eq : (u2At 0).getD 4 0 = T :=
    (getD_set3_ne_b rfl rfl rfl ..).trans hp.r4
  rw [hu4_eq] at hm
  have hany_len : ∀ k, (anyAt k).1.length = r1_1.length + 4 * k ∧
      (anyAt k).2 = (if k = 0 then 0 else r1_1.length + 4 * k - 1) := fun k => by
    simpa using sEmitAny_len r1_1 ((List.range k).map (fun m => gs.length + oracleMuxPrefix m + m + 3))
  set um := (u2At m).set 21 m
  have hum_c26 : CleanFrom 26 um :=
    ((((hc.mono_b rfl).set_lt_b rfl (anyAt m).2).set_lt_b rfl (anyAt m).1.length).set_lt_b rfl
      (gs.length + oracleMuxPrefix m)).set_lt_b rfl m
  have hanym_1_le : (anyAt m).1.length + 4 ≤ B := by
    rw [(hany_len m).1, hr1_len]; exact Bnd.s2_anym_1_le hm
  have hanym_2_le : (anyAt m).2 ≤ B := by
    rw [(hany_len m).2]; split_ifs
    · exact Nat.zero_le B
    · rw [hr1_len]; exact Bnd.s2_anym_2_le hm
  have hum_sum : um.sum ≤ u.sum + 4 * B := by
    have s1 := sum_set_le_of 20 (le_refl u.sum) hanym_2_le
    have s2 := sum_set_le_of 1 s1 (le_trans (Nat.le_add_right _ 4) hanym_1_le)
    have s3 := sum_set_le_of 22 s2 (le_trans (Nat.le_add_right _ (m + 3)) (Bnd.s2_ev_le hm))
    have s4 := sum_set_le_of 21 s3 (le_of_lt hm)
    change um.sum ≤ u.sum + B + B + B + T at s4
    have := Bnd.T_B; omega
  have hum_1 : um.getD 1 0 = (anyAt m).1.length :=
    (getD_set2_ne_b rfl rfl ..).trans (getD_set_same32 ((List.length_set ..).trans hc.1) rfl _)
  have hum_20 : um.getD 20 0 = (anyAt m).2 :=
    (getD_set3_ne_b rfl rfl rfl ..).trans (getD_set_same32 hc.1 rfl _)
  have hum_22 : um.getD 22 0 = gs.length + oracleMuxPrefix m :=
    (getD_set_ne_b rfl _).trans (getD_set_same32 ((List.length_set ..).trans ((List.length_set ..).trans hc.1)) rfl _)
  have hu2m_len : (u2At m).length = 32 :=
    (List.length_set ..).trans ((List.length_set ..).trans ((List.length_set ..).trans hc.1))
  have hum_21 : um.getD 21 0 = m := getD_set_same32 hu2m_len rfl m
  have hor := bEmitOr_runs emit (B := B) (.regAdd 20 0) (.reg2Add 22 21 3)
    (safe_regAdd_b rfl) (safe_reg2Add_b rfl)
    (x := x) (hdr := hdr) (gs := (anyAt m).1) (u := um) (peak := peak)
    hum_c26 hum_1 hanym_1_le
    (Nat.le_of_eq (Nat.add_zero _ |>.trans hum_20) |>.trans hanym_2_le)
    (by dsimp [WireExpr.eval]; rw [hum_22, hum_21]; exact Bnd.s2_ev_le hm)
    (Nat.add_le_add_right (Nat.add_le_add_right hum_sum _) _ |>.trans
      (peak_mk (nat_le_of_ble rfl) (nat_le_of_ble rfl) hsum))
  dsimp only [WireExpr.eval] at hor
  rw [hum_20, Nat.add_zero, hum_22, hum_21] at hor
  have hany_next : sEmitOr (anyAt m).1 (anyAt m).2 (gs.length + oracleMuxPrefix m + m + 3) =
      anyAt (m + 1) := by
    dsimp [anyAt]; rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, sEmitAny_snoc]
  rw [hany_next] at hor
  have hanym1_le : (anyAt (m + 1)).1.length ≤ B := (hany_len (m + 1)).1 ▸ hr1_len ▸ Bnd.s2_anym1_le hm
  set um1 := um.set 1 (anyAt (m + 1)).1.length
  have hum1_sum : um1.sum ≤ u.sum + 5 * B := sum_kB_le (nat_le_of_ble rfl) (sum_set_le_of 1 hum_sum hanym1_le)
  have ht29_m1 : um1.getD 29 0 = 0 := (getD_set_ne_b rfl _).trans (hum_c26.getD_zero_b (j := 29) rfl rfl)
  have hum1_1 : um1.getD 1 0 = (anyAt (m + 1)).1.length := getD_set_same32 hum_c26.1 rfl _
  have hc_acc := sCopy32_b (dst := 20) (src := 1) (tmp := 29)
    (x := x) (u := um1) (out := out2At (m + 1)) (peak := peak)
    hor.len_out rfl ht29_m1 (Nat.add_le_add hum1_sum (Nat.mul_le_mul_left 2 (hum1_1.symm ▸ hanym1_le)) |>.trans
      (peak_mk0 (nat_le_of_ble rfl) hsum))
  rw [hum1_1] at hc_acc
  have hs_cacc := sum_set_le_add um1 20 (anyAt (m + 1)).1.length
  have hd_acc := sDecOne32_b (j := 20) (x := x)
    (u := um1.set 20 (anyAt (m + 1)).1.length) (out := out2At (m + 1)) (peak := peak)
    hc_acc.len_out rfl (hs_cacc.trans (Nat.add_le_add hum1_sum hanym1_le) |>.trans
      (peak_m1 (nat_le_of_ble rfl) hsum))
  have hany_2_next : (anyAt (m + 1)).1.length - 1 = (anyAt (m + 1)).2 := by
    rw [(hany_len (m + 1)).1, (hany_len (m + 1)).2]; exact Nat.add_sub_cancel _ 1
  rw [getD_set_same32 ((List.length_set ..).trans hum_c26.1) rfl, List.set_set, hany_2_next] at hd_acc
  set um2 := um1.set 20 (anyAt (m + 1)).2
  have hanym2_le : (anyAt (m + 1)).2 ≤ B := hany_2_next ▸ le_trans (Nat.sub_le _ 1) hanym1_le
  have hum2_sum : um2.sum ≤ u.sum + 6 * B := sum_kB_le (nat_le_of_ble rfl) (sum_set_le_of 20 hum1_sum hanym2_le)
  have hum2_22 : um2.getD 22 0 = gs.length + oracleMuxPrefix m := (getD_set2_ne_b rfl rfl ..).trans hum_22
  have hum2_21 : um2.getD 21 0 = m := (getD_set2_ne_b rfl rfl ..).trans hum_21
  have hm_B' : m ≤ B := by
    have := Bnd.s2_ev_le hm; exact le_trans (Nat.le_add_left _ _) (le_trans (Nat.le_add_right _ 3) this)
  have hadd_g := sAddReg32_b (dst := 22) (src := 21) (tmp := 29)
    (x := x) (u := um2) (out := out2At (m + 1)) (peak := peak)
    hd_acc.len_out rfl ((getD_set_ne_b rfl _).trans ht29_m1)
    (Nat.add_le_add hum2_sum (Nat.mul_le_mul_left 2 (hum2_21.symm ▸ hm_B')) |>.trans
      (peak_mk0 (nat_le_of_ble rfl) hsum))
  rw [hum2_22, hum2_21] at hadd_g
  have hs_addg := sum_set_le_add um2 22 (gs.length + oracleMuxPrefix m + m)
  have hinc_g := sIncConst32_b 4 (dst := 22) (x := x)
    (u := um2.set 22 (gs.length + oracleMuxPrefix m + m)) (out := out2At (m + 1)) (peak := peak)
    hadd_g.len_out rfl
    (Nat.add_le_add_right (hs_addg.trans (Nat.add_le_add hum2_sum (le_trans (Nat.le_add_right _ 3) (Bnd.s2_ev_le hm)))) 4 |>.trans
      (peak_m1_c (nat_le_of_ble rfl) (nat_le_of_ble rfl) hsum))
  have hpref_next : gs.length + oracleMuxPrefix m + m + 4 = gs.length + oracleMuxPrefix (m + 1) := by
    simp [oracleMuxPrefix, Nat.add_assoc]
  rw [getD_set_same32 ((List.length_set ..).trans ((List.length_set ..).trans hum_c26.1)) rfl,
    List.set_set, hpref_next] at hinc_g
  have hfin_u2 : um2.set 22 (gs.length + oracleMuxPrefix (m + 1)) = (u2At (m + 1)).set 21 m := by
    dsimp only [um2, um1, um, u2At]
    rw [list_set_comm_ne_b _ (i := 21) (j := 1) rfl, list_set_comm_ne_b _ (i := 22) (j := 1) rfl, List.set_set,
      list_set_comm_ne_b _ (i := 21) (j := 20) rfl, list_set_comm_ne_b _ (i := 22) (j := 20) rfl,
      list_set_comm_ne_b _ (i := 1) (j := 20) rfl, List.set_set,
      list_set_comm_ne_b _ (i := 21) (j := 22) rfl, List.set_set]
  rw [hfin_u2] at hinc_g
  have hsum_end : ((u2At (m + 1)).set 21 m).sum + 1 ≤ peak := by
    have s1 := sum_set_le_of 20 (le_refl u.sum) hanym2_le
    have s2 := sum_set_le_of 1 s1 hanym1_le
    have hm1_le : gs.length + oracleMuxPrefix (m + 1) ≤ B := by
      rw [← hpref_next, Nat.add_assoc]; exact Bnd.s1_gsm_le hm
    have s3 := sum_set_le_of 22 s2 hm1_le
    have s4 := sum_set_le_of 21 s3 (le_of_lt hm)
    have _ := Bnd.T_B; dsimp only [u2At]; omega
  have hbody2 := sSeq_runs hor (sSeq_runs (sSeq_runs hc_acc hd_acc) (sSeq_runs hadd_g hinc_g))
  have hgs_eq : GateStep B = 200 * (B + 1) := rfl
  have hcost2 : 5 * GateStep B + (((4 + 3 * (anyAt (m + 1)).1.length) + 1) + ((3 + 3 * m) + 4)) ≤ 7 * GateStep B := by
    omega
  exact ⟨hbody2.mono_s hcost2, hsum_end⟩

private theorem bEmitOracleMux_runs (emit : Bool) {B Q : Nat}
    {x hdr : Word} {W T : Nat} {wst : sWireState} {gs : List sGateT} {u : List Nat} {peak : Nat}
    (hc : CleanFrom 20 u) (hp : RepParams x W T u) (hw : RepWst B Q x W T wst u)
    (hg : u.getD 1 0 = gs.length)
    (hg_le : gs.length + oracleMuxGates T ≤ B)
    (hsum : u.sum + 34 * B + 48 ≤ peak) :
    let r := sEmitOracleMux T gs wst.2.2
    SRuns 32 x (bEmitOracleMux emit) u (BuilderOut emit hdr gs)
      ((10 * T * T + 32 * T + 16) * GateStep B) peak
      ((u.set 20 r.2).set 1 r.1.length) (BuilderOut emit hdr r.1) ∧
    r.2 ≤ B := by
  have hT_le_B : T ≤ B := by have := hw.bnd_basic.2; omega
  have Bnd := mk_oracleMuxBounds (g0 := gs.length) (T := T) (B := B) hT_le_B hg_le
  set qSeq := (wst.2.2.2.1 :: wst.2.2.2.2).take T
  let step := fun (g : List sGateT) (m : Nat) =>
    let s1 := sEmitAll g ((List.range m).map fun j => (qSeq.getD j (0, 0)).1)
    let s2 := sEmitNot s1.1 (qSeq.getD m (0, 0)).1
    let s3 := sEmitAnd s2.1 s1.2 s2.2
    let s4 := sEmitOracle s3.1 ((List.range m).map fun j => (qSeq.getD j (0, 0)).2)
    sEmitAnd s4.1 s3.2 s4.2
  have hom_spec := sEmitOracleMux_spec T gs wst.2.2
  have ht29 : u.getD 29 0 = 0 := hc.getD_zero_b (j := 29) rfl rfl
  -- 0. Copy reg 1 -> 20
  have hcp0 := sCopy32_b (dst := 20) (src := 1) (tmp := 29)
    (x := x) (u := u) (out := BuilderOut emit hdr gs) (peak := peak)
    hc.1 rfl ht29 (by have := Bnd.g0_B; rw [hg]; omega)
  rw [hg] at hcp0
  set u0 := u.set 20 gs.length
  have hu0_c21 : CleanFrom 21 u0 := (hc.mono_b rfl).set_lt_b rfl gs.length
  have hu0_p : RepParams x W T u0 := hp.set_ne_b rfl gs.length
  have hu0_sum : u0.sum ≤ u.sum + gs.length := sum_set_le_add u 20 gs.length
  -- 1. Phase 1 loop (m < T)
  let gs1At : Nat → List sGateT := fun k => (List.range k).foldl (fun g m => (step g m).1) gs
  have hgs1_len : ∀ k, (gs1At k).length = gs.length + oracleMuxPrefix k := by
    intro k; induction k with
    | zero => simp [gs1At, oracleMuxPrefix]
    | succ k ih =>
        have hstep_eq : gs1At (k + 1) = (step (gs1At k) k).1 := by
          dsimp [gs1At]; rw [List.range_succ, List.foldl_append]; rfl
        have hsl : (step (gs1At k) k).1.length = (gs1At k).length + (k + 4) := by
          dsimp [step]
          have a1 := (sEmitAll_len (gs1At k) ((List.range k).map fun j => (qSeq.getD j (0, 0)).1)).1
          simp only [List.length_map, List.length_range] at a1
          rw [(sEmitAnd_len ..).1, (sEmitOracle_len ..).1, (sEmitAnd_len ..).1, (sEmitNot_len ..).1, a1]
          omega
        rw [hstep_eq, hsl, ih]; simp [oracleMuxPrefix]; omega
  let u1At : Nat → List Nat := fun k => u0.set 1 (gs1At k).length
  let out1At : Nat → Word := fun k => BuilderOut emit hdr (gs1At k)
  have hu1_0 : u1At 0 = u0 :=
    set_eq_self_of_getD (hu0_c21.1 ▸ nat_lt_of_ble rfl) ((getD_set_ne_b rfl _).trans hg)
  have hinv1 : ∀ m ≤ u0.getD 4 0,
      (u1At m).length = 32 ∧ (u1At m).getD 21 0 = 0 ∧ (u1At m).getD 4 0 = u0.getD 4 0 := fun m _ =>
    ⟨(List.length_set ..).trans hu0_c21.1,
      (getD_set_ne_b rfl _).trans (hu0_c21.getD_zero_b (j := 21) rfl rfl),
      getD_set_ne_b rfl _⟩
  have hfr1 := bForRangeClean_runs (idx := 21) (bound := 4) (x := x)
    (nat_lt_of_ble rfl) (nat_lt_of_ble rfl) (nat_ne_of_beq rfl) u1At out1At hu1_0 hinv1
    (by have := Bnd.g0_B; omega) (oracleMux_step1 emit Bnd hsum hc hp hw hu0_sum hgs1_len)
  dsimp only [u1At, out1At] at hfr1
  rw [hu0_p.r4] at hfr1
  set r1 := sEmitList gs (List.range T) step
  have hr1_eq : r1 = (gs1At T, (List.range T).map (fun m => gs.length + oracleMuxPrefix m + m + 3)) :=
    hom_spec.1
  have hr1_1_eq : r1.1 = gs1At T := congrArg Prod.fst hr1_eq
  rw [← hr1_1_eq] at hfr1
  have hr1_len : r1.1.length = gs.length + oracleMuxPrefix T := hr1_1_eq.symm ▸ hgs1_len T
  -- 2. Phase 2 setup: copy 20 -> 22, clear 20
  set ua := u0.set 1 r1.1.length
  have hua_sum : ua.sum ≤ u.sum + 2 * B :=
    sum_0_2B_le (sum_set_le_of 1 (Nat.le_trans hu0_sum (Nat.add_le_add_left Bnd.g0_B _)) (hr1_len ▸ Bnd.r1_len_B))
  have hua_20 : ua.getD 20 0 = gs.length :=
    (getD_set_ne_b rfl _).trans (getD_set_same32 hc.1 rfl _)
  have hua_29 : ua.getD 29 0 = 0 := (getD_set2_ne_b rfl rfl ..).trans ht29
  have hcp2 := sCopy32_b (dst := 22) (src := 20) (tmp := 29)
    (x := x) (u := ua) (out := BuilderOut emit hdr r1.1) (peak := peak)
    ((List.length_set ..).trans hu0_c21.1) rfl
    hua_29 (by have := Bnd.g0_B; rw [hua_20]; omega)
  rw [hua_20] at hcp2
  have hclr20 := sClear32_b (j := 20) (x := x) (u := ua.set 22 gs.length)
    (out := BuilderOut emit hdr r1.1) (peak := peak) hcp2.len_out rfl hcp2.sum_out
  -- 3. Phase 2 loop (sEmitAny r1.1 r1.2)
  let anyAt : Nat → List sGateT × Nat := fun k =>
    sEmitAny r1.1 ((List.range k).map (fun m => gs.length + oracleMuxPrefix m + m + 3))
  have hany0 : anyAt 0 = (r1.1, 0) := by simp [anyAt, sEmitAny_nil]
  let u2At : Nat → List Nat := fun k =>
    (((u.set 20 (anyAt k).2).set 1 (anyAt k).1.length).set 22 (gs.length + oracleMuxPrefix k))
  let out2At : Nat → Word := fun k => BuilderOut emit hdr (anyAt k).1
  have hu2_init : (ua.set 22 gs.length).set 20 0 = u2At 0 := by
    dsimp only [u2At, ua, u0]; rw [hany0]; simp only [oracleMuxPrefix, Nat.add_zero]
    rw [list_set_comm_ne_b _ (i := 22) (j := 20) rfl, list_set_comm_ne_b _ (i := 1) (j := 20) rfl, List.set_set]
  rw [hu2_init] at hclr20
  have hu4_eq : (u2At 0).getD 4 0 = T :=
    (getD_set3_ne_b rfl rfl rfl ..).trans hp.r4
  have hinv2 : ∀ m ≤ (u2At 0).getD 4 0,
      (u2At m).length = 32 ∧ (u2At m).getD 21 0 = 0 ∧ (u2At m).getD 4 0 = (u2At 0).getD 4 0 := fun m _ =>
    ⟨(List.length_set ..).trans ((List.length_set ..).trans ((List.length_set ..).trans hc.1)),
      (getD_set3_ne_b rfl rfl rfl ..).trans (hc.getD_zero_b (j := 21) rfl rfl),
      (getD_set3_ne_b rfl rfl rfl ..).trans (hp.r4.trans hu4_eq.symm)⟩
  have hfr2 := bForRangeClean_runs (idx := 21) (bound := 4) (x := x) (u := u2At 0)
    (nat_lt_of_ble rfl) (nat_lt_of_ble rfl) (nat_ne_of_beq rfl) u2At out2At rfl hinv2 hclr20.sum_out
    (oracleMux_step2 emit Bnd hsum hc hp hr1_len)
  dsimp only at hfr2
  rw [hu4_eq] at hfr2
  change SRuns 32 x _ (u2At 0) (BuilderOut emit hdr (anyAt 0).1) _ peak
    (((u.set 20 (anyAt T).2).set 1 (anyAt T).1.length).set 22 (gs.length + oracleMuxPrefix T))
    (BuilderOut emit hdr (anyAt T).1) at hfr2
  rw [hany0] at hfr2
  have hanyT_eq : anyAt T = sEmitOracleMux T gs wst.2.2 := by
    dsimp [anyAt, sEmitOracleMux]
    have hr1_2 : r1.2 = (List.range T).map (fun m => gs.length + oracleMuxPrefix m + m + 3) :=
      congrArg Prod.snd hr1_eq
    rw [← hr1_2]
  rw [hanyT_eq] at hfr2
  set r := sEmitOracleMux T gs wst.2.2
  have hc22_end := sClear32_b (j := 22) (x := x)
    (u := ((u.set 20 r.2).set 1 r.1.length).set 22 (gs.length + oracleMuxPrefix T))
    (out := BuilderOut emit hdr r.1) (peak := peak) hfr2.len_out rfl hfr2.sum_out
  have hfin_end : (((u.set 20 r.2).set 1 r.1.length).set 22 (gs.length + oracleMuxPrefix T)).set 22 0 =
      (u.set 20 r.2).set 1 r.1.length := by
    rw [List.set_set]
    exact set_eq_self_of_getD ((List.length_set ..).trans ((List.length_set ..).trans hc.1) ▸ nat_lt_of_ble rfl)
      ((getD_set_ne_b rfl _).trans ((getD_set_ne_b rfl _).trans (hc.getD_zero_b (j := 22) rfl rfl)))
  rw [hfin_end] at hc22_end
  have hr2_le : r.2 ≤ B := by
    rw [hom_spec.2.2]; split_ifs
    · exact Nat.zero_le B
    · unfold oracleMuxGates; rw [← Nat.add_assoc]; exact Bnd.r2_le_B
  have hall := sSeq_runs hcp0 (sSeq_runs hfr1 (sSeq_runs hcp2 (sSeq_runs hclr20 (sSeq_runs hfr2 hc22_end))))
  exact ⟨hall.mono_s (oracleMux_cost_mono Bnd.g0_B), hr2_le⟩

attribute [irreducible] bEmitOracleMux sEmitOracleMux

private def bEmitLeadsRow (Q : Nat) (rowModes : List Nat) (target : Nat) (emit : Bool) : OBlock 1 :=
  let nCells := (Q + 1) * 9
  (oListSeq ((List.range nCells).map fun idx =>
    let mode := rowModes.getD idx 0
    if mode = 1 then bEmitAnd emit (.regAdd 19 (9 + 2 * idx)) (.const 1)
    else if mode = 2 then bEmitAnd emit (.regAdd 19 (9 + 2 * idx)) (.regAdd 21 0)
    else if mode = 3 then bEmitAnd emit (.regAdd 19 (9 + 2 * idx)) (.regAdd 20 0)
    else bEmitAnd emit (.const 0) (.const 0))).seq
    (bEmitStaticAny emit 22 (target * (5 * nCells) + nCells)
      (fun idx => target * (5 * nCells) + idx) nCells)

private theorem bEmitLeadsRow_runs (Q : Nat) (rowModes : List Nat) (target : Nat) (emit : Bool)
    {B g0 w4 w5 shBase : Nat} {x hdr : Word} {cellWires : List Nat} {gs : List sGateT}
    {u : List Nat} {peak : Nat}
    (hc : CleanFrom 23 u) (hg : u.getD 1 0 = gs.length)
    (h19 : u.getD 19 0 = g0) (h20 : u.getD 20 0 = w4)
    (h21 : u.getD 21 0 = w5) (h22 : u.getD 22 0 = shBase)
    (h1_le : 1 ≤ B) (hw4_le : w4 ≤ B) (hw5_le : w5 ≤ B)
    (hcw : ∀ idx < (Q + 1) * 9, cellWires.getD idx 0 = g0 + (9 + 2 * idx) ∧ cellWires.getD idx 0 ≤ B)
    (hg_eq : gs.length = shBase + target * (5 * ((Q + 1) * 9)))
    (hg_le : gs.length + 5 * ((Q + 1) * 9) ≤ B)
    (hsum : u.sum + 6 * B + 16 ≤ peak) :
    let nCells := (Q + 1) * 9
    let rt := sEmitList gs (List.range nCells) fun gC idx =>
      let cellW := cellWires.getD idx 0
      let mode := rowModes.getD idx 0
      if mode = 1 then sEmitAnd gC cellW 1
      else if mode = 2 then sEmitAnd gC cellW w5
      else if mode = 3 then sEmitAnd gC cellW w4
      else sEmitAnd gC 0 0
    let r := sEmitAny rt.1 rt.2
    SRuns 32 x (bEmitLeadsRow Q rowModes target emit) u (BuilderOut emit hdr gs)
      ((6 * nCells) * GateStep B) peak (u.set 1 r.1.length) (BuilderOut emit hdr r.1) ∧
    r.1.length = gs.length + 5 * nCells ∧
    r.2 = gs.length + (5 * nCells - 1) := by
  set nCells := (Q + 1) * 9
  let stepCell := fun (gC : List sGateT) (idx : Nat) =>
    let cellW := cellWires.getD idx 0
    let mode := rowModes.getD idx 0
    if mode = 1 then sEmitAnd gC cellW 1
    else if mode = 2 then sEmitAnd gC cellW w5
    else if mode = 3 then sEmitAnd gC cellW w4
    else sEmitAnd gC 0 0
  have hstep_len : ∀ gC idx, idx < nCells →
      (stepCell gC idx).1.length = gC.length + 1 ∧ (stepCell gC idx).2 = gC.length + 0 := by
    intro gC idx _; dsimp only [stepCell]
    split_ifs <;> exact sEmitAnd_len ..
  obtain ⟨hrt_runs, hrt_1_len, hrt_2_eq⟩ := bEmitStaticList_runs nCells 1 0 (GateStep B)
    (fun idx =>
      let mode := rowModes.getD idx 0
      if mode = 1 then bEmitAnd emit (.regAdd 19 (9 + 2 * idx)) (.const 1)
      else if mode = 2 then bEmitAnd emit (.regAdd 19 (9 + 2 * idx)) (.regAdd 21 0)
      else if mode = 3 then bEmitAnd emit (.regAdd 19 (9 + 2 * idx)) (.regAdd 20 0)
      else bEmitAnd emit (.const 0) (.const 0))
    stepCell (emit := emit) (x := x) (hdr := hdr) (gs := gs) (u := u) (peak := peak)
    hc.1 hg (by omega) hstep_len
    (fun gC i hi hglen => by
      set ui := u.set 1 gC.length
      have hui_c27 : CleanFrom 27 ui := (hc.set_lt_b rfl _).mono_b rfl
      have hui_g : ui.getD 1 0 = gC.length := getD_set_same32 hc.1 rfl _
      have hui_19 : ui.getD 19 0 = g0 := by dsimp [ui]; rw [getD_set_ne_b rfl]; exact h19
      have hui_20 : ui.getD 20 0 = w4 := by dsimp [ui]; rw [getD_set_ne_b rfl]; exact h20
      have hui_21 : ui.getD 21 0 = w5 := by dsimp [ui]; rw [getD_set_ne_b rfl]; exact h21
      have hui_sum : ui.sum ≤ u.sum + B := by
        have := sum_set_le_add u 1 gC.length
        have : i < nCells := hi
        dsimp only [ui]; omega
      obtain ⟨hcw_eq, hcw_le⟩ := hcw i hi
      have run_mode : ∀ (e1 e2 : WireExpr) (hs1 : e1.Safe 27) (hs2 : e2.Safe 27) {w1 w2 : Nat},
          e1.eval ui = w1 → e2.eval ui = w2 → w1 ≤ B → w2 ≤ B →
          SRuns 32 x (bEmitAnd emit e1 e2) ui (BuilderOut emit hdr gC) (GateStep B) peak
            (u.set 1 (sEmitAnd gC w1 w2).1.length) (BuilderOut emit hdr (sEmitAnd gC w1 w2).1) := by
        intro e1 e2 hs1 hs2 w1 w2 he1 he2 hw1 hw2
        have ha := bEmitAnd_runs emit (B := B) e1 e2 hs1 hs2 (x := x) (hdr := hdr) (gs := gC)
          (u := ui) (peak := peak) hui_c27 hui_g (he1.symm ▸ hw1) (he2.symm ▸ hw2) (by omega)
        dsimp only at ha
        rw [he1, he2, show ui.set 1 (sEmitAnd gC w1 w2).1.length =
          u.set 1 (sEmitAnd gC w1 w2).1.length from List.set_set ..] at ha
        exact ha
      dsimp only [stepCell]
      by_cases hm1 : rowModes.getD i 0 = 1
      · simp only [hm1, ↓reduceIte]
        exact run_mode (.regAdd 19 (9 + 2 * i)) (.const 1) (safe_regAdd_b rfl) trivial
          (by dsimp [WireExpr.eval]; rw [hui_19, ← hcw_eq]) rfl hcw_le h1_le
      · by_cases hm2 : rowModes.getD i 0 = 2
        · simp only [hm1, hm2, ↓reduceIte]
          exact run_mode (.regAdd 19 (9 + 2 * i)) (.regAdd 21 0) (safe_regAdd_b rfl) (safe_regAdd_b rfl)
            (by dsimp [WireExpr.eval]; rw [hui_19, ← hcw_eq])
            (by dsimp [WireExpr.eval]; rw [hui_21]) hcw_le hw5_le
        · by_cases hm3 : rowModes.getD i 0 = 3
          · simp only [hm1, hm2, hm3, ↓reduceIte]
            exact run_mode (.regAdd 19 (9 + 2 * i)) (.regAdd 20 0) (safe_regAdd_b rfl) (safe_regAdd_b rfl)
              (by dsimp [WireExpr.eval]; rw [hui_19, ← hcw_eq])
              (by dsimp [WireExpr.eval]; rw [hui_20]) hcw_le hw4_le
          · simp only [hm1, hm2, hm3, ↓reduceIte]
            exact run_mode (.const 0) (.const 0) trivial trivial rfl rfl (Nat.zero_le B) (Nat.zero_le B))
  set rt := sEmitList gs (List.range nCells) stepCell
  have hrt_len' : rt.1.length = gs.length + nCells := by rw [hrt_1_len]; omega
  set u1 := u.set 1 rt.1.length
  have hu1_c26 : CleanFrom 26 u1 := (hc.set_lt_b rfl _).mono_b rfl
  have hu1_g : u1.getD 1 0 = rt.1.length := getD_set_same32 hc.1 rfl _
  have hu1_22 : u1.getD 22 0 = shBase := by dsimp [u1]; rw [getD_set_ne_b rfl]; exact h22
  have hu1_sum : u1.sum ≤ u.sum + B := by
    have := sum_set_le_add u 1 rt.1.length; dsimp only [u1]; omega
  have hrt_2_sh : rt.2 = (List.range nCells).map (fun idx => shBase + (target * (5 * nCells) + idx)) := by
    rw [hrt_2_eq]; refine List.map_congr_left fun idx _ => ?_; rw [hg_eq]; omega
  have hany_runs := bEmitStaticAny_runs emit (B := B) (baseReg := 22)
    (startOff := target * (5 * nCells) + nCells)
    (fun idx => target * (5 * nCells) + idx) nCells (nat_lt_of_ble rfl) (nat_ne_of_beq rfl)
    (x := x) (hdr := hdr) (gs := rt.1) (u := u1) (peak := peak)
    hu1_c26 hu1_g (by rw [hu1_22, hrt_len', hg_eq]; omega)
    (by rw [hrt_len']; omega)
    (fun idx hidx => by rw [hu1_22]; omega) (by omega)
  dsimp only at hany_runs
  rw [hu1_22, ← hrt_2_sh, show u1.set 1 (sEmitAny rt.1 rt.2).1.length =
    u.set 1 (sEmitAny rt.1 rt.2).1.length from List.set_set ..] at hany_runs
  have hany_spec := sEmitAny_len rt.1 rt.2
  have hrt2_len : rt.2.length = nCells := by rw [hrt_2_eq]; simp
  have hnc_ne : nCells ≠ 0 := by dsimp [nCells]; omega
  simp only [hrt2_len, hnc_ne, ↓reduceIte] at hany_spec
  refine ⟨(sSeq_runs hrt_runs hany_runs).mono_s (Nat.le_of_eq ?_),
    by rw [hany_spec.1, hrt_len']; omega, by rw [hany_spec.2, hrt_len']; omega⟩
  calc nCells * GateStep B + nCells * (5 * GateStep B)
      = nCells * GateStep B + (nCells * 5) * GateStep B := by rw [← Nat.mul_assoc nCells 5 (GateStep B)]
    _ = (nCells + nCells * 5) * GateStep B := by rw [← Nat.add_mul]
    _ = (6 * nCells) * GateStep B := by apply congrArg (· * GateStep B); omega

attribute [irreducible] bEmitLeadsRow

private def bEmitLeadsTable (Q : Nat) (leadsTable : List (List Nat)) (emit : Bool) : OBlock 1 :=
  oListSeq ((List.range (Q + 1)).map fun target =>
    bEmitLeadsRow Q (leadsTable.getD target []) target emit)

private theorem bEmitLeadsTable_runs (Q : Nat) (leadsTable : List (List Nat)) (emit : Bool)
    {B g0 w4 w5 : Nat} {x hdr : Word} {cellWires : List Nat} {gs : List sGateT}
    {u : List Nat} {peak : Nat}
    (hc : CleanFrom 23 u) (hg : u.getD 1 0 = gs.length)
    (h19 : u.getD 19 0 = g0) (h20 : u.getD 20 0 = w4)
    (h21 : u.getD 21 0 = w5) (h22 : u.getD 22 0 = gs.length)
    (h1_le : 1 ≤ B) (hw4_le : w4 ≤ B) (hw5_le : w5 ≤ B)
    (hcw : ∀ idx < (Q + 1) * 9, cellWires.getD idx 0 = g0 + (9 + 2 * idx) ∧ cellWires.getD idx 0 ≤ B)
    (hg_le : gs.length + (Q + 1) * (5 * ((Q + 1) * 9)) ≤ B)
    (hsum : u.sum + 8 * B + 16 ≤ peak) :
    let nCells := (Q + 1) * 9
    let r := sEmitList gs (List.range (Q + 1)) fun g target =>
      let rowModes := leadsTable.getD target []
      let rt := sEmitList g (List.range nCells) fun gC idx =>
        let cellW := cellWires.getD idx 0
        let mode := rowModes.getD idx 0
        if mode = 1 then sEmitAnd gC cellW 1
        else if mode = 2 then sEmitAnd gC cellW w5
        else if mode = 3 then sEmitAnd gC cellW w4
        else sEmitAnd gC 0 0
      sEmitAny rt.1 rt.2
    SRuns 32 x (bEmitLeadsTable Q leadsTable emit) u (BuilderOut emit hdr gs)
      (((Q + 1) * (6 * nCells)) * GateStep B) peak
      (u.set 1 r.1.length) (BuilderOut emit hdr r.1) ∧
    r.1.length = gs.length + (Q + 1) * (5 * nCells) := by
  set nCells := (Q + 1) * 9
  let stepTarget := fun (g : List sGateT) (target : Nat) =>
    let rowModes := leadsTable.getD target []
    let rt := sEmitList g (List.range nCells) fun gC idx =>
      let cellW := cellWires.getD idx 0
      let mode := rowModes.getD idx 0
      if mode = 1 then sEmitAnd gC cellW 1
      else if mode = 2 then sEmitAnd gC cellW w5
      else if mode = 3 then sEmitAnd gC cellW w4
      else sEmitAnd gC 0 0
    sEmitAny rt.1 rt.2
  have hstride : ∀ g target, target < Q + 1 →
      (stepTarget g target).1.length = g.length + 5 * nCells ∧
      (stepTarget g target).2 = g.length + (5 * nCells - 1) := by
    intro g target _
    dsimp only [stepTarget]
    have hrt := sEmitList_range_fixed g nCells 1 0
      (fun gC idx =>
        let cellW := cellWires.getD idx 0
        let mode := (leadsTable.getD target []).getD idx 0
        if mode = 1 then sEmitAnd gC cellW 1
        else if mode = 2 then sEmitAnd gC cellW w5
        else if mode = 3 then sEmitAnd gC cellW w4
        else sEmitAnd gC 0 0)
      (fun gC _ _ => by dsimp only; split_ifs <;> exact sEmitAnd_len ..)
    set rt := sEmitList g (List.range nCells) _
    have hrt_1 : rt.1.length = g.length + nCells := by rw [hrt.1]; dsimp only; rw [hrt.2]; omega
    have hrt_2 : rt.2.length = nCells := by rw [hrt.1]; simp
    have hany := sEmitAny_len rt.1 rt.2
    have hnc_ne : nCells ≠ 0 := by dsimp [nCells]; omega
    simp only [hrt_2, hnc_ne, ↓reduceIte] at hany
    exact ⟨by rw [hany.1, hrt_1]; omega, by rw [hany.2, hrt_1]; omega⟩
  obtain ⟨hruns, h1, _⟩ := bEmitStaticList_runs (Q + 1) (5 * nCells) (5 * nCells - 1)
    ((6 * nCells) * GateStep B)
    (fun target => bEmitLeadsRow Q (leadsTable.getD target []) target emit)
    stepTarget (emit := emit) (x := x) (hdr := hdr) (gs := gs) (u := u) (peak := peak)
    hc.1 hg (by omega) hstride
    (fun g target ht hglen => by
      have ht_mul : (target + 1) * (5 * nCells) ≤ (Q + 1) * (5 * nCells) :=
        Nat.mul_le_mul_right _ ht
      have hg_target_le : g.length + 5 * nCells ≤ B := by
        rw [hglen, Nat.mul_comm (5 * nCells) target]
        rw [Nat.add_mul] at ht_mul; simp only [Nat.one_mul] at ht_mul; omega
      set ut := u.set 1 g.length
      have hut_sum : ut.sum ≤ u.sum + B := by
        have := sum_set_le_add u 1 g.length; dsimp only [ut]; omega
      obtain ⟨hr_t, _, _⟩ := bEmitLeadsRow_runs Q (leadsTable.getD target []) target emit
        (B := B) (g0 := g0) (w4 := w4) (w5 := w5) (shBase := gs.length)
        (x := x) (hdr := hdr) (cellWires := cellWires) (gs := g) (u := ut) (peak := peak)
        (hc.set_lt (by decide) _) (getD_set_same (hc.1 ▸ by decide) _)
        (by rw [getD_set_ne (by decide)]; exact h19)
        (by rw [getD_set_ne (by decide)]; exact h20)
        (by rw [getD_set_ne (by decide)]; exact h21)
        (by rw [getD_set_ne (by decide)]; exact h22)
        h1_le hw4_le hw5_le hcw
        (by rw [hglen, Nat.mul_comm]) hg_target_le (by omega)
      dsimp only at hr_t
      rw [show ut.set 1 (stepTarget g target).1.length = u.set 1 (stepTarget g target).1.length from
        List.set_set ..] at hr_t
      exact hr_t)
  refine ⟨hruns.mono_s ?_, by rw [h1, Nat.mul_comm]⟩
  rw [← Nat.mul_assoc]

attribute [irreducible] bEmitLeadsTable

private def bEmitOpsRow (Q : Nat) (rowOps : List Bool) (opIdx : Nat) (emit : Bool) : OBlock 1 :=
  let nCells := (Q + 1) * 9
  (oListSeq ((List.range nCells).map fun idx =>
    if rowOps.getD idx false then bEmitAnd emit (.regAdd 19 (9 + 2 * idx)) (.const 1)
    else bEmitAnd emit (.const 0) (.const 0))).seq
    (bEmitStaticAny emit 20 (opIdx * (5 * nCells) + nCells)
      (fun idx => opIdx * (5 * nCells) + idx) nCells)

private theorem bEmitOpsRow_runs (Q : Nat) (rowOps : List Bool) (opIdx : Nat) (emit : Bool)
    {B g0 opBase : Nat} {x hdr : Word} {cellWires : List Nat} {gs : List sGateT}
    {u : List Nat} {peak : Nat}
    (hc : CleanFrom 23 u) (hg : u.getD 1 0 = gs.length)
    (h19 : u.getD 19 0 = g0) (h20 : u.getD 20 0 = opBase)
    (h1_le : 1 ≤ B)
    (hcw : ∀ idx < (Q + 1) * 9, cellWires.getD idx 0 = g0 + (9 + 2 * idx) ∧ cellWires.getD idx 0 ≤ B)
    (hg_eq : gs.length = opBase + opIdx * (5 * ((Q + 1) * 9)))
    (hg_le : gs.length + 5 * ((Q + 1) * 9) ≤ B)
    (hsum : u.sum + 6 * B + 16 ≤ peak) :
    let nCells := (Q + 1) * 9
    let rt := sEmitList gs (List.range nCells) fun gC idx =>
      if rowOps.getD idx false then sEmitAnd gC (cellWires.getD idx 0) 1 else sEmitAnd gC 0 0
    let r := sEmitAny rt.1 rt.2
    SRuns 32 x (bEmitOpsRow Q rowOps opIdx emit) u (BuilderOut emit hdr gs)
      ((6 * nCells) * GateStep B) peak (u.set 1 r.1.length) (BuilderOut emit hdr r.1) := by
  set nCells := (Q + 1) * 9
  let stepCell := fun (gC : List sGateT) (idx : Nat) =>
    if rowOps.getD idx false then sEmitAnd gC (cellWires.getD idx 0) 1 else sEmitAnd gC 0 0
  have hstep_len : ∀ gC idx, idx < nCells →
      (stepCell gC idx).1.length = gC.length + 1 ∧ (stepCell gC idx).2 = gC.length + 0 := by
    intro gC idx _; dsimp only [stepCell]; split_ifs <;> exact sEmitAnd_len ..
  obtain ⟨hrt_runs, hrt_1_len, hrt_2_eq⟩ := bEmitStaticList_runs nCells 1 0 (GateStep B)
    (fun idx =>
      if rowOps.getD idx false then bEmitAnd emit (.regAdd 19 (9 + 2 * idx)) (.const 1)
      else bEmitAnd emit (.const 0) (.const 0))
    stepCell (emit := emit) (x := x) (hdr := hdr) (gs := gs) (u := u) (peak := peak)
    hc.1 hg (by omega) hstep_len
    (fun gC i hi hglen => by
      set ui := u.set 1 gC.length
      have hui_c27 : CleanFrom 27 ui := (hc.set_lt_b rfl _).mono_b rfl
      have hui_g : ui.getD 1 0 = gC.length := getD_set_same32 hc.1 rfl _
      have hui_19 : ui.getD 19 0 = g0 := by dsimp [ui]; rw [getD_set_ne_b rfl]; exact h19
      have hui_sum : ui.sum ≤ u.sum + B := by
        have := sum_set_le_add u 1 gC.length
        have : i < nCells := hi
        dsimp only [ui]; omega
      obtain ⟨hcw_eq, hcw_le⟩ := hcw i hi
      dsimp only [stepCell]
      by_cases hop : rowOps.getD i false
      · simp only [hop, ↓reduceIte]
        have ha := bEmitAnd_runs emit (B := B) (.regAdd 19 (9 + 2 * i)) (.const 1)
          (safe_regAdd_b rfl) trivial (x := x) (hdr := hdr) (gs := gC) (u := ui) (peak := peak)
          hui_c27 hui_g (by dsimp [WireExpr.eval]; rw [hui_19, ← hcw_eq]; exact hcw_le) h1_le (by omega)
        dsimp only [WireExpr.eval] at ha
        rw [hui_19, ← hcw_eq, show ui.set 1 (sEmitAnd gC (cellWires.getD i 0) 1).1.length =
          u.set 1 (sEmitAnd gC (cellWires.getD i 0) 1).1.length from List.set_set ..] at ha
        exact ha
      · simp only [hop, Bool.false_eq_true, ↓reduceIte]
        have ha := bEmitAnd_runs emit (B := B) (.const 0) (.const 0)
          trivial trivial (x := x) (hdr := hdr) (gs := gC) (u := ui) (peak := peak)
          hui_c27 hui_g (Nat.zero_le B) (Nat.zero_le B) (by omega)
        dsimp only [WireExpr.eval] at ha
        rw [show ui.set 1 (sEmitAnd gC 0 0).1.length =
          u.set 1 (sEmitAnd gC 0 0).1.length from List.set_set ..] at ha
        exact ha)
  set rt := sEmitList gs (List.range nCells) stepCell
  have hrt_len' : rt.1.length = gs.length + nCells := by rw [hrt_1_len]; omega
  set u1 := u.set 1 rt.1.length
  have hu1_c26 : CleanFrom 26 u1 := (hc.set_lt_b rfl _).mono_b rfl
  have hu1_g : u1.getD 1 0 = rt.1.length := getD_set_same32 hc.1 rfl _
  have hu1_20 : u1.getD 20 0 = opBase := by dsimp [u1]; rw [getD_set_ne_b rfl]; exact h20
  have hu1_sum : u1.sum ≤ u.sum + B := by
    have := sum_set_le_add u 1 rt.1.length; dsimp only [u1]; omega
  have hrt_2_op : rt.2 = (List.range nCells).map (fun idx => opBase + (opIdx * (5 * nCells) + idx)) := by
    rw [hrt_2_eq]; refine List.map_congr_left fun idx _ => ?_; rw [hg_eq]; omega
  have hany_runs := bEmitStaticAny_runs emit (B := B) (baseReg := 20)
    (startOff := opIdx * (5 * nCells) + nCells)
    (fun idx => opIdx * (5 * nCells) + idx) nCells (nat_lt_of_ble rfl) (nat_ne_of_beq rfl)
    (x := x) (hdr := hdr) (gs := rt.1) (u := u1) (peak := peak)
    hu1_c26 hu1_g (by rw [hu1_20, hrt_len', hg_eq]; omega)
    (by rw [hrt_len']; omega)
    (fun idx hidx => by rw [hu1_20]; omega) (by omega)
  dsimp only at hany_runs
  rw [hu1_20, ← hrt_2_op, show u1.set 1 (sEmitAny rt.1 rt.2).1.length =
    u.set 1 (sEmitAny rt.1 rt.2).1.length from List.set_set ..] at hany_runs
  refine (sSeq_runs hrt_runs hany_runs).mono_s (Nat.le_of_eq ?_)
  calc nCells * GateStep B + nCells * (5 * GateStep B)
      = nCells * GateStep B + (nCells * 5) * GateStep B := by rw [← Nat.mul_assoc nCells 5 (GateStep B)]
    _ = (nCells + nCells * 5) * GateStep B := by rw [← Nat.add_mul]
    _ = (6 * nCells) * GateStep B := by apply congrArg (· * GateStep B); omega

attribute [irreducible] bEmitOpsRow

private def bEmitOpsTable (Q : Nat) (opTable : List (List Bool)) (emit : Bool) : OBlock 1 :=
  oListSeq ((List.range 10).map fun opIdx =>
    bEmitOpsRow Q (opTable.getD opIdx []) opIdx emit)

private theorem bEmitOpsTable_runs (Q : Nat) (opTable : List (List Bool)) (emit : Bool)
    {B g0 : Nat} {x hdr : Word} {cellWires : List Nat} {gs : List sGateT}
    {u : List Nat} {peak : Nat}
    (hc : CleanFrom 23 u) (hg : u.getD 1 0 = gs.length)
    (h19 : u.getD 19 0 = g0) (h20 : u.getD 20 0 = gs.length)
    (h1_le : 1 ≤ B)
    (hcw : ∀ idx < (Q + 1) * 9, cellWires.getD idx 0 = g0 + (9 + 2 * idx) ∧ cellWires.getD idx 0 ≤ B)
    (hg_le : gs.length + 10 * (5 * ((Q + 1) * 9)) ≤ B)
    (hsum : u.sum + 8 * B + 16 ≤ peak) :
    let nCells := (Q + 1) * 9
    let r := sEmitList gs (List.range 10) fun g opIdx =>
      let rowOps := opTable.getD opIdx []
      let rt := sEmitList g (List.range nCells) fun gC idx =>
        if rowOps.getD idx false then sEmitAnd gC (cellWires.getD idx 0) 1 else sEmitAnd gC 0 0
      sEmitAny rt.1 rt.2
    SRuns 32 x (bEmitOpsTable Q opTable emit) u (BuilderOut emit hdr gs)
      ((60 * nCells) * GateStep B) peak
      (u.set 1 r.1.length) (BuilderOut emit hdr r.1) ∧
    r.1.length = gs.length + 10 * (5 * nCells) ∧
    r.2 = (List.range 10).map (fun opIdx => gs.length + opIdx * (5 * nCells) + (5 * nCells - 1)) := by
  set nCells := (Q + 1) * 9
  let stepOp := fun (g : List sGateT) (opIdx : Nat) =>
    let rowOps := opTable.getD opIdx []
    let rt := sEmitList g (List.range nCells) fun gC idx =>
      if rowOps.getD idx false then sEmitAnd gC (cellWires.getD idx 0) 1 else sEmitAnd gC 0 0
    sEmitAny rt.1 rt.2
  have hstride : ∀ g opIdx, opIdx < 10 →
      (stepOp g opIdx).1.length = g.length + 5 * nCells ∧
      (stepOp g opIdx).2 = g.length + (5 * nCells - 1) := by
    intro g opIdx _
    dsimp only [stepOp]
    have hrt := sEmitList_range_fixed g nCells 1 0
      (fun gC idx =>
        if (opTable.getD opIdx []).getD idx false then sEmitAnd gC (cellWires.getD idx 0) 1
        else sEmitAnd gC 0 0)
      (fun gC _ _ => by split_ifs <;> exact sEmitAnd_len ..)
    set rt := sEmitList g (List.range nCells) _
    have hrt_1 : rt.1.length = g.length + nCells := by rw [hrt.1]; dsimp only; rw [hrt.2]; omega
    have hrt_2 : rt.2.length = nCells := by rw [hrt.1]; simp
    have hany := sEmitAny_len rt.1 rt.2
    have hnc_ne : nCells ≠ 0 := by dsimp [nCells]; omega
    simp only [hrt_2, hnc_ne, ↓reduceIte] at hany
    exact ⟨by rw [hany.1, hrt_1]; omega, by rw [hany.2, hrt_1]; omega⟩
  obtain ⟨hruns, h1, h2⟩ := bEmitStaticList_runs 10 (5 * nCells) (5 * nCells - 1)
    ((6 * nCells) * GateStep B)
    (fun opIdx => bEmitOpsRow Q (opTable.getD opIdx []) opIdx emit)
    stepOp (emit := emit) (x := x) (hdr := hdr) (gs := gs) (u := u) (peak := peak)
    hc.1 hg (by omega) hstride
    (fun g opIdx hop hglen => by
      have hg_op_le : g.length + 5 * nCells ≤ B := by
        have hop_mul : (opIdx + 1) * (5 * nCells) ≤ 10 * (5 * nCells) :=
          Nat.mul_le_mul_right _ hop
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm opIdx (5 * nCells)] at hop_mul
        rw [hglen]; omega
      set uo := u.set 1 g.length
      have huo_sum : uo.sum ≤ u.sum + B := by
        have := sum_set_le_add u 1 g.length; dsimp only [uo]; omega
      have hr_o := bEmitOpsRow_runs Q (opTable.getD opIdx []) opIdx emit
        (B := B) (g0 := g0) (opBase := gs.length)
        (x := x) (hdr := hdr) (cellWires := cellWires) (gs := g) (u := uo) (peak := peak)
        (hc.set_lt (by decide) _) (getD_set_same (hc.1 ▸ by decide) _)
        (by rw [getD_set_ne (by decide)]; exact h19)
        (by rw [getD_set_ne (by decide)]; exact h20)
        h1_le hcw (by rw [hglen, Nat.mul_comm]) hg_op_le (by omega)
      dsimp only at hr_o
      rw [show uo.set 1 (stepOp g opIdx).1.length = u.set 1 (stepOp g opIdx).1.length from
        List.set_set ..] at hr_o
      exact hr_o)
  refine ⟨hruns.mono_s ?_, by rw [h1, Nat.mul_comm], ?_⟩
  · rw [← Nat.mul_assoc, show 10 * (6 * nCells) = 60 * nCells by omega]
  · rw [h2]; refine List.map_congr_left fun opIdx _ => ?_; rw [Nat.mul_comm]

attribute [irreducible] bEmitOpsTable

private def bUpdateWstRegs (Q : Nat) : OBlock 1 :=
  let nCells := (Q + 1) * 9
  (sSetConst 32 14 1).seq
    ((sCopy 32 15 19 29).seq
      (((sCopy 32 16 19 29).seq
        ((sIncConst 32 16 ((Q + 11) * (5 * nCells))).seq
          (sAddScaledConst 32 16 7 56 29))).seq
        (((sCopy 32 17 19 29).seq
          ((sIncConst 32 17 ((Q + 11) * (5 * nCells))).seq
            (sAddScaledConst 32 17 7 126 29))).seq
          ((clearSlot 35 19).seq (clearSlot 35 20)))))

private theorem updWst_setTapeReg (dst c k : Nat) {shB L2M1 B : Nat}
    {x : Word} {u : List Nat} {out : Word} {peak : Nat}
    (hlen : u.length = 32) (hdst : Nat.ble (dst + 1) 32 = true)
    (h19 : u.getD 19 0 = shB) (h7 : u.getD 7 0 = L2M1) (h29 : u.getD 29 0 = 0)
    (hne_19 : Nat.beq dst 19 = false) (hne_7 : Nat.beq dst 7 = false) (hne_29 : Nat.beq dst 29 = false)
    (hk_le : (k + 1) * L2M1 ≤ 10 * (14 * L2M1))
    (hsh_c_B : shB + c + 10 * (14 * L2M1) ≤ B)
    (hsum : u.sum + 2 * B ≤ peak) :
    SRuns 32 x
      ((sCopy 32 dst 19 29).seq ((sIncConst 32 dst c).seq (sAddScaledConst 32 dst 7 k 29)))
      u out ((4 + 3 * shB) + (c + (3 + L2M1 * (k + 2)))) peak
      (u.set dst (shB + c + k * L2M1)) out := by
  have hsh_B : shB ≤ B := by omega
  have hshc_B : shB + c ≤ B := by omega
  have ha := sCopy32_b (dst := dst) (src := 19) (tmp := 29) (x := x) (u := u) (out := out) (peak := peak)
    hlen (by simp [hdst, hne_19, hne_29]; rfl) h29 (by rw [h19]; omega)
  rw [h19] at ha
  have hsa := sum_set_le_add u dst shB
  have hb := sIncConst32_b c (dst := dst) (x := x) (u := u.set dst shB) (out := out) (peak := peak)
    ha.len_out hdst (by omega)
  rw [getD_set_same32 hlen hdst, List.set_set] at hb
  have hsb := sum_set_le_add u dst (shB + c)
  have hc := sAddScaledConst32_b k (dst := dst) (src := 7) (tmp := 29)
    (x := x) (u := u.set dst (shB + c)) (out := out) (peak := peak)
    hb.len_out (by simp [hdst, hne_7, hne_29]; rfl) (by rw [getD_set_ne (nat_ne_of_beq hne_29).symm]; exact h29)
    (by rw [getD_set_ne (nat_ne_of_beq hne_7).symm, h7]; omega)
  rw [getD_set_same32 hlen hdst, getD_set_ne (nat_ne_of_beq hne_7).symm, h7, List.set_set] at hc
  exact sSeq_runs ha (sSeq_runs hb hc)

private theorem updWst_tape_bnd {g0 wt M B c : Nat} (hc : c + 1 ≤ 10)
    (h : g0 + wt + 10 * (14 * (2 * M + 1)) ≤ B) :
    g0 + wt + c * (14 * (2 * M + 1)) + 14 * (2 * M + 1) ≤ B := by
  have : (c + 1) * (14 * (2 * M + 1)) ≤ 10 * (14 * (2 * M + 1)) := Nat.mul_le_mul_right _ hc
  rw [Nat.add_assoc (g0 + wt), ← Nat.add_one_mul]; omega

private theorem bUpdateWstRegs_runs (Q : Nat) {B g0 : Nat}
    {x : Word} {W T : Nat} {wstNext : sWireState} {u : List Nat} {out : Word} {peak : Nat}
    (hc : CleanFrom 21 u) (hp : RepParams x W T u)
    (hbnd_basic : 2 + 2 * W ≤ B ∧ 2 * ((2 * x.length + 1) + W + T + 1) + 2 ≤ B)
    (h19 : u.getD 19 0 = g0 + shOff Q T)
    (hnext_le : g0 + tabStepGates Q T ((2 * x.length + 1) + W + T + 1) ≤ B)
    (hsh_eq : wstNext.1 = (List.range (Q + 1)).map
      (fun target => g0 + shOff Q T + target * (5 * ((Q + 1) * 9)) + (5 * ((Q + 1) * 9) - 1)))
    (hwt_eq : wstNext.2.1 = contigTape ((2 * x.length + 1) + W + T + 1)
      (g0 + wtOff Q T + 4 * (14 * (2 * ((2 * x.length + 1) + W + T + 1) + 1))))
    (hqt_eq : wstNext.2.2 = contigTape ((2 * x.length + 1) + W + T + 1)
      (g0 + wtOff Q T + 9 * (14 * (2 * ((2 * x.length + 1) + W + T + 1) + 1))))
    (hsum : u.sum + 10 * B + 32 ≤ peak) :
    ∃ u',
      SRuns 32 x (bUpdateWstRegs Q) u out (16 * GateStep B) peak u' out ∧
      CleanFrom 19 u' ∧
      RepParams x W T u' ∧
      RepWst B Q x W T wstNext u' ∧
      (∀ j < 14, u'.getD j 0 = u.getD j 0) ∧
      u'.getD 18 0 = u.getD 18 0 := by
  set M := (2 * x.length + 1) + W + T + 1
  set nCells := (Q + 1) * 9
  set shB := g0 + shOff Q T
  set wtB := g0 + wtOff Q T + 4 * (14 * (2 * M + 1))
  set qtB := g0 + wtOff Q T + 9 * (14 * (2 * M + 1))
  have htab_expand : shB + (Q + 11) * (5 * nCells) + 10 * (14 * (2 * M + 1)) ≤ B := by
    unfold tabStepGates wtOff at hnext_le; dsimp only [shB, M, nCells] at hnext_le ⊢
    simpa only [Nat.add_assoc] using hnext_le
  have h57_le : 57 * (2 * M + 1) ≤ 10 * (14 * (2 * M + 1)) :=
    (Nat.mul_le_mul_right _ (nat_le_of_ble rfl)).trans (Nat.mul_assoc 10 14 _).le
  have h127_le : 127 * (2 * M + 1) ≤ 10 * (14 * (2 * M + 1)) :=
    (Nat.mul_le_mul_right _ (nat_le_of_ble rfl)).trans (Nat.mul_assoc 10 14 _).le
  have hwtB_eq : shB + (Q + 11) * (5 * nCells) + 56 * (2 * M + 1) = wtB := by
    dsimp [shB, wtB, wtOff, nCells]; rw [← Nat.mul_assoc 4 14, Nat.add_assoc g0]
  have hqtB_eq : shB + (Q + 11) * (5 * nCells) + 126 * (2 * M + 1) = qtB := by
    dsimp [shB, qtB, wtOff, nCells]; rw [← Nat.mul_assoc 9 14, Nat.add_assoc g0]
  have hsh_le : shB ≤ B :=
    Nat.le_trans (Nat.le_add_right shB _) (Nat.le_trans (Nat.le_add_right _ _) htab_expand)
  have hwtB_le : wtB ≤ B := by
    rw [← hwtB_eq]
    have h56 : 56 * (2 * M + 1) ≤ 10 * (14 * (2 * M + 1)) :=
      (Nat.mul_le_mul_right _ (nat_le_of_ble rfl)).trans (Nat.mul_assoc 10 14 _).le
    exact Nat.le_trans (Nat.add_le_add_left h56 _) htab_expand
  have hqtB_le : qtB ≤ B := by
    rw [← hqtB_eq]
    have h126 : 126 * (2 * M + 1) ≤ 10 * (14 * (2 * M + 1)) :=
      (Nat.mul_le_mul_right _ (nat_le_of_ble rfl)).trans (Nat.mul_assoc 10 14 _).le
    exact Nat.le_trans (Nat.add_le_add_left h126 _) htab_expand
  have ht29 : u.getD 29 0 = 0 := hc.getD_zero_b rfl rfl
  -- 1. Set 14 := 1
  have hs14 := sSetConst32_b 1 (dst := 14) (x := x) (u := u) (out := out) (peak := peak) hc.1 rfl (by omega)
  set u1 := u.set 14 1
  have hu1_sum : u1.sum ≤ u.sum + 1 := sum_set_le_add u 14 1
  -- 2. Copy 19 -> 15
  have hc15 := sCopy32_b (dst := 15) (src := 19) (tmp := 29) (x := x) (u := u1) (out := out) (peak := peak)
    hs14.len_out rfl ((getD_set_ne_b rfl _).trans ht29) (by rw [getD_set_ne_b rfl, h19]; omega)
  rw [getD_set_ne_b rfl, h19] at hc15
  set u2 := u1.set 15 shB
  have hu2_sum : u2.sum ≤ u.sum + 1 + B := by
    have := sum_set_le_add u1 15 shB; dsimp only [u2]; omega
  -- 3. Set 16 := wtB
  have h16_runs := updWst_setTapeReg 16 ((Q + 11) * (5 * nCells)) 56 (x := x) (out := out) hc15.len_out rfl
    ((getD_set2_ne_b rfl rfl 1 shB).trans h19) ((getD_set2_ne_b rfl rfl 1 shB).trans hp.r7)
    ((getD_set2_ne_b rfl rfl 1 shB).trans ht29) rfl rfl rfl h57_le htab_expand (peak := peak) (by omega)
  rw [hwtB_eq] at h16_runs
  set u3 := u2.set 16 wtB
  have hu3_sum : u3.sum ≤ u.sum + 1 + 2 * B := by
    have := sum_set_le_add u2 16 wtB; dsimp only [u3]; omega
  -- 4. Set 17 := qtB
  have h17_runs := updWst_setTapeReg 17 ((Q + 11) * (5 * nCells)) 126 (x := x) (out := out) h16_runs.len_out rfl
    ((getD_set3_ne_b rfl rfl rfl 1 shB wtB).trans h19) ((getD_set3_ne_b rfl rfl rfl 1 shB wtB).trans hp.r7)
    ((getD_set3_ne_b rfl rfl rfl 1 shB wtB).trans ht29) rfl rfl rfl h127_le htab_expand (peak := peak) (by omega)
  rw [hqtB_eq] at h17_runs
  set u4 := u3.set 17 qtB
  -- 5. Clear 19, 20
  have hclr := sClear2_32_b (j1 := 19) (j2 := 20) (x := x) (out := out) h17_runs.len_out rfl rfl h17_runs.sum_out
  set u' := (u4.set 19 0).set 20 0
  have hall := sSeq_runs hs14 (sSeq_runs hc15 (sSeq_runs h16_runs (sSeq_runs h17_runs hclr)))
  refine ⟨u', hall.mono_s ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hsh_le : shB ≤ B := by omega
    have hq11_le : shB + (Q + 11) * (5 * nCells) ≤ B := by omega
    have h2M1_le : 2 * M + 1 ≤ B := by dsimp only [M] at hbnd_basic ⊢; omega
    generalize 2 * M + 1 = Lt at h2M1_le ⊢
    generalize (Q + 11) * (5 * nCells) = QN at hq11_le ⊢
    unfold GateStep; omega
  · exact ((((hc.set_lt_b rfl _).set_lt_b rfl _).set_lt_b rfl _).set_lt_b rfl _).set2_eq_zero_b rfl
  · exact (((((hp.set_ne_b rfl _).set_ne_b rfl _).set_ne_b rfl _).set_ne_b rfl _).set_ne_b rfl _).set_ne_b rfl _
  · have hu'_14 : u'.getD 14 0 = 1 :=
      (getD_set5_ne_b rfl rfl rfl rfl rfl ..).trans (getD_set_same32 hc.1 rfl _)
    have hu'_15 : u'.getD 15 0 = shB :=
      (getD_set4_ne_b rfl rfl rfl rfl ..).trans (getD_set_same32 hs14.len_out rfl _)
    have hu'_16 : u'.getD 16 0 = wtB :=
      (getD_set3_ne_b rfl rfl rfl ..).trans (getD_set_same32 hc15.len_out rfl _)
    have hu'_17 : u'.getD 17 0 = qtB :=
      (getD_set2_ne_b rfl rfl ..).trans (getD_set_same32 h16_runs.len_out rfl _)
    have hnext' : g0 + wtOff Q T + 10 * (14 * (2 * ((2 * x.length + 1) + W + T + 1) + 1)) ≤ B :=
      (Nat.add_assoc g0 (wtOff Q T) _) ▸ hnext_le
    refine ⟨by rw [hsh_eq]; simp, by rw [hwt_eq]; exact wellSizedTape_contigTape ..,
      by rw [hqt_eq]; exact wellSizedTape_contigTape .., hbnd_basic,
      Or.inr ⟨hu'_14, hu'_15.symm ▸ hsh_eq, hu'_16.symm ▸ hwt_eq, hu'_17.symm ▸ hqt_eq, ?_, ?_, ?_⟩⟩
    · rw [hu'_15]
      have : (Q + 1) * (5 * nCells) ≤ (Q + 11) * (5 * nCells) := Nat.mul_le_mul_right _ (by omega)
      dsimp only [nCells] at *; omega
    · rw [hu'_16]; exact updWst_tape_bnd (nat_le_of_ble rfl) hnext'
    · rw [hu'_17]; exact updWst_tape_bnd (nat_le_of_ble rfl) hnext'
  · intro j hj; dsimp [u', u4, u3, u2, u1]
    rw [getD_set_ne (by omega), getD_set_ne (by omega), getD_set_ne (by omega),
        getD_set_ne (by omega), getD_set_ne (by omega), getD_set_ne (by omega)]
  · dsimp [u', u4, u3, u2, u1]; exact (getD_set5_ne_b rfl rfl rfl rfl rfl ..).trans (getD_set_ne_b rfl _)

attribute [irreducible] bUpdateWstRegs

private def bEmitTableauStepFromTables (Q : Nat) (leadsTable : List (List Nat))
    (opTable : List (List Bool)) (emit : Bool) : OBlock 1 :=
  let nCells := (Q + 1) * 9
  let opWire := fun (k : Nat) => WireExpr.regAdd 20 (k * (5 * nCells) + (5 * nCells - 1))
  (((bEmitStepPreamble Q emit).seq ((clearSlot 35 20).seq (clearSlot 35 21))).seq
    ((bEmitOracleMux emit).seq
      ((bEmitNot emit (.regAdd 20 0)).seq
        (((sCopy 32 21 1 29).seq (sDecOne 32 21)).seq
          ((sCopy 32 22 1 29).seq (bEmitLeadsTable Q leadsTable emit)))))).seq
    ((((clearSlot 35 20).seq (clearSlot 35 21)).seq
      ((sCopy 32 20 1 29).seq
        ((bEmitOpsTable Q opTable emit).seq
          ((sCopy 32 19 22 29).seq (clearSlot 35 22))))).seq
      ((bEmitApplyTapeOps false emit (opWire 0) (opWire 1) (opWire 2) (opWire 3) (opWire 4)).seq
        ((bEmitApplyTapeOps true emit (opWire 5) (opWire 6) (opWire 7) (opWire 8) (opWire 9)).seq
          (bUpdateWstRegs Q))))

private theorem tab_r6c_comm {u : List Nat} (hc : CleanFrom 19 u) (g0 a4 a5 b5 a6 : Nat) :
    (((((((u.set 19 g0).set 20 a4).set 1 a5).set 21 b5).set 22 a5).set 1 a6).set 20 0).set 21 0 =
      (((u.set 19 g0).set 22 a5).set 1 a6) := by
  have hub_c20 : CleanFrom 20 (u.set 19 g0) := (hc.mono_b rfl).set_lt_b rfl g0
  rw [list_set_comm_ne_b _ (i := 20) (j := 21) rfl, list_set_comm_ne_b _ (i := 1) (j := 21) rfl,
    list_set_comm_ne_b _ (i := 22) (j := 21) rfl, List.set_set,
    list_set_comm_ne_b _ (i := 1) (j := 20) rfl, list_set_comm_ne_b _ (i := 22) (j := 20) rfl,
    list_set_comm_ne_b _ (i := 21) (j := 20) rfl, list_set_comm_ne_b _ (i := 1) (j := 20) rfl, List.set_set,
    set_eq_self_of_getD (j := 20) (hub_c20.1 ▸ nat_lt_of_ble rfl) (hub_c20.getD_zero_b rfl rfl),
    list_set_comm_ne_b _ (i := 1) (j := 21) rfl,
    set_eq_self_of_getD (j := 21) (hub_c20.1 ▸ nat_lt_of_ble rfl) (hub_c20.getD_zero_b rfl rfl),
    list_set_comm_ne_b _ (i := 22) (j := 1) rfl, List.set_set,
    list_set_comm_ne_b _ (i := 1) (j := 22) rfl]

private theorem tab_pre8_comm {u : List Nat} (hc : CleanFrom 19 u) (g0 a5 a6 a7 : Nat) :
    ((((((u.set 19 g0).set 22 a5).set 1 a6).set 20 a6).set 1 a7).set 19 a5).set 22 0 =
      ((u.set 19 a5).set 20 a6).set 1 a7 := by
  rw [list_set_comm_ne_b _ (i := 19) (j := 22) rfl, list_set_comm_ne_b _ (i := 1) (j := 22) rfl,
    list_set_comm_ne_b _ (i := 20) (j := 22) rfl, list_set_comm_ne_b _ (i := 1) (j := 22) rfl, List.set_set,
    set_eq_self_of_getD (j := 22) (by simp [hc.1]) (by rw [getD_set_ne_b rfl]; exact hc.getD_zero_b rfl rfl),
    list_set_comm_ne_b _ (i := 1) (j := 19) rfl, list_set_comm_ne_b _ (i := 20) (j := 19) rfl,
    list_set_comm_ne_b _ (i := 1) (j := 19) rfl, List.set_set,
    list_set_comm_ne_b _ (i := 20) (j := 1) rfl, List.set_set,
    list_set_comm_ne_b _ (i := 1) (j := 20) rfl]

private structure TabStepBounds (g0 Q T M B : Nat) : Prop where
  g0_B : g0 ≤ B
  pre_B : g0 + 8 + 2 * ((Q + 1) * 9) ≤ B
  r3_mux_B : g0 + 8 + 2 * ((Q + 1) * 9) + oracleMuxGates T ≤ B
  r5_B : g0 + shOff Q T ≤ B
  r5_leads_B : (g0 + shOff Q T) + (Q + 1) * (5 * ((Q + 1) * 9)) ≤ B
  r6_ops_B : (g0 + shOff Q T + (Q + 1) * (5 * ((Q + 1) * 9))) + 10 * (5 * ((Q + 1) * 9)) ≤ B
  r6_B : g0 + shOff Q T + (Q + 1) * (5 * ((Q + 1) * 9)) ≤ B
  wt_split : shOff Q T + (Q + 1) * (5 * ((Q + 1) * 9)) + 10 * (5 * ((Q + 1) * 9)) = wtOff Q T
  r7_B : g0 + wtOff Q T ≤ B
  r7_qt_B : (g0 + wtOff Q T) + 5 * (14 * (2 * M + 1)) ≤ B
  r8_B : g0 + wtOff Q T + 5 * (14 * (2 * M + 1)) ≤ B
  r8_qt_B2 : (g0 + wtOff Q T + 5 * (14 * (2 * M + 1))) + 5 * (14 * (2 * M + 1)) ≤ B

private theorem mk_tabStepBounds {g0 Q T M B : Nat}
    (htab : g0 + tabStepGates Q T M ≤ B) : TabStepBounds g0 Q T M B := by
  unfold tabStepGates wtOff shOff at htab
  have hq11 : (Q + 1) * (5 * ((Q + 1) * 9)) + 10 * (5 * ((Q + 1) * 9)) =
      (Q + 11) * (5 * ((Q + 1) * 9)) := (Nat.add_mul (Q + 1) 10 _).symm
  have hwt : shOff Q T + (Q + 1) * (5 * ((Q + 1) * 9)) + 10 * (5 * ((Q + 1) * 9)) = wtOff Q T := by
    unfold wtOff shOff; omega
  have hsh : g0 + shOff Q T + (Q + 1) * (5 * ((Q + 1) * 9)) + 10 * (5 * ((Q + 1) * 9)) +
      10 * (14 * (2 * M + 1)) ≤ B := by
    unfold shOff; rw [Nat.add_assoc (g0 + _), hq11]; omega
  have hwt_B : (g0 + wtOff Q T) + 10 * (14 * (2 * M + 1)) ≤ B := by
    rw [← hwt]; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hwt, ?_, ?_, ?_, ?_⟩ <;> omega

private theorem tab_cell_wire_le {w idx g0 nCells B : Nat}
    (hw : w = g0 + (9 + 2 * idx)) (hi : idx < nCells) (hB : g0 + 8 + 2 * nCells ≤ B) : w ≤ B := by
  omega

private theorem tab_opWire_eval {Q g6 B : Nat} {r7_2 : List Nat} {u_base8 : List Nat}
    (hr7_2_eq : r7_2 = (List.range 10).map (fun opIdx => g6 + opIdx * (5 * ((Q + 1) * 9)) + (5 * ((Q + 1) * 9) - 1)))
    (hg6_le : g6 + 10 * (5 * ((Q + 1) * 9)) ≤ B)
    (h20 : u_base8.getD 20 0 = g6)
    {k : Nat} (hk : k < 10) (v1 : Nat) :
    (WireExpr.regAdd 20 (k * (5 * ((Q + 1) * 9)) + (5 * ((Q + 1) * 9) - 1))).eval (u_base8.set 1 v1) =
      r7_2.getD k 0 ∧ r7_2.getD k 0 ≤ B := by
  have h20_v : (u_base8.set 1 v1).getD 20 0 = g6 := (getD_set_ne_b rfl _).trans h20
  have hk_getD : r7_2.getD k 0 = g6 + k * (5 * ((Q + 1) * 9)) + (5 * ((Q + 1) * 9) - 1) := by
    rw [hr7_2_eq]; simp [List.getD_eq_getElem?_getD, List.getElem?_range hk]
  have hk_le : r7_2.getD k 0 ≤ B := by
    rw [hk_getD]
    have : (k + 1) * (5 * ((Q + 1) * 9)) ≤ 10 * (5 * ((Q + 1) * 9)) := Nat.mul_le_mul_right _ hk
    rw [Nat.add_mul, Nat.one_mul] at this; omega
  exact ⟨by dsimp [WireExpr.eval]; rw [h20_v, hk_getD, Nat.add_assoc], hk_le⟩

private theorem tab_apply_ops_runs (isQ emit : Bool) (k0 : Nat) {B Q W T Msum g6 : Nat}
    {x hdr : Word} {wst : sWireState} {r7_2 : List Nat} {gs : List sGateT}
    {u_base8 : List Nat} {peak : Nat}
    (hc : CleanFrom 21 u_base8) (hp : RepParams x W T u_base8) (hw : RepWst B Q x W T wst u_base8)
    (h20 : u_base8.getD 20 0 = g6)
    (hr7_2_eq : r7_2 = (List.range 10).map (fun opIdx => g6 + opIdx * (5 * ((Q + 1) * 9)) + (5 * ((Q + 1) * 9) - 1)))
    (hg6_le : g6 + 10 * (5 * ((Q + 1) * 9)) ≤ B) (hk0 : k0 + 4 < 10)
    (hgs_qt : gs.length + 5 * (14 * (2 * ((2 * x.length + 1) + W + T + 1) + 1)) ≤ B)
    (hgs_B : gs.length ≤ B) (hu_sum : u_base8.sum ≤ Msum)
    (hpeak : Msum + 37 * B + 48 ≤ peak) :
    let nCells := (Q + 1) * 9
    let opWire := fun (k : Nat) => WireExpr.regAdd 20 (k * (5 * nCells) + (5 * nCells - 1))
    let r := sEmitApplyTapeOps gs (if isQ then wst.2.2 else wst.2.1)
      (r7_2.getD k0 0) (r7_2.getD (k0 + 1) 0) (r7_2.getD (k0 + 2) 0) (r7_2.getD (k0 + 3) 0) (r7_2.getD (k0 + 4) 0)
    SRuns 32 x
      (bEmitApplyTapeOps isQ emit (opWire k0) (opWire (k0 + 1)) (opWire (k0 + 2)) (opWire (k0 + 3)) (opWire (k0 + 4)))
      (u_base8.set 1 gs.length) (BuilderOut emit hdr gs)
      ((150 * (2 * ((2 * x.length + 1) + W + T + 1) + 1) + 30) * GateStep B) peak
      (u_base8.set 1 r.1.length) (BuilderOut emit hdr r.1) := by
  intro nCells opWire r
  have hop_safe : ∀ k, (opWire k).Safe 21 := fun _ => ⟨nat_lt_of_ble rfl, nat_ne_of_beq rfl⟩
  have hop_eval : ∀ k < 10, ∀ v1, (opWire k).eval (u_base8.set 1 v1) = r7_2.getD k 0 ∧ r7_2.getD k 0 ≤ B :=
    fun k hk v1 => tab_opWire_eval hr7_2_eq hg6_le h20 hk v1
  have hu_in_sum : (u_base8.set 1 gs.length).sum ≤ Msum + B := sum_set_le_of 1 hu_sum hgs_B
  have hrun := bEmitApplyTapeOps_runs isQ emit
    (opWire k0) (opWire (k0 + 1)) (opWire (k0 + 2)) (opWire (k0 + 3)) (opWire (k0 + 4))
    (hop_safe k0) (hop_safe (k0 + 1)) (hop_safe (k0 + 2)) (hop_safe (k0 + 3)) (hop_safe (k0 + 4))
    (B := B) (Q := Q) (hdr := hdr) (gs := gs) (u := u_base8.set 1 gs.length) (peak := peak)
    (hc.set_lt_b rfl _) (hp.set_ne_b rfl _) (hw.set_ne_b rfl _)
    (getD_set_same32 hc.1 rfl _) hgs_qt
    ((hop_eval k0 (by omega) _).1.symm ▸ (hop_eval k0 (by omega) 0).2)
    ((hop_eval (k0 + 1) (by omega) _).1.symm ▸ (hop_eval (k0 + 1) (by omega) 0).2)
    ((hop_eval (k0 + 2) (by omega) _).1.symm ▸ (hop_eval (k0 + 2) (by omega) 0).2)
    ((hop_eval (k0 + 3) (by omega) _).1.symm ▸ (hop_eval (k0 + 3) (by omega) 0).2)
    ((hop_eval (k0 + 4) (by omega) _).1.symm ▸ (hop_eval (k0 + 4) (by omega) 0).2)
    (by omega)
  dsimp only at hrun
  rw [(hop_eval k0 (by omega) _).1, (hop_eval (k0 + 1) (by omega) _).1,
      (hop_eval (k0 + 2) (by omega) _).1, (hop_eval (k0 + 3) (by omega) _).1,
      (hop_eval (k0 + 4) (by omega) _).1] at hrun
  have hss : (u_base8.set 1 gs.length).set 1 r.1.length = u_base8.set 1 r.1.length := by rw [List.set_set]
  rw [hss] at hrun
  exact hrun

private theorem bEmitTableauStepFromTables_runs (Q : Nat) (leadsTable : List (List Nat))
    (opTable : List (List Bool)) (emit : Bool)
    {B : Nat} {x hdr : Word} {W T : Nat} {wst : sWireState} {gs : List sGateT}
    {u : List Nat} {peak : Nat}
    (hc : CleanFrom 19 u) (hp : RepParams x W T u) (hw : RepWst B Q x W T wst u)
    (hg : u.getD 1 0 = gs.length)
    (hg_le : gs.length + tabStepGates Q T ((2 * x.length + 1) + W + T + 1) ≤ B)
    (hsum : u.sum + 44 * B + 64 ≤ peak) :
    let M := (2 * x.length + 1) + W + T + 1
    let r := sEmitTableauStepFromTables Q leadsTable opTable T gs wst
    ∃ u',
      SRuns 32 x (bEmitTableauStepFromTables Q leadsTable opTable emit) u (BuilderOut emit hdr gs)
        ((10 * T * T + 32 * T + (Q + 12) * (60 * ((Q + 1) * 9)) + 300 * (2 * M + 1) + 136) * GateStep B) peak
        u' (BuilderOut emit hdr r.1) ∧
      CleanFrom 19 u' ∧
      RepParams x W T u' ∧
      RepWst B Q x W T r.2 u' ∧
      u'.getD 1 0 = r.1.length ∧
      (∀ j < 14, j ≠ 1 → u'.getD j 0 = u.getD j 0) ∧
      u'.getD 18 0 = u.getD 18 0 := by
  set M := (2 * x.length + 1) + W + T + 1
  have hM1 : 1 ≤ M := Nat.le_add_left 1 _
  set nCells := (Q + 1) * 9
  set g0 := gs.length
  have h1_le_B : 1 ≤ B := by have := hw.bnd_basic.1; omega
  have Bnd := mk_tabStepBounds (g0 := g0) (Q := Q) (T := T) (M := M) (B := B) hg_le
  -- 1. Step preamble + clear 20, 21
  obtain ⟨hpre, _, _, hr3_len, hr3_getD⟩ :=
    bEmitStepPreamble_runs Q emit (B := B) (hdr := hdr) (gs := gs) (u := u) (peak := peak)
      hc hp hw hg Bnd.pre_B (peak_k (nat_le_of_ble rfl) (nat_le_of_ble rfl) hsum)
  obtain ⟨r1, hr1_def⟩ : ∃ r1, r1 = sEmitSymCodeMatches gs wst.2.1.2.1 := ⟨_, rfl⟩
  obtain ⟨r2, hr2_def⟩ : ∃ r2, r2 = sEmitSymCodeMatches r1.1 wst.2.2.2.1 := ⟨_, rfl⟩
  obtain ⟨r3, hr3_def⟩ : ∃ r3, r3 = sEmitCellGrid Q r2.1 wst.1 r1.2 r2.2 := ⟨_, rfl⟩
  rw [← hr1_def, ← hr2_def, ← hr3_def] at hpre hr3_len hr3_getD
  have hc20_p := sClear32_b (j := 20) (x := x)
    (u := (((u.set 19 g0).set 20 wst.2.1.2.1.1).set 21 wst.2.1.2.1.2).set 1 r3.1.length)
    (out := BuilderOut emit hdr r3.1) (peak := peak) hpre.len_out rfl hpre.sum_out
  have hc21_p := sClear32_b (j := 21) (x := x)
    (u := ((((u.set 19 g0).set 20 wst.2.1.2.1.1).set 21 wst.2.1.2.1.2).set 1 r3.1.length).set 20 0)
    (out := BuilderOut emit hdr r3.1) (peak := peak) hc20_p.len_out rfl hc20_p.sum_out
  have hfin_p : (((((u.set 19 g0).set 20 wst.2.1.2.1.1).set 21 wst.2.1.2.1.2).set 1 r3.1.length).set 20 0).set 21 0 =
      (u.set 19 g0).set 1 r3.1.length :=
    set_2clear_comm ((List.length_set ..).trans hc.1 ▸ nat_lt_of_ble rfl)
      ((List.length_set ..).trans hc.1 ▸ nat_lt_of_ble rfl)
      ((getD_set_ne_b rfl _).trans (hc.getD_zero_b rfl rfl))
      ((getD_set_ne_b rfl _).trans (hc.getD_zero_b rfl rfl)) _ _ _
      ⟨nat_ne_of_beq rfl, nat_ne_of_beq rfl, nat_ne_of_beq rfl⟩
  rw [hfin_p] at hc21_p
  have hpart1a := sSeq_runs hpre (sSeq_runs hc20_p hc21_p)
  -- 2. bEmitOracleMux
  set ub := u.set 19 g0
  have hub_c20 : CleanFrom 20 ub := (hc.mono_b rfl).set_lt_b rfl g0
  have hub_p : RepParams x W T ub := hp.set_ne_b rfl g0
  have hub_w : RepWst B Q x W T wst ub := hw.set_ne_b rfl g0
  have hub_sum : ub.sum ≤ u.sum + B := sum_set_le_of 19 (le_refl _) Bnd.g0_B
  set u_r3 := ub.set 1 r3.1.length
  have hr3_len_B : r3.1.length ≤ B := hr3_len ▸ Bnd.pre_B
  have hur3_sum : u_r3.sum ≤ u.sum + 2 * B := sum_0_2B_le (sum_set_le_of 1 hub_sum hr3_len_B)
  obtain ⟨hom_runs, hr4_2_le⟩ := bEmitOracleMux_runs emit (B := B) (Q := Q)
    (hdr := hdr) (gs := r3.1) (u := u_r3) (peak := peak)
    (hub_c20.set_lt_b rfl _) (hub_p.set_ne_b rfl _) (hub_w.set_ne_b rfl _)
    (getD_set_same32 hub_c20.1 rfl _)
    (hr3_len ▸ Bnd.r3_mux_B)
    (Nat.add_le_add_right (Nat.add_le_add_right hur3_sum _) _ |>.trans
      (peak_mk (nat_le_of_ble rfl) (nat_le_of_ble rfl) hsum))
  obtain ⟨r4, hr4_def⟩ : ∃ r4, r4 = sEmitOracleMux T r3.1 wst.2.2 := ⟨_, rfl⟩
  rw [← hr4_def] at hom_runs hr4_2_le
  have hr4_len : r4.1.length = g0 + 8 + 2 * nCells + oracleMuxGates T :=
    hr4_def ▸ (sEmitOracleMux_spec T r3.1 wst.2.2).2.1.trans (congrArg (· + oracleMuxGates T) hr3_len)
  have hu_r4_eq : ((ub.set 1 r3.1.length).set 20 r4.2).set 1 r4.1.length =
      (ub.set 20 r4.2).set 1 r4.1.length :=
    (congrArg (·.set 1 r4.1.length) (list_set_comm_ne_b ub (i := 1) (j := 20) rfl r3.1.length r4.2)).trans
      (List.set_set ..)
  rw [hu_r4_eq] at hom_runs
  -- 3. r5 := sEmitNot r4.1 r4.2 + load r5.2 -> 21, shBase -> 22 + bEmitLeadsTable
  set u_r4 := (ub.set 20 r4.2).set 1 r4.1.length
  have hur4_len : u_r4.length = 32 := (List.length_set ..).trans ((List.length_set ..).trans hub_c20.1)
  have hur4_c21 : CleanFrom 21 u_r4 := ((hub_c20.mono_b rfl).set_lt_b rfl r4.2).set_lt_b rfl _
  have hr4_len_B : r4.1.length ≤ B := hr4_len ▸ Bnd.r3_mux_B
  have hur4_sum : u_r4.sum ≤ u.sum + 3 * B :=
    sum_0_3B_le (sum_set2_le_of 20 1 hub_sum hr4_2_le hr4_len_B)
  have hur4_20 : u_r4.getD 20 0 = r4.2 :=
    (getD_set_ne_b rfl _).trans (getD_set_same32 hub_c20.1 rfl _)
  have hn5 := bEmitNot_runs emit (B := B) (.regAdd 20 0) ⟨nat_lt_of_ble rfl, nat_ne_of_beq rfl⟩
    (x := x) (hdr := hdr) (gs := r4.1) (u := u_r4) (peak := peak)
    (hur4_c21.mono_b rfl) (getD_set_same32 ((List.length_set ..).trans hub_c20.1) rfl _)
    (Nat.le_of_eq (Nat.add_zero _ |>.trans hur4_20) |>.trans hr4_2_le)
    (Nat.add_le_add_right (Nat.add_le_add_right hur4_sum _) _ |>.trans
      (peak_mk (nat_le_of_ble rfl) (nat_le_of_ble rfl) hsum))
  dsimp only [WireExpr.eval] at hn5
  obtain ⟨r5, hr5_def⟩ : ∃ r5, r5 = sEmitNot r4.1 r4.2 := ⟨_, rfl⟩
  rw [hur4_20, Nat.add_zero, show u_r4.set 1 (sEmitNot r4.1 r4.2).1.length =
    (ub.set 20 r4.2).set 1 r5.1.length from hr5_def ▸ List.set_set .., ← hr5_def] at hn5
  have hr5_spec := sEmitNot_len r4.1 r4.2
  have hr5_len_1 : r5.1.length = g0 + shOff Q T := by
    unfold shOff; rw [hr5_def, hr5_spec.1, hr4_len]; omega
  have hr5_2_eq : r5.2 = r4.1.length := hr5_def ▸ hr5_spec.2
  have hr5_len_B : r5.1.length ≤ B := hr5_len_1 ▸ Bnd.r5_B
  have hr5_2_B : r5.2 ≤ B := hr5_2_eq ▸ hr4_len_B
  set u_r5 := (ub.set 20 r4.2).set 1 r5.1.length
  have hur5_sum : u_r5.sum ≤ u.sum + 3 * B :=
    sum_0_3B_le (sum_set2_le_of 20 1 hub_sum hr4_2_le hr5_len_B)
  have ht29_5 : u_r5.getD 29 0 = 0 :=
    (getD_set3_ne_b rfl rfl rfl ..).trans (hc.getD_zero_b rfl rfl)
  have hur5_1 : u_r5.getD 1 0 = r5.1.length := getD_set_same32 ((List.length_set ..).trans hub_c20.1) rfl _
  have hc21_5 := sCopy32_b (dst := 21) (src := 1) (tmp := 29)
    (x := x) (u := u_r5) (out := BuilderOut emit hdr r5.1) (peak := peak)
    hn5.len_out rfl ht29_5 (Nat.add_le_add hur5_sum (Nat.mul_le_mul_left 2 (hur5_1.symm ▸ hr5_len_B)) |>.trans
      (peak_mk0 (nat_le_of_ble rfl) hsum))
  rw [hur5_1] at hc21_5
  have hs_21_5 := sum_set_le_add u_r5 21 r5.1.length
  have hd21_5 := sDecOne32_b (j := 21) (x := x) (u := u_r5.set 21 r5.1.length)
    (out := BuilderOut emit hdr r5.1) (peak := peak) hc21_5.len_out rfl
    (hs_21_5.trans (Nat.add_le_add hur5_sum hr5_len_B) |>.trans (peak_m1 (nat_le_of_ble rfl) hsum))
  have hr5_2_sub : r5.1.length - 1 = r5.2 :=
    hr5_def ▸ hr5_spec.2 ▸ hr5_spec.1 ▸ Nat.add_sub_cancel r4.1.length 1
  rw [getD_set_same32 ((List.length_set ..).trans ((List.length_set ..).trans hub_c20.1)) rfl,
    List.set_set, hr5_2_sub] at hd21_5
  set u_r5a := u_r5.set 21 r5.2
  have hur5a_sum : u_r5a.sum ≤ u.sum + 4 * B := sum_kB_le (nat_le_of_ble rfl) (sum_set_le_of 21 hur5_sum hr5_2_B)
  have hur5a_1 : u_r5a.getD 1 0 = r5.1.length := (getD_set_ne_b rfl _).trans hur5_1
  have hc22_5 := sCopy32_b (dst := 22) (src := 1) (tmp := 29)
    (x := x) (u := u_r5a) (out := BuilderOut emit hdr r5.1) (peak := peak)
    hd21_5.len_out rfl ((getD_set_ne_b rfl _).trans ht29_5)
    (Nat.add_le_add hur5a_sum (Nat.mul_le_mul_left 2 (hur5a_1.symm ▸ hr5_len_B)) |>.trans
      (peak_mk0 (nat_le_of_ble rfl) hsum))
  rw [hur5a_1] at hc22_5
  set u_r5b := u_r5a.set 22 r5.1.length
  have hur5b_c23 : CleanFrom 23 u_r5b :=
    ((((((hub_c20.mono_b (k₂ := 21) rfl).set_lt_b rfl _).set_lt_b rfl _).mono_b
      (k₂ := 22) rfl).set_lt_b rfl _).mono_b (k₂ := 23) rfl).set_lt_b rfl _
  have hur5b_sum : u_r5b.sum ≤ u.sum + 5 * B := sum_kB_le (nat_le_of_ble rfl) (sum_set_le_of 22 hur5a_sum hr5_len_B)
  have hr5_leads_le : r5.1.length + (Q + 1) * (5 * nCells) ≤ B := hr5_len_1 ▸ Bnd.r5_leads_B
  obtain ⟨hr6_runs, hr6_len⟩ := bEmitLeadsTable_runs Q leadsTable emit
    (B := B) (g0 := g0) (w4 := r4.2) (w5 := r5.2)
    (x := x) (hdr := hdr) (cellWires := r3.2) (gs := r5.1) (u := u_r5b) (peak := peak)
    hur5b_c23
    ((getD_set2_ne_b rfl rfl ..).trans hur5_1)
    ((getD_set4_ne_b rfl rfl rfl rfl ..).trans (getD_set_same32 hc.1 rfl _))
    ((getD_set3_ne_b rfl rfl rfl ..).trans (getD_set_same32 hub_c20.1 rfl _))
    ((getD_set_ne_b rfl _).trans (getD_set_same32 hn5.len_out rfl _))
    (getD_set_same32 hd21_5.len_out rfl _)
    h1_le_B hr4_2_le hr5_2_B
    (fun idx hidx => ⟨hr3_getD idx hidx, tab_cell_wire_le (hr3_getD idx hidx) hidx Bnd.pre_B⟩)
    hr5_leads_le
    (Nat.add_le_add_right (Nat.add_le_add_right hur5b_sum _) _ |>.trans
      (peak_mk (nat_le_of_ble rfl) (nat_le_of_ble rfl) hsum))
  obtain ⟨r6, hr6_def⟩ : ∃ r6, r6 = sEmitList r5.1 (List.range (Q + 1)) (fun g target =>
    let rowModes := leadsTable.getD target []
    let rt := sEmitList g (List.range nCells) fun gC idx =>
      let cellW := r3.2.getD idx 0
      let mode := rowModes.getD idx 0
      if mode = 1 then sEmitAnd gC cellW 1
      else if mode = 2 then sEmitAnd gC cellW r5.2
      else if mode = 3 then sEmitAnd gC cellW r4.2
      else sEmitAnd gC 0 0
    sEmitAny rt.1 rt.2) := ⟨_, rfl⟩
  rw [← hr6_def] at hr6_runs hr6_len
  have hpart1 := sSeq_runs hpart1a (sSeq_runs hom_runs (sSeq_runs hn5
    (sSeq_runs (sSeq_runs hc21_5 hd21_5) (sSeq_runs hc22_5 hr6_runs))))
  -- 4. Second half: clear 20, 21; copy 1 -> 20; bEmitOpsTable; copy 22 -> 19; clear 22
  set u_r6 := u_r5b.set 1 r6.1.length
  have hc20_6 := sClear32_b (j := 20) (x := x) (u := u_r6)
    (out := BuilderOut emit hdr r6.1) (peak := peak) hr6_runs.len_out rfl hr6_runs.sum_out
  have hc21_6 := sClear32_b (j := 21) (x := x) (u := u_r6.set 20 0)
    (out := BuilderOut emit hdr r6.1) (peak := peak) hc20_6.len_out rfl hc20_6.sum_out
  have hu_r6c_eq : (u_r6.set 20 0).set 21 0 = ((ub.set 22 r5.1.length).set 1 r6.1.length) :=
    tab_r6c_comm hc g0 r4.2 r5.1.length r5.2 r6.1.length
  rw [hu_r6c_eq] at hc21_6
  set u_r6c := (ub.set 22 r5.1.length).set 1 r6.1.length
  have hur6_len_B : r6.1.length + 10 * (5 * nCells) ≤ B :=
    (hr6_len.symm ▸ hr5_len_1.symm ▸ Bnd.r6_ops_B)
  have hr6_len_B : r6.1.length ≤ B := hr6_len.symm ▸ hr5_len_1.symm ▸ Bnd.r6_B
  have hur6c_sum : u_r6c.sum ≤ u.sum + 3 * B :=
    sum_0_3B_le (sum_set2_le_of 22 1 hub_sum hr5_len_B hr6_len_B)
  have hur6c_1 : u_r6c.getD 1 0 = r6.1.length := getD_set_same32 ((List.length_set ..).trans hub_c20.1) rfl _
  have hc20_op := sCopy32_b (dst := 20) (src := 1) (tmp := 29)
    (x := x) (u := u_r6c) (out := BuilderOut emit hdr r6.1) (peak := peak)
    hc21_6.len_out rfl
    ((getD_set3_ne_b rfl rfl rfl ..).trans (hc.getD_zero_b rfl rfl))
    (Nat.add_le_add hur6c_sum (Nat.mul_le_mul_left 2 (hur6c_1.symm ▸ hr6_len_B)) |>.trans
      (peak_mk0 (nat_le_of_ble rfl) hsum))
  rw [hur6c_1] at hc20_op
  set u_op := u_r6c.set 20 r6.1.length
  have huop_c23 : CleanFrom 23 u_op :=
    (((hub_c20.mono_b (k₂ := 23) rfl).set_lt_b rfl _).set_lt_b rfl _).set_lt_b rfl _
  have huop_sum : u_op.sum ≤ u.sum + 4 * B := sum_kB_le (nat_le_of_ble rfl) (sum_set_le_of 20 hur6c_sum hr6_len_B)
  obtain ⟨hr7_runs, hr7_len, hr7_2_eq⟩ := bEmitOpsTable_runs Q opTable emit
    (B := B) (g0 := g0) (x := x) (hdr := hdr) (cellWires := r3.2) (gs := r6.1)
    (u := u_op) (peak := peak) huop_c23
    ((getD_set_ne_b rfl _).trans hur6c_1)
    ((getD_set3_ne_b rfl rfl rfl ..).trans (getD_set_same32 hc.1 rfl _))
    (getD_set_same32 hc21_6.len_out rfl _)
    h1_le_B
    (fun idx hidx => ⟨hr3_getD idx hidx, tab_cell_wire_le (hr3_getD idx hidx) hidx Bnd.pre_B⟩)
    hur6_len_B
    (Nat.add_le_add_right (Nat.add_le_add_right huop_sum _) _ |>.trans
      (peak_mk (nat_le_of_ble rfl) (nat_le_of_ble rfl) hsum))
  obtain ⟨r7, hr7_def⟩ : ∃ r7, r7 = sEmitList r6.1 (List.range 10) (fun g opIdx =>
    let rowOps := opTable.getD opIdx []
    let rt := sEmitList g (List.range nCells) fun gC idx =>
      if rowOps.getD idx false then sEmitAnd gC (r3.2.getD idx 0) 1 else sEmitAnd gC 0 0
    sEmitAny rt.1 rt.2) := ⟨_, rfl⟩
  rw [← hr7_def] at hr7_runs hr7_len hr7_2_eq
  have hr7_len_wt : r7.1.length = g0 + wtOff Q T := by
    rw [hr7_len, hr6_len, hr5_len_1, Nat.add_assoc g0, Nat.add_assoc g0, Bnd.wt_split]
  have hr7_len_B : r7.1.length ≤ B := hr7_len_wt ▸ Bnd.r7_B
  set u_r7 := u_op.set 1 r7.1.length
  have hur7_sum : u_r7.sum ≤ u.sum + 5 * B := sum_kB_le (nat_le_of_ble rfl) (sum_set_le_of 1 huop_sum hr7_len_B)
  have hur7_22 : u_r7.getD 22 0 = r5.1.length :=
    (getD_set3_ne_b rfl rfl rfl ..).trans (getD_set_same32 hub_c20.1 rfl _)
  have hc19_sh := sCopy32_b (dst := 19) (src := 22) (tmp := 29)
    (x := x) (u := u_r7) (out := BuilderOut emit hdr r7.1) (peak := peak)
    hr7_runs.len_out rfl
    ((getD_set5_ne_b rfl rfl rfl rfl rfl ..).trans (hc.getD_zero_b rfl rfl))
    (Nat.add_le_add hur7_sum (Nat.mul_le_mul_left 2 (hur7_22.symm ▸ hr5_len_B)) |>.trans
      (peak_mk0 (nat_le_of_ble rfl) hsum))
  rw [hur7_22] at hc19_sh
  have hclr22_7 := sClear32_b (j := 22) (x := x) (u := u_r7.set 19 r5.1.length)
    (out := BuilderOut emit hdr r7.1) (peak := peak) hc19_sh.len_out rfl hc19_sh.sum_out
  have hu_pre8_eq : (u_r7.set 19 r5.1.length).set 22 0 =
      ((u.set 19 r5.1.length).set 20 r6.1.length).set 1 r7.1.length :=
    tab_pre8_comm hc g0 r5.1.length r6.1.length r7.1.length
  rw [hu_pre8_eq] at hclr22_7
  have hpart2a := sSeq_runs (sSeq_runs hc20_6 hc21_6)
    (sSeq_runs hc20_op (sSeq_runs hr7_runs (sSeq_runs hc19_sh hclr22_7)))
  -- 5. bEmitApplyTapeOps (r8 and r9) + bUpdateWstRegs
  set u_base8 := (u.set 19 r5.1.length).set 20 r6.1.length
  have hub8_c21 : CleanFrom 21 u_base8 :=
    ((hc.mono_b rfl).set_lt_b rfl r5.1.length).set_lt_b rfl r6.1.length
  have hub8_p : RepParams x W T u_base8 := hp.set_ne_b rfl _ |>.set_ne_b rfl _
  have hub8_w : RepWst B Q x W T wst u_base8 := hw.set_ne_b rfl _ |>.set_ne_b rfl _
  have hub8_sum : u_base8.sum ≤ u.sum + 2 * B :=
    sum_0_2B_le (sum_set2_le_of 19 20 (le_refl _) hr5_len_B hr6_len_B)
  have hu_20 : u_base8.getD 20 0 = r6.1.length := getD_set_same32 ((List.length_set ..).trans hc.1) rfl _
  have hr8_runs := tab_apply_ops_runs false emit 0 (hdr := hdr) hub8_c21 hub8_p hub8_w hu_20 hr7_2_eq hur6_len_B (nat_lt_of_ble rfl)
    (hr7_len_wt ▸ Bnd.r7_qt_B) hr7_len_B hub8_sum (peak_mk (nat_le_of_ble rfl) (nat_le_of_ble rfl) hsum)
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hr8_runs
  obtain ⟨r8, hr8_def⟩ : ∃ r8, r8 = sEmitApplyTapeOps r7.1 wst.2.1
    (r7.2.getD 0 0) (r7.2.getD 1 0) (r7.2.getD 2 0) (r7.2.getD 3 0) (r7.2.getD 4 0) := ⟨_, rfl⟩
  rw [← hr8_def] at hr8_runs
  have hr8_len : r8.1.length = g0 + wtOff Q T + 5 * (14 * (2 * M + 1)) :=
    hr8_def ▸ (sEmitApplyTapeOps_spec hM1 r7.1 hw.wt_sz ..).1.trans (congrArg (· + 5 * (14 * (2 * M + 1))) hr7_len_wt)
  have hr8_len_B : r8.1.length ≤ B := hr8_len ▸ Bnd.r8_B
  have hr9_runs := tab_apply_ops_runs true emit 5 (hdr := hdr) hub8_c21 hub8_p hub8_w hu_20 hr7_2_eq hur6_len_B (nat_lt_of_ble rfl)
    (hr8_len ▸ Bnd.r8_qt_B2) hr8_len_B hub8_sum (peak_mk (nat_le_of_ble rfl) (nat_le_of_ble rfl) hsum)
  simp only [↓reduceIte] at hr9_runs
  obtain ⟨r, hr_def⟩ : ∃ r, r = sEmitTableauStepFromTables Q leadsTable opTable T gs wst := ⟨_, rfl⟩
  have hr_spec := sEmitTableauStepFromTables_spec Q leadsTable opTable T hM1 gs hw.wt_sz hw.qt_sz
  rw [← hr_def] at hr_spec; dsimp only at hr_spec
  have hr9_eq : (sEmitApplyTapeOps r8.1 wst.2.2
      (r7.2.getD 5 0) (r7.2.getD 6 0) (r7.2.getD 7 0) (r7.2.getD 8 0) (r7.2.getD 9 0)).1 = r.1 := by
    rw [hr_def, hr8_def, hr7_def, hr6_def, hr5_def, hr4_def, hr3_def, hr2_def, hr1_def]; rfl
  rw [hr9_eq] at hr9_runs
  have hr_len_B : r.1.length ≤ B := hr_spec.1.symm ▸ hg_le
  have hu_upd_sum : (u_base8.set 1 r.1.length).sum ≤ u.sum + 3 * B :=
    sum_kB_le (nat_le_of_ble rfl) (sum_set_le_of 1 hub8_sum hr_len_B)
  obtain ⟨u', hupd_runs, hu'_c19, hu'_p, hu'_w, hu'_lo, hu'_18⟩ :=
    bUpdateWstRegs_runs Q (B := B) (g0 := g0) (x := x) (W := W) (T := T) (wstNext := r.2)
      (u := u_base8.set 1 r.1.length) (out := BuilderOut emit hdr r.1) (peak := peak)
      (hub8_c21.set_lt_b rfl _) (hub8_p.set_ne_b rfl _) hw.bnd_basic
      ((getD_set2_ne_b rfl rfl ..).trans ((getD_set_same32 hc.1 rfl _).trans hr5_len_1))
      hg_le hr_spec.2.1 hr_spec.2.2.1 hr_spec.2.2.2
      (Nat.add_le_add_right (Nat.add_le_add_right hu_upd_sum _) _ |>.trans
        (peak_mk (nat_le_of_ble rfl) (nat_le_of_ble rfl) hsum))
  have hall := sSeq_runs hpart1 (sSeq_runs hpart2a (sSeq_runs hr8_runs (sSeq_runs hr9_runs hupd_runs)))
  dsimp only; rw [← hr_def]
  refine ⟨u', hall.mono_s ?_, hu'_c19, hu'_p, hu'_w, ?_, ?_, ?_⟩
  · exact tabStep_cost_mono (g5 := r5.1.length) (g6 := r6.1.length) (Q := Q) (T := T)
      (M := 2 * x.length + 1 + W + T + 1) hr5_len_B (le_trans (Nat.le_add_right _ (10 * (5 * nCells))) hur6_len_B)
  · exact (hu'_lo 1 (nat_lt_of_ble rfl)).trans (getD_set_same32 hub8_c21.1 rfl _)
  · intro j hj hne1
    rw [hu'_lo j hj]; dsimp [u_base8]
    rw [getD_set_ne hne1, getD_set_ne (by omega), getD_set_ne (by omega)]
  · exact hu'_18.trans ((getD_set_ne_b rfl _).trans ((getD_set_ne_b rfl _).trans (getD_set_ne_b rfl _)))

attribute [irreducible] bEmitTableauStepFromTables sEmitTableauStepFromTables

private def iterCostUnits (Q T M : Nat) : Nat :=
  10 * T * T + 32 * T + (Q + 13) * (60 * ((Q + 1) * 9)) + 300 * (2 * M + 1) + 166

private def bTableauIterStep (Q : Nat) (accTable : List Bool)
    (leadsTable : List (List Nat)) (opTable : List (List Bool)) (emit : Bool) : OBlock 1 :=
  (bEmitAcceptFromTable Q accTable emit).seq
    (bEmitTableauStepFromTables Q leadsTable opTable emit)

private theorem bTableauIterStep_runs (Q : Nat) (accTable : List Bool)
    (leadsTable : List (List Nat)) (opTable : List (List Bool)) (emit : Bool)
    {B : Nat} {x hdr : Word} {W T : Nat}
    {st : List sGateT × (sWireState × List Nat)} {u : List Nat} {peak : Nat}
    (hc : CleanFrom 19 u) (hp : RepParams x W T u) (hw : RepWst B Q x W T st.2.1 u)
    (hg : u.getD 1 0 = st.1.length)
    (hg_le : st.1.length + iterStepGates Q T ((2 * x.length + 1) + W + T + 1) ≤ B)
    (hsum : u.sum + 46 * B + 64 ≤ peak) :
    let M := (2 * x.length + 1) + W + T + 1
    let st' := sTableauIterStep Q accTable leadsTable opTable T st
    ∃ u',
      SRuns 32 x (bTableauIterStep Q accTable leadsTable opTable emit) u (BuilderOut emit hdr st.1)
        (iterCostUnits Q T M * GateStep B) peak
        u' (BuilderOut emit hdr st'.1) ∧
      CleanFrom 19 u' ∧
      RepParams x W T u' ∧
      RepWst B Q x W T st'.2.1 u' ∧
      u'.getD 1 0 = st'.1.length ∧
      (∀ j < 14, j ≠ 1 → u'.getD j 0 = u.getD j 0) ∧
      u'.getD 18 0 = u.getD 18 0 ∧
      st'.1.length = st.1.length + iterStepGates Q T M ∧
      st'.2.2 = st.2.2 ++ [st.1.length + (accGates Q - 1)] := by
  set M := (2 * x.length + 1) + W + T + 1
  have hM1 : 1 ≤ M := by dsimp [M]; omega
  unfold iterStepGates at hg_le
  have hacc_runs := bEmitAcceptFromTable_runs Q accTable emit (B := B) (hdr := hdr)
    (W := W) (T := T) (wst := st.2.1) (gs := st.1) (u := u) (peak := peak)
    hc hp hw hg (by omega) (by omega)
  dsimp only at hacc_runs
  set rAcc := sEmitAcceptFromTable Q accTable st.1 st.2.1.1 st.2.1.2.1.2.1 st.2.1.2.2.2.1
  have hacc_len := sEmitAcceptFromTable_len Q accTable st.1 st.2.1.1 st.2.1.2.1.2.1 st.2.1.2.2.2.1
  have hu1_sum : (u.set 1 rAcc.1.length).sum ≤ u.sum + B := by
    have := sum_set_le_add u 1 rAcc.1.length
    have : rAcc.1.length ≤ B := by rw [hacc_len.1]; dsimp [M] at hg_le; omega
    omega
  obtain ⟨u', hstep_runs, hu'_c19, hu'_p, hu'_w, hu'_1, hu'_lo, hu'_18⟩ :=
    bEmitTableauStepFromTables_runs Q leadsTable opTable emit (B := B) (hdr := hdr)
      (W := W) (T := T) (wst := st.2.1) (gs := rAcc.1) (u := u.set 1 rAcc.1.length) (peak := peak)
      (hc.set_lt_b rfl _) (hp.set_ne_b rfl _) (hw.set_ne_b rfl _)
      (getD_set_same32 hc.1 rfl _) (by rw [hacc_len.1]; dsimp [M] at hg_le ⊢; omega) (by omega)
  have htab_len := (sEmitTableauStepFromTables_spec Q leadsTable opTable T hM1 rAcc.1 hw.wt_sz hw.qt_sz).1
  refine ⟨u', (sSeq_runs hacc_runs hstep_runs).mono_s ?_,
    hu'_c19, hu'_p, hu'_w, hu'_1, ?_, ?_, ?_, ?_⟩
  · unfold iterCostUnits
    rw [← Nat.add_mul]
    refine Nat.mul_le_mul_right (GateStep B) ?_
    set nCells := (Q + 1) * 9
    have hqn : 20 * nCells + (Q + 12) * (60 * nCells) ≤ (Q + 13) * (60 * nCells) := by
      calc 20 * nCells + (Q + 12) * (60 * nCells)
          ≤ 1 * (60 * nCells) + (Q + 12) * (60 * nCells) := Nat.add_le_add_right (by omega) _
        _ = (Q + 13) * (60 * nCells) := by rw [← Nat.add_mul]; apply congrArg (· * (60 * nCells)); omega
    generalize 10 * T * T = TT
    generalize (Q + 12) * (60 * nCells) = QN1 at hqn ⊢
    generalize (Q + 13) * (60 * nCells) = QN2 at hqn ⊢
    generalize 300 * (2 * M + 1) = M300
    omega
  · intro j hj hne1
    rw [hu'_lo j hj hne1, getD_set_ne hne1]
  · rw [hu'_18, getD_set_ne (by decide)]
  · dsimp [sTableauIterStep]; rw [htab_len, hacc_len.1]; unfold iterStepGates; omega
  · dsimp [sTableauIterStep]; rw [hacc_len.2]
    congr 2

private def RepWstBounded (B : Nat) (u : List Nat) : Prop :=
  u.getD 14 0 ≤ 1 ∧ u.getD 15 0 ≤ B ∧ u.getD 16 0 ≤ B ∧ u.getD 17 0 ≤ B

private theorem RepWstBounded.set_ne {B : Nat} {u : List Nat} (h : RepWstBounded B u)
    {j : Nat} (hj : j < 14 ∨ 18 ≤ j) (v : Nat) : RepWstBounded B (u.set j v) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [getD_set_ne (by omega)]; exact h.1
  · rw [getD_set_ne (by omega)]; exact h.2.1
  · rw [getD_set_ne (by omega)]; exact h.2.2.1
  · rw [getD_set_ne (by omega)]; exact h.2.2.2

private theorem RepWstBounded.set_ne_b {B : Nat} {u : List Nat} (h : RepWstBounded B u)
    {j : Nat} (hj : (Nat.ble (j + 1) 14 || Nat.ble 18 j) = true) (v : Nat) :
    RepWstBounded B (u.set j v) :=
  h.set_ne (by
    cases h1 : Nat.ble (j + 1) 14
    · simp [h1] at hj; exact Or.inr hj
    · exact Or.inl (nat_lt_of_ble h1)) v

private theorem sTableauIterStep_repWstBounded (Q : Nat) (accTable : List Bool)
    (leadsTable : List (List Nat)) (opTable : List (List Bool))
    {B : Nat} {x : Word} {W T : Nat}
    {st : List sGateT × (sWireState × List Nat)} {u u' : List Nat}
    (hw : RepWst B Q x W T st.2.1 u)
    (hw' : RepWst B Q x W T (sTableauIterStep Q accTable leadsTable opTable T st).2.1 u') :
    RepWstBounded B u' := by
  have hM1 : 1 ≤ (2 * x.length + 1) + W + T + 1 := by omega
  set rAcc := sEmitAcceptFromTable Q accTable st.1 st.2.1.1 st.2.1.2.1.2.1 st.2.1.2.2.2.1
  have hsh := (sEmitTableauStepFromTables_spec Q leadsTable opTable T hM1 rAcc.1 hw.wt_sz hw.qt_sz).2.1
  rcases hw'.mode with ⟨_, heq⟩ | ⟨h14, _, _, _, h15, h16, h17⟩
  · exfalso
    have h0 : ((sTableauIterStep Q accTable leadsTable opTable T st).2.1.1).getD 0 0 =
        ((sWst0 Q x W T).1).getD 0 0 := by rw [heq]
    dsimp only [sTableauIterStep] at h0
    rw [hsh] at h0
    have hlt : 0 < Q + 1 := by omega
    simp only [sWst0, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_map,
      List.getElem?_range hlt, Option.map_some, Option.getD_some, Nat.zero_mul, Nat.add_zero] at h0
    omega
  · exact ⟨by omega, by omega, by omega, by omega⟩

attribute [irreducible] bTableauIterStep sTableauIterStep
attribute [irreducible] sEmitWord sEmitUnary sEmitClampedUnary

/-! ### Section 3E: Top-Level Verifier Streaming Blocks & 2-Pass Compiler -/

private theorem builderOut_true (hdr : Word) (gs : List sGateT) :
    BuilderOut true hdr gs = hdr ++ gs.flatMap sEncodeGateT := by
  unfold BuilderOut; rfl

private theorem builderOut_sBaseGates (emit : Bool) (hdr : Word) :
    hdr ++ (if emit then [false, false, false, false, false, true] else []) =
      BuilderOut emit hdr sBaseGates := by
  unfold BuilderOut sBaseGates
  cases emit <;> simp [sEncodeGateT]

private theorem sBaseGates_len : sBaseGates.length = 2 := rfl

private theorem bForRangeEmitList_runs {idx bound : Nat} {β : Type*}
    (Bbody : OBlock 1) (step : List sGateT → Nat → List sGateT × β)
    {emit : Bool} {x hdr : Word} {gs : List sGateT} {u : List Nat} {c_step peak : Nat}
    (hidx : idx < 32) (hbound : bound < 32)
    (hne_ib : idx ≠ bound) (hne_1i : 1 ≠ idx) (hne_1b : 1 ≠ bound)
    (hlen : u.length = 32) (hg : u.getD 1 0 = gs.length)
    (hidx0 : u.getD idx 0 = 0) (hs0 : u.sum ≤ peak)
    (hstep : ∀ i < u.getD bound 0,
      let g := (sEmitList gs (List.range i) step).1
      SRuns 32 x Bbody ((u.set 1 g.length).set idx i) (BuilderOut emit hdr g) c_step peak
        ((u.set 1 (step g i).1.length).set idx i) (BuilderOut emit hdr (step g i).1) ∧
      ((u.set 1 (step g i).1.length).set idx i).sum + 1 ≤ peak) :
    let N := u.getD bound 0
    let r := sEmitList gs (List.range N) step
    SRuns 32 x (bForRangeClean idx bound Bbody) u (BuilderOut emit hdr gs)
      (3 + N * (c_step + 2)) peak (u.set 1 r.1.length) (BuilderOut emit hdr r.1) := by
  let gsAt : Nat → List sGateT := fun k => (sEmitList gs (List.range k) step).1
  let uAt : Nat → List Nat := fun k => u.set 1 (gsAt k).length
  let outAt : Nat → Word := fun k => BuilderOut emit hdr (gsAt k)
  have hgs0 : gsAt 0 = gs := congrArg Prod.fst (sEmitList_nil gs step)
  have hout0 : outAt 0 = BuilderOut emit hdr gs := by dsimp [outAt]; rw [hgs0]
  have hu0 : uAt 0 = u := by
    dsimp [uAt]; rw [hgs0]; exact set_eq_self_of_getD (hlen ▸ by decide) hg
  have hgs_succ : ∀ i, gsAt (i + 1) = (step (gsAt i) i).1 := by
    intro i; dsimp [gsAt]; rw [List.range_succ, sEmitList_snoc]
  rw [← hout0]
  exact bForRangeClean_runs hidx hbound hne_ib uAt outAt hu0
    (fun k _ => ⟨by simp [uAt, hlen],
      by dsimp [uAt]; rw [getD_set_ne hne_1i.symm]; exact hidx0,
      by dsimp [uAt]; rw [getD_set_ne hne_1b.symm]⟩)
    hs0
    (fun i hi => by
      dsimp only [uAt, outAt]
      rw [hgs_succ i]
      exact hstep i hi)

private theorem repParams_clean11_sum {x : Word} {W T : Nat} {u : List Nat}
    (hc : CleanFrom 11 u) (hp : RepParams x W T u) :
    u.sum ≤ u.getD 1 0 + 10 * ((2 * x.length + 1) + W + T + 1) := by
  have hr11 : List.range 11 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] := rfl
  rw [list_sum_of_clean hc, list_sum_take_eq_range, hr11]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
    hp.r0, hp.r2, hp.r3, hp.r4, hp.r5, hp.r6, hp.r7, hp.r8, hp.r9, hp.r10]
  omega

private def bSetupWT (c_V k_V c_w k_w : Nat) : OBlock 1 :=
  ((sCopy 32 8 0 29).seq (regInc 35 8)).seq
    (((sPowConst 32 25 8 k_w 28 29 30).seq
      ((sAddScaledConst 32 2 25 c_w 29).seq (clearSlot 35 25))).seq
      (((sAddScaledConst 32 3 0 2 29).seq (regInc 35 3)).seq
        (((sCopy 32 9 3 29).seq (sAddReg 32 9 2 29)).seq
          (((sCopy 32 25 9 29).seq (regInc 35 25)).seq
            ((sPowConst 32 26 25 k_V 28 29 30).seq
              ((sAddScaledConst 32 4 26 c_V 29).seq
                ((clearSlot 35 25).seq (clearSlot 35 26))))))))

private theorem bSetupWT_cost_le {k_w k_V pk_w pk_V PK xl P W T M xw pw : Nat}
    (hPK : PK = pk_w + pk_V) (hxw : xw ≤ pk_w) (hpw : pw ≤ pk_V)
    (hxl : xl ≤ M) (hPM : P ≤ M) (hWM : W ≤ M) (hTM : T ≤ M) :
    ((4 + 3 * xl) + 1) +
      (((k_w + 1) * (20 * pk_w) + ((3 + (W + 2 * xw)) + 1)) +
        (((3 + xl * (2 + 2)) + 1) +
          (((4 + 3 * P) + (3 + 3 * W)) +
            (((4 + 3 * (P + W)) + 1) + ((k_V + 1) * (20 * pk_V) + ((3 + (T + 2 * pw)) + (1 + 1))))))) ≤
      (k_w + k_V + 2) * (44 * PK) + 40 * M + 60 := by
  have hk1 : (k_w + 1) * (20 * pk_w) ≤ (k_w + k_V + 2) * (20 * PK) :=
    Nat.mul_le_mul (Nat.le_trans (Nat.add_le_add_right (Nat.le_add_right k_w k_V) 1) (Nat.le_succ _))
      (Nat.mul_le_mul_left 20 (hPK ▸ Nat.le_add_right pk_w pk_V))
  have hk2 : (k_V + 1) * (20 * pk_V) ≤ (k_w + k_V + 2) * (20 * PK) :=
    Nat.mul_le_mul (Nat.le_trans (Nat.add_le_add_right (Nat.le_add_left k_V k_w) 1) (Nat.le_succ _))
      (Nat.mul_le_mul_left 20 (hPK ▸ Nat.le_add_left pk_V pk_w))
  have h4PK : 4 * PK ≤ (k_w + k_V + 2) * (4 * PK) := by
    have h1 := Nat.mul_le_mul_right (4 * PK) (Nat.le_add_left 1 (k_w + k_V + 1))
    simpa [Nat.add_assoc, Nat.one_mul] using h1
  have h44 : (k_w + k_V + 2) * (20 * PK) + (k_w + k_V + 2) * (20 * PK) +
      (k_w + k_V + 2) * (4 * PK) = (k_w + k_V + 2) * (44 * PK) := by
    rw [← Nat.mul_add, ← Nat.mul_add, ← Nat.add_mul, ← Nat.add_mul]
  have hxl4 : xl * (2 + 2) = 4 * xl := Nat.mul_comm xl 4
  omega

private theorem cleanFrom10_setupWT (n : Nat) : CleanFrom 10 (n :: List.replicate 31 0) := by
  refine ⟨by simp, fun j hj1 hj2 => ?_⟩
  rcases j with _ | j'
  · cases hj1
  · rw [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_replicate]
    simp [Nat.lt_of_succ_lt_succ hj2]

private theorem bSetupWT_hs2 (c_w k_w W P xw pk_w : Nat) {x : Word} {ua : List Nat} {peak : Nat}
    (hW : W = c_w * xw) (hxw_def : xw = (x.length + 1) ^ k_w) (hpkw_def : pk_w = (x.length + 2) ^ (k_w + 1))
    (hc_ua : CleanFrom 10 ua) (hua_sum : ua.sum ≤ P) (hua_8 : ua.getD 8 0 = x.length + 1)
    (hua_2 : ua.getD 2 0 = 0)
    (hcw_prod : (c_w + 1) * xw = W + xw) (h2a_bnd : ua.sum + 4 * pk_w ≤ peak)
    (hs2b_bnd : ua.sum + xw + 4 * (W + xw + 2) ≤ peak) :
    SRuns 32 x ((sPowConst 32 25 8 k_w 28 29 30).seq ((sAddScaledConst 32 2 25 c_w 29).seq (clearSlot 35 25)))
      ua [] ((k_w + 1) * (20 * pk_w) + ((3 + xw * (c_w + 2)) + 1)) peak (ua.set 2 W) [] := by
  have hs2a := sPowConst32_b k_w (dst := 25) (src := 8) (tmp0 := 28) (tmp1 := 29) (tmp2 := 30)
    (x := x) (u := ua) (out := []) (peak := peak) hc_ua.1 rfl
    (hc_ua.getD_zero_b rfl rfl) (hc_ua.getD_zero_b rfl rfl) (hc_ua.getD_zero_b rfl rfl)
    (by rw [hua_8, show x.length + 1 + 1 = x.length + 2 from rfl, ← hpkw_def]; exact h2a_bnd)
  rw [hua_8, ← hxw_def, show x.length + 1 + 1 = x.length + 2 from rfl, ← hpkw_def] at hs2a
  set ua1 := ua.set 25 xw
  have hua1_sum : ua1.sum ≤ P + xw := sum_set_le_of 25 hua_sum (le_refl _)
  have hua1_25 : ua1.getD 25 0 = xw := getD_set_same32 hc_ua.1 rfl _
  have hua1_2 : ua1.getD 2 0 = 0 := (getD_set_ne_b rfl _).trans hua_2
  have hs2b := sAddScaledConst32_b c_w (dst := 2) (src := 25) (tmp := 29)
    (x := x) (u := ua1) (out := []) (peak := peak) hs2a.len_out rfl
    ((getD_set_ne_b rfl _).trans (hc_ua.getD_zero_b rfl rfl))
    (by have := sum_set_le_add ua 25 xw; dsimp only [ua1]; rw [hua1_25, hcw_prod]; omega)
  rw [hua1_25, hua1_2, Nat.zero_add, ← hW] at hs2b
  have hs2c := sClear32_b (j := 25) (x := x) (u := ua1.set 2 W) (out := []) (peak := peak) hs2b.len_out rfl hs2b.sum_out
  rw [set_1clear_comm (hc_ua.1 ▸ nat_lt_of_ble rfl) (hc_ua.getD_zero_b rfl rfl) W xw (nat_ne_of_beq rfl)] at hs2c
  exact sSeq_runs hs2a (sSeq_runs hs2b hs2c)

private theorem bSetupWT_hs5 (c_V k_V W P T pw pk_V : Nat) {x : Word} {ud : List Nat} {peak : Nat}
    (hT : T = c_V * pw) (hpw_def : pw = (P + W + 1) ^ k_V) (hpkv_def : pk_V = (P + W + 2) ^ (k_V + 1))
    (hc_ud : CleanFrom 10 ud) (hud_sum : ud.sum ≤ 3 * P + 2 * W) (hud_9 : ud.getD 9 0 = P + W)
    (hud_4 : ud.getD 4 0 = 0) (hcv_prod : (c_V + 1) * pw = T + pw)
    (h5ab_bnd : ud.sum + 4 * (P + W) + 4 ≤ peak)
    (h5c_bnd : 4 * P + 3 * W + 1 + 4 * pk_V ≤ peak)
    (h5d_bnd : 4 * P + 3 * W + 1 + pw + 4 * (T + pw + 2) ≤ peak) :
    SRuns 32 x
      (((sCopy 32 25 9 29).seq (regInc 35 25)).seq
        ((sPowConst 32 26 25 k_V 28 29 30).seq
          ((sAddScaledConst 32 4 26 c_V 29).seq ((clearSlot 35 25).seq (clearSlot 35 26)))))
      ud [] ((4 + 3 * (P + W) + 1) + ((k_V + 1) * (20 * pk_V) + ((3 + pw * (c_V + 2)) + (1 + 1)))) peak
      (ud.set 4 T) [] := by
  have hs5a := sCopy32_b (dst := 25) (src := 9) (tmp := 29) (x := x) (u := ud) (out := [])
    (peak := peak) hc_ud.1 rfl (hc_ud.getD_zero_b rfl rfl) (by rw [hud_9]; omega)
  rw [hud_9] at hs5a
  have hs5a_sum : (ud.set 25 (P + W)).sum ≤ 4 * P + 3 * W := (sum_set_le_of 25 hud_sum (le_refl _)).trans (by omega)
  have hs5b := sInc32_b (j := 25) (x := x) (u := ud.set 25 (P + W)) (out := []) (peak := peak)
    hs5a.len_out rfl (by omega)
  rw [getD_set_same32 hc_ud.1 rfl, List.set_set] at hs5b
  set ud1 := ud.set 25 (P + W + 1)
  have hud1_sum : ud1.sum ≤ 4 * P + 3 * W + 1 := (sum_set_le_of 25 hud_sum (le_refl _)).trans (by omega)
  have hud1_25 : ud1.getD 25 0 = P + W + 1 := getD_set_same32 hc_ud.1 rfl _
  have hs5c := sPowConst32_b k_V (dst := 26) (src := 25) (tmp0 := 28) (tmp1 := 29) (tmp2 := 30)
    (x := x) (u := ud1) (out := []) (peak := peak) hs5b.len_out rfl
    ((getD_set_ne_b rfl _).trans (hc_ud.getD_zero_b rfl rfl))
    ((getD_set_ne_b rfl _).trans (hc_ud.getD_zero_b rfl rfl))
    ((getD_set_ne_b rfl _).trans (hc_ud.getD_zero_b rfl rfl))
    (by rw [hud1_25, show P + W + 1 + 1 = P + W + 2 from rfl, ← hpkv_def]; omega)
  rw [hud1_25, ← hpw_def, show P + W + 1 + 1 = P + W + 2 from rfl, ← hpkv_def] at hs5c
  set ud2 := ud1.set 26 pw
  have hud2_sum : ud2.sum ≤ 4 * P + 3 * W + 1 + pw := sum_set_le_of 26 hud1_sum (le_refl _)
  have hud2_26 : ud2.getD 26 0 = pw := getD_set_same32 hs5b.len_out rfl _
  have hud2_4 : ud2.getD 4 0 = 0 :=
    (getD_set_ne_b rfl _).trans ((getD_set_ne_b rfl _).trans hud_4)
  have hs5d := sAddScaledConst32_b c_V (dst := 4) (src := 26) (tmp := 29)
    (x := x) (u := ud2) (out := []) (peak := peak) hs5c.len_out rfl
    ((getD_set2_ne_b rfl rfl _ _).trans (hc_ud.getD_zero_b rfl rfl)) (by rw [hud2_26, hcv_prod]; omega)
  rw [hud2_26, hud2_4, Nat.zero_add, ← hT] at hs5d
  have hs5ef := sClear2_cf_b (x := x) (out := []) hc_ud T (P + W + 1) pw rfl hs5d.sum_out
  exact sSeq_runs (sSeq_runs hs5a hs5b) (sSeq_runs hs5c (sSeq_runs hs5d hs5ef))

private theorem bSetupWT_runs_core (c_V k_V c_w k_w W P T M xw pw pk_w pk_V PK : Nat)
    {x : Word} {peak : Nat}
    (hP : P = 2 * x.length + 1) (hW : W = c_w * xw) (hxw_def : xw = (x.length + 1) ^ k_w)
    (hT : T = c_V * pw) (hpw_def : pw = (P + W + 1) ^ k_V) (hM : M = P + W + T + 1)
    (hpkw_def : pk_w = (x.length + 2) ^ (k_w + 1)) (hpkv_def : pk_V = (P + W + 2) ^ (k_V + 1))
    (hPK : PK = pk_w + pk_V) (hxw_le : xw ≤ pk_w) (hpw_le : pw ≤ pk_V)
    (hsum_op : 16 * M + 6 * pk_w + 6 * pk_V ≤ peak) :
    ∃ u1,
      SRuns 32 x (bSetupWT c_V k_V c_w k_w) (x.length :: List.replicate 31 0) []
        ((k_w + k_V + 2) * (44 * PK) + 40 * M + 60) peak u1 [] ∧
      CleanFrom 10 u1 ∧
      u1.getD 0 0 = x.length ∧ u1.getD 1 0 = 0 ∧ u1.getD 2 0 = W ∧
      u1.getD 3 0 = P ∧ u1.getD 4 0 = T ∧ u1.getD 5 0 = 0 ∧
      u1.getD 6 0 = 0 ∧ u1.getD 7 0 = 0 ∧ u1.getD 8 0 = x.length + 1 ∧
      u1.getD 9 0 = P + W ∧ u1.sum ≤ 8 * M := by
  have hc0 : CleanFrom 10 (x.length :: List.replicate 31 0) := cleanFrom10_setupWT x.length
  have hu0_sum : (x.length :: List.replicate 31 0).sum = x.length := by simp
  have hu0_0 : (x.length :: List.replicate 31 0).getD 0 0 = x.length := rfl
  have hu0_zero : ∀ j, 1 ≤ j → j < 8 → (x.length :: List.replicate 31 0).getD j 0 = 0 := by
    intro j h1 h8; interval_cases j <;> rfl
  generalize (x.length :: List.replicate 31 0) = u0 at hc0 hu0_sum hu0_0 hu0_zero ⊢
  have hu0_len : u0.length = 32 := hc0.1
  have hcw_prod : (c_w + 1) * xw = W + xw := (Nat.add_one_mul c_w xw).trans (congrArg (· + xw) hW.symm)
  have hcw_cost : xw * (c_w + 2) = W + 2 * xw := by rw [Nat.mul_add, Nat.mul_comm _ c_w, hW, Nat.mul_comm xw 2]
  have hcv_prod : (c_V + 1) * pw = T + pw := (Nat.add_one_mul c_V pw).trans (congrArg (· + pw) hT.symm)
  have hcv_cost : pw * (c_V + 2) = T + 2 * pw := by rw [Nat.mul_add, Nat.mul_comm _ c_V, hT, Nat.mul_comm pw 2]
  -- 1. reg 8 := x.length + 1
  have hs1a := sCopy32_b (dst := 8) (src := 0) (tmp := 29) (x := x) (u := u0) (out := [])
    (peak := peak) hu0_len rfl (hc0.getD_zero_b rfl rfl) (by omega)
  rw [hu0_0] at hs1a
  have hs1a_sum : (u0.set 8 x.length).sum ≤ x.length + x.length := sum_set_le_of 8 (le_of_eq hu0_sum) (le_refl _)
  have hs1b := sInc32_b (j := 8) (x := x) (u := u0.set 8 x.length) (out := []) (peak := peak) hs1a.len_out rfl (by omega)
  rw [getD_set_same32 hu0_len rfl, List.set_set] at hs1b
  have hs1 := sSeq_runs hs1a hs1b
  set ua := u0.set 8 (x.length + 1)
  have hc_ua : CleanFrom 10 ua := hc0.set_lt_b rfl _
  have hua_sum : ua.sum ≤ P := (sum_set_le_of 8 (le_of_eq hu0_sum) (le_refl _)).trans (by omega)
  have hua_8 : ua.getD 8 0 = x.length + 1 := getD_set_same32 hu0_len rfl _
  -- 2. reg 2 := W (via reg 25 := (x.length + 1)^k_w)
  have hs2 := bSetupWT_hs2 c_w k_w W P xw pk_w hW hxw_def hpkw_def hc_ua hua_sum hua_8
    ((getD_set_ne_b rfl _).trans (hu0_zero 2 (by decide) (by decide))) hcw_prod (peak := peak)
    (by omega) (by have hM2 : 2 ≤ M := by omega
                   omega)
  clear hxw_def hpkw_def hcw_prod hs1a hs1b hs1a_sum hua_8 hua_sum
  set ub := ua.set 2 W
  have hc_ub : CleanFrom 10 ub := hc_ua.set_lt_b rfl _
  have hub_sum : ub.sum ≤ P + W := sum_set_le_of 2 (sum_set_le_of 8 (le_of_eq hu0_sum) (le_refl _) |>.trans (by omega)) (le_refl _)
  have hub_0 : ub.getD 0 0 = x.length := (getD_set2_ne_b rfl rfl _ _).trans hu0_0
  have hub_3 : ub.getD 3 0 = 0 := (getD_set2_ne_b rfl rfl _ _).trans (hu0_zero 3 (by decide) (by decide))
  -- 3. reg 3 := P = 2 * x.length + 1
  have hs3a := sAddScaledConst32_b 2 (dst := 3) (src := 0) (tmp := 29)
    (x := x) (u := ub) (out := []) (peak := peak) hs2.len_out rfl (hc_ub.getD_zero_b rfl rfl) (by rw [hub_0]; omega)
  rw [hub_0, hub_3, Nat.zero_add] at hs3a
  have hs3a_sum : (ub.set 3 (2 * x.length)).sum ≤ P + W + P := (sum_set_le_of 3 hub_sum (le_refl _)).trans (by omega)
  have hs3b := sInc32_b (j := 3) (x := x) (u := ub.set 3 (2 * x.length)) (out := []) (peak := peak) hs3a.len_out rfl (by omega)
  rw [getD_set_same32 hs2.len_out rfl, List.set_set, ← hP] at hs3b
  have hs3 := sSeq_runs hs3a hs3b
  set uc := ub.set 3 P
  have hc_uc : CleanFrom 10 uc := hc_ub.set_lt_b rfl _
  have huc_sum : uc.sum ≤ 2 * P + W := (sum_set_le_of 3 hub_sum (le_refl _)).trans (by omega)
  have huc_3 : uc.getD 3 0 = P := getD_set_same32 hs2.len_out rfl _
  have huc_2 : uc.getD 2 0 = W := (getD_set_ne_b rfl _).trans (getD_set_same32 hs1.len_out rfl _)
  -- 4. reg 9 := P + W
  have hs4a := sCopy32_b (dst := 9) (src := 3) (tmp := 29) (x := x) (u := uc) (out := [])
    (peak := peak) hs3.len_out rfl (hc_uc.getD_zero_b rfl rfl) (by rw [huc_3]; omega)
  rw [huc_3] at hs4a
  have hs4a_sum : (uc.set 9 P).sum ≤ 3 * P + W := (sum_set_le_of 9 huc_sum (le_refl _)).trans (by omega)
  have hs4b := sAddReg32_b (dst := 9) (src := 2) (tmp := 29) (x := x) (u := uc.set 9 P) (out := [])
    (peak := peak) hs4a.len_out rfl ((getD_set_ne_b rfl _).trans (hc_uc.getD_zero_b rfl rfl)) (by rw [getD_set_ne_b rfl, huc_2]; omega)
  rw [getD_set_same32 hs3.len_out rfl, getD_set_ne_b rfl, huc_2, List.set_set] at hs4b
  have hs4 := sSeq_runs hs4a hs4b
  set ud := uc.set 9 (P + W)
  have hc_ud : CleanFrom 10 ud := hc_uc.set_lt_b rfl _
  have hud_sum : ud.sum ≤ 3 * P + 2 * W := (sum_set_le_of 9 huc_sum (le_refl _)).trans (by omega)
  -- 5. reg 4 := T (via reg 25 := P + W + 1, reg 26 := (P + W + 1)^k_V)
  have hs5 := bSetupWT_hs5 c_V k_V W P T pw pk_V (x := x) hT hpw_def hpkv_def hc_ud hud_sum
    (getD_set_same32 hs3.len_out rfl _) ((getD_set4_ne_b rfl rfl rfl rfl _ _ _ _).trans (hu0_zero 4 (by decide) (by decide)))
    hcv_prod (peak := peak) (by omega) (by omega) (by omega)
  set u1 := ud.set 4 T
  have hu1_sum : u1.sum ≤ 8 * M := (sum_set_le_of 4 hud_sum (le_refl _)).trans (by omega)
  clear hpw_def hpkv_def hcv_prod hs3a hs3b hs3a_sum hs4a hs4b hs4a_sum hub_sum huc_sum hud_sum hub_0 hub_3 huc_3 huc_2
  have hall := sSeq_runs hs1 (sSeq_runs hs2 (sSeq_runs hs3 (sSeq_runs hs4 hs5)))
  refine ⟨u1, hall.mono_s ?_, hc_ud.set_lt_b rfl _,
    (getD_set5_ne_b rfl rfl rfl rfl rfl _ _ _ _ _).trans hu0_0,
    (getD_set5_ne_b rfl rfl rfl rfl rfl _ _ _ _ _).trans (hu0_zero 1 (by decide) (by decide)),
    (getD_set3_ne_b rfl rfl rfl _ _ _).trans (getD_set_same32 hs1.len_out rfl W),
    (getD_set2_ne_b rfl rfl _ _).trans (getD_set_same32 hs2.len_out rfl P),
    getD_set_same32 hs4.len_out rfl T,
    (getD_set5_ne_b rfl rfl rfl rfl rfl _ _ _ _ _).trans (hu0_zero 5 (by decide) (by decide)),
    (getD_set5_ne_b rfl rfl rfl rfl rfl _ _ _ _ _).trans (hu0_zero 6 (by decide) (by decide)),
    (getD_set5_ne_b rfl rfl rfl rfl rfl _ _ _ _ _).trans (hu0_zero 7 (by decide) (by decide)),
    (getD_set4_ne_b rfl rfl rfl rfl _ _ _ _).trans (getD_set_same32 hu0_len rfl _),
    (getD_set_ne_b rfl _).trans (getD_set_same32 hs3.len_out rfl _),
    hu1_sum⟩
  rw [hcw_cost, hcv_cost]
  exact bSetupWT_cost_le hPK hxw_le hpw_le (by omega) (by omega) (by omega) (by omega)

private theorem bSetupWT_runs (c_V k_V c_w k_w : Nat) {x : Word} {peak : Nat}
    (hsum : 16 * ((2 * x.length + 1) + c_w * (x.length + 1) ^ k_w +
        c_V * ((2 * x.length + 1) + c_w * (x.length + 1) ^ k_w + 1) ^ k_V + 1) +
      6 * (x.length + 2) ^ (k_w + 1) +
      6 * ((2 * x.length + 1) + c_w * (x.length + 1) ^ k_w + 2) ^ (k_V + 1) ≤ peak) :
    let W := c_w * (x.length + 1) ^ k_w
    let P := 2 * x.length + 1
    let T := c_V * (P + W + 1) ^ k_V
    let M := P + W + T + 1
    let PK := (x.length + 2) ^ (k_w + 1) + (P + W + 2) ^ (k_V + 1)
    ∃ u1,
      SRuns 32 x (bSetupWT c_V k_V c_w k_w) (x.length :: List.replicate 31 0) []
        ((k_w + k_V + 2) * (44 * PK) + 40 * M + 60) peak u1 [] ∧
      CleanFrom 10 u1 ∧
      u1.getD 0 0 = x.length ∧ u1.getD 1 0 = 0 ∧ u1.getD 2 0 = W ∧
      u1.getD 3 0 = P ∧ u1.getD 4 0 = T ∧ u1.getD 5 0 = 0 ∧
      u1.getD 6 0 = 0 ∧ u1.getD 7 0 = 0 ∧ u1.getD 8 0 = x.length + 1 ∧
      u1.getD 9 0 = P + W ∧ u1.sum ≤ 8 * M :=
  bSetupWT_runs_core c_V k_V c_w k_w _ _ _ _ _ _ _ _ _
    rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (le_trans (Nat.pow_le_pow_left (Nat.le_succ _) _) (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ _)))
    (le_trans (Nat.pow_le_pow_left (Nat.le_succ _) _) (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ _)))
    hsum

attribute [irreducible] bSetupWT

private theorem list_set_1_comm {u : List Nat} {j : Nat} (hne : 1 ≠ j) (a b c : Nat) :
    ((u.set 1 a).set j b).set 1 c = (u.set 1 c).set j b := by
  rw [list_set_comm_ne _ hne.symm, List.set_set]

private theorem bForRangeRel_runs {idx bound : Nat} {x : Word} (Bbody : OBlock 1)
    {u0 : List Nat} {c_step peak : Nat}
    (hidx : idx < 32) (hbound : bound < 32) (hne : idx ≠ bound)
    (Inv : Nat → List Nat → Prop) (outAt : Nat → Word)
    (h0 : Inv 0 u0)
    (hprops : ∀ k ≤ u0.getD bound 0, ∀ uk, Inv k uk →
      uk.length = 32 ∧ uk.getD idx 0 = 0 ∧ uk.getD bound 0 = u0.getD bound 0 ∧ uk.sum + k ≤ peak)
    (hstep : ∀ k < u0.getD bound 0, ∀ uk, Inv k uk →
      ∃ uk1,
        SRuns 32 x Bbody (uk.set idx k) (outAt k) c_step peak (uk1.set idx k) (outAt (k + 1)) ∧
        Inv (k + 1) uk1) :
    let N := u0.getD bound 0
    ∃ uN,
      SRuns 32 x (bForRangeClean idx bound Bbody) u0 (outAt 0)
        (3 + N * (c_step + 2)) peak uN (outAt N) ∧
      Inv N uN := by
  classical
  set N := u0.getD bound 0
  let pairAt : (k : Nat) → k ≤ N → { u : List Nat // Inv k u } :=
    Nat.rec (fun _ => ⟨u0, h0⟩) (fun k ih hk1 =>
      let prev := ih (Nat.le_of_succ_le hk1)
      have hex := hstep k (Nat.lt_of_succ_le hk1) prev.1 prev.2
      ⟨Classical.choose hex, (Classical.choose_spec hex).2⟩)
  let uAt : Nat → List Nat := fun k => if hk : k ≤ N then (pairAt k hk).1 else u0
  have huAt_eq : ∀ k (hk : k ≤ N), uAt k = (pairAt k hk).1 := fun k hk => by simp [uAt, hk]
  have huAt_inv : ∀ k (hk : k ≤ N), Inv k (uAt k) := fun k hk => by rw [huAt_eq k hk]; exact (pairAt k hk).2
  have hu0_eq : uAt 0 = u0 := huAt_eq 0 (Nat.zero_le N)
  have hs0 : u0.sum ≤ peak := by have := (hprops 0 (Nat.zero_le N) u0 h0).2.2.2; omega
  have hfr := bForRangeClean_runs hidx hbound hne uAt outAt hu0_eq
    (fun k hk => by
      have hp := hprops k hk (uAt k) (huAt_inv k hk)
      exact ⟨hp.1, hp.2.1, hp.2.2.1⟩)
    hs0
    (fun k hk => by
      have hk_le : k ≤ N := Nat.le_of_lt hk
      have hk1_le : k + 1 ≤ N := hk
      have hspec := Classical.choose_spec (hstep k hk (pairAt k hk_le).1 (pairAt k hk_le).2)
      have heq_k : uAt k = (pairAt k hk_le).1 := huAt_eq k hk_le
      have heq_k1 : uAt (k + 1) = Classical.choose (hstep k hk (pairAt k hk_le).1 (pairAt k hk_le).2) :=
        huAt_eq (k + 1) hk1_le
      rw [heq_k, heq_k1]
      refine ⟨hspec.1, ?_⟩
      have hp1 := (hprops (k + 1) hk1_le _ hspec.2).2.2.2
      have hs_set := sum_set_le_add (Classical.choose (hstep k hk (pairAt k hk_le).1 (pairAt k hk_le).2)) idx k
      omega)
  exact ⟨uAt N, hfr, huAt_inv N (Nat.le_refl N)⟩

private theorem clean19_core (xl W T : Nat) :
    xl + W + (2 * xl + 1) + T + ((2 * xl + 1) + W + T + 1) + 2 * W +
      (2 * ((2 * xl + 1) + W + T + 1) + 1) + (xl + 1) + ((2 * xl + 1) + W) + 1 ≤
    10 * ((2 * xl + 1) + W + T + 1) := by omega

private theorem clean19_arith {xl W T B a1 a11 a12 a13 a14 a15 a16 a17 a18 : Nat}
    (h14 : a14 ≤ 1) (h15 : a15 ≤ B) (h16 : a16 ≤ B) (h17 : a17 ≤ B) :
    xl + (a1 + (W + ((2 * xl + 1) + (T + (((2 * xl + 1) + W + T + 1) + (2 * W +
      ((2 * ((2 * xl + 1) + W + T + 1) + 1) + ((xl + 1) + (((2 * xl + 1) + W) + (1 +
      (a11 + (a12 + (a13 + (a14 + (a15 + (a16 + (a17 + a18))))))))))))))))) ≤
    10 * ((2 * xl + 1) + W + T + 1) + 3 * B + 1 + a1 + a11 + a12 + a13 + a18 := by
  have h1 := clean19_core xl W T
  have h2 : a14 + (a15 + (a16 + a17)) ≤ 3 * B + 1 := by omega
  have hl : xl + (a1 + (W + ((2 * xl + 1) + (T + (((2 * xl + 1) + W + T + 1) + (2 * W +
      ((2 * ((2 * xl + 1) + W + T + 1) + 1) + ((xl + 1) + (((2 * xl + 1) + W) + (1 +
      (a11 + (a12 + (a13 + (a14 + (a15 + (a16 + (a17 + a18))))))))))))))))) =
    (xl + W + (2 * xl + 1) + T + ((2 * xl + 1) + W + T + 1) + 2 * W +
      (2 * ((2 * xl + 1) + W + T + 1) + 1) + (xl + 1) + ((2 * xl + 1) + W) + 1) +
    (a14 + (a15 + (a16 + a17))) + (a1 + a11 + a12 + a13 + a18) := by ac_rfl
  have hr : 10 * ((2 * xl + 1) + W + T + 1) + 3 * B + 1 + a1 + a11 + a12 + a13 + a18 =
    10 * ((2 * xl + 1) + W + T + 1) + (3 * B + 1) + (a1 + a11 + a12 + a13 + a18) := by ac_rfl
  rw [hl, hr]; exact Nat.add_le_add_right (Nat.add_le_add h1 h2) _

private theorem repParams_clean19_sum {B : Nat} {x : Word} {W T : Nat} {u : List Nat}
    (hc : CleanFrom 19 u) (hp : RepParams x W T u) (hwb : RepWstBounded B u) :
    u.sum ≤ 10 * ((2 * x.length + 1) + W + T + 1) + 3 * B + 1 +
      u.getD 1 0 + u.getD 11 0 + u.getD 12 0 + u.getD 13 0 + u.getD 18 0 := by
  have hr19 : List.range 19 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18] := rfl
  obtain ⟨h14, h15, h16, h17⟩ := hwb
  rw [list_sum_of_clean hc, list_sum_take_eq_range, hr19]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
    hp.r0, hp.r2, hp.r3, hp.r4, hp.r5, hp.r6, hp.r7, hp.r8, hp.r9, hp.r10]
  exact clean19_arith h14 h15 h16 h17

private def bFinishParams : OBlock 1 :=
  (((sCopy 32 5 9 29).seq (sAddReg 32 5 4 29)).seq (regInc 35 5)).seq
    ((sAddScaledConst 32 6 2 2 29).seq
      (((sAddScaledConst 32 7 5 2 29).seq (regInc 35 7)).seq
        (sSetConst 32 10 1)))

private theorem bFinishParams_runs {x : Word} {W T : Nat} {u1 : List Nat} {peak : Nat}
    (hc : CleanFrom 10 u1)
    (h0 : u1.getD 0 0 = x.length) (h1 : u1.getD 1 0 = 0) (h2 : u1.getD 2 0 = W)
    (h3 : u1.getD 3 0 = 2 * x.length + 1) (h4 : u1.getD 4 0 = T)
    (_h5 : u1.getD 5 0 = 0) (h6 : u1.getD 6 0 = 0) (h7 : u1.getD 7 0 = 0)
    (h8 : u1.getD 8 0 = x.length + 1) (h9 : u1.getD 9 0 = (2 * x.length + 1) + W)
    (hu1_sum : u1.sum ≤ 8 * ((2 * x.length + 1) + W + T + 1))
    (hpeak : 20 * ((2 * x.length + 1) + W + T + 1) ≤ peak) :
    let M := (2 * x.length + 1) + W + T + 1
    ∃ u2,
      SRuns 32 x bFinishParams u1 [] (20 * M + 25) peak u2 [] ∧
      CleanFrom 11 u2 ∧
      RepParams x W T u2 ∧
      u2.getD 1 0 = 0 := by
  set P := 2 * x.length + 1
  set M := P + W + T + 1
  have ht29 : u1.getD 29 0 = 0 := hc.getD_zero_b rfl rfl
  have hs1a := sCopy32_b (dst := 5) (src := 9) (tmp := 29) (x := x) (u := u1) (out := [])
    (peak := peak) hc.1 rfl ht29 (by rw [h9]; omega)
  rw [show u1.getD 9 0 = P + W from h9] at hs1a
  have hs1a_sum := sum_set_le_add u1 5 (P + W)
  have hs1b := sAddReg32_b (dst := 5) (src := 4) (tmp := 29) (x := x)
    (u := u1.set 5 (P + W)) (out := []) (peak := peak) hs1a.len_out rfl
    (by rw [getD_set_ne_b rfl]; exact ht29) (by rw [getD_set_ne_b rfl, h4]; omega)
  rw [getD_set_same32 hc.1 rfl, getD_set_ne_b rfl, h4, List.set_set] at hs1b
  have hs1b_sum := sum_set_le_add u1 5 (P + W + T)
  have hs1c := sInc32_b (j := 5) (x := x) (u := u1.set 5 (P + W + T)) (out := []) (peak := peak) hs1b.len_out rfl (by omega)
  rw [getD_set_same32 hc.1 rfl, List.set_set] at hs1c
  change SRuns 32 x _ _ [] 1 peak (u1.set 5 M) [] at hs1c
  set ua := u1.set 5 M
  have hua_sum : ua.sum ≤ 9 * M := by have := sum_set_le_add u1 5 M; dsimp only [ua]; omega
  have hua_2 : ua.getD 2 0 = W := (getD_set_ne_b rfl _).trans h2
  have hs2 := sAddScaledConst32_b 2 (dst := 6) (src := 2) (tmp := 29) (x := x) (u := ua) (out := [])
    (peak := peak) hs1c.len_out rfl ((getD_set_ne_b rfl _).trans ht29) (by rw [hua_2]; omega)
  rw [(getD_set_ne_b rfl _).trans h6, hua_2, Nat.zero_add] at hs2
  set ub := ua.set 6 (2 * W)
  have hub_sum : ub.sum ≤ 11 * M := by have := sum_set_le_add ua 6 (2 * W); dsimp only [ub]; omega
  have hub_5 : ub.getD 5 0 = M := (getD_set_ne_b rfl _).trans (getD_set_same32 hc.1 rfl _)
  have hs3a := sAddScaledConst32_b 2 (dst := 7) (src := 5) (tmp := 29) (x := x) (u := ub) (out := [])
    (peak := peak) hs2.len_out rfl ((getD_set2_ne_b rfl rfl _ _).trans ht29) (by rw [hub_5]; omega)
  rw [(getD_set2_ne_b rfl rfl _ _).trans h7, hub_5, Nat.zero_add] at hs3a
  have hs3a_sum := sum_set_le_add ub 7 (2 * M)
  have hs3b := sInc32_b (j := 7) (x := x) (u := ub.set 7 (2 * M)) (out := []) (peak := peak) hs3a.len_out rfl (by omega)
  rw [getD_set_same32 hs2.len_out rfl, List.set_set] at hs3b
  set uc := ub.set 7 (2 * M + 1)
  have huc_sum : uc.sum ≤ 14 * M := by have := sum_set_le_add ub 7 (2 * M + 1); dsimp only [uc]; omega
  have hs4 := sSetConst32_b 1 (dst := 10) (x := x) (u := uc) (out := []) (peak := peak) hs3b.len_out rfl (by omega)
  set u2 := uc.set 10 1
  have hall := sSeq_runs (sSeq_runs (sSeq_runs hs1a hs1b) hs1c)
    (sSeq_runs hs2 (sSeq_runs (sSeq_runs hs3a hs3b) hs4))
  have h_other {j} (h5 : Nat.beq j 5 = false) (h6' : Nat.beq j 6 = false) (h7' : Nat.beq j 7 = false)
      (h10 : Nat.beq j 10 = false) : u2.getD j 0 = u1.getD j 0 := getD_set4_ne_b h5 h6' h7' h10 _ _ _ _
  refine ⟨u2, hall.mono_s (by omega),
    ((((hc.mono_b rfl).set_lt_b rfl M).set_lt_b rfl (2 * W)).set_lt_b rfl (2 * M + 1)).set_lt_b rfl 1,
    ⟨(h_other rfl rfl rfl rfl).trans h0, (h_other rfl rfl rfl rfl).trans h2,
     (h_other rfl rfl rfl rfl).trans h3, (h_other rfl rfl rfl rfl).trans h4,
     (getD_set3_ne_b rfl rfl rfl _ _ _).trans (getD_set_same32 hc.1 rfl M),
     (getD_set2_ne_b rfl rfl _ _).trans (getD_set_same32 hs1c.len_out rfl (2 * W)),
     (getD_set_ne_b rfl _).trans (getD_set_same32 hs2.len_out rfl (2 * M + 1)),
     (h_other rfl rfl rfl rfl).trans h8, (h_other rfl rfl rfl rfl).trans h9,
     getD_set_same32 hs3b.len_out rfl 1⟩, (h_other rfl rfl rfl rfl).trans h1⟩

attribute [irreducible] bFinishParams

private theorem gateStep_eq (B : Nat) : GateStep B = 200 * (B + 1) := rfl
private theorem gateStep_ge_200 (B : Nat) : 200 ≤ GateStep B := by rw [gateStep_eq]; omega

attribute [irreducible] GateStep

private theorem getD_map_range {N : Nat} (f : Nat → Nat) {i : Nat} (hi : i < N) :
    ((List.range N).map f).getD i 0 = f i := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_range hi]

private theorem sEmitList_range_fixed_spec (gs : List sGateT) (N stride off : Nat)
    (step : List sGateT → Nat → List sGateT × Nat)
    (hstep : ∀ g i, i < N → (step g i).1.length = g.length + stride ∧ (step g i).2 = g.length + off) :
    (sEmitList gs (List.range N) step).1.length = gs.length + stride * N ∧
    (sEmitList gs (List.range N) step).2 = (List.range N).map (fun i => gs.length + stride * i + off) := by
  have h := sEmitList_range_fixed gs N stride off step hstep
  exact ⟨by rw [congrArg Prod.fst h.1]; exact h.2, congrArg Prod.snd h.1⟩

private theorem sCompileVerifierTuple_wst0_eq (Q : Nat) (x : Word) (W T : Nat) :
    let vc := 2 * W
    let r1 := sEmitList sBaseGates (List.range W) (sEmitInput vc)
    let r2 := sEmitList r1.1 (List.range W) fun g i => sEmitInput vc g (W + i)
    let pre := OracleCircuit.unary x.length ++ x
    let P := pre.length
    let M := P + W + T + 1
    let initSyms : List sWireSym :=
      (pre.map fun b => (1, if b then 1 else 0)) ++
      ((List.range W).map fun i => (r2.2.getD i 0, r1.2.getD i 0)) ++
      List.replicate (T + 2) (0, 0)
    let wTape₀ : sWireTape := (List.replicate M (0, 0), (initSyms.head?.getD (0, 0), initSyms.tail))
    let qTape₀ : sWireTape := (List.replicate M (0, 0), ((0, 0), List.replicate M (0, 0)))
    ((1 :: List.replicate Q 0, (wTape₀, qTape₀)) : sWireState) = sWst0 Q x W T := by
  dsimp only
  set vc := 2 * W
  set r1 := sEmitList sBaseGates (List.range W) (sEmitInput vc)
  set r2 := sEmitList r1.1 (List.range W) fun g i => sEmitInput vc g (W + i)
  have hr1 := sEmitList_range_fixed_spec sBaseGates W 1 0 (sEmitInput vc)
    (fun g i _ => sEmitInput_len vc g i)
  have hr1_len : r1.1.length = 2 + W := by
    have h1 := hr1.1; rw [sBaseGates_len] at h1; dsimp only [r1]; omega
  have hr1_2 : r1.2 = (List.range W).map (fun i => 2 + i) := by
    rw [hr1.2, sBaseGates_len]
    exact List.map_congr_left fun i _ => by omega
  have hr2 := sEmitList_range_fixed_spec r1.1 W 1 0 (fun g i => sEmitInput vc g (W + i))
    (fun g i _ => sEmitInput_len vc g (W + i))
  have hr2_2 : r2.2 = (List.range W).map (fun i => 2 + W + i) := by
    rw [hr2.2, hr1_len]
    exact List.map_congr_left fun i _ => by omega
  have hmap_eq : ((List.range W).map fun i => (r2.2.getD i 0, r1.2.getD i 0)) =
      ((List.range W).map fun i => (2 + W + i, 2 + i)) := by
    refine List.map_congr_left fun i hi => ?_
    have hiW : i < W := List.mem_range.mp hi
    rw [hr2_2, hr1_2, getD_map_range _ hiW, getD_map_range _ hiW]
  unfold sWst0 sWTape0 sQTape0 sInitSyms
  dsimp only
  rw [pre_length_eq x, hmap_eq]

private def bPassPrefix12 (emit : Bool) : OBlock 1 :=
  ((bEmitMaybeWord emit [false, false, false, false, false, true]).seq (sSetConst 32 1 2)).seq
    ((bForRangeClean 20 2 (bEmitInput emit (.regAdd 20 0))).seq
      (bForRangeClean 20 2 (bEmitInput emit (.reg2Add 2 20 0))))

private theorem passPrefix_input_loop (emit : Bool) {B W T off : Nat} {e : WireExpr} (he : e.Safe 21)
    {x hdr : Word} {gs0 : List sGateT} {u ug : List Nat} {peak : Nat}
    (hc : CleanFrom 11 ug) (hp : RepParams x W T ug) (hg : ug.getD 1 0 = gs0.length)
    (hgs0_len : gs0.length = 2 + off) (hoff_le : off ≤ W) (hbnd1 : 2 + 2 * W ≤ B)
    (hug_sum : ug.sum ≤ u.sum + B) (hsum : u.sum + 10 * B + 16 ≤ peak)
    (he_eval : ∀ {ui : List Nat} {i : Nat}, ui.getD 2 0 = W → ui.getD 20 0 = i → e.eval ui = off + i) :
    SRuns 32 x (bForRangeClean 20 2 (bEmitInput emit e)) ug (BuilderOut emit hdr gs0)
      ((2 * W + 1) * GateStep B) peak
      (ug.set 1 (sEmitList gs0 (List.range W) (fun g i => sEmitInput (2 * W) g (off + i))).1.length)
      (BuilderOut emit hdr (sEmitList gs0 (List.range W) (fun g i => sEmitInput (2 * W) g (off + i))).1) := by
  have hgs_pos := gateStep_ge_200 B
  have hR := bForRangeEmitList_runs (idx := 20) (bound := 2)
    (bEmitInput emit e) (fun g i => sEmitInput (2 * W) g (off + i))
    (emit := emit) (x := x) (hdr := hdr) (gs := gs0) (u := ug)
    (c_step := GateStep B) (peak := peak)
    (nat_lt_of_ble rfl) (nat_lt_of_ble rfl) (nat_ne_of_beq rfl) (nat_ne_of_beq rfl) (nat_ne_of_beq rfl)
    hc.1 hg (hc.getD_zero_b rfl rfl) (by omega)
    (fun i hi => by
      rw [hp.r2] at hi
      set g := (sEmitList gs0 (List.range i) (fun g' j => sEmitInput (2 * W) g' (off + j))).1
      have hg_spec := sEmitList_range_fixed_spec gs0 i 1 0 (fun g' j => sEmitInput (2 * W) g' (off + j))
        (fun g' j _ => sEmitInput_len (2 * W) g' (off + j))
      have hg_len : g.length = 2 + off + i := by
        have h1 := hg_spec.1; rw [hgs0_len] at h1; dsimp only [g]; omega
      set ui := (ug.set 1 g.length).set 20 i
      have hui_c27 : CleanFrom 27 ui :=
        (((hc.set_lt_b rfl _).mono_b (k₂ := 21) rfl).set_lt_b rfl i).mono_b rfl
      have hui_1 : ui.getD 1 0 = g.length := (getD_set_ne_b rfl _).trans (getD_set_same32 hc.1 rfl _)
      have hui_2 : ui.getD 2 0 = W := (getD_set2_ne_b rfl rfl ..).trans hp.r2
      have hui_6 : ui.getD 6 0 = 2 * W := (getD_set2_ne_b rfl rfl ..).trans hp.r6
      have hui_20 : ui.getD 20 0 = i := getD_set_same32 ((List.length_set ..).trans hc.1) rfl i
      have hui_sum : ui.sum ≤ u.sum + 3 * B := by
        have := sum_set2_le_of 1 20 hug_sum (by omega : g.length ≤ B) (by omega : i ≤ B)
        dsimp only [ui] at *; omega
      have hin := bEmitInput_runs emit (B := B) e (he.mono_b rfl)
        (x := x) (hdr := hdr) (gs := g) (u := ui) (peak := peak) hui_c27 hui_1
        (by rw [he_eval hui_2 hui_20]; omega) (by omega)
      rw [hui_6, he_eval hui_2 hui_20] at hin
      dsimp only [ui] at hin
      rw [list_set_1_comm (nat_ne_of_beq rfl)] at hin
      have hsum_end : ((ug.set 1 (sEmitInput (2 * W) g (off + i)).1.length).set 20 i).sum + 1 ≤ peak := by
        have := sum_set2_le_of 1 20 hug_sum
          (by rw [(sEmitInput_len (2 * W) g (off + i)).1]; omega : (sEmitInput (2 * W) g (off + i)).1.length ≤ B)
          (by omega : i ≤ B)
        omega
      exact ⟨hin, hsum_end⟩)
  dsimp only at hR; rw [hp.r2] at hR
  exact hR.mono_s (show 3 + W * (GateStep B + 2) ≤ (2 * W + 1) * GateStep B by
    calc 3 + W * (GateStep B + 2) ≤ GateStep B + W * (2 * GateStep B) :=
          Nat.add_le_add (by omega) (Nat.mul_le_mul_left W (by omega))
      _ = (2 * W + 1) * GateStep B := by ring)

private theorem bPassPrefix12_runs (emit : Bool) {B : Nat} {x hdr : Word} {W T : Nat}
    {u : List Nat} {peak : Nat}
    (hc : CleanFrom 11 u) (hp : RepParams x W T u)
    (hbnd1 : 2 + 2 * W ≤ B) (hsum : u.sum + 10 * B + 16 ≤ peak) :
    let vc := 2 * W
    let r1 := sEmitList sBaseGates (List.range W) (sEmitInput vc)
    let r2 := sEmitList r1.1 (List.range W) fun g i => sEmitInput vc g (W + i)
    SRuns 32 x (bPassPrefix12 emit) u hdr ((4 * W + 3) * GateStep B) peak
      (u.set 1 r2.1.length) (BuilderOut emit hdr r2.1) ∧
    r2.1.length = 2 + 2 * W ∧
    r2.2 = (List.range W).map (fun i => 2 + W + i) := by
  set vc := 2 * W
  set r1 := sEmitList sBaseGates (List.range W) (sEmitInput vc)
  set r2 := sEmitList r1.1 (List.range W) fun g i => sEmitInput vc g (W + i)
  have hr1_spec := sEmitList_range_fixed_spec sBaseGates W 1 0 (sEmitInput vc)
    (fun g i _ => sEmitInput_len vc g i)
  have hr1_len : r1.1.length = 2 + W := by
    have h1 := hr1_spec.1; rw [sBaseGates_len] at h1; dsimp only [r1]; omega
  have hr2_spec := sEmitList_range_fixed_spec r1.1 W 1 0 (fun g i => sEmitInput vc g (W + i))
    (fun g i _ => sEmitInput_len vc g (W + i))
  have hr2_len : r2.1.length = 2 + 2 * W := by
    have h1 := hr2_spec.1; rw [hr1_len] at h1; dsimp only [r2]; omega
  have hr2_2 : r2.2 = (List.range W).map (fun i => 2 + W + i) := by
    rw [hr2_spec.2, hr1_len]; exact List.map_congr_left fun i _ => by omega
  have hb1 := bEmitMaybeWord_runs emit [false, false, false, false, false, true]
    (x := x) (u := u) (out := hdr) (peak := peak) hc.1 (by omega)
  rw [builderOut_sBaseGates emit hdr] at hb1
  have hb2 := sSetConst32_b 2 (dst := 1) (x := x) (u := u)
    (out := BuilderOut emit hdr sBaseGates) (peak := peak) hc.1 rfl (by omega)
  have hgs_pos := gateStep_ge_200 B
  have hbBase := (sSeq_runs hb1 hb2).mono_s (show 6 + (1 + 2) ≤ GateStep B by omega)
  have hR1 := passPrefix_input_loop emit (off := 0) (e := .regAdd 20 0) (safe_regAdd_b rfl) (hdr := hdr)
    (hc.set_lt_b rfl 2) (hp.set_ne_b rfl 2) (getD_set_same32 hc.1 rfl 2)
    sBaseGates_len (Nat.zero_le W) hbnd1 (sum_set_le_of 1 (le_refl _) (by omega : 2 ≤ B)) hsum
    (fun _ hi20 => by dsimp only [WireExpr.eval]; rw [hi20]; omega)
  simp only [Nat.zero_add, List.set_set] at hR1
  have hR2 := passPrefix_input_loop emit (off := W) (e := .reg2Add 2 20 0) (safe_reg2Add_b rfl) (hdr := hdr)
    (hc.set_lt_b rfl _) (hp.set_ne_b rfl _) (getD_set_same32 hc.1 rfl _)
    hr1_len (Nat.le_refl W) hbnd1 (sum_set_le_of 1 (le_refl _) (by omega : r1.1.length ≤ B)) hsum
    (fun hi2 hi20 => by dsimp only [WireExpr.eval]; rw [hi2, hi20]; omega)
  rw [List.set_set] at hR2
  refine ⟨(sSeq_runs hbBase (sSeq_runs hR1 hR2)).mono_s ?_, hr2_len, hr2_2⟩
  have : GateStep B + ((2 * W + 1) * GateStep B + (2 * W + 1) * GateStep B) =
      (4 * W + 3) * GateStep B := by ring
  rw [this]

attribute [irreducible] bPassPrefix12

private def bPassPrefixR3Body (emit : Bool) : OBlock 1 :=
  (sCopy 32 22 1 29).seq
    ((bEmitNot emit (.reg2Add 2 20 2)).seq
      ((bEmitAnd emit (.reg2Add 2 20 3) (.regAdd 22 0)).seq
        ((bEmitNot emit (.regAdd 22 1)).seq (clearSlot 35 22))))

private theorem bPassPrefixR3Body_runs (emit : Bool) {B W i w0 w1 : Nat}
    {x hdr : Word} {g : List sGateT} {u : List Nat} {peak : Nat}
    (hc : CleanFrom 22 u) (h1 : u.getD 1 0 = g.length)
    (h2 : u.getD 2 0 = W) (h20 : u.getD 20 0 = i)
    (hw0 : w0 = W + i + 2) (hw1 : w1 = W + i + 3)
    (hg_le : g.length + 3 ≤ B) (hw_le : W + i + 3 ≤ B)
    (hsum : u.sum + 8 * B + 16 ≤ peak) :
    let s1 := sEmitNot g w0
    let s2 := sEmitAnd s1.1 w1 s1.2
    let s3 := sEmitNot s2.1 s2.2
    SRuns 32 x (bPassPrefixR3Body emit) u (BuilderOut emit hdr g)
      (5 * GateStep B) peak (u.set 1 s3.1.length) (BuilderOut emit hdr s3.1) := by
  have hcp22 := sCopy32_b (dst := 22) (src := 1) (tmp := 29)
    (x := x) (u := u) (out := BuilderOut emit hdr g) (peak := peak)
    hc.1 rfl (hc.getD_zero_b rfl rfl) (by rw [h1]; omega)
  rw [h1] at hcp22
  set ua := u.set 22 g.length
  have hua_c27 : CleanFrom 27 ua := ((hc.mono_b (k₂ := 23) rfl).set_lt_b rfl _).mono_b rfl
  have hua_sum : ua.sum ≤ u.sum + B := by have := sum_set_le_add u 22 g.length; dsimp only [ua]; omega
  have hua_1 : ua.getD 1 0 = g.length := by rw [getD_set_ne_b rfl]; exact h1
  have hua_2 : ua.getD 2 0 = W := by rw [getD_set_ne_b rfl]; exact h2
  have hua_20 : ua.getD 20 0 = i := by rw [getD_set_ne_b rfl]; exact h20
  have hua_22 : ua.getD 22 0 = g.length := getD_set_same32 hc.1 rfl _
  have hn1 := bEmitNot_runs emit (B := B) (.reg2Add 2 20 2)
    (safe_reg2Add_b rfl) (x := x) (hdr := hdr) (gs := g)
    (u := ua) (peak := peak) hua_c27 hua_1
    (by dsimp [WireExpr.eval]; rw [hua_2, hua_20]; omega) (by omega)
  dsimp only [WireExpr.eval] at hn1
  rw [hua_2, hua_20, ← hw0] at hn1
  set s1 := sEmitNot g w0
  have hs1_len : s1.1.length = g.length + 1 := (sEmitNot_len g w0).1
  have hs1_2 : s1.2 = g.length := (sEmitNot_len g w0).2
  set ub := ua.set 1 s1.1.length
  have hub_c27 : CleanFrom 27 ub := hua_c27.set_lt_b rfl _
  have hub_sum : ub.sum ≤ u.sum + 2 * B := by have := sum_set_le_add ua 1 s1.1.length; dsimp only [ub]; omega
  have hub_1 : ub.getD 1 0 = s1.1.length := getD_set_same32 hua_c27.1 rfl _
  have hub_2 : ub.getD 2 0 = W := by rw [getD_set_ne_b rfl]; exact hua_2
  have hub_20 : ub.getD 20 0 = i := by rw [getD_set_ne_b rfl]; exact hua_20
  have hub_22 : ub.getD 22 0 = s1.2 := by rw [getD_set_ne_b rfl, hua_22, hs1_2]
  have ha2 := bEmitAnd_runs emit (B := B) (.reg2Add 2 20 3) (.regAdd 22 0)
    (safe_reg2Add_b rfl) (safe_regAdd_b rfl)
    (x := x) (hdr := hdr) (gs := s1.1) (u := ub) (peak := peak) hub_c27 hub_1
    (by dsimp [WireExpr.eval]; rw [hub_2, hub_20]; omega)
    (by dsimp [WireExpr.eval]; rw [hub_22, hs1_2]; omega) (by omega)
  dsimp only [WireExpr.eval] at ha2
  rw [hub_2, hub_20, hub_22, Nat.add_zero, ← hw1] at ha2
  set s2 := sEmitAnd s1.1 w1 s1.2
  have hs2_len : s2.1.length = s1.1.length + 1 := (sEmitAnd_len s1.1 w1 s1.2).1
  have hs2_2_eq : s2.2 = s1.1.length := (sEmitAnd_len s1.1 w1 s1.2).2
  set uc := ub.set 1 s2.1.length
  have huc_c27 : CleanFrom 27 uc := hub_c27.set_lt_b rfl _
  have huc_sum : uc.sum ≤ u.sum + 3 * B := by have := sum_set_le_add ub 1 s2.1.length; dsimp only [uc]; omega
  have huc_1 : uc.getD 1 0 = s2.1.length := getD_set_same32 hub_c27.1 rfl _
  have huc_22 : uc.getD 22 0 = g.length := by
    dsimp [uc, ub]; rw [getD_set_ne_b rfl, getD_set_ne_b rfl]; exact hua_22
  have hs2_2 : g.length + 1 = s2.2 := by rw [hs2_2_eq, hs1_len]
  have hn3 := bEmitNot_runs emit (B := B) (.regAdd 22 1) (safe_regAdd_b rfl)
    (x := x) (hdr := hdr) (gs := s2.1) (u := uc) (peak := peak) huc_c27 huc_1
    (by dsimp [WireExpr.eval]; rw [huc_22]; omega) (by omega)
  dsimp only [WireExpr.eval] at hn3
  rw [huc_22, hs2_2] at hn3
  set s3 := sEmitNot s2.1 s2.2
  have hclr22 := sClear32_b (j := 22) (x := x)
    (u := uc.set 1 s3.1.length) (out := BuilderOut emit hdr s3.1)
    (peak := peak) hn3.len_out rfl hn3.sum_out
  have hfin22 : (uc.set 1 s3.1.length).set 22 0 = u.set 1 s3.1.length := by
    dsimp only [uc, ub, ua]; rw [List.set_set, List.set_set]
    exact cf_set1_b hc _ _ rfl
  rw [hfin22] at hclr22
  exact (sSeq_runs hcp22 (sSeq_runs hn1 (sSeq_runs ha2 (sSeq_runs hn3 hclr22)))).mono_s
    (by rw [gateStep_eq]; omega)

attribute [irreducible] bPassPrefixR3Body

private def bPassPrefix34 (emit : Bool) : OBlock 1 :=
  let bStep4 :=
    (bEmitAnd emit (.regAdd 11 0) (.regAdd 22 0)).seq
      (((sCopy 32 11 1 29).seq (sDecOne 32 11)).seq
        (sIncConst 32 22 3))
  ((sCopy 32 21 2 29).seq (sDecOne 32 21)).seq
    ((bForRangeClean 20 21 (bPassPrefixR3Body emit)).seq
      ((((sCopy 32 22 6 29).seq (sIncConst 32 22 4)).seq (sSetConst 32 11 1)).seq
        ((bForRangeClean 20 21 bStep4).seq
          ((clearSlot 35 21).seq (clearSlot 35 22)))))

private theorem sum_set5_add1_le {u : List Nat} (j1 j2 j3 j4 j5 : Nat)
    {v1 v2 v3 v4 v5 B peak : Nat}
    (h1 : v1 ≤ B) (h2 : v2 ≤ B) (h3 : v3 ≤ B) (h4 : v4 ≤ B) (h5 : v5 ≤ B)
    (hp : u.sum + 5 * B + 1 ≤ peak) :
    (((((u.set j1 v1).set j2 v2).set j3 v3).set j4 v4).set j5 v5).sum + 1 ≤ peak := by
  have hs := sum_set_le_of j5 (sum_set_le_of j4 (sum_set3_le_of j1 j2 j3 (le_refl u.sum) h1 h2 h3) h4) h5
  omega

private theorem pass34_state_comm (u : List Nat) (a1 b1 c d1 e a2 b2 d2 : Nat) :
    (((((((u.set 1 a1).set 11 b1).set 21 c).set 22 d1).set 20 e).set 1 a2).set 11 b2).set 22 d2 =
      ((((u.set 1 a2).set 11 b2).set 21 c).set 22 d2).set 20 e := by
  rw [list_set_comm_ne_b _ (i := 11) (j := 22) rfl, list_set_comm_ne_b _ (i := 1) (j := 22) rfl,
    list_set_comm_ne_b _ (i := 20) (j := 22) rfl, List.set_set,
    list_set_comm_ne_b _ (i := 1) (j := 11) rfl, list_set_comm_ne_b _ (i := 20) (j := 11) rfl,
    list_set_comm_ne_b _ (i := 22) (j := 11) rfl, list_set_comm_ne_b _ (i := 21) (j := 11) rfl, List.set_set,
    list_set_comm_ne_b _ (i := 20) (j := 1) rfl, list_set_comm_ne_b _ (i := 22) (j := 1) rfl,
    list_set_comm_ne_b _ (i := 21) (j := 1) rfl, list_set_comm_ne_b _ (i := 11) (j := 1) rfl, List.set_set]

private structure Pass34Bounds (W B : Nat) : Prop where
  W1_B : W - 1 ≤ B
  r3_len_B : 2 + 2 * W + 3 * (W - 1) ≤ B
  r4_2_B : 2 + 2 * W + 3 * (W - 1) + (W - 1) - 1 ≤ B
  r3_g_B : ∀ {i}, i < W - 1 → 2 + 2 * W + 3 * i ≤ B
  r3_g3_B : ∀ {i}, i < W - 1 → (2 + 2 * W + 3 * i) + 3 ≤ B
  r3_w_B : ∀ {i}, i < W - 1 → W + i + 3 ≤ B
  r4_k_B : ∀ {k}, k < W - 1 → 2 + 2 * W + 3 * (W - 1) + k ≤ B
  r4_k1_B : ∀ {k}, k < W - 1 → 2 + 2 * W + 3 * (W - 1) + (k + 1) ≤ B
  r4_all2_B : ∀ {k}, k < W - 1 → 2 + 2 * W + 3 * (W - 1) + k - 1 ≤ B
  r4_f3_B : ∀ {k}, k < W - 1 → 2 * W + 4 + 3 * k ≤ B
  r4_f31_B : ∀ {k}, k < W - 1 → 2 * W + 4 + 3 * (k + 1) ≤ B

private theorem mk_pass34Bounds {W B : Nat} (hbnd1 : 2 + 6 * W ≤ B) : Pass34Bounds W B := by
  have h4s : 4 * (W - 1) ≤ 4 * W := Nat.mul_le_mul_left 4 (Nat.sub_le W 1)
  have h3s : 3 * (W - 1) ≤ 3 * W := Nat.mul_le_mul_left 3 (Nat.sub_le W 1)
  refine ⟨?_, ?_, ?_, fun hi => ?_, fun hi => ?_, fun hi => ?_,
    fun hk => ?_, fun hk => ?_, fun hk => ?_, fun hk => ?_, fun hk => ?_⟩ <;> omega

private theorem pass34_r3_step (emit : Bool) {B : Nat} {x hdr : Word} {W T : Nat}
    {gs2 : List sGateT} {r2w : List Nat} {u : List Nat} {peak : Nat}
    (Bnd : Pass34Bounds W B) (hbnd1 : 2 + 6 * W ≤ B) (hsum : u.sum + 10 * B + 24 ≤ peak)
    (hc : CleanFrom 11 u) (hp : RepParams x W T u)
    (hgs2_len : gs2.length = 2 + 2 * W)
    (hr2w : r2w = (List.range W).map (fun i => 2 + W + i))
    (step3 : List sGateT → Nat → List sGateT × Nat)
    (hstep3_eq : ∀ g i, step3 g i =
      let s1 := sEmitNot g (r2w.getD i 0)
      let s2 := sEmitAnd s1.1 (r2w.getD (i + 1) 0) s1.2
      sEmitNot s2.1 s2.2)
    (hstep3_spec : ∀ g i, (step3 g i).1.length = g.length + 3 ∧ (step3 g i).2 = g.length + 2)
    (hug2w_sum : (u.set 21 (W - 1)).sum ≤ u.sum + W) :
    let ug2w := u.set 21 (W - 1)
    ∀ i < W - 1,
      SRuns 32 x (bPassPrefixR3Body emit) ((ug2w.set 1 (sEmitList gs2 (List.range i) step3).1.length).set 20 i)
          (BuilderOut emit hdr (sEmitList gs2 (List.range i) step3).1)
          (5 * GateStep B) peak
          ((ug2w.set 1 (step3 (sEmitList gs2 (List.range i) step3).1 i).1.length).set 20 i)
          (BuilderOut emit hdr (step3 (sEmitList gs2 (List.range i) step3).1 i).1) ∧
        ((ug2w.set 1 (step3 (sEmitList gs2 (List.range i) step3).1 i).1.length).set 20 i).sum + 1 ≤ peak := by
  dsimp only; intro i hi
  set ug2w := u.set 21 (W - 1)
  have hiW : i < W := by omega
  have hi1W : i + 1 < W := by omega
  set g := (sEmitList gs2 (List.range i) step3).1
  have hg_len : g.length = 2 + 2 * W + 3 * i :=
    (sEmitList_range_fixed_spec gs2 i 3 2 step3 (fun g' j _ => hstep3_spec g' j)).1.trans
      (congrArg (· + 3 * i) hgs2_len)
  have hg_le_B : g.length ≤ B := hg_len ▸ Bnd.r3_g_B hi
  have hug2w_c22 : CleanFrom 22 ug2w := (hc.mono_b rfl).set_lt_b rfl (W - 1)
  set ui := (ug2w.set 1 g.length).set 20 i
  have hui_sum : ui.sum ≤ u.sum + 2 * B := by
    have hs1 := sum_set2_le_of 1 20 hug2w_sum hg_le_B (le_of_lt hiW)
    dsimp only [ui, ug2w]; exact Nat.le_trans hs1 (by omega)
  have hr2_i : r2w.getD i 0 = W + i + 2 := by rw [hr2w, getD_map_range _ hiW]; omega
  have hr2_i1 : r2w.getD (i + 1) 0 = W + i + 3 := by rw [hr2w, getD_map_range _ hi1W]; omega
  have hb3 := bPassPrefixR3Body_runs emit (B := B) (W := W) (i := i)
    (w0 := r2w.getD i 0) (w1 := r2w.getD (i + 1) 0) (x := x) (hdr := hdr) (g := g)
    (u := ui) (peak := peak) ((hug2w_c22.set_lt_b rfl _).set_lt_b rfl i)
    ((getD_set_ne_b rfl _).trans (getD_set_same32 hug2w_c22.1 rfl _))
    ((getD_set3_ne_b rfl rfl rfl ..).trans hp.r2)
    (getD_set_same32 ((List.length_set ..).trans hug2w_c22.1) rfl i)
    hr2_i hr2_i1
    (hg_len ▸ Bnd.r3_g3_B hi) (Bnd.r3_w_B hi)
    (Nat.add_le_add_right (Nat.add_le_add_right hui_sum _) _ |>.trans
      (peak_mk (nat_le_of_ble rfl) (nat_le_of_ble rfl) hsum))
  dsimp only at hb3
  rw [← hstep3_eq g i, list_set_1_comm (nat_ne_of_beq rfl)] at hb3
  have hnext_B : (step3 g i).1.length ≤ B := (hstep3_spec g i).1 ▸ hg_len ▸ Bnd.r3_g3_B hi
  have hs2 := sum_set2_le_of 1 20 hug2w_sum hnext_B (le_of_lt hiW)
  exact ⟨hb3, by dsimp only [ug2w]; exact Nat.le_trans (Nat.succ_le_succ hs2) (by omega)⟩

private theorem pass34_r4_step (emit : Bool) {B : Nat} {x hdr : Word} {W : Nat}
    {r3_1 : List sGateT} {u : List Nat} {peak : Nat}
    (Bnd : Pass34Bounds W B) (hbnd1 : 2 + 6 * W ≤ B) (hsum : u.sum + 10 * B + 24 ≤ peak)
    (hc : CleanFrom 11 u)
    (hr3_len : r3_1.length = 2 + 2 * W + 3 * (W - 1)) :
    let f3 := fun (k : Nat) => 2 * W + 4 + 3 * k
    let allAt : Nat → List sGateT × Nat := fun k => sEmitAll r3_1 ((List.range k).map f3)
    let u4At : Nat → List Nat := fun k =>
      (((u.set 1 (allAt k).1.length).set 11 (allAt k).2).set 21 (W - 1)).set 22 (f3 k)
    let out4At : Nat → Word := fun k => BuilderOut emit hdr (allAt k).1
    let bStep4 :=
      (bEmitAnd emit (.regAdd 11 0) (.regAdd 22 0)).seq
        (((sCopy 32 11 1 29).seq (sDecOne 32 11)).seq (sIncConst 32 22 3))
    ∀ k < W - 1,
      SRuns 32 x bStep4 ((u4At k).set 20 k) (out4At k) (3 * GateStep B) peak
          ((u4At (k + 1)).set 20 k) (out4At (k + 1)) ∧
        ((u4At (k + 1)).set 20 k).sum + 1 ≤ peak := by
  intro f3 allAt u4At out4At bStep4 k hk
  have hall_succ : allAt (k + 1) = sEmitAnd (allAt k).1 (allAt k).2 (f3 k) := by
    dsimp [allAt]; rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, sEmitAll_snoc]
  have hall_len : ∀ j, (allAt j).1.length = r3_1.length + j ∧
      (allAt j).2 = (if j = 0 then 1 else r3_1.length + j - 1) := by
    intro j; simpa using sEmitAll_len r3_1 ((List.range j).map f3)
  set uk := (u4At k).set 20 k
  have huk_c27 : CleanFrom 27 uk :=
    (((((hc.set_lt_b rfl _).mono_b rfl).set_lt_b rfl _).set_lt_b rfl _).set_lt_b rfl _).set_lt_b rfl _
  have hlen_k_B : (allAt k).1.length ≤ B := (hall_len k).1 ▸ hr3_len ▸ Bnd.r4_k_B hk
  have hak2 : (allAt k).2 ≤ B := by
    rw [(hall_len k).2]; split_ifs
    · omega
    · exact hr3_len ▸ Bnd.r4_all2_B hk
  have hf3_k_B : f3 k ≤ B := Bnd.r4_f3_B hk
  have hk_le_B : k ≤ B := le_trans (Nat.le_of_lt hk) Bnd.W1_B
  have huk_sum : uk.sum ≤ u.sum + 5 * B :=
    Nat.le_of_succ_le_succ (sum_set5_add1_le 1 11 21 22 20 hlen_k_B hak2 Bnd.W1_B hf3_k_B hk_le_B (le_refl _))
  have huk_1 : uk.getD 1 0 = (allAt k).1.length :=
    (getD_set4_ne_b rfl rfl rfl rfl ..).trans (getD_set_same32 hc.1 rfl _)
  have huk_11 : uk.getD 11 0 = (allAt k).2 :=
    (getD_set3_ne_b rfl rfl rfl ..).trans (getD_set_same32 ((List.length_set ..).trans hc.1) rfl _)
  have huk_22 : uk.getD 22 0 = f3 k :=
    (getD_set_ne_b rfl _).trans (getD_set_same32 ((List.length_set ..).trans
      ((List.length_set ..).trans ((List.length_set ..).trans hc.1))) rfl _)
  have hand := bEmitAnd_runs emit (B := B) (.regAdd 11 0) (.regAdd 22 0)
    ⟨nat_lt_of_ble rfl, nat_ne_of_beq rfl⟩ ⟨nat_lt_of_ble rfl, nat_ne_of_beq rfl⟩ (x := x) (hdr := hdr)
    (gs := (allAt k).1) (u := uk) (peak := peak) huk_c27 huk_1
    (Nat.le_of_eq (Nat.add_zero _ |>.trans huk_11) |>.trans hak2)
    (Nat.le_of_eq (Nat.add_zero _ |>.trans huk_22) |>.trans hf3_k_B)
    (Nat.add_le_add_right (Nat.add_le_add_right huk_sum _) _ |>.trans
      (peak_mk (nat_le_of_ble rfl) (nat_le_of_ble rfl) hsum))
  dsimp only [WireExpr.eval] at hand
  rw [huk_11, huk_22, Nat.add_zero, Nat.add_zero, ← hall_succ] at hand
  set uk1 := uk.set 1 (allAt (k + 1)).1.length
  have hlen_k1_B : (allAt (k + 1)).1.length ≤ B := (hall_len (k + 1)).1 ▸ hr3_len ▸ Bnd.r4_k1_B hk
  have huk1_sum : uk1.sum ≤ u.sum + 6 * B := sum_kB_le (nat_le_of_ble rfl) (sum_set_le_of 1 huk_sum hlen_k1_B)
  have huk1_1 : uk1.getD 1 0 = (allAt (k + 1)).1.length := getD_set_same32 huk_c27.1 rfl _
  have hcp11 := sCopy32_b (dst := 11) (src := 1) (tmp := 29)
    (x := x) (u := uk1) (out := out4At (k + 1)) (peak := peak)
    ((List.length_set ..).trans huk_c27.1) rfl
    ((getD_set_ne_b rfl _).trans (huk_c27.getD_zero_b rfl rfl))
    (Nat.add_le_add huk1_sum (Nat.mul_le_mul_left 2 (huk1_1.symm ▸ hlen_k1_B)) |>.trans
      (peak_mk0 (nat_le_of_ble rfl) hsum))
  rw [huk1_1] at hcp11
  have hs_cp11 := sum_set_le_add uk1 11 (allAt (k + 1)).1.length
  have hdec11 := sDecOne32_b (j := 11) (x := x)
    (u := uk1.set 11 (allAt (k + 1)).1.length) (out := out4At (k + 1))
    (peak := peak) hcp11.len_out rfl
    (hs_cp11.trans (Nat.add_le_add huk1_sum hlen_k1_B) |>.trans (peak_m1 (nat_le_of_ble rfl) hsum))
  rw [getD_set_same32 ((List.length_set ..).trans huk_c27.1) rfl, List.set_set] at hdec11
  have hak1_2 : (allAt (k + 1)).1.length - 1 = (allAt (k + 1)).2 := by
    rw [hall_succ, (sEmitAnd_len ..).1, (sEmitAnd_len ..).2]; exact Nat.add_sub_cancel _ 1
  rw [hak1_2] at hdec11
  have hak1_2_B : (allAt (k + 1)).2 ≤ B := hak1_2 ▸ le_trans (Nat.sub_le _ 1) hlen_k1_B
  have hs_dec11 := sum_set_le_add uk1 11 (allAt (k + 1)).2
  have hinc22 := sIncConst32_b 3 (dst := 22) (x := x)
    (u := uk1.set 11 (allAt (k + 1)).2) (out := out4At (k + 1))
    (peak := peak) hdec11.len_out rfl
    (Nat.add_le_add_right (hs_dec11.trans (Nat.add_le_add huk1_sum hak1_2_B)) 3 |>.trans
      (peak_m1_c (nat_le_of_ble rfl) (nat_le_of_ble rfl) hsum))
  have h22_uk1 : (uk1.set 11 (allAt (k + 1)).2).getD 22 0 = f3 k :=
    (getD_set2_ne_b rfl rfl ..).trans huk_22
  have hf3_succ : f3 k + 3 = f3 (k + 1) := by dsimp [f3]; omega
  rw [h22_uk1, hf3_succ, pass34_state_comm] at hinc22
  have hbody := (sSeq_runs hand (sSeq_runs (sSeq_runs hcp11 hdec11) hinc22)).mono_s
    (steps' := 3 * GateStep B) (by have _ := hlen_k1_B; have := gateStep_eq B; omega)
  exact ⟨hbody, sum_set5_add1_le 1 11 21 22 20 hlen_k1_B hak1_2_B Bnd.W1_B (Bnd.r4_f31_B hk) hk_le_B
    (by omega : u.sum + 5 * B + 1 ≤ peak)⟩

private theorem bPassPrefix34_runs (emit : Bool) {B : Nat} {x hdr : Word} {W T : Nat}
    {gs2 : List sGateT} {r2w : List Nat} {u : List Nat} {peak : Nat}
    (hc : CleanFrom 11 u) (hp : RepParams x W T u)
    (hg2 : u.getD 1 0 = gs2.length)
    (hgs2_len : gs2.length = 2 + 2 * W)
    (hr2w : r2w = (List.range W).map (fun i => 2 + W + i))
    (hbnd1 : 2 + 6 * W ≤ B) (hsum : u.sum + 10 * B + 24 ≤ peak) :
    let r3 := sEmitList gs2 (List.range (W - 1)) fun g i =>
      let s1 := sEmitNot g (r2w.getD i 0)
      let s2 := sEmitAnd s1.1 (r2w.getD (i + 1) 0) s1.2
      sEmitNot s2.1 s2.2
    let r4 := sEmitAll r3.1 r3.2
    SRuns 32 x (bPassPrefix34 emit) u (BuilderOut emit hdr gs2)
      ((10 * W + 6) * GateStep B) peak ((u.set 1 r4.1.length).set 11 r4.2) (BuilderOut emit hdr r4.1) ∧
    r4.1.length ≤ 2 + 6 * W ∧
    r4.2 ≤ B := by
  have Bnd := mk_pass34Bounds hbnd1
  let step3 := fun (g : List sGateT) (i : Nat) =>
    let s1 := sEmitNot g (r2w.getD i 0)
    let s2 := sEmitAnd s1.1 (r2w.getD (i + 1) 0) s1.2
    sEmitNot s2.1 s2.2
  obtain ⟨r3, hr3_def⟩ : ∃ r3, r3 = sEmitList gs2 (List.range (W - 1)) step3 := ⟨_, rfl⟩
  obtain ⟨r4, hr4_def⟩ : ∃ r4, r4 = sEmitAll r3.1 r3.2 := ⟨_, rfl⟩
  have hstep3_spec : ∀ g i, (step3 g i).1.length = g.length + 3 ∧ (step3 g i).2 = g.length + 2 := by
    intro g i; dsimp only [step3]
    have a1 := sEmitNot_len g (r2w.getD i 0)
    have a2 := sEmitAnd_len (sEmitNot g (r2w.getD i 0)).1 (r2w.getD (i + 1) 0) (sEmitNot g (r2w.getD i 0)).2
    have a3 := sEmitNot_len (sEmitAnd (sEmitNot g (r2w.getD i 0)).1 (r2w.getD (i + 1) 0) (sEmitNot g (r2w.getD i 0)).2).1
      (sEmitAnd (sEmitNot g (r2w.getD i 0)).1 (r2w.getD (i + 1) 0) (sEmitNot g (r2w.getD i 0)).2).2
    omega
  have hr3_spec := sEmitList_range_fixed_spec gs2 (W - 1) 3 2 step3 (fun g i _ => hstep3_spec g i)
  have hr3_len : r3.1.length = 2 + 2 * W + 3 * (W - 1) := by
    have h1 := hr3_spec.1; rw [hgs2_len, ← hr3_def] at h1; omega
  have hr3_2 : r3.2 = (List.range (W - 1)).map (fun i => 2 * W + 4 + 3 * i) := by
    rw [hr3_def, hr3_spec.2, hgs2_len]; exact List.map_congr_left fun i _ => by omega
  have hr4_spec := sEmitAll_len r3.1 r3.2
  have hr3_2_len : r3.2.length = W - 1 := hr3_2 ▸ List.length_map .. |>.trans (List.length_range ..)
  have hr4_len : r4.1.length = 2 + 2 * W + 4 * (W - 1) := by
    have h1 := hr4_spec.1; rw [hr3_len, hr3_2_len, ← hr4_def] at h1; omega
  have hr4_2_le : r4.2 ≤ B := by
    have h2 := hr4_spec.2; rw [hr3_len, hr3_2_len, ← hr4_def] at h2; rw [h2]
    split_ifs
    · omega
    · exact Bnd.r4_2_B
  have hr3_len_B : r3.1.length ≤ B := hr3_len ▸ Bnd.r3_len_B
  have hgs := gateStep_ge_200 B
  have hgs_eq := gateStep_eq B
  -- 1. Setup reg 21 := W - 1
  have hcp21 := sCopy32_b (dst := 21) (src := 2) (tmp := 29)
    (x := x) (u := u) (out := BuilderOut emit hdr gs2) (peak := peak)
    hc.1 rfl (hc.getD_zero_b rfl rfl) (by rw [hp.r2]; omega)
  rw [hp.r2] at hcp21
  have hs_cp21 := sum_set_le_add u 21 W
  have hdec21 := sDecOne32_b (j := 21) (x := x) (u := u.set 21 W)
    (out := BuilderOut emit hdr gs2) (peak := peak) hcp21.len_out rfl (by omega)
  rw [getD_set_same32 hc.1 rfl, List.set_set] at hdec21
  have hset21 := (sSeq_runs hcp21 hdec21).mono_s (steps' := GateStep B) (by omega)
  set ug2w := u.set 21 (W - 1)
  have hug2w_len : ug2w.length = 32 := (List.length_set ..).trans hc.1
  have hug2w_21 : ug2w.getD 21 0 = W - 1 := getD_set_same32 hc.1 rfl (W - 1)
  have hug2w_sum : ug2w.sum ≤ u.sum + W := sum_set_le_of 21 (le_refl _) (Nat.sub_le W 1)
  -- 2. r3 loop
  have hR3 := bForRangeEmitList_runs (idx := 20) (bound := 21)
    (bPassPrefixR3Body emit) step3
    (emit := emit) (x := x) (hdr := hdr) (gs := gs2) (u := ug2w)
    (c_step := 5 * GateStep B) (peak := peak)
    (nat_lt_of_ble rfl) (nat_lt_of_ble rfl) (nat_ne_of_beq rfl) (nat_ne_of_beq rfl) (nat_ne_of_beq rfl)
    hug2w_len ((getD_set_ne_b rfl _).trans hg2) ((getD_set_ne_b rfl _).trans (hc.getD_zero_b rfl rfl))
    (by omega)
    (hug2w_21 ▸ pass34_r3_step emit Bnd hbnd1 hsum hc hp hgs2_len hr2w step3 (fun _ _ => rfl) hstep3_spec hug2w_sum)
  dsimp only at hR3
  rw [hug2w_21, ← hr3_def, show ug2w.set 1 r3.1.length = (u.set 1 r3.1.length).set 21 (W - 1) from
    list_set_comm_ne_b u (i := 21) (j := 1) rfl (W - 1) r3.1.length] at hR3
  have hR3' := hR3.mono_s (mul_gs_add2_mono (k := 5) (Nat.sub_le W 1))
  -- 3. Setup reg 22 := 2 * W + 4, reg 11 := 1, and r4 loop
  set ug3 := (u.set 1 r3.1.length).set 21 (W - 1)
  have hug3_c22 : CleanFrom 22 ug3 := ((hc.set_lt_b rfl _).mono_b rfl).set_lt_b rfl (W - 1)
  have hug3_6 : ug3.getD 6 0 = 2 * W := (getD_set2_ne_b rfl rfl ..).trans hp.r6
  have hug3_sum : ug3.sum ≤ u.sum + 2 * B := sum_0_2B_le (sum_set2_le_of 1 21 (le_refl _) hr3_len_B Bnd.W1_B)
  have hcp22_0 := sCopy32_b (dst := 22) (src := 6) (tmp := 29)
    (x := x) (u := ug3) (out := BuilderOut emit hdr r3.1) (peak := peak)
    hug3_c22.1 rfl (hug3_c22.getD_zero_b rfl rfl) (by rw [hug3_6]; omega)
  rw [hug3_6] at hcp22_0
  have hs_cp22 := sum_set_le_add ug3 22 (2 * W)
  have hinc22_0 := sIncConst32_b 4 (dst := 22) (x := x) (u := ug3.set 22 (2 * W))
    (out := BuilderOut emit hdr r3.1) (peak := peak) hcp22_0.len_out rfl (by omega)
  rw [getD_set_same32 hug3_c22.1 rfl, List.set_set] at hinc22_0
  have hs_inc22 := sum_set_le_add ug3 22 (2 * W + 4)
  have hset11_0 := sSetConst32_b 1 (dst := 11) (x := x)
    (u := ug3.set 22 (2 * W + 4)) (out := BuilderOut emit hdr r3.1)
    (peak := peak) hinc22_0.len_out rfl (by omega)
  have hsetup4 := (sSeq_runs (sSeq_runs hcp22_0 hinc22_0) hset11_0).mono_s (steps' := GateStep B) (by omega)
  let f3 := fun (k : Nat) => 2 * W + 4 + 3 * k
  let allAt : Nat → List sGateT × Nat := fun k => sEmitAll r3.1 ((List.range k).map f3)
  have hall0 : allAt 0 = (r3.1, 1) := by simp [allAt, sEmitAll_nil]
  let u4At : Nat → List Nat := fun k =>
    (((u.set 1 (allAt k).1.length).set 11 (allAt k).2).set 21 (W - 1)).set 22 (f3 k)
  let out4At : Nat → Word := fun k => BuilderOut emit hdr (allAt k).1
  have hu4_init : (ug3.set 22 (2 * W + 4)).set 11 1 = u4At 0 := by
    dsimp only [u4At, ug3, f3]; rw [hall0]; dsimp only
    rw [Nat.mul_zero, Nat.add_zero, list_set_comm_ne_b _ (i := 22) (j := 11) rfl,
      list_set_comm_ne_b _ (i := 21) (j := 11) rfl]
  rw [hu4_init] at hsetup4
  have hu4_21 : (u4At 0).getD 21 0 = W - 1 :=
    (getD_set_ne_b rfl _).trans (getD_set_same32 ((List.length_set ..).trans ((List.length_set ..).trans hc.1)) rfl _)
  have hinv4 : ∀ k ≤ (u4At 0).getD 21 0,
      (u4At k).length = 32 ∧ (u4At k).getD 20 0 = 0 ∧ (u4At k).getD 21 0 = (u4At 0).getD 21 0 :=
    fun k _ =>
      ⟨((List.length_set ..).trans ((List.length_set ..).trans ((List.length_set ..).trans ((List.length_set ..).trans hc.1)))),
       (getD_set4_ne_b rfl rfl rfl rfl ..).trans (hc.getD_zero_b rfl rfl),
       (getD_set_ne_b rfl _).trans ((getD_set_same32 ((List.length_set ..).trans ((List.length_set ..).trans hc.1)) rfl _).trans hu4_21.symm)⟩
  let bStep4 :=
    (bEmitAnd emit (.regAdd 11 0) (.regAdd 22 0)).seq
      (((sCopy 32 11 1 29).seq (sDecOne 32 11)).seq (sIncConst 32 22 3))
  have hR4 := bForRangeClean_runs (idx := 20) (bound := 21) (x := x) (Bbody := bStep4)
    (c_step := 3 * GateStep B) (peak := peak)
    (nat_lt_of_ble rfl) (nat_lt_of_ble rfl) (nat_ne_of_beq rfl) u4At out4At rfl hinv4 hsetup4.sum_out
    (hu4_21 ▸ pass34_r4_step emit Bnd hbnd1 hsum hc hr3_len)
  dsimp only [out4At] at hR4
  rw [hall0, hu4_21] at hR4
  have hall_eq_r4 : allAt (W - 1) = r4 := by dsimp [allAt, f3]; rw [← hr3_2, hr4_def]
  have hu4_end_eq : u4At (W - 1) = (((u.set 1 r4.1.length).set 11 r4.2).set 21 (W - 1)).set 22 (f3 (W - 1)) := by
    dsimp [u4At]; rw [hall_eq_r4]
  rw [hall_eq_r4, hu4_end_eq] at hR4
  have hR4' := hR4.mono_s (mul_gs_add2_mono (k := 3) (Nat.sub_le W 1))
  have hclr := (sClear2_32_b (j1 := 21) (j2 := 22) (x := x) (out := BuilderOut emit hdr r4.1)
    hR4'.len_out rfl rfl hR4'.sum_out).mono_s (steps' := GateStep B + GateStep B) (by unfold GateStep; omega)
  have hfin_pre : (((((u.set 1 r4.1.length).set 11 r4.2).set 21 (W - 1)).set 22 (f3 (W - 1))).set 21 0).set 22 0 =
      (u.set 1 r4.1.length).set 11 r4.2 := by
    have h21 : ((u.set 1 r4.1.length).set 11 r4.2).getD 21 0 = 0 :=
      (getD_set2_ne_b rfl rfl ..).trans (hc.getD_zero_b rfl rfl)
    have h22 : ((u.set 1 r4.1.length).set 11 r4.2).getD 22 0 = 0 :=
      (getD_set2_ne_b rfl rfl ..).trans (hc.getD_zero_b rfl rfl)
    rw [list_set_comm_ne_b _ (i := 22) (j := 21) rfl, List.set_set, List.set_set,
      set_eq_self_of_getD ((List.length_set ..).trans ((List.length_set ..).trans hc.1) ▸ nat_lt_of_ble rfl) h21,
      set_eq_self_of_getD ((List.length_set ..).trans ((List.length_set ..).trans hc.1) ▸ nat_lt_of_ble rfl) h22]
  rw [hfin_pre] at hclr
  have hall_runs := sSeq_runs hset21 (sSeq_runs hR3' (sSeq_runs hsetup4 (sSeq_runs hR4' hclr)))
  have hfin := hall_runs.mono_s (le_of_eq (pass34_final_cost W B))
  have hr4_len_6W : r4.1.length ≤ 2 + 6 * W := by omega
  rw [hr4_def, hr3_def] at hfin hr4_len_6W hr4_2_le
  dsimp only [step3] at hfin hr4_len_6W hr4_2_le
  exact ⟨hfin, hr4_len_6W, hr4_2_le⟩

attribute [irreducible] bPassPrefix34

private def bPassPrefix (emit : Bool) : OBlock 1 :=
  (bPassPrefix12 emit).seq (bPassPrefix34 emit)

private theorem bPassPrefix_runs (emit : Bool) {B Q : Nat} {x hdr : Word} {W T : Nat}
    {u : List Nat} {peak : Nat}
    (hc : CleanFrom 11 u) (hp : RepParams x W T u)
    (hbnd1 : 2 + 6 * W ≤ B)
    (hbnd2 : 2 * ((2 * x.length + 1) + W + T + 1) + 2 ≤ B)
    (hsum : u.sum + 12 * B + 32 ≤ peak) :
    let vc := 2 * W
    let r1 := sEmitList sBaseGates (List.range W) (sEmitInput vc)
    let r2 := sEmitList r1.1 (List.range W) fun g i => sEmitInput vc g (W + i)
    let r3 := sEmitList r2.1 (List.range (W - 1)) fun g i =>
      let s1 := sEmitNot g (r2.2.getD i 0)
      let s2 := sEmitAnd s1.1 (r2.2.getD (i + 1) 0) s1.2
      sEmitNot s2.1 s2.2
    let r4 := sEmitAll r3.1 r3.2
    ∃ u_pre,
      SRuns 32 x (bPassPrefix emit) u hdr ((14 * W + 10) * GateStep B) peak
        u_pre (BuilderOut emit hdr r4.1) ∧
      CleanFrom 19 u_pre ∧
      RepParams x W T u_pre ∧
      RepWst B Q x W T (sWst0 Q x W T) u_pre ∧
      RepWstBounded B u_pre ∧
      u_pre.getD 1 0 = r4.1.length ∧
      u_pre.getD 11 0 = r4.2 ∧
      u_pre.getD 12 0 = 0 ∧
      u_pre.getD 13 0 = 0 ∧
      u_pre.getD 18 0 = 0 ∧
      r4.1.length ≤ 2 + 6 * W ∧
      r4.2 ≤ B := by
  obtain ⟨h12, hr2_len, hr2_2⟩ := bPassPrefix12_runs emit (B := B) (hdr := hdr) (u := u) (peak := peak)
    hc hp (by omega) (by omega)
  set r1 := sEmitList sBaseGates (List.range W) (sEmitInput (2 * W))
  set r2 := sEmitList r1.1 (List.range W) fun g i => sEmitInput (2 * W) g (W + i)
  set u2 := u.set 1 r2.1.length
  have hu2_sum : u2.sum ≤ u.sum + B := by have := sum_set_le_add u 1 r2.1.length; dsimp only [u2]; omega
  obtain ⟨h34, hr4_len_le, hr4_2_le⟩ := bPassPrefix34_runs emit (B := B) (hdr := hdr)
    (gs2 := r2.1) (r2w := r2.2) (u := u2) (peak := peak)
    (hc.set_lt_b rfl _) (hp.set_ne_b rfl _)
    (getD_set_same32 hc.1 rfl _) hr2_len hr2_2 hbnd1 (by omega)
  dsimp only at h34
  set r3 := sEmitList r2.1 (List.range (W - 1)) fun g i =>
    let s1 := sEmitNot g (r2.2.getD i 0)
    let s2 := sEmitAnd s1.1 (r2.2.getD (i + 1) 0) s1.2
    sEmitNot s2.1 s2.2
  set r4 := sEmitAll r3.1 r3.2
  rw [show u2.set 1 r4.1.length = u.set 1 r4.1.length from List.set_set ..] at h34
  set u_pre := (u.set 1 r4.1.length).set 11 r4.2
  have hup_c12 : CleanFrom 12 u_pre := ((hc.set_lt_b rfl _).mono_b rfl).set_lt_b rfl _
  refine ⟨u_pre, (sSeq_runs h12 h34).mono_s ?_, hup_c12.mono_b rfl,
    (hp.set_ne_b rfl _).set_ne_b rfl _,
    ⟨by simp [sWst0], wellSizedTape_sWTape0 x W T, wellSizedTape_sQTape0 _, ⟨by omega, hbnd2⟩,
      Or.inl ⟨hup_c12.getD_zero_b rfl rfl, rfl⟩⟩,
    ⟨by rw [hup_c12.getD_zero_b rfl rfl]; omega,
     by rw [hup_c12.getD_zero_b rfl rfl]; omega,
     by rw [hup_c12.getD_zero_b rfl rfl]; omega,
     by rw [hup_c12.getD_zero_b rfl rfl]; omega⟩,
    by dsimp [u_pre]; rw [getD_set_ne_b rfl, getD_set_same32 hc.1 rfl],
    getD_set_same32 (by simp [hc.1]) rfl _,
    hup_c12.getD_zero_b rfl rfl,
    hup_c12.getD_zero_b rfl rfl,
    hup_c12.getD_zero_b rfl rfl,
    hr4_len_le, hr4_2_le⟩
  have : (4 * W + 3) * GateStep B + (10 * W + 6) * GateStep B = (14 * W + 9) * GateStep B := by ring
  rw [this]; exact Nat.mul_le_mul_right _ (by omega)

attribute [irreducible] bPassPrefix

private def bPassTableauBody (Q : Nat) (accTable : List Bool)
    (leadsTable : List (List Nat)) (opTable : List (List Bool)) (emit : Bool) : OBlock 1 :=
  (bTableauIterStep Q accTable leadsTable opTable emit).seq
    (sIfLt 32 18 10
      ((sCopy 32 13 1 29).seq (sSubReg 32 13 12 29))
      OBlock.nop)

private theorem bPassTableauBody_runs (Q : Nat) (accTable : List Bool)
    (leadsTable : List (List Nat)) (opTable : List (List Bool)) (emit : Bool)
    {B k w4 g4 : Nat} {x hdr : Word} {W T : Nat}
    {st : List sGateT × (sWireState × List Nat)} {uk : List Nat} {peak : Nat}
    (hc : CleanFrom 19 uk) (hp : RepParams x W T uk)
    (hw : RepWst B Q x W T st.2.1 uk) (hwb : RepWstBounded B uk)
    (h1 : uk.getD 1 0 = st.1.length) (h11 : uk.getD 11 0 = w4)
    (h12 : uk.getD 12 0 = g4)
    (h13 : uk.getD 13 0 = (if k = 0 then 0 else iterStepGates Q T ((2 * x.length + 1) + W + T + 1)))
    (hst_len : st.1.length = g4 + k * iterStepGates Q T ((2 * x.length + 1) + W + T + 1))
    (hk_lt : k < T) (hw4_le : w4 ≤ B)
    (hg_le : st.1.length + iterStepGates Q T ((2 * x.length + 1) + W + T + 1) ≤ B)
    (hpeak : 70 * B + 128 ≤ peak) :
    let M := (2 * x.length + 1) + W + T + 1
    let st' := sTableauIterStep Q accTable leadsTable opTable T st
    ∃ uk1,
      SRuns 32 x (bPassTableauBody Q accTable leadsTable opTable emit)
        (uk.set 18 k) (BuilderOut emit hdr st.1)
        ((iterCostUnits Q T M + 1) * GateStep B) peak
        (uk1.set 18 k) (BuilderOut emit hdr st'.1) ∧
      CleanFrom 19 uk1 ∧
      RepParams x W T uk1 ∧
      RepWst B Q x W T st'.2.1 uk1 ∧
      RepWstBounded B uk1 ∧
      uk1.getD 1 0 = st'.1.length ∧
      uk1.getD 11 0 = w4 ∧
      uk1.getD 12 0 = g4 ∧
      uk1.getD 13 0 = iterStepGates Q T M ∧
      uk1.getD 18 0 = 0 ∧
      st'.1.length = st.1.length + iterStepGates Q T M ∧
      st'.2.2 = st.2.2 ++ [st.1.length + (accGates Q - 1)] := by
  set M := (2 * x.length + 1) + W + T + 1
  set st' := sTableauIterStep Q accTable leadsTable opTable T st
  have hg_le_M : st.1.length + iterStepGates Q T M ≤ B := hg_le
  have hst_len_M : st.1.length = g4 + k * iterStepGates Q T M := hst_len
  have h13_M : uk.getD 13 0 = (if k = 0 then 0 else iterStepGates Q T M) := h13
  set uk_in := uk.set 18 k
  have hin_c19 : CleanFrom 19 uk_in := hc.set_lt_b rfl k
  have hin_p : RepParams x W T uk_in := hp.set_ne_b rfl k
  have hin_w : RepWst B Q x W T st.2.1 uk_in := hw.set_ne_b rfl k
  have hin_wb : RepWstBounded B uk_in := hwb.set_ne_b rfl k
  have hin_1 : uk_in.getD 1 0 = st.1.length := by rw [getD_set_ne_b rfl]; exact h1
  have hin_11 : uk_in.getD 11 0 = w4 := by rw [getD_set_ne_b rfl]; exact h11
  have hin_12 : uk_in.getD 12 0 = g4 := by rw [getD_set_ne_b rfl]; exact h12
  have hin_13 : uk_in.getD 13 0 = uk.getD 13 0 := getD_set_ne_b rfl k
  have hin_18 : uk_in.getD 18 0 = k := getD_set_same32 hc.1 rfl k
  have hM_le : 2 * M + 2 ≤ B := hw.bnd_basic.2
  have hM_def : (2 * x.length + 1) + W + T + 1 = M := rfl
  have hTM : T ≤ M := by dsimp only [M]; omega
  have h13_le : uk.getD 13 0 ≤ B := by rw [h13_M]; split_ifs <;> omega
  have hg4_le : g4 ≤ B := by omega
  have hin_sum : uk_in.sum ≤ 14 * B := by
    have hs := repParams_clean19_sum hin_c19 hin_p hin_wb
    rw [hin_1, hin_11, hin_12, hin_13, hin_18] at hs
    omega
  obtain ⟨u_mid, htab, hmid_c19, hmid_p, hmid_w, hmid_1, hmid_lo, hmid_18, hst'_len, hst'_acc⟩ :=
    bTableauIterStep_runs Q accTable leadsTable opTable emit (B := B) (hdr := hdr)
      (W := W) (T := T) (st := st) (u := uk_in) (peak := peak)
      hin_c19 hin_p hin_w hin_1 hg_le (by omega)
  change SRuns 32 x (bTableauIterStep Q accTable leadsTable opTable emit) uk_in
    (BuilderOut emit hdr st.1) (iterCostUnits Q T M * GateStep B) peak u_mid (BuilderOut emit hdr st'.1) at htab
  change RepWst B Q x W T st'.2.1 u_mid at hmid_w
  change u_mid.getD 1 0 = st'.1.length at hmid_1
  change st'.1.length = st.1.length + iterStepGates Q T M at hst'_len
  change st'.2.2 = st.2.2 ++ [st.1.length + (accGates Q - 1)] at hst'_acc
  have hmid_wb : RepWstBounded B u_mid :=
    sTableauIterStep_repWstBounded Q accTable leadsTable opTable hin_w hmid_w
  have hmid_11 : u_mid.getD 11 0 = w4 := by rw [hmid_lo 11 (nat_le_of_ble rfl) (nat_ne_of_beq rfl)]; exact hin_11
  have hmid_12 : u_mid.getD 12 0 = g4 := by rw [hmid_lo 12 (nat_le_of_ble rfl) (nat_ne_of_beq rfl)]; exact hin_12
  have hmid_13 : u_mid.getD 13 0 = uk.getD 13 0 := by rw [hmid_lo 13 (nat_le_of_ble rfl) (nat_ne_of_beq rfl)]; exact hin_13
  rw [hin_18] at hmid_18
  have hst'_le : st'.1.length ≤ B := by omega
  have hmid_sum : u_mid.sum ≤ 14 * B := by
    have hs := repParams_clean19_sum hmid_c19 hmid_p hmid_wb
    rw [hmid_1, hmid_11, hmid_12, hmid_13, hmid_18] at hs
    omega
  set u_end : List Nat := u_mid.set 13 (iterStepGates Q T M)
  have hif : SRuns 32 x
      (sIfLt 32 18 10 ((sCopy 32 13 1 29).seq (sSubReg 32 13 12 29)) OBlock.nop)
      u_mid (BuilderOut emit hdr st'.1) (GateStep B) peak
      u_end (BuilderOut emit hdr st'.1) := by
    by_cases hk0 : k = 0
    · have hlt10 : u_mid.getD 18 0 < u_mid.getD 10 0 := by rw [hmid_18, hk0, hmid_p.r10]; exact Nat.zero_lt_one
      have hcp := sCopy32_b (dst := 13) (src := 1) (tmp := 29)
        (x := x) (u := u_mid) (out := BuilderOut emit hdr st'.1) (peak := peak)
        hmid_c19.1 rfl (hmid_c19.getD_zero_b rfl rfl) (by rw [hmid_1]; omega)
      rw [hmid_1] at hcp
      have hs_cp := sum_set_le_add u_mid 13 st'.1.length
      have hsub := sSubReg32_b (dst := 13) (src := 12) (tmp := 29)
        (x := x) (u := u_mid.set 13 st'.1.length) (out := BuilderOut emit hdr st'.1) (peak := peak)
        hcp.len_out rfl
        (by rw [getD_set_ne_b rfl]; exact hmid_c19.getD_zero_b rfl rfl)
        (by rw [getD_set_ne_b rfl, hmid_12]; omega)
      rw [getD_set_same32 hmid_c19.1 rfl, getD_set_ne_b rfl, hmid_12, List.set_set] at hsub
      have hdiff : st'.1.length - g4 = iterStepGates Q T M := by
        rw [hst'_len, hst_len_M, hk0, Nat.zero_mul, Nat.add_zero]; omega
      rw [hdiff] at hsub
      exact (sIfLt32_true OBlock.nop hmid_c19.1 rfl (by omega) hlt10
        (sSeq_runs hcp hsub)).mono_s (by rw [gateStep_eq]; omega)
    · have hnlt10 : ¬(u_mid.getD 18 0 < u_mid.getD 10 0) := by rw [hmid_18, hmid_p.r10]; omega
      have h13_eq : u_mid.getD 13 0 = iterStepGates Q T M := by rw [hmid_13, h13_M]; simp [hk0]
      have hu_eq : u_end = u_mid := set_eq_self_of_getD (hmid_c19.1 ▸ nat_lt_of_ble rfl) h13_eq
      rw [hu_eq]
      exact (sIfLt32_false _ hmid_c19.1 rfl (by omega) hnlt10
        (sSkip_runs hmid_c19.1 (by omega))).mono_s (by rw [gateStep_eq]; omega)
  set uk1 := u_end.set 18 0
  have hend_18 : u_end.getD 18 0 = k := by dsimp [u_end]; rw [getD_set_ne_b rfl]; exact hmid_18
  have huk1_set18 : uk1.set 18 k = u_end := by
    dsimp [uk1]; rw [List.set_set]; exact set_eq_self_of_getD (by simp [u_end, hmid_c19.1]) hend_18
  rw [← huk1_set18] at hif
  have hbody := (sSeq_runs htab hif).mono_s
    (steps' := (iterCostUnits Q T M + 1) * GateStep B)
    (by rw [Nat.add_mul, Nat.one_mul])
  refine ⟨uk1, hbody,
    (hmid_c19.set_lt_b rfl _).set_lt_b rfl 0,
    (hmid_p.set_ne_b rfl _).set_ne_b rfl 0,
    (hmid_w.set_ne_b rfl _).set_ne_b rfl 0,
    (hmid_wb.set_ne_b rfl _).set_ne_b rfl 0,
    by dsimp [uk1, u_end]; rw [getD_set_ne_b rfl, getD_set_ne_b rfl]; exact hmid_1,
    by dsimp [uk1, u_end]; rw [getD_set_ne_b rfl, getD_set_ne_b rfl]; exact hmid_11,
    by dsimp [uk1, u_end]; rw [getD_set_ne_b rfl, getD_set_ne_b rfl]; exact hmid_12,
    by dsimp [uk1, u_end]; rw [getD_set_ne_b rfl, getD_set_same32 hmid_c19.1 rfl],
    getD_set_same32 (by simp [u_end, hmid_c19.1]) rfl 0,
    hst'_len, hst'_acc⟩

attribute [irreducible] bPassTableauBody

private def bPassTableau (Q : Nat) (accTable : List Bool)
    (leadsTable : List (List Nat)) (opTable : List (List Bool)) (emit : Bool) : OBlock 1 :=
  (sCopy 32 12 1 29).seq
    (bForRangeClean 18 4 (bPassTableauBody Q accTable leadsTable opTable emit))

private theorem bPassTableau_runs (Q : Nat) (accTable : List Bool)
    (leadsTable : List (List Nat)) (opTable : List (List Bool)) (emit : Bool)
    {B w4 : Nat} {x hdr : Word} {W T : Nat}
    {gs4 : List sGateT} {u : List Nat} {peak : Nat}
    (hc : CleanFrom 19 u) (hp : RepParams x W T u)
    (hw : RepWst B Q x W T (sWst0 Q x W T) u) (hwb : RepWstBounded B u)
    (h1 : u.getD 1 0 = gs4.length) (h11 : u.getD 11 0 = w4)
    (h12 : u.getD 12 0 = 0) (h13 : u.getD 13 0 = 0) (h18 : u.getD 18 0 = 0)
    (hw4_le : w4 ≤ B)
    (hg_le : gs4.length + T * iterStepGates Q T ((2 * x.length + 1) + W + T + 1) ≤ B)
    (hpeak : 70 * B + 128 ≤ peak) :
    let M := (2 * x.length + 1) + W + T + 1
    let r5 := ((sTableauIterStep Q accTable leadsTable opTable T)^[T]) (gs4, (sWst0 Q x W T, []))
    ∃ u_tab,
      SRuns 32 x (bPassTableau Q accTable leadsTable opTable emit) u (BuilderOut emit hdr gs4)
        ((T * (iterCostUnits Q T M + 2) + 2) * GateStep B) peak
        u_tab (BuilderOut emit hdr r5.1) ∧
      CleanFrom 19 u_tab ∧
      RepParams x W T u_tab ∧
      RepWst B Q x W T r5.2.1 u_tab ∧
      RepWstBounded B u_tab ∧
      u_tab.getD 1 0 = r5.1.length ∧
      u_tab.getD 11 0 = w4 ∧
      u_tab.getD 12 0 = gs4.length ∧
      u_tab.getD 13 0 = (if T = 0 then 0 else iterStepGates Q T M) ∧
      u_tab.getD 18 0 = 0 ∧
      r5.1.length = gs4.length + T * iterStepGates Q T M ∧
      r5.2.2 = (List.range T).map (fun t => gs4.length + t * iterStepGates Q T M + (accGates Q - 1)) := by
  set M := (2 * x.length + 1) + W + T + 1
  set stepF := sTableauIterStep Q accTable leadsTable opTable T
  let stAt : Nat → List sGateT × (sWireState × List Nat) :=
    fun k => (stepF^[k]) (gs4, (sWst0 Q x W T, []))
  have hst0 : stAt 0 = (gs4, (sWst0 Q x W T, [])) := rfl
  have hst_succ : ∀ k, stAt (k + 1) = stepF (stAt k) := fun k => Function.iterate_succ_apply' stepF k _
  have hgs_pos := gateStep_ge_200 B
  have hM_le : 2 * M + 2 ≤ B := hw.bnd_basic.2
  have hM_def : (2 * x.length + 1) + W + T + 1 = M := rfl
  have hg_le_M : gs4.length + T * iterStepGates Q T M ≤ B := hg_le
  have hTM : T ≤ M := by dsimp only [M]; omega
  have hgs4_le : gs4.length ≤ B := by omega
  have hu_sum : u.sum ≤ 14 * B := by
    have hs := repParams_clean19_sum hc hp hwb
    rw [h1, h11, h12, h13, h18] at hs; omega
  have hcp12 := (sCopy32_b (dst := 12) (src := 1) (tmp := 29)
    (x := x) (u := u) (out := BuilderOut emit hdr gs4) (peak := peak)
    hc.1 rfl (hc.getD_zero_b rfl rfl) (by rw [h1]; omega)).mono_s
    (show 4 + 3 * u.getD 1 0 ≤ GateStep B by rw [h1, gateStep_eq]; omega)
  set u0 := u.set 12 gs4.length
  rw [h1] at hcp12
  let Inv : Nat → List Nat → Prop := fun k uk =>
    CleanFrom 19 uk ∧ RepParams x W T uk ∧
    RepWst B Q x W T (stAt k).2.1 uk ∧ RepWstBounded B uk ∧
    uk.getD 1 0 = (stAt k).1.length ∧ uk.getD 11 0 = w4 ∧
    uk.getD 12 0 = gs4.length ∧
    uk.getD 13 0 = (if k = 0 then 0 else iterStepGates Q T M) ∧
    uk.getD 18 0 = 0 ∧
    (stAt k).1.length = gs4.length + k * iterStepGates Q T M ∧
    (stAt k).2.2 = (List.range k).map (fun t => gs4.length + t * iterStepGates Q T M + (accGates Q - 1))
  have hInv0 : Inv 0 u0 := ⟨hc.set_lt_b rfl _, hp.set_ne_b rfl _,
    hw.set_ne_b rfl _, hwb.set_ne_b rfl _,
    by dsimp [u0]; rw [getD_set_ne_b rfl]; exact h1,
    by dsimp [u0]; rw [getD_set_ne_b rfl]; exact h11,
    getD_set_same32 hc.1 rfl _,
    by dsimp [u0]; rw [getD_set_ne_b rfl]; exact h13,
    by dsimp [u0]; rw [getD_set_ne_b rfl]; exact h18,
    by simp [hst0], by simp [hst0]⟩
  have hu0_4 : u0.getD 4 0 = T := by dsimp [u0]; rw [getD_set_ne_b rfl]; exact hp.r4
  obtain ⟨u_tab, hfr, hInvT⟩ := bForRangeRel_runs
    (idx := 18) (bound := 4) (x := x) (Bbody := bPassTableauBody Q accTable leadsTable opTable emit)
    (u0 := u0) (c_step := (iterCostUnits Q T M + 1) * GateStep B) (peak := peak)
    (nat_lt_of_ble rfl) (nat_lt_of_ble rfl) (nat_ne_of_beq rfl) Inv (fun k => BuilderOut emit hdr (stAt k).1) hInv0
    (fun k hk uk hik => by
      rw [hu0_4] at hk
      obtain ⟨hk_c19, hk_p, _, hk_wb, hk_1, hk_11, hk_12, hk_13, hk_18, hk_len, _⟩ := hik
      have hmul_le : k * iterStepGates Q T M ≤ T * iterStepGates Q T M := Nat.mul_le_mul_right _ hk
      have h13_le : uk.getD 13 0 ≤ B := by
        rw [hk_13]; split_ifs with hk0
        · omega
        · have h1_le_T : 1 ≤ T := by omega
          have := Nat.mul_le_mul_right (iterStepGates Q T M) h1_le_T
          rw [Nat.one_mul] at this
          omega
      have hs := repParams_clean19_sum hk_c19 hk_p hk_wb
      rw [hk_1, hk_11, hk_12, hk_18] at hs
      refine ⟨hk_c19.1, hk_18, by rw [hk_p.r4, hu0_4], ?_⟩
      omega)
    (fun k hk uk hik => by
      rw [hu0_4] at hk
      obtain ⟨hk_c19, hk_p, hk_w, hk_wb, hk_1, hk_11, hk_12, hk_13, _, hk_len, hk_acc⟩ := hik
      have hmul_le : (k + 1) * iterStepGates Q T M ≤ T * iterStepGates Q T M := Nat.mul_le_mul_right _ hk
      have hg_step_le : (stAt k).1.length + iterStepGates Q T M ≤ B := by
        rw [hk_len]; rw [Nat.succ_mul] at hmul_le; omega
      obtain ⟨uk1, hbody, h1_c19, h1_p, h1_w, h1_wb, h1_1, h1_11, h1_12, h1_13, h1_18, hlen1, hacc1⟩ :=
        bPassTableauBody_runs Q accTable leadsTable opTable emit (B := B) (k := k) (w4 := w4)
          (g4 := gs4.length) (x := x) (hdr := hdr) (W := W) (T := T) (st := stAt k) (uk := uk)
          (peak := peak) hk_c19 hk_p hk_w hk_wb hk_1 hk_11 hk_12 hk_13 hk_len hk hw4_le hg_step_le hpeak
      have hst_eq : sTableauIterStep Q accTable leadsTable opTable T (stAt k) = stAt (k + 1) := (hst_succ k).symm
      rw [hst_eq] at hbody h1_w h1_1 hlen1 hacc1
      refine ⟨uk1, hbody, h1_c19, h1_p, h1_w, h1_wb, h1_1, h1_11, h1_12, ?_, h1_18, ?_, ?_⟩
      · simp only [Nat.succ_ne_zero, ↓reduceIte]; exact h1_13
      · have hlen1' : (stAt (k + 1)).1.length = (stAt k).1.length + iterStepGates Q T M := hlen1
        rw [hlen1', hk_len, Nat.succ_mul]; omega
      · rw [hacc1, hk_acc, hk_len, List.range_succ, List.map_append, List.map_cons, List.map_nil])
  dsimp only [Inv] at hInvT
  rw [hst0, hu0_4] at hfr
  rw [hu0_4] at hInvT
  obtain ⟨hT_c19, hT_p, hT_w, hT_wb, hT_1, hT_11, hT_12, hT_13, hT_18, hT_len, hT_acc⟩ := hInvT
  refine ⟨u_tab, (sSeq_runs hcp12 hfr).mono_s ?_,
    hT_c19, hT_p, hT_w, hT_wb, hT_1, hT_11, hT_12, hT_13, hT_18, hT_len, hT_acc⟩
  have hstep_le : (iterCostUnits Q T M + 1) * GateStep B + 2 ≤ (iterCostUnits Q T M + 2) * GateStep B := by
    have : (iterCostUnits Q T M + 2) * GateStep B = (iterCostUnits Q T M + 1) * GateStep B + GateStep B := by ring
    rw [this]; omega
  calc GateStep B + (3 + T * ((iterCostUnits Q T M + 1) * GateStep B + 2))
      ≤ GateStep B + (GateStep B + T * ((iterCostUnits Q T M + 2) * GateStep B)) :=
        Nat.add_le_add_left (Nat.add_le_add (by omega) (Nat.mul_le_mul_left T hstep_le)) _
    _ = (T * (iterCostUnits Q T M + 2) + 2) * GateStep B := by ring

attribute [irreducible] bPassTableau

private def bPassR7Sel (emit : Bool) : OBlock 1 :=
  sIfLt 32 2 10
    (bEmitAnd emit (.const 1) (.const 1))
    (sIfLt 32 20 10
      (bEmitNot emit (.regAdd 2 2))
      (sIfLt 32 20 2
        ((sCopy 32 21 1 29).seq
          ((bEmitNot emit (.reg2Add 2 20 2)).seq
            ((bEmitAnd emit (.reg2Add 2 20 1) (.regAdd 21 0)).seq
              (clearSlot 35 21))))
        (bEmitAnd emit (.regAdd 6 1) (.const 1))))

private theorem bPassR7Sel_runs (emit : Bool) {B W L : Nat}
    {x hdr : Word} {r2w : List Nat} {g : List sGateT} {u : List Nat} {peak : Nat}
    (hc : CleanFrom 21 u) (h1 : u.getD 1 0 = g.length)
    (h2 : u.getD 2 0 = W) (h6 : u.getD 6 0 = 2 * W)
    (h10 : u.getD 10 0 = 1) (h20 : u.getD 20 0 = L)
    (hL : L < W + 1)
    (hr2w : r2w = (List.range W).map (fun i => 2 + W + i))
    (hbndW : 2 + 2 * W ≤ B) (hg_le : g.length + 2 ≤ B)
    (hsum : u.sum + 6 * B + 16 ≤ peak) :
    let rSel :=
      if W = 0 then sEmitAnd g 1 1
      else if L = 0 then sEmitNot g (r2w.getD 0 0)
      else if L < W then
        let gn := sEmitNot g (r2w.getD L 0)
        sEmitAnd gn.1 (r2w.getD (L - 1) 0) gn.2
      else sEmitAnd g (r2w.getD (W - 1) 0) 1
    SRuns 32 x (bPassR7Sel emit) u (BuilderOut emit hdr g)
      (4 * GateStep B) peak (u.set 1 rSel.1.length) (BuilderOut emit hdr rSel.1) ∧
    rSel.1.length = g.length + (if W = 0 then 1 else if L = 0 then 1 else if L < W then 2 else 1) ∧
    rSel.2 = rSel.1.length - 1 := by
  have hc27 : CleanFrom 27 u := hc.mono_b rfl
  have hgs_pos := gateStep_ge_200 B
  by_cases hW0 : W = 0
  · have hlt2 : u.getD 2 0 < u.getD 10 0 := by rw [h2, hW0, h10]; exact Nat.zero_lt_one
    have ha := bEmitAnd_runs emit (B := B) (.const 1) (.const 1) trivial trivial
      (x := x) (hdr := hdr) (gs := g) (u := u) (peak := peak) hc27 h1
      (by dsimp [WireExpr.eval]; omega) (by dsimp [WireExpr.eval]; omega) (by omega)
    dsimp only [WireExpr.eval] at ha
    have hlen := sEmitAnd_len g 1 1
    simp only [hW0, ↓reduceIte]
    refine ⟨(sIfLt32_true _ hc.1 rfl (by omega) hlt2 ha).mono_s
      (by omega), hlen.1, by omega⟩
  · have hnlt2 : ¬(u.getD 2 0 < u.getD 10 0) := by rw [h2, h10]; omega
    have hW_pos : 0 < W := by omega
    by_cases hL0 : L = 0
    · have hlt20 : u.getD 20 0 < u.getD 10 0 := by rw [h20, hL0, h10]; exact Nat.zero_lt_one
      have hr2_0 : r2w.getD 0 0 = W + 2 := by rw [hr2w, getD_map_range _ hW_pos]; omega
      have hn := bEmitNot_runs emit (B := B) (.regAdd 2 2) (safe_regAdd_b rfl)
        (x := x) (hdr := hdr) (gs := g) (u := u) (peak := peak) hc27 h1
        (by dsimp [WireExpr.eval]; rw [h2]; omega) (by omega)
      dsimp only [WireExpr.eval] at hn
      rw [h2, ← hr2_0] at hn
      have hlen := sEmitNot_len g (r2w.getD 0 0)
      simp only [hW0, hL0, ↓reduceIte]
      refine ⟨(sIfLt32_false _ hc.1 rfl (by omega) hnlt2
        (sIfLt32_true _ hc.1 rfl (by omega) hlt20 hn)).mono_s
        (by omega), hlen.1, by omega⟩
    · have hnlt20 : ¬(u.getD 20 0 < u.getD 10 0) := by rw [h20, h10]; omega
      by_cases hLW : L < W
      · have hltLW : u.getD 20 0 < u.getD 2 0 := by rw [h20, h2]; exact hLW
        have hLm1 : L - 1 < W := by omega
        have hr2_L : r2w.getD L 0 = W + L + 2 := by rw [hr2w, getD_map_range _ hLW]; omega
        have hr2_Lm1 : r2w.getD (L - 1) 0 = W + L + 1 := by rw [hr2w, getD_map_range _ hLm1]; omega
        have hcp21 := sCopy32_b (dst := 21) (src := 1) (tmp := 29)
          (x := x) (u := u) (out := BuilderOut emit hdr g) (peak := peak)
          hc.1 rfl (hc.getD_zero_b rfl rfl) (by rw [h1]; omega)
        rw [h1] at hcp21
        set u1 := u.set 21 g.length
        have hu1_c27 : CleanFrom 27 u1 := ((hc.mono_b (k₂ := 22) rfl).set_lt_b rfl _).mono_b rfl
        have hu1_sum : u1.sum ≤ u.sum + B := by have := sum_set_le_add u 21 g.length; dsimp only [u1]; omega
        have hn := bEmitNot_runs emit (B := B) (.reg2Add 2 20 2)
          (safe_reg2Add_b rfl) (x := x) (hdr := hdr) (gs := g)
          (u := u1) (peak := peak) hu1_c27 ((getD_set_ne_b rfl _).trans h1)
          (by dsimp [WireExpr.eval]; rw [getD_set_ne_b rfl, getD_set_ne_b rfl, h2, h20]; omega) (by omega)
        dsimp only [WireExpr.eval] at hn
        rw [getD_set_ne_b rfl, getD_set_ne_b rfl, h2, h20, ← hr2_L] at hn
        set gn := sEmitNot g (r2w.getD L 0)
        have hgn_len := sEmitNot_len g (r2w.getD L 0)
        have hgn1 : gn.1.length = g.length + 1 := hgn_len.1
        set u2 := u1.set 1 gn.1.length
        have hu2_c27 : CleanFrom 27 u2 := hu1_c27.set_lt_b rfl _
        have hu2_sum : u2.sum ≤ u.sum + 2 * B := by
          have := sum_set_le_add u1 1 gn.1.length; dsimp only [u2]; omega
        have ha := bEmitAnd_runs emit (B := B) (.reg2Add 2 20 1) (.regAdd 21 0)
          (safe_reg2Add_b rfl) (safe_regAdd_b rfl)
          (x := x) (hdr := hdr) (gs := gn.1) (u := u2) (peak := peak) hu2_c27 (getD_set_same32 hu1_c27.1 rfl _)
          (by dsimp [WireExpr.eval]; rw [getD_set2_ne_b rfl rfl, getD_set2_ne_b rfl rfl, h2, h20]; omega)
          (by dsimp [WireExpr.eval]; rw [getD_set_ne_b rfl, getD_set_same32 hc.1 rfl]; omega) (by omega)
        dsimp only [WireExpr.eval] at ha
        rw [getD_set2_ne_b rfl rfl, getD_set2_ne_b rfl rfl, h2, h20,
            getD_set_ne_b rfl, getD_set_same32 hc.1 rfl, Nat.add_zero, ← hgn_len.2, ← hr2_Lm1] at ha
        set rS := sEmitAnd gn.1 (r2w.getD (L - 1) 0) gn.2
        have hrS_len := sEmitAnd_len gn.1 (r2w.getD (L - 1) 0) gn.2
        have hrS1 : rS.1.length = gn.1.length + 1 := hrS_len.1
        have hrS2 : rS.2 = gn.1.length := hrS_len.2
        have hclr21 := sClear32_b (j := 21) (x := x) (u := u2.set 1 rS.1.length)
          (out := BuilderOut emit hdr rS.1) (peak := peak) ha.len_out rfl ha.sum_out
        rw [show (u2.set 1 rS.1.length).set 21 0 = u.set 1 rS.1.length from by
          dsimp only [u2, u1]; rw [List.set_set]; exact cf_set1_b hc _ _ rfl] at hclr21
        simp only [hW0, hL0, hLW, ↓reduceIte]
        refine ⟨(sIfLt32_false _ hc.1 rfl (by omega) hnlt2
          (sIfLt32_false _ hc.1 rfl (by omega) hnlt20
            (sIfLt32_true _ hc.1 rfl (by omega) hltLW
              (sSeq_runs hcp21 (sSeq_runs hn (sSeq_runs ha hclr21)))))).mono_s
          (by rw [gateStep_eq]; omega), by omega, by omega⟩
      · have hnltLW : ¬(u.getD 20 0 < u.getD 2 0) := by rw [h20, h2]; exact hLW
        have hWm1 : W - 1 < W := by omega
        have hr2_Wm1 : r2w.getD (W - 1) 0 = 2 * W + 1 := by rw [hr2w, getD_map_range _ hWm1]; omega
        have ha := bEmitAnd_runs emit (B := B) (.regAdd 6 1) (.const 1)
          (safe_regAdd_b rfl) trivial (x := x) (hdr := hdr) (gs := g)
          (u := u) (peak := peak) hc27 h1
          (by dsimp [WireExpr.eval]; rw [h6]; omega) (by dsimp [WireExpr.eval]; omega) (by omega)
        dsimp only [WireExpr.eval] at ha
        rw [h6, ← hr2_Wm1] at ha
        have hlen := sEmitAnd_len g (r2w.getD (W - 1) 0) 1
        simp only [hW0, hL0, hLW, ↓reduceIte]
        refine ⟨(sIfLt32_false _ hc.1 rfl (by omega) hnlt2
          (sIfLt32_false _ hc.1 rfl (by omega) hnlt20
            (sIfLt32_false _ hc.1 rfl (by omega) hnltLW ha))).mono_s
          (by omega), hlen.1, by omega⟩

attribute [irreducible] bPassR7Sel

private def bComputeAccWire (Q c_V k_V : Nat) : OBlock 1 :=
  (((sCopy 32 22 3 29).seq (sAddReg 32 22 20 29)).seq (regInc 35 22)).seq
    ((sPowConst 32 23 22 k_V 28 29 30).seq
      (((sAddScaledConst 32 24 23 c_V 29).seq
        ((clearSlot 35 22).seq (clearSlot 35 23))).seq
        ((sMulReg 32 25 24 13 28 29).seq
          (((sAddReg 32 25 12 29).seq (sIncConst 32 25 (accGates Q - 1))).seq
            (clearSlot 35 24)))))

private theorem bComputeAccWire_cost_le (k_V PWK T B : Nat) :
    22 * PWK + ((k_V + 1) * (20 * PWK) + (2 * PWK + GateStep B + ((T + 1) * GateStep B + 2 * GateStep B))) ≤
      (k_V + 2) * (22 * PWK) + (T + 8) * GateStep B := by
  have h2pwk : 2 * PWK ≤ (k_V + 1) * (2 * PWK) :=
    Nat.le_trans (by rw [Nat.one_mul]) (Nat.mul_le_mul_right (2 * PWK) (Nat.succ_pos k_V))
  have hpk : 22 * PWK + (k_V + 1) * (20 * PWK) + 2 * PWK ≤ (k_V + 2) * (22 * PWK) := by
    calc 22 * PWK + (k_V + 1) * (20 * PWK) + 2 * PWK
        ≤ 22 * PWK + (k_V + 1) * (20 * PWK) + (k_V + 1) * (2 * PWK) := Nat.add_le_add_left h2pwk _
      _ = 22 * PWK + (k_V + 1) * (22 * PWK) := by rw [Nat.add_assoc, ← Nat.mul_add, ← Nat.add_mul]
      _ = (k_V + 2) * (22 * PWK) := by
          rw [Nat.add_comm (22 * PWK)]
          exact (Nat.succ_mul (k_V + 1) (22 * PWK)).symm
  have hgs_sum : GateStep B + (T + 1) * GateStep B + 2 * GateStep B ≤ (T + 8) * GateStep B := by
    have : GateStep B + (T + 1) * GateStep B + 2 * GateStep B = (T + 4) * GateStep B := by
      calc GateStep B + (T + 1) * GateStep B + 2 * GateStep B
          = (1 + (T + 1) + 2) * GateStep B := by simp only [Nat.add_mul, Nat.one_mul]
        _ = (T + 4) * GateStep B := by congr 1; omega
    rw [this]; exact Nat.mul_le_mul_right _ (by omega)
  omega

private theorem bComputeAccWire_runs_core (Q c_V k_V P tL wAcc PWK plk : Nat)
    {B W T L g4 isg : Nat} {x out : Word} {u : List Nat} {peak : Nat}
    (hc : CleanFrom 22 u)
    (hP : P = 2 * x.length + 1) (htL : tL = c_V * plk) (hplk : plk = (P + L + 1) ^ k_V)
    (hwAcc : wAcc = g4 + tL * isg + (accGates Q - 1))
    (hPWK : PWK = (P + W + 2) ^ (k_V + 1))
    (h3 : u.getD 3 0 = P) (h12 : u.getD 12 0 = g4)
    (h13 : u.getD 13 0 = (if T = 0 then 0 else isg))
    (h20 : u.getD 20 0 = L) (hLW : L ≤ W)
    (hT_eq : T = c_V * ((2 * x.length + 1) + W + 1) ^ k_V)
    (hg_acc_le : g4 + T * isg + accGates Q ≤ B)
    (hT_le : T ≤ B) (hisg_le : (if T = 0 then 0 else isg) ≤ B)
    (hsum_op : u.sum + 10 * B + 6 * PWK + 32 ≤ peak) :
    SRuns 32 x (bComputeAccWire Q c_V k_V) u out
      ((k_V + 2) * (22 * PWK) + (T + 8) * GateStep B) peak
      (u.set 25 wAcc) out ∧
    tL ≤ T ∧ wAcc ≤ B := by
  have ht29 : u.getD 29 0 = 0 := hc.getD_zero_b rfl rfl
  have hPL_pow_le : plk ≤ (P + W + 1) ^ k_V := hplk ▸ Nat.pow_le_pow_left (by omega) k_V
  have htL_le_T : tL ≤ T := by rw [htL, hT_eq, ← hP]; exact Nat.mul_le_mul_left c_V hPL_pow_le
  have hPL2_le : (P + L + 2) ^ (k_V + 1) ≤ PWK := hPWK ▸ Nat.pow_le_pow_left (by omega) (k_V + 1)
  have hPL_le_PWK : plk ≤ PWK :=
    hplk ▸ le_trans (Nat.pow_le_pow_left (Nat.le_succ _) k_V)
      (le_trans (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ k_V)) hPL2_le)
  have hPB : P + L + 1 ≤ PWK :=
    le_trans (Nat.le_succ (P + L + 1))
      (le_trans (Nat.le_of_eq (Nat.pow_one (P + L + 2)).symm)
        (le_trans (Nat.pow_le_pow_right (by omega) (Nat.succ_pos k_V)) hPL2_le))
  have htL_isg_le : tL * isg ≤ B := by
    have : tL * isg ≤ T * isg := Nat.mul_le_mul_right isg htL_le_T
    omega
  have hgs := gateStep_ge_200 B
  have hgs_eq := gateStep_eq B
  -- 1. reg 22 := P + L + 1
  have hs1a := sCopy32_b (dst := 22) (src := 3) (tmp := 29) (x := x) (u := u) (out := out) (peak := peak)
    hc.1 rfl ht29 (by omega)
  rw [h3] at hs1a
  have hs1a_sum : (u.set 22 P).sum ≤ u.sum + P := sum_set_le_add u 22 P
  have hs1b := sAddReg32_b (dst := 22) (src := 20) (tmp := 29) (x := x) (u := u.set 22 P) (out := out) (peak := peak)
    hs1a.len_out rfl ((getD_set_ne_b rfl _).trans ht29) (by rw [getD_set_ne_b rfl, h20]; omega)
  rw [getD_set_same32 hc.1 rfl, getD_set_ne_b rfl, h20, List.set_set] at hs1b
  have hs1b_sum : (u.set 22 (P + L)).sum ≤ u.sum + (P + L) := sum_set_le_add u 22 (P + L)
  have hs1c := sInc32_b (j := 22) (x := x) (u := u.set 22 (P + L)) (out := out) (peak := peak) hs1b.len_out rfl (by omega)
  rw [getD_set_same32 hc.1 rfl, List.set_set] at hs1c
  have hs1 := (sSeq_runs (sSeq_runs hs1a hs1b) hs1c).mono_s (steps' := 22 * PWK) (by omega)
  set u1 := u.set 22 (P + L + 1)
  have hu1_sum : u1.sum ≤ u.sum + PWK := sum_set_le_of 22 (le_refl _) hPB
  -- 2. reg 23 := (P + L + 1)^k_V
  have hu1_22 : u1.getD 22 0 = P + L + 1 := getD_set_same32 hc.1 rfl _
  have hs2 := sPowConst32_b k_V (dst := 23) (src := 22) (tmp0 := 28) (tmp1 := 29) (tmp2 := 30)
    (x := x) (u := u1) (out := out) (peak := peak) hs1.len_out rfl
    ((getD_set_ne_b rfl _).trans (hc.getD_zero_b rfl rfl)) ((getD_set_ne_b rfl _).trans ht29)
    ((getD_set_ne_b rfl _).trans (hc.getD_zero_b rfl rfl))
    (by rw [hu1_22, show P + L + 1 + 1 = P + L + 2 from rfl]; have := Nat.mul_le_mul_left 4 hPL2_le; omega)
  rw [hu1_22, ← hplk, show P + L + 1 + 1 = P + L + 2 from rfl] at hs2
  have hs2' := hs2.mono_s (Nat.mul_le_mul_left (k_V + 1) (Nat.mul_le_mul_left 20 hPL2_le))
  set u2 := u1.set 23 plk
  have hu2_sum : u2.sum ≤ u.sum + 2 * PWK := by have := sum_set_le_of 23 hu1_sum hPL_le_PWK; dsimp only [u2]; omega
  -- 3. reg 24 := tL = c_V * (P + L + 1)^k_V, then clear 22, 23
  have hu2_23 : u2.getD 23 0 = plk := getD_set_same32 hs1.len_out rfl _
  have hcv_prod : (c_V + 1) * plk = tL + plk := (Nat.add_one_mul c_V plk).trans (congrArg (· + plk) htL.symm)
  have hcv_cost : plk * (c_V + 2) = tL + 2 * plk := by rw [Nat.mul_add, Nat.mul_comm _ c_V, htL, Nat.mul_comm plk 2]
  have hs3a := sAddScaledConst32_b c_V (dst := 24) (src := 23) (tmp := 29) (x := x) (u := u2) (out := out)
    (peak := peak) hs2'.len_out rfl ((getD_set2_ne_b rfl rfl _ _).trans ht29) (by rw [hu2_23, hcv_prod]; omega)
  rw [hu2_23, (getD_set2_ne_b rfl rfl _ _).trans (hc.getD_zero_b rfl rfl), Nat.zero_add, ← htL] at hs3a
  have hs3 := (sSeq_runs hs3a (sClear2_cf_b hc tL (P + L + 1) plk rfl hs3a.sum_out)).mono_s
    (steps' := 2 * PWK + GateStep B) (by rw [hcv_cost]; omega)
  clear hplk hPWK hT_eq hP hPL_pow_le hPL2_le hPL_le_PWK hPB hcv_prod hcv_cost hu2_23 hu2_sum hu1_22 hu1_sum hs1a hs1b hs1c hs1a_sum hs1b_sum hs2 hs3a htL
  -- 4. reg 25 := tL * reg 13 + g4 + (accGates Q - 1), then clear 24
  set u3 := u.set 24 tL
  have hu3_sum : u3.sum ≤ u.sum + B := sum_set_le_of 24 (le_refl _) (le_trans htL_le_T hT_le)
  have hu3_24 : u3.getD 24 0 = tL := getD_set_same32 hc.1 rfl tL
  have hu3_13 : u3.getD 13 0 = u.getD 13 0 := getD_set_ne_b rfl tL
  have hu3_12 : u3.getD 12 0 = g4 := (getD_set_ne_b rfl _).trans h12
  have hu3_29 : u3.getD 29 0 = 0 := (getD_set_ne_b rfl _).trans ht29
  have hmul_eq : tL * u.getD 13 0 = tL * isg := by
    rw [h13]; split_ifs with hT0 <;> [simp [show tL = 0 by omega]; rfl]
  have hs4a := sMulReg32_b (dst := 25) (a := 24) (b := 13) (tmp0 := 28) (tmp1 := 29) (x := x) (u := u3)
    (out := out) (peak := peak) hs3.len_out rfl ((getD_set_ne_b rfl _).trans (hc.getD_zero_b rfl rfl)) hu3_29
    (by rw [hu3_24, hu3_13, hmul_eq]; omega)
  rw [hu3_24, hu3_13, hmul_eq] at hs4a
  have hs4a_cost : 4 + tL * (5 + 3 * u.getD 13 0) ≤ (T + 1) * GateStep B := by
    have := Nat.mul_le_mul htL_le_T (by omega : 5 + 3 * u.getD 13 0 ≤ GateStep B)
    calc 4 + tL * (5 + 3 * u.getD 13 0) ≤ GateStep B + T * GateStep B := Nat.add_le_add (by omega) this
      _ = (T + 1) * GateStep B := by rw [Nat.add_comm (GateStep B), ← Nat.add_one_mul]
  have hs4a' := hs4a.mono_s (steps' := (T + 1) * GateStep B) hs4a_cost
  set u4 := u3.set 25 (tL * isg)
  have hu4_sum : u4.sum ≤ u.sum + 2 * B := by
    have := sum_set_le_of 25 hu3_sum htL_isg_le; dsimp only [u4]; omega
  have hs4b := sAddReg32_b (dst := 25) (src := 12) (tmp := 29) (x := x) (u := u4) (out := out) (peak := peak)
    hs4a'.len_out rfl ((getD_set_ne_b rfl _).trans hu3_29) (by rw [(getD_set_ne_b rfl _).trans hu3_12]; omega)
  rw [getD_set_same32 hs3.len_out rfl, (getD_set_ne_b rfl _).trans hu3_12, List.set_set, Nat.add_comm (tL * isg) g4] at hs4b
  have hs4b_sum : (u3.set 25 (g4 + tL * isg)).sum ≤ u.sum + 2 * B := by
    have : tL * isg ≤ T * isg := Nat.mul_le_mul_right isg htL_le_T
    have := sum_set_le_of 25 hu3_sum (by omega : g4 + tL * isg ≤ B); omega
  have hs4c := sIncConst32_b (accGates Q - 1) (dst := 25) (x := x) (u := u3.set 25 (g4 + tL * isg))
    (out := out) (peak := peak) hs4b.len_out rfl (by omega)
  rw [getD_set_same32 hs3.len_out rfl, List.set_set, ← hwAcc] at hs4c
  have hs4d := sClear32_b (j := 24) (x := x) (u := u3.set 25 wAcc) (out := out) (peak := peak) hs4c.len_out rfl hs4c.sum_out
  rw [cf_set1_b hc _ _ rfl] at hs4d
  have hs4_tail := (sSeq_runs (sSeq_runs hs4b hs4c) hs4d).mono_s (steps' := 2 * GateStep B) (by omega)
  have hall := sSeq_runs hs1 (sSeq_runs hs2' (sSeq_runs hs3 (sSeq_runs hs4a' hs4_tail)))
  refine ⟨hall.mono_s (bComputeAccWire_cost_le k_V PWK T B), htL_le_T,
    by rw [hwAcc]; have : tL * isg ≤ T * isg := Nat.mul_le_mul_right isg htL_le_T; omega⟩

private theorem bComputeAccWire_runs (Q c_V k_V : Nat) {B W T L g4 isg : Nat}
    {x out : Word} {u : List Nat} {peak : Nat}
    (hc : CleanFrom 22 u)
    (h3 : u.getD 3 0 = 2 * x.length + 1)
    (h12 : u.getD 12 0 = g4)
    (h13 : u.getD 13 0 = (if T = 0 then 0 else isg))
    (h20 : u.getD 20 0 = L)
    (hLW : L ≤ W)
    (hT_eq : T = c_V * ((2 * x.length + 1) + W + 1) ^ k_V)
    (hg_acc_le : g4 + T * isg + accGates Q ≤ B)
    (hT_le : T ≤ B) (hisg_le : (if T = 0 then 0 else isg) ≤ B)
    (hsum : u.sum + 10 * B + 6 * ((2 * x.length + 1) + W + 2) ^ (k_V + 1) + 32 ≤ peak) :
    let P := 2 * x.length + 1
    let tL := c_V * (P + L + 1) ^ k_V
    let wAcc := g4 + tL * isg + (accGates Q - 1)
    let PWK := (P + W + 2) ^ (k_V + 1)
    SRuns 32 x (bComputeAccWire Q c_V k_V) u out
      ((k_V + 2) * (22 * PWK) + (T + 8) * GateStep B) peak
      (u.set 25 wAcc) out ∧
    tL ≤ T ∧ wAcc ≤ B :=
  bComputeAccWire_runs_core Q c_V k_V _ _ _ _ _ hc rfl rfl rfl rfl rfl h3 h12 h13 h20 hLW hT_eq
    hg_acc_le hT_le hisg_le hsum

attribute [irreducible] bComputeAccWire

private def bPassR7Body (Q c_V k_V : Nat) (emit : Bool) : OBlock 1 :=
  (bPassR7Sel emit).seq
    (((sCopy 32 21 1 29).seq (sDecOne 32 21)).seq
      ((bComputeAccWire Q c_V k_V).seq
        ((bEmitAnd emit (.regAdd 21 0) (.regAdd 25 0)).seq
          ((clearSlot 35 21).seq (clearSlot 35 25)))))

private theorem bPassR7Body_runs (Q c_V k_V : Nat) (emit : Bool)
    {B W T L g4 isg : Nat} {x hdr : Word} {r2w accWires : List Nat}
    {g : List sGateT} {u : List Nat} {peak : Nat}
    (hc : CleanFrom 21 u) (hp : RepParams x W T u)
    (h1 : u.getD 1 0 = g.length) (h12 : u.getD 12 0 = g4)
    (h13 : u.getD 13 0 = (if T = 0 then 0 else isg))
    (h20 : u.getD 20 0 = L) (hL : L < W + 1)
    (hr2w : r2w = (List.range W).map (fun i => 2 + W + i))
    (haccW : accWires = (List.range (T + 1)).map (fun t => g4 + t * isg + (accGates Q - 1)))
    (hT_eq : T = c_V * ((2 * x.length + 1) + W + 1) ^ k_V)
    (hbndW : 2 + 2 * W ≤ B) (hg_le : g.length + 3 ≤ B)
    (hg_acc_le : g4 + T * isg + accGates Q ≤ B)
    (hT_le : T ≤ B) (hisg_le : (if T = 0 then 0 else isg) ≤ B)
    (hsum : u.sum + 14 * B + 6 * ((2 * x.length + 1) + W + 2) ^ (k_V + 1) + 48 ≤ peak) :
    let P := 2 * x.length + 1
    let rSel :=
      if W = 0 then sEmitAnd g 1 1
      else if L = 0 then sEmitNot g (r2w.getD 0 0)
      else if L < W then
        let gn := sEmitNot g (r2w.getD L 0)
        sEmitAnd gn.1 (r2w.getD (L - 1) 0) gn.2
      else sEmitAnd g (r2w.getD (W - 1) 0) 1
    let tL := c_V * (P + L + 1) ^ k_V
    let r := sEmitAnd rSel.1 rSel.2 (accWires.getD tL 0)
    let PWK := (P + W + 2) ^ (k_V + 1)
    SRuns 32 x (bPassR7Body Q c_V k_V emit) u (BuilderOut emit hdr g)
      ((k_V + 2) * (22 * PWK) + (T + 15) * GateStep B) peak
      (u.set 1 r.1.length) (BuilderOut emit hdr r.1) := by
  set P := 2 * x.length + 1
  set PWK := (P + W + 2) ^ (k_V + 1)
  have hsum_op : u.sum + 14 * B + 6 * PWK + 48 ≤ peak := hsum
  have hgs_pos := gateStep_ge_200 B
  obtain ⟨hsel, hsel_len, hsel_2⟩ := bPassR7Sel_runs emit (B := B) (W := W) (L := L)
    (x := x) (hdr := hdr) (r2w := r2w) (g := g) (u := u) (peak := peak)
    hc h1 hp.r2 hp.r6 hp.r10 h20 hL hr2w hbndW (by omega) (by omega)
  set rSel :=
    if W = 0 then sEmitAnd g 1 1
    else if L = 0 then sEmitNot g (r2w.getD 0 0)
    else if L < W then
      let gn := sEmitNot g (r2w.getD L 0)
      sEmitAnd gn.1 (r2w.getD (L - 1) 0) gn.2
    else sEmitAnd g (r2w.getD (W - 1) 0) 1
  have hrSel_le : rSel.1.length + 1 ≤ B := by
    rw [hsel_len]; split_ifs <;> omega
  set u1 := u.set 1 rSel.1.length
  have hu1_c21 : CleanFrom 21 u1 := hc.set_lt_b rfl _
  have hu1_sum : u1.sum ≤ u.sum + B := by have := sum_set_le_add u 1 rSel.1.length; dsimp only [u1]; omega
  have hu1_1 : u1.getD 1 0 = rSel.1.length := getD_set_same32 hc.1 rfl _
  have hcp21 := sCopy32_b (dst := 21) (src := 1) (tmp := 29)
    (x := x) (u := u1) (out := BuilderOut emit hdr rSel.1) (peak := peak)
    hu1_c21.1 rfl (hu1_c21.getD_zero_b rfl rfl) (by rw [hu1_1]; omega)
  rw [hu1_1] at hcp21
  have hs_cp21 := sum_set_le_add u1 21 rSel.1.length
  have hdec21 := sDecOne32_b (j := 21) (x := x) (u := u1.set 21 rSel.1.length)
    (out := BuilderOut emit hdr rSel.1) (peak := peak) hcp21.len_out rfl (by omega)
  rw [getD_set_same32 hu1_c21.1 rfl, List.set_set, ← hsel_2] at hdec21
  have hsave21 := (sSeq_runs hcp21 hdec21).mono_s
    (show (4 + 3 * rSel.1.length) + 1 ≤ GateStep B by rw [gateStep_eq]; omega)
  set u2 := u1.set 21 rSel.2
  have hrSel2_le : rSel.2 ≤ B := by rw [hsel_2]; omega
  have hu2_c22 : CleanFrom 22 u2 := (hu1_c21.mono_b rfl).set_lt_b rfl rSel.2
  have hu2_sum : u2.sum ≤ u.sum + 2 * B := by have := sum_set_le_add u1 21 rSel.2; dsimp only [u2]; omega
  obtain ⟨hcomp, htL_le_T, hwAcc_le⟩ := bComputeAccWire_runs Q c_V k_V
    (B := B) (W := W) (T := T) (L := L) (g4 := g4) (isg := isg)
    (x := x) (out := BuilderOut emit hdr rSel.1) (u := u2) (peak := peak)
    hu2_c22 ((getD_set2_ne_b rfl rfl ..).trans hp.r3) ((getD_set2_ne_b rfl rfl ..).trans h12)
    ((getD_set2_ne_b rfl rfl ..).trans h13) ((getD_set2_ne_b rfl rfl ..).trans h20) (by omega)
    hT_eq hg_acc_le hT_le hisg_le (by dsimp only [P, PWK] at hsum_op; omega)
  set tL := c_V * (P + L + 1) ^ k_V
  have hwAcc_eq : g4 + tL * isg + (accGates Q - 1) = accWires.getD tL 0 := by
    rw [haccW, getD_map_range _ (by omega : tL < T + 1)]
  rw [hwAcc_eq] at hcomp hwAcc_le
  set u3 := u2.set 25 (accWires.getD tL 0)
  have hu3_sum : u3.sum ≤ u.sum + 3 * B := by
    have := sum_set_le_add u2 25 (accWires.getD tL 0); dsimp only [u3]; omega
  have hu3_21 : u3.getD 21 0 = rSel.2 :=
    (getD_set_ne_b rfl _).trans (getD_set_same32 hu1_c21.1 rfl _)
  have hu3_25 : u3.getD 25 0 = accWires.getD tL 0 := getD_set_same32 hu2_c22.1 rfl _
  have hand := bEmitAnd_runs emit (B := B) (.regAdd 21 0) (.regAdd 25 0)
    (safe_regAdd_b rfl) (safe_regAdd_b rfl) (x := x) (hdr := hdr) (gs := rSel.1)
    (u := u3) (peak := peak) (((hu2_c22.mono_b (k₂ := 26) rfl).set_lt_b rfl _).mono_b rfl)
    ((getD_set2_ne_b rfl rfl ..).trans hu1_1)
    (by dsimp [WireExpr.eval]; rw [hu3_21]; omega)
    (by dsimp [WireExpr.eval]; rw [hu3_25]; omega) (by omega)
  dsimp only [WireExpr.eval] at hand
  rw [hu3_21, hu3_25, Nat.add_zero, Nat.add_zero] at hand
  set r := sEmitAnd rSel.1 rSel.2 (accWires.getD tL 0)
  have hclr21 := sClear32_b (j := 21) (x := x) (u := u3.set 1 r.1.length)
    (out := BuilderOut emit hdr r.1) (peak := peak) hand.len_out rfl hand.sum_out
  have hclr25 := sClear32_b (j := 25) (x := x) (u := (u3.set 1 r.1.length).set 21 0)
    (out := BuilderOut emit hdr r.1) (peak := peak) hclr21.len_out rfl hclr21.sum_out
  rw [show ((u3.set 1 r.1.length).set 21 0).set 25 0 = u.set 1 r.1.length from
    cf_set2_ow hc _ _ _ _ (by decide)] at hclr25
  have htail := (sSeq_runs hand (sSeq_runs hclr21 hclr25)).mono_s
    (show GateStep B + (1 + 1) ≤ 2 * GateStep B by omega)
  have hall := sSeq_runs hsel (sSeq_runs hsave21 (sSeq_runs hcomp htail))
  refine hall.mono_s ?_
  change 4 * GateStep B + (GateStep B + (((k_V + 2) * (22 * PWK) + (T + 8) * GateStep B) + 2 * GateStep B)) ≤
    (k_V + 2) * (22 * PWK) + (T + 15) * GateStep B
  ring_nf; omega

attribute [irreducible] bPassR7Body

private theorem sEmitList_step7_spec (W : Nat) (gs6 : List sGateT) (r2w : List Nat) (accWire : Nat → Nat) :
    let step7 := fun (g : List sGateT) (L : Nat) =>
      let rSel :=
        if W = 0 then sEmitAnd g 1 1
        else if L = 0 then sEmitNot g (r2w.getD 0 0)
        else if L < W then
          let gn := sEmitNot g (r2w.getD L 0)
          sEmitAnd gn.1 (r2w.getD (L - 1) 0) gn.2
        else sEmitAnd g (r2w.getD (W - 1) 0) 1
      sEmitAnd rSel.1 rSel.2 (accWire L)
    ∀ k ≤ W + 1,
      (sEmitList gs6 (List.range k) step7).1.length =
        (if k = 0 then gs6.length
         else if W = 0 then gs6.length + 2
         else if k ≤ W then gs6.length + 3 * k - 1
         else gs6.length + 3 * W + 1) ∧
      (sEmitList gs6 (List.range k) step7).2 =
        (List.range k).map (fun L => if 0 < W ∧ L = W then gs6.length + 3 * W else gs6.length + 3 * L + 1) := by
  intro step7 k hk
  have hstep_len : ∀ g L,
      (step7 g L).1.length = g.length + (if W = 0 then 2 else if L = 0 then 2 else if L < W then 3 else 2) ∧
      (step7 g L).2 = g.length + (if W = 0 then 1 else if L = 0 then 1 else if L < W then 2 else 1) := by
    intro g L; dsimp only [step7]
    split_ifs with h1 h2 h3
    · have a := sEmitAnd_len g 1 1; have b := sEmitAnd_len (sEmitAnd g 1 1).1 (sEmitAnd g 1 1).2 (accWire L); omega
    · have a := sEmitNot_len g (r2w.getD 0 0); have b := sEmitAnd_len (sEmitNot g (r2w.getD 0 0)).1 (sEmitNot g (r2w.getD 0 0)).2 (accWire L); omega
    · have a := sEmitNot_len g (r2w.getD L 0)
      have b := sEmitAnd_len (sEmitNot g (r2w.getD L 0)).1 (r2w.getD (L - 1) 0) (sEmitNot g (r2w.getD L 0)).2
      have c := sEmitAnd_len (sEmitAnd (sEmitNot g (r2w.getD L 0)).1 (r2w.getD (L - 1) 0) (sEmitNot g (r2w.getD L 0)).2).1
        (sEmitAnd (sEmitNot g (r2w.getD L 0)).1 (r2w.getD (L - 1) 0) (sEmitNot g (r2w.getD L 0)).2).2 (accWire L)
      omega
    · have a := sEmitAnd_len g (r2w.getD (W - 1) 0) 1
      have b := sEmitAnd_len (sEmitAnd g (r2w.getD (W - 1) 0) 1).1 (sEmitAnd g (r2w.getD (W - 1) 0) 1).2 (accWire L)
      omega
  induction k with
  | zero =>
      change (sEmitList gs6 [] step7).1.length = _ ∧ (sEmitList gs6 [] step7).2 = _
      rw [sEmitList_nil]
      simp
  | succ k ih =>
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      rw [List.range_succ, sEmitList_snoc]
      dsimp only
      set g := (sEmitList gs6 (List.range k) step7).1
      obtain ⟨hsl1, hsl2⟩ := hstep_len g k
      refine ⟨?_, ?_⟩
      · rw [hsl1, ih1]
        by_cases hW0 : W = 0
        · subst hW0; have hk0 : k = 0 := by omega
          subst hk0; simp
        · by_cases hk0 : k = 0
          · subst hk0; simp [hW0]
          · by_cases hkW : k < W
            · have hk1W : k + 1 ≤ W := by omega
              have hk_le : k ≤ W := by omega
              simp [hW0, hk0, hkW, hk1W, hk_le]; omega
            · have hk_eq : k = W := by omega
              subst hk_eq; simp [hW0, hk0]; omega
      · rw [ih2, List.map_append, List.map_cons, List.map_nil, hsl2, ih1]
        congr 1; congr 1
        by_cases hW0 : W = 0
        · subst hW0; have hk0 : k = 0 := by omega
          subst hk0; simp
        · have hW_pos : 0 < W := by omega
          by_cases hk0 : k = 0
          · subst hk0; have h0ne : (0 : Nat) ≠ W := by omega
            simp [hW0, hW_pos, h0ne]
          · by_cases hkW : k < W
            · have hkne : k ≠ W := by omega
              have hkle : k ≤ W := by omega
              simp [hW0, hW_pos, hk0, hkW, hkne, hkle]; omega
            · have hk_eq : k = W := by omega
              subst hk_eq; simp [hW0, hW_pos, hk0]; omega

private def bPassR8Body (emit : Bool) : OBlock 1 :=
  (sIfLt 32 20 2
    (bEmitOr emit (.regAdd 18 0) (.regAdd 17 1))
    (sIfLt 32 2 10
      (bEmitOr emit (.regAdd 18 0) (.regAdd 17 1))
      (bEmitOr emit (.regAdd 18 0) (.regAdd 17 0)))).seq
    (((sCopy 32 18 1 29).seq (sDecOne 32 18)).seq
      (sIncConst 32 17 3))

private theorem bPassR8Body_runs (emit : Bool) {B W L base7 wAccIn : Nat}
    {x hdr : Word} {g : List sGateT} {u : List Nat} {peak : Nat}
    (hc : CleanFrom 21 u)
    (h1 : u.getD 1 0 = g.length) (h2 : u.getD 2 0 = W) (h10 : u.getD 10 0 = 1)
    (h17 : u.getD 17 0 = base7 + 3 * L) (h18 : u.getD 18 0 = wAccIn)
    (h20 : u.getD 20 0 = L) (hLW : L ≤ W)
    (hg_le : g.length + 4 ≤ B) (hw_in_le : wAccIn ≤ B)
    (hbase_le : base7 + 3 * L + 1 ≤ B)
    (hsum : u.sum + 6 * B + 16 ≤ peak) :
    let wElem := if 0 < W ∧ L = W then base7 + 3 * W else base7 + 3 * L + 1
    let r := sEmitOr g wAccIn wElem
    SRuns 32 x (bPassR8Body emit) u (BuilderOut emit hdr g)
      (7 * GateStep B) peak
      (((u.set 1 r.1.length).set 18 r.2).set 17 (base7 + 3 * (L + 1)))
      (BuilderOut emit hdr r.1) := by
  set wElem := if 0 < W ∧ L = W then base7 + 3 * W else base7 + 3 * L + 1
  set r := sEmitOr g wAccIn wElem
  have hc26 : CleanFrom 26 u := hc.mono_b rfl
  have hgs_pos := gateStep_ge_200 B
  have hor_branch : SRuns 32 x
      (sIfLt 32 20 2
        (bEmitOr emit (.regAdd 18 0) (.regAdd 17 1))
        (sIfLt 32 2 10
          (bEmitOr emit (.regAdd 18 0) (.regAdd 17 1))
          (bEmitOr emit (.regAdd 18 0) (.regAdd 17 0))))
      u (BuilderOut emit hdr g) (6 * GateStep B) peak
      (u.set 1 r.1.length) (BuilderOut emit hdr r.1) := by
    by_cases hltLW : L < W
    · have hlt : u.getD 20 0 < u.getD 2 0 := by rw [h20, h2]; exact hltLW
      have hwElem : wElem = base7 + 3 * L + 1 := by dsimp [wElem]; simp [ Nat.ne_of_lt hltLW ]
      have hor := bEmitOr_runs emit (B := B) (.regAdd 18 0) (.regAdd 17 1)
        (safe_regAdd_b rfl) (safe_regAdd_b rfl) (x := x) (hdr := hdr) (gs := g)
        (u := u) (peak := peak) hc26 h1 hg_le
        (by dsimp [WireExpr.eval]; rw [h18]; omega)
        (by dsimp [WireExpr.eval]; rw [h17]; omega) (by omega)
      dsimp only [WireExpr.eval] at hor
      rw [h18, h17, Nat.add_zero, ← hwElem] at hor
      exact (sIfLt32_true _ hc.1 rfl (by omega) hlt hor).mono_s
        (by omega)
    · have hnlt : ¬(u.getD 20 0 < u.getD 2 0) := by rw [h20, h2]; exact hltLW
      have hLeqW : L = W := by omega
      by_cases hW0 : W = 0
      · have hltW0 : u.getD 2 0 < u.getD 10 0 := by rw [h2, hW0, h10]; exact Nat.zero_lt_one
        have hwElem : wElem = base7 + 3 * L + 1 := by dsimp [wElem]; simp [hW0]
        have hor := bEmitOr_runs emit (B := B) (.regAdd 18 0) (.regAdd 17 1)
          (safe_regAdd_b rfl) (safe_regAdd_b rfl) (x := x) (hdr := hdr) (gs := g)
          (u := u) (peak := peak) hc26 h1 hg_le
          (by dsimp [WireExpr.eval]; rw [h18]; omega)
          (by dsimp [WireExpr.eval]; rw [h17]; omega) (by omega)
        dsimp only [WireExpr.eval] at hor
        rw [h18, h17, Nat.add_zero, ← hwElem] at hor
        exact (sIfLt32_false _ hc.1 rfl (by omega) hnlt
          (sIfLt32_true _ hc.1 rfl (by omega) hltW0 hor)).mono_s
          (by omega)
      · have hnltW0 : ¬(u.getD 2 0 < u.getD 10 0) := by rw [h2, h10]; omega
        have hW_pos : 0 < W := by omega
        have hwElem : wElem = base7 + 3 * L := by dsimp [wElem]; simp [hW_pos, hLeqW]
        have hor := bEmitOr_runs emit (B := B) (.regAdd 18 0) (.regAdd 17 0)
          (safe_regAdd_b rfl) (safe_regAdd_b rfl) (x := x) (hdr := hdr) (gs := g)
          (u := u) (peak := peak) hc26 h1 hg_le
          (by dsimp [WireExpr.eval]; rw [h18]; omega)
          (by dsimp [WireExpr.eval]; rw [h17]; omega) (by omega)
        dsimp only [WireExpr.eval] at hor
        rw [h18, h17, Nat.add_zero, Nat.add_zero, ← hwElem] at hor
        exact (sIfLt32_false _ hc.1 rfl (by omega) hnlt
          (sIfLt32_false _ hc.1 rfl (by omega) hnltW0 hor)).mono_s
          (by omega)
  have hr1 : r.1.length = g.length + 4 := (sEmitOr_len g wAccIn wElem).1
  have hr2 : r.2 = g.length + 3 := (sEmitOr_len g wAccIn wElem).2
  set u1 := u.set 1 r.1.length
  have hu1_sum : u1.sum ≤ u.sum + B := by have := sum_set_le_add u 1 r.1.length; dsimp only [u1]; omega
  have hu1_1 : u1.getD 1 0 = r.1.length := getD_set_same32 hc.1 rfl _
  have hcp18 := sCopy32_b (dst := 18) (src := 1) (tmp := 29)
    (x := x) (u := u1) (out := BuilderOut emit hdr r.1) (peak := peak)
    hor_branch.len_out rfl
    (by dsimp [u1]; rw [getD_set_ne_b rfl]; exact hc.getD_zero_b rfl rfl)
    (by rw [hu1_1]; omega)
  rw [hu1_1] at hcp18
  have hs_cp18 := sum_set_le_add u1 18 r.1.length
  have hdec18 := sDecOne32_b (j := 18) (x := x) (u := u1.set 18 r.1.length)
    (out := BuilderOut emit hdr r.1) (peak := peak) hcp18.len_out rfl
    (by omega)
  rw [getD_set_same32 hor_branch.len_out rfl, List.set_set] at hdec18
  have hr2_eq : r.1.length - 1 = r.2 := by omega
  rw [hr2_eq] at hdec18
  have hs_dec18 := sum_set_le_add u1 18 r.2
  have hinc17 := sIncConst32_b 3 (dst := 17) (x := x) (u := u1.set 18 r.2)
    (out := BuilderOut emit hdr r.1) (peak := peak) hdec18.len_out rfl
    (by omega)
  have hu18_17 : (u1.set 18 r.2).getD 17 0 = base7 + 3 * L := by
    dsimp [u1]; rw [getD_set_ne_b rfl, getD_set_ne_b rfl]; exact h17
  have h17_succ : (base7 + 3 * L) + 3 = base7 + 3 * (L + 1) := by omega
  rw [hu18_17, h17_succ] at hinc17
  have htail := (sSeq_runs (sSeq_runs hcp18 hdec18) hinc17).mono_s
    (show ((4 + 3 * r.1.length) + 1) + 3 ≤ GateStep B by rw [gateStep_eq]; omega)
  exact (sSeq_runs hor_branch htail).mono_s (by omega)

attribute [irreducible] bPassR8Body

private def bPassSuffix67 (Q : Nat) (accTable : List Bool) (c_V k_V : Nat) (emit : Bool) : OBlock 1 :=
  ((bEmitAcceptFromTable Q accTable emit).seq
    ((clearSlot 35 14).seq ((clearSlot 35 15).seq ((clearSlot 35 16).seq (clearSlot 35 17))))).seq
    ((((sCopy 32 14 2 29).seq (regInc 35 14)).seq (sCopy 32 15 1 29)).seq
      (bForRangeClean 20 14 (bPassR7Body Q c_V k_V emit)))

private theorem suffix67_clean14 {u : List Nat} (hc : CleanFrom 19 u) (h18 : u.getD 18 0 = 0)
    (v1 : Nat) : CleanFrom 14 (((((u.set 1 v1).set 14 0).set 15 0).set 16 0).set 17 0) := by
  refine ⟨by simp [hc.1], fun j hj1 hj2 => ?_⟩
  rcases eq_or_ne j 17 with rfl | h17; · exact getD_set_same32 (by simp [hc.1]) rfl 0
  rw [getD_set_ne h17]
  rcases eq_or_ne j 16 with rfl | h16; · exact getD_set_same32 (by simp [hc.1]) rfl 0
  rw [getD_set_ne h16]
  rcases eq_or_ne j 15 with rfl | h15; · exact getD_set_same32 (by simp [hc.1]) rfl 0
  rw [getD_set_ne h15]
  rcases eq_or_ne j 14 with rfl | h14; · exact getD_set_same32 (by simp [hc.1]) rfl 0
  rw [getD_set_ne h14, getD_set_ne (by omega)]
  rcases eq_or_ne j 18 with rfl | h18'; · exact h18
  exact hc.getD_zero (by omega) hj2

private theorem step7_len_lt (gs6_len W L : Nat) (hL : L < W + 1) :
    (if L = 0 then gs6_len else if W = 0 then gs6_len + 2
     else if L ≤ W then gs6_len + 3 * L - 1 else gs6_len + 3 * W + 1) ≤ gs6_len + 3 * W := by
  split_ifs <;> omega

private theorem step7_len_le (gs6_len W k : Nat) (_hk : k ≤ W + 1) :
    (if k = 0 then gs6_len else if W = 0 then gs6_len + 2
     else if k ≤ W then gs6_len + 3 * k - 1 else gs6_len + 3 * W + 1) ≤ gs6_len + 3 * W + 2 := by
  split_ifs <;> omega

private theorem pass67_r7_step (Q c_V k_V : Nat) (emit : Bool)
    {B W T g4 isg : Nat} {x hdr : Word} {r2w accWires : List Nat}
    {gs6 : List sGateT} {u3 : List Nat} {peak : Nat}
    (hc : CleanFrom 16 u3) (hp : RepParams x W T u3)
    (_h1 : u3.getD 1 0 = gs6.length) (h12 : u3.getD 12 0 = g4)
    (h13 : u3.getD 13 0 = (if T = 0 then 0 else isg)) (h14 : u3.getD 14 0 = W + 1)
    (hr2w : r2w = (List.range W).map (fun i => 2 + W + i))
    (haccW : accWires = (List.range (T + 1)).map (fun t => g4 + t * isg + (accGates Q - 1)))
    (hT_eq : T = c_V * ((2 * x.length + 1) + W + 1) ^ k_V)
    (hbndW : 2 + 2 * W ≤ B) (hg_acc_le : g4 + T * isg + accGates Q ≤ B)
    (hT_le : T ≤ B) (hisg_le : (if T = 0 then 0 else isg) ≤ B)
    (hgs6_le : gs6.length + 3 * W + 6 ≤ B)
    (hu3_sum : u3.sum ≤ 17 * B)
    (hpeak : 70 * B + 6 * ((2 * x.length + 1) + W + 2) ^ (k_V + 1) + 128 ≤ peak) :
    let P := 2 * x.length + 1
    let PWK := (P + W + 2) ^ (k_V + 1)
    let step7 := fun (g : List sGateT) (L : Nat) =>
      let rSel :=
        if W = 0 then sEmitAnd g 1 1
        else if L = 0 then sEmitNot g (r2w.getD 0 0)
        else if L < W then let gn := sEmitNot g (r2w.getD L 0); sEmitAnd gn.1 (r2w.getD (L - 1) 0) gn.2
        else sEmitAnd g (r2w.getD (W - 1) 0) 1
      sEmitAnd rSel.1 rSel.2 (accWires.getD (c_V * (P + L + 1) ^ k_V) 0)
    ∀ L < u3.getD 14 0,
      SRuns 32 x (bPassR7Body Q c_V k_V emit) ((u3.set 1 (sEmitList gs6 (List.range L) step7).1.length).set 20 L)
        (BuilderOut emit hdr (sEmitList gs6 (List.range L) step7).1)
        ((k_V + 2) * (22 * PWK) + (T + 15) * GateStep B) peak
        ((u3.set 1 (step7 (sEmitList gs6 (List.range L) step7).1 L).1.length).set 20 L)
        (BuilderOut emit hdr (step7 (sEmitList gs6 (List.range L) step7).1 L).1) ∧
      ((u3.set 1 (step7 (sEmitList gs6 (List.range L) step7).1 L).1.length).set 20 L).sum + 1 ≤ peak := by
  intro P PWK step7 L hL
  rw [h14] at hL
  have hstep7_spec := sEmitList_step7_spec W gs6 r2w (fun L => accWires.getD (c_V * (P + L + 1) ^ k_V) 0)
  set g := (sEmitList gs6 (List.range L) step7).1
  have hg_lt : g.length ≤ gs6.length + 3 * W := (hstep7_spec L (le_of_lt hL)).1 ▸ step7_len_lt gs6.length W L hL
  have hg_B : g.length ≤ B := by omega
  have hg_bnd : g.length + 3 ≤ B := by omega
  set ui := (u3.set 1 g.length).set 20 L
  have hui_sum : ui.sum ≤ 19 * B := by
    have hs := sum_set2_le_of 1 20 hu3_sum hg_B ((Nat.le_of_lt_succ hL).trans (by omega : W ≤ B))
    change ui.sum ≤ _ at hs; omega
  have hbody := bPassR7Body_runs Q c_V k_V emit (B := B) (W := W) (T := T) (L := L)
    (g4 := g4) (isg := isg) (x := x) (hdr := hdr) (r2w := r2w) (accWires := accWires)
    (g := g) (u := ui) (peak := peak)
    ((hc.set_lt_b rfl _).mono_b rfl |>.set_lt_b rfl L) ((hp.set_ne_b rfl _).set_ne_b rfl L)
    ((getD_set_ne_b rfl _).trans (getD_set_same32 hc.1 rfl _))
    ((getD_set_ne_b rfl _).trans ((getD_set_ne_b rfl _).trans h12))
    ((getD_set_ne_b rfl _).trans ((getD_set_ne_b rfl _).trans h13))
    (getD_set_same32 ((List.length_set ..).trans hc.1) rfl L)
    hL hr2w haccW hT_eq hbndW hg_bnd hg_acc_le hT_le hisg_le
    (by change ui.sum + 14 * B + 6 * PWK + 48 ≤ peak; dsimp only [PWK, P]; omega)
  change SRuns 32 x (bPassR7Body Q c_V k_V emit) ui (BuilderOut emit hdr g) _ peak
    (ui.set 1 (step7 g L).1.length) (BuilderOut emit hdr (step7 g L).1) at hbody
  rw [list_set_1_comm (nat_ne_of_beq rfl)] at hbody
  have hnext_eq : (step7 g L).1 = (sEmitList gs6 (List.range (L + 1)) step7).1 := by
    rw [List.range_succ, sEmitList_snoc]
  have hn_lt : (step7 g L).1.length ≤ gs6.length + 3 * W + 2 :=
    hnext_eq ▸ (hstep7_spec (L + 1) hL).1 ▸ step7_len_le gs6.length W (L + 1) hL
  have hnext_le : (step7 g L).1.length ≤ B := by omega
  have hsum_end : ((u3.set 1 (step7 g L).1.length).set 20 L).sum + 1 ≤ peak := by
    have hs := sum_set2_le_of 1 20 hu3_sum hnext_le ((Nat.le_of_lt_succ hL).trans (by omega : W ≤ B)); omega
  exact ⟨hbody, hsum_end⟩

private theorem bPassSuffix67_runs (Q : Nat) (accTable : List Bool) (c_V k_V : Nat) (emit : Bool)
    {B W T w4 g4 isg : Nat} {x hdr : Word} {r2w : List Nat}
    {r5_wst : sWireState} {r5_acc : List Nat} {gs5 : List sGateT} {u : List Nat} {peak : Nat}
    (hc : CleanFrom 19 u) (hp : RepParams x W T u)
    (hw : RepWst B Q x W T r5_wst u) (hwb : RepWstBounded B u)
    (h1 : u.getD 1 0 = gs5.length) (h11 : u.getD 11 0 = w4)
    (h12 : u.getD 12 0 = g4) (h13 : u.getD 13 0 = (if T = 0 then 0 else isg))
    (h18 : u.getD 18 0 = 0)
    (hr2w : r2w = (List.range W).map (fun i => 2 + W + i))
    (hr5_acc : r5_acc = (List.range T).map (fun t => g4 + t * isg + (accGates Q - 1)))
    (hgs5_len : gs5.length = g4 + T * isg)
    (hT_eq : T = c_V * ((2 * x.length + 1) + W + 1) ^ k_V)
    (hw4_le : w4 ≤ B) (hT_le : T ≤ B) (hisg_le : (if T = 0 then 0 else isg) ≤ B)
    (hg_le : gs5.length + accGates Q + 3 * W + 6 ≤ B)
    (hpeak : 70 * B + 6 * ((2 * x.length + 1) + W + 2) ^ (k_V + 1) + 128 ≤ peak) :
    let P := 2 * x.length + 1
    let r6 := sEmitAcceptFromTable Q accTable gs5 r5_wst.1 r5_wst.2.1.2.1 r5_wst.2.2.2.1
    let accWires := r5_acc ++ [r6.2]
    let r7 := sEmitList r6.1 (List.range (W + 1)) fun g L =>
      let rSel :=
        if W = 0 then sEmitAnd g 1 1
        else if L = 0 then sEmitNot g (r2w.getD 0 0)
        else if L < W then
          let gn := sEmitNot g (r2w.getD L 0)
          sEmitAnd gn.1 (r2w.getD (L - 1) 0) gn.2
        else sEmitAnd g (r2w.getD (W - 1) 0) 1
      let tL := c_V * (P + L + 1) ^ k_V
      sEmitAnd rSel.1 rSel.2 (accWires.getD tL 0)
    let PWK := (P + W + 2) ^ (k_V + 1)
    ∃ u67,
      SRuns 32 x (bPassSuffix67 Q accTable c_V k_V emit) u (BuilderOut emit hdr gs5)
        ((W + 1) * ((k_V + 2) * (22 * PWK) + (T + 16) * GateStep B) +
          (34 + 20 * ((Q + 1) * 9)) * GateStep B)
        peak u67 (BuilderOut emit hdr r7.1) ∧
      CleanFrom 16 u67 ∧
      RepParams x W T u67 ∧
      u67.getD 1 0 = r7.1.length ∧
      u67.getD 11 0 = w4 ∧
      u67.getD 12 0 = g4 ∧
      u67.getD 13 0 = (if T = 0 then 0 else isg) ∧
      u67.getD 14 0 = W + 1 ∧
      u67.getD 15 0 = r6.1.length ∧
      r7.1.length ≤ r6.1.length + 3 * W + 2 ∧
      r7.2 = (List.range (W + 1)).map
        (fun L => if 0 < W ∧ L = W then r6.1.length + 3 * W else r6.1.length + 3 * L + 1) := by
  set P := 2 * x.length + 1
  set PWK := (P + W + 2) ^ (k_V + 1)
  have hgs_pos := gateStep_ge_200 B
  have hbndW : 2 + 2 * W ≤ B := hw.bnd_basic.1
  have hbndM : 2 * (P + W + T + 1) + 2 ≤ B := hw.bnd_basic.2
  have hu_sum : u.sum ≤ 14 * B := by
    have hs := repParams_clean19_sum hc hp hwb
    rw [h1, h11, h12, h13, h18] at hs; dsimp only [P] at hbndM; omega
  have hacc := bEmitAcceptFromTable_runs Q accTable emit (B := B) (hdr := hdr)
    (W := W) (T := T) (wst := r5_wst) (gs := gs5) (u := u) (peak := peak)
    hc hp hw h1 (by omega) (by omega)
  dsimp only at hacc
  set r6 := sEmitAcceptFromTable Q accTable gs5 r5_wst.1 r5_wst.2.1.2.1 r5_wst.2.2.2.1
  have hr6_1 : r6.1.length = gs5.length + accGates Q :=
    (sEmitAcceptFromTable_len Q accTable gs5 r5_wst.1 r5_wst.2.1.2.1 r5_wst.2.2.2.1).1
  have hr6_2 : r6.2 = gs5.length + accGates Q - 1 :=
    (sEmitAcceptFromTable_len Q accTable gs5 r5_wst.1 r5_wst.2.1.2.1 r5_wst.2.2.2.1).2
  have haccG_pos : 1 ≤ accGates Q := by unfold accGates; omega
  set accWires := r5_acc ++ [r6.2]
  have haccW_eq : accWires = (List.range (T + 1)).map (fun t => g4 + t * isg + (accGates Q - 1)) := by
    dsimp only [accWires]; rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, hr5_acc]
    congr 1; congr 1; omega
  set u1 := u.set 1 r6.1.length
  have hu1_sum : u1.sum ≤ 15 * B := by have := sum_set_le_add u 1 r6.1.length; dsimp only [u1]; omega
  have hc14 := sClear32_b (j := 14) (x := x) (u := u1) (out := BuilderOut emit hdr r6.1)
    (peak := peak) hacc.len_out rfl hacc.sum_out
  have hc15 := sClear32_b (j := 15) (x := x) (u := u1.set 14 0) (out := BuilderOut emit hdr r6.1)
    (peak := peak) hc14.len_out rfl hc14.sum_out
  have hc16 := sClear32_b (j := 16) (x := x) (u := (u1.set 14 0).set 15 0) (out := BuilderOut emit hdr r6.1)
    (peak := peak) hc15.len_out rfl hc15.sum_out
  have hc17 := sClear32_b (j := 17) (x := x) (u := ((u1.set 14 0).set 15 0).set 16 0)
    (out := BuilderOut emit hdr r6.1) (peak := peak) hc16.len_out rfl hc16.sum_out
  have hclrs := (sSeq_runs hc14 (sSeq_runs hc15 (sSeq_runs hc16 hc17))).mono_s
    (show 1 + (1 + (1 + 1)) ≤ GateStep B by omega)
  set u2 := (((u1.set 14 0).set 15 0).set 16 0).set 17 0
  have hu2_sum : u2.sum ≤ 15 * B := by
    have s14 := sum_set_le_add u1 14 0
    have s15 := sum_set_le_add (u1.set 14 0) 15 0
    have s16 := sum_set_le_add ((u1.set 14 0).set 15 0) 16 0
    have s17 := sum_set_le_add (((u1.set 14 0).set 15 0).set 16 0) 17 0
    dsimp only [u2]; omega
  have hu2_c14 : CleanFrom 14 u2 := suffix67_clean14 hc h18 r6.1.length
  have hu2_p : RepParams x W T u2 :=
    ((((hp.set_ne_b rfl _).set_ne_b rfl 0).set_ne_b rfl 0).set_ne_b rfl 0).set_ne_b rfl 0
  have hu2_1 : u2.getD 1 0 = r6.1.length :=
    (getD_set4_ne_b rfl rfl rfl rfl ..).trans (getD_set_same32 hc.1 rfl _)
  have hu2_12 : u2.getD 12 0 = g4 := (getD_set5_ne_b rfl rfl rfl rfl rfl ..).trans h12
  have hu2_13 : u2.getD 13 0 = (if T = 0 then 0 else isg) := (getD_set5_ne_b rfl rfl rfl rfl rfl ..).trans h13
  have hcp14 := sCopy32_b (dst := 14) (src := 2) (tmp := 29) (x := x) (u := u2)
    (out := BuilderOut emit hdr r6.1) (peak := peak) hu2_c14.1 rfl (hu2_c14.getD_zero_b rfl rfl)
    (by rw [hu2_p.r2]; omega)
  rw [hu2_p.r2] at hcp14
  have hs_cp14 := sum_set_le_add u2 14 W
  have hinc14 := sInc32_b (j := 14) (x := x) (u := u2.set 14 W) (out := BuilderOut emit hdr r6.1)
    (peak := peak) hcp14.len_out rfl (by omega)
  rw [getD_set_same32 hu2_c14.1 rfl, List.set_set] at hinc14
  have hs_inc14 := sum_set_le_add u2 14 (W + 1)
  have hcp15 := sCopy32_b (dst := 15) (src := 1) (tmp := 29) (x := x) (u := u2.set 14 (W + 1))
    (out := BuilderOut emit hdr r6.1) (peak := peak) hinc14.len_out rfl
    ((getD_set_ne_b rfl _).trans (hu2_c14.getD_zero_b rfl rfl)) (by rw [getD_set_ne_b rfl, hu2_1]; omega)
  rw [getD_set_ne_b rfl, hu2_1] at hcp15
  have hsetup67 := (sSeq_runs (sSeq_runs hcp14 hinc14) hcp15).mono_s
    (show ((4 + 3 * W) + 1) + (4 + 3 * r6.1.length) ≤ 2 * GateStep B by rw [gateStep_eq]; omega)
  set u3 := (u2.set 14 (W + 1)).set 15 r6.1.length
  have hu3_c16 : CleanFrom 16 u3 :=
    (((hu2_c14.mono_b (k₂ := 15) rfl).set_lt_b rfl (W + 1)).mono_b (k₂ := 16) rfl).set_lt_b rfl r6.1.length
  have hu3_p : RepParams x W T u3 := (hu2_p.set_ne_b rfl (W + 1)).set_ne_b rfl r6.1.length
  have hr6_B : r6.1.length ≤ B := by rw [hr6_1]; omega
  have hu3_sum : u3.sum ≤ 17 * B := by
    have hs := sum_set2_le_of 14 15 hu2_sum (by omega : W + 1 ≤ B) hr6_B; dsimp only [u3]; omega
  have hu3_1 : u3.getD 1 0 = r6.1.length := (getD_set2_ne_b rfl rfl ..).trans hu2_1
  have hu3_12 : u3.getD 12 0 = g4 := (getD_set2_ne_b rfl rfl ..).trans hu2_12
  have hu3_13 : u3.getD 13 0 = (if T = 0 then 0 else isg) := (getD_set2_ne_b rfl rfl ..).trans hu2_13
  have hu3_14 : u3.getD 14 0 = W + 1 := (getD_set_ne_b rfl _).trans (getD_set_same32 hu2_c14.1 rfl _)
  let step7 := fun (g : List sGateT) (L : Nat) =>
    let rSel :=
      if W = 0 then sEmitAnd g 1 1
      else if L = 0 then sEmitNot g (r2w.getD 0 0)
      else if L < W then let gn := sEmitNot g (r2w.getD L 0); sEmitAnd gn.1 (r2w.getD (L - 1) 0) gn.2
      else sEmitAnd g (r2w.getD (W - 1) 0) 1
    sEmitAnd rSel.1 rSel.2 (accWires.getD (c_V * (P + L + 1) ^ k_V) 0)
  have hstep7_spec := sEmitList_step7_spec W r6.1 r2w (fun L => accWires.getD (c_V * (P + L + 1) ^ k_V) 0)
  set c7 := (k_V + 2) * (22 * PWK) + (T + 15) * GateStep B
  have hR7 := bForRangeEmitList_runs (idx := 20) (bound := 14) (bPassR7Body Q c_V k_V emit) step7
    (emit := emit) (x := x) (hdr := hdr) (gs := r6.1) (u := u3) (c_step := c7) (peak := peak)
    (nat_lt_of_ble rfl) (nat_lt_of_ble rfl) (nat_ne_of_beq rfl) (nat_ne_of_beq rfl) (nat_ne_of_beq rfl)
    hu3_c16.1 hu3_1 (hu3_c16.getD_zero_b rfl rfl) (by omega)
    (pass67_r7_step Q c_V k_V emit hu3_c16 hu3_p hu3_1 hu3_12 hu3_13 hu3_14 hr2w haccW_eq hT_eq
      hbndW (by rw [← hgs5_len]; omega) hT_le hisg_le (by rw [hr6_1]; omega) hu3_sum hpeak)
  dsimp only at hR7
  rw [hu3_14] at hR7
  set r7 := sEmitList r6.1 (List.range (W + 1)) step7
  have hr7_spec := hstep7_spec (W + 1) (Nat.le_refl _)
  set u67 := u3.set 1 r7.1.length
  have hall := sSeq_runs (sSeq_runs hacc hclrs) (sSeq_runs hsetup67 hR7)
  exact ⟨u67, hall.mono_s (suffix67_cost_mono Q W T k_V PWK B),
    hu3_c16.set_lt_b rfl _, hu3_p.set_ne_b rfl _,
    getD_set_same32 hu3_c16.1 rfl _,
    (getD_set3_ne_b rfl rfl rfl ..).trans ((getD_set5_ne_b rfl rfl rfl rfl rfl ..).trans h11),
    (getD_set_ne_b rfl _).trans hu3_12,
    (getD_set_ne_b rfl _).trans hu3_13,
    (getD_set_ne_b rfl _).trans hu3_14,
    (getD_set_ne_b rfl _).trans (getD_set_same32 (by simp [hu2_c14.1]) rfl _),
    hr7_spec.1 ▸ step7_len_le r6.1.length W (W + 1) (Nat.le_refl _),
    hr7_spec.2⟩

attribute [irreducible] bPassSuffix67

private def bPassSuffix89 (emit : Bool) : OBlock 1 :=
  ((sCopy 32 17 15 29).seq
    (bForRangeClean 20 14 (bPassR8Body emit))).seq
    (((bEmitAnd emit (.regAdd 11 0) (.regAdd 18 0)).seq
      ((sCopy 32 11 1 29).seq (sDecOne 32 11))).seq
      ((clearSlot 35 12).seq ((clearSlot 35 13).seq ((clearSlot 35 14).seq
        ((clearSlot 35 15).seq ((clearSlot 35 17).seq (clearSlot 35 18)))))))

private theorem suffix89_clean12 {u : List Nat} (hc : CleanFrom 16 u) (v1 v18 v17 v1' v11 : Nat) :
    CleanFrom 12 (((((((((((u.set 1 v1).set 18 v18).set 17 v17).set 1 v1').set 11 v11).set 12 0).set 13 0).set 14 0).set 15 0).set 17 0).set 18 0) := by
  refine ⟨by simp [hc.1], fun j hj1 hj2 => ?_⟩
  rcases eq_or_ne j 18 with rfl | h18; · exact getD_set_same32 (by simp [hc.1]) rfl 0
  rw [getD_set_ne h18]
  rcases eq_or_ne j 17 with rfl | h17; · exact getD_set_same32 (by simp [hc.1]) rfl 0
  rw [getD_set_ne h17]
  rcases eq_or_ne j 15 with rfl | h15; · exact getD_set_same32 (by simp [hc.1]) rfl 0
  rw [getD_set_ne h15]
  rcases eq_or_ne j 14 with rfl | h14; · exact getD_set_same32 (by simp [hc.1]) rfl 0
  rw [getD_set_ne h14]
  rcases eq_or_ne j 13 with rfl | h13; · exact getD_set_same32 (by simp [hc.1]) rfl 0
  rw [getD_set_ne h13]
  rcases eq_or_ne j 12 with rfl | h12; · exact getD_set_same32 (by simp [hc.1]) rfl 0
  rw [getD_set_ne h12, getD_set_ne (by omega), getD_set_ne (by omega),
    getD_set_ne (by omega), getD_set_ne (by omega), getD_set_ne (by omega)]
  exact hc.getD_zero (by omega) hj2

private theorem pass89_r8_step (emit : Bool) {B W T base7 : Nat}
    {x hdr : Word} {gs7 : List sGateT} {u : List Nat} {peak : Nat}
    (hc : CleanFrom 16 u) (hp : RepParams x W T u)
    (h14 : u.getD 14 0 = W + 1) (hbase_le : base7 + 3 * W + 1 ≤ B)
    (hgs7_le : gs7.length + 4 * (W + 1) + 2 ≤ B)
    (hsum : u.sum + 14 * B + 32 ≤ peak) :
    let f7 : Nat → Nat := fun L => if 0 < W ∧ L = W then base7 + 3 * W else base7 + 3 * L + 1
    let anyAt : Nat → List sGateT × Nat := fun k => sEmitAny gs7 ((List.range k).map f7)
    let u8At : Nat → List Nat := fun k => (((u.set 1 (anyAt k).1.length).set 18 (anyAt k).2).set 17 (base7 + 3 * k))
    ∀ L < (u8At 0).getD 14 0,
      SRuns 32 x (bPassR8Body emit) ((u8At L).set 20 L) (BuilderOut emit hdr (anyAt L).1) (7 * GateStep B) peak
        ((u8At (L + 1)).set 20 L) (BuilderOut emit hdr (anyAt (L + 1)).1) ∧
      ((u8At (L + 1)).set 20 L).sum + 1 ≤ peak := by
  intro f7 anyAt u8At L hL
  have h14_0 : (u8At 0).getD 14 0 = W + 1 := by
    dsimp only [u8At]; rw [getD_set_ne_b rfl, getD_set_ne_b rfl, getD_set_ne_b rfl]; exact h14
  rw [h14_0] at hL
  have hany0 : ∀ k, anyAt (k + 1) = sEmitOr (anyAt k).1 (anyAt k).2 (f7 k) := fun k => by
    dsimp only [anyAt]; rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, sEmitAny_snoc]
  have hany_spec : ∀ k, (anyAt k).1.length = gs7.length + 4 * k ∧
      (anyAt k).2 = (if k = 0 then 0 else gs7.length + 4 * k - 1) :=
    fun k => ⟨(sEmitAny_map_range gs7 k f7).2.2, (sEmitAny_map_range gs7 k f7).2.1⟩
  have hlenL := (hany_spec L).1
  have h2L := (hany_spec L).2
  have h2L1 := (hany_spec (L + 1)).2
  have hgL_le : (anyAt L).1.length ≤ B := by omega
  have hwL_le : (anyAt L).2 ≤ B := by rw [h2L]; split_ifs <;> omega
  have hbL_le : base7 + 3 * L ≤ B := by omega
  have hW_le : W ≤ B := by omega
  set uL := (u8At L).set 20 L
  have huL_sum : uL.sum ≤ u.sum + 4 * B + 4 := by
    have hs := sum_set_le_of 20 (sum_set3_le_of 1 18 17 (le_refl u.sum) hgL_le hwL_le hbL_le) (by omega : L ≤ B)
    change uL.sum ≤ _ at hs; omega
  have hbody := bPassR8Body_runs emit (B := B) (W := W) (L := L) (base7 := base7) (wAccIn := (anyAt L).2)
    (x := x) (hdr := hdr) (g := (anyAt L).1) (u := uL) (peak := peak)
    ((((hc.mono_b rfl).set_lt_b rfl _).set_lt_b rfl _).set_lt_b rfl _ |>.set_lt_b rfl L)
    (by dsimp only [uL, u8At]; rw [getD_set_ne_b rfl, getD_set_ne_b rfl, getD_set_ne_b rfl]; exact getD_set_same32 hc.1 rfl _)
    (by dsimp only [uL, u8At]; rw [getD_set_ne_b rfl, getD_set_ne_b rfl, getD_set_ne_b rfl, getD_set_ne_b rfl]; exact hp.r2)
    (by dsimp only [uL, u8At]; rw [getD_set_ne_b rfl, getD_set_ne_b rfl, getD_set_ne_b rfl, getD_set_ne_b rfl]; exact hp.r10)
    (by dsimp only [uL, u8At]; rw [getD_set_ne_b rfl]; exact getD_set_same32 (by simp [hc.1]) rfl _)
    (by dsimp only [uL, u8At]; rw [getD_set_ne_b rfl, getD_set_ne_b rfl]; exact getD_set_same32 (by simp [hc.1]) rfl _)
    (getD_set_same32 (by simp [u8At, hc.1]) rfl L)
    (by omega) (by omega) hwL_le (by omega) (by omega)
  change SRuns 32 x (bPassR8Body emit) uL (BuilderOut emit hdr (anyAt L).1) (7 * GateStep B) peak
    (((uL.set 1 (sEmitOr (anyAt L).1 (anyAt L).2 (f7 L)).1.length).set 18
      (sEmitOr (anyAt L).1 (anyAt L).2 (f7 L)).2).set 17 (base7 + 3 * (L + 1)))
    (BuilderOut emit hdr (sEmitOr (anyAt L).1 (anyAt L).2 (f7 L)).1) at hbody
  rw [← hany0 L] at hbody
  have hst_eq : (((uL.set 1 (anyAt (L + 1)).1.length).set 18 (anyAt (L + 1)).2).set 17 (base7 + 3 * (L + 1))) =
      (u8At (L + 1)).set 20 L := by
    dsimp only [uL, u8At]
    rw [list_set_comm_ne_b _ (i := 20) (j := 1) rfl, list_set_comm_ne_b _ (i := 17) (j := 1) rfl,
      list_set_comm_ne_b _ (i := 18) (j := 1) rfl, List.set_set,
      list_set_comm_ne_b _ (i := 20) (j := 18) rfl, list_set_comm_ne_b _ (i := 17) (j := 18) rfl, List.set_set,
      list_set_comm_ne_b _ (i := 20) (j := 17) rfl, List.set_set]
  rw [hst_eq] at hbody
  have hlenL1 := (hany_spec (L + 1)).1
  have hw_out_le : (anyAt (L + 1)).2 ≤ B := by rw [h2L1]; split_ifs <;> omega
  have hsum_end : ((u8At (L + 1)).set 20 L).sum + 1 ≤ peak := by
    have hs := sum_set_le_of 20 (sum_set3_le_of 1 18 17 (le_refl u.sum)
      (by omega : (anyAt (L + 1)).1.length ≤ B) hw_out_le (by omega : base7 + 3 * (L + 1) ≤ B + 2))
      (by omega : L ≤ B)
    dsimp only [u8At]; omega
  exact ⟨hbody, hsum_end⟩

private theorem bPassSuffix89_runs (emit : Bool) {B W T w4 base7 : Nat}
    {x hdr : Word} {r7w : List Nat} {gs7 : List sGateT} {u : List Nat} {peak : Nat}
    (hc : CleanFrom 16 u) (hp : RepParams x W T u)
    (h1 : u.getD 1 0 = gs7.length) (h11 : u.getD 11 0 = w4)
    (h14 : u.getD 14 0 = W + 1) (h15 : u.getD 15 0 = base7)
    (hr7w : r7w = (List.range (W + 1)).map
      (fun L => if 0 < W ∧ L = W then base7 + 3 * W else base7 + 3 * L + 1))
    (hw4_le : w4 ≤ B) (hbase_le : base7 + 3 * W + 1 ≤ B)
    (hgs7_le : gs7.length + 4 * (W + 1) + 2 ≤ B)
    (hsum : u.sum + 14 * B + 32 ≤ peak) :
    let r8 := sEmitAny gs7 r7w
    let r9 := sEmitAnd r8.1 w4 r8.2
    ∃ u_out,
      SRuns 32 x (bPassSuffix89 emit) u (BuilderOut emit hdr gs7)
        ((8 * W + 13) * GateStep B) peak u_out (BuilderOut emit hdr r9.1) ∧
      CleanFrom 12 u_out ∧
      RepParams x W T u_out ∧
      u_out.getD 1 0 = r9.1.length ∧
      u_out.getD 11 0 = r9.2 := by
  have hgs_pos := gateStep_ge_200 B
  let f7 : Nat → Nat := fun L => if 0 < W ∧ L = W then base7 + 3 * W else base7 + 3 * L + 1
  let anyAt : Nat → List sGateT × Nat := fun k => sEmitAny gs7 ((List.range k).map f7)
  have hany0 : anyAt 0 = (gs7, 0) := by simp [anyAt, sEmitAny]
  have hany_spec : ∀ k, (anyAt k).1.length = gs7.length + 4 * k ∧
      (anyAt k).2 = (if k = 0 then 0 else gs7.length + 4 * k - 1) :=
    fun k => ⟨(sEmitAny_map_range gs7 k f7).2.2, (sEmitAny_map_range gs7 k f7).2.1⟩
  have hcp17 := (sCopy32_b (dst := 17) (src := 15) (tmp := 29)
    (x := x) (u := u) (out := BuilderOut emit hdr gs7) (peak := peak)
    hc.1 rfl (hc.getD_zero_b rfl rfl) (by rw [h15]; omega)).mono_s
    (show 4 + 3 * u.getD 15 0 ≤ GateStep B by rw [h15, gateStep_eq]; omega)
  rw [h15] at hcp17
  let u8At : Nat → List Nat := fun k => (((u.set 1 (anyAt k).1.length).set 18 (anyAt k).2).set 17 (base7 + 3 * k))
  let out8At : Nat → Word := fun k => BuilderOut emit hdr (anyAt k).1
  have hu8_0 : u.set 17 base7 = u8At 0 := by
    dsimp only [u8At]; rw [hany0]; dsimp only
    rw [set_eq_self_of_getD (hc.1 ▸ nat_lt_of_ble rfl) h1,
        set_eq_self_of_getD (hc.1 ▸ nat_lt_of_ble rfl) (hc.getD_zero_b rfl rfl)]; simp
  rw [hu8_0] at hcp17
  have hu8_14 : (u8At 0).getD 14 0 = W + 1 := by
    dsimp only [u8At]; rw [getD_set_ne_b rfl, getD_set_ne_b rfl, getD_set_ne_b rfl]; exact h14
  have hinv8 : ∀ k ≤ (u8At 0).getD 14 0,
      (u8At k).length = 32 ∧ (u8At k).getD 20 0 = 0 ∧ (u8At k).getD 14 0 = (u8At 0).getD 14 0 := fun k _ =>
    ⟨by simp [u8At, hc.1],
      by dsimp only [u8At]; rw [getD_set_ne_b rfl, getD_set_ne_b rfl, getD_set_ne_b rfl]; exact hc.getD_zero_b rfl rfl,
      by dsimp only [u8At]; rw [getD_set_ne_b rfl, getD_set_ne_b rfl, getD_set_ne_b rfl, h14, hu8_14]⟩
  have hR8 := bForRangeClean_runs (idx := 20) (bound := 14) (x := x) (Bbody := bPassR8Body emit)
    (c_step := 7 * GateStep B) (peak := peak) (nat_lt_of_ble rfl) (nat_lt_of_ble rfl) (nat_ne_of_beq rfl)
    u8At out8At rfl hinv8 hcp17.sum_out (pass89_r8_step emit hc hp h14 hbase_le hgs7_le hsum)
  dsimp only [out8At] at hR8; rw [hany0, hu8_14] at hR8
  set r8 := sEmitAny gs7 r7w
  have hany_eq_r8 : anyAt (W + 1) = r8 := by dsimp only [anyAt, r8, f7]; rw [hr7w]
  have hu8_end_eq : u8At (W + 1) = (((u.set 1 r8.1.length).set 18 r8.2).set 17 (base7 + 3 * (W + 1))) := by
    dsimp only [u8At]; rw [hany_eq_r8]
  rw [hany_eq_r8, hu8_end_eq] at hR8
  have hR8' := hR8.mono_s ((mul_gs_add2_mono (k := 7) (Nat.le_refl (W + 1))).trans_eq
    (by rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc]))
  have hr8_1 : r8.1.length = gs7.length + 4 * (W + 1) := hany_eq_r8 ▸ (hany_spec (W + 1)).1
  have hr8_2 : r8.2 = gs7.length + 4 * (W + 1) - 1 := by rw [← hany_eq_r8, (hany_spec (W + 1)).2]; simp
  set u8 := (((u.set 1 r8.1.length).set 18 r8.2).set 17 (base7 + 3 * (W + 1)))
  have hu8_c19 : CleanFrom 19 u8 := (((hc.mono_b rfl).set_lt_b rfl _).set_lt_b rfl _).set_lt_b rfl _
  have hu8_sum : u8.sum ≤ u.sum + 3 * B + 3 := by
    have s1 := sum_set_le_add u 1 r8.1.length
    have s2 := sum_set_le_add (u.set 1 r8.1.length) 18 r8.2
    have s3 := sum_set_le_add ((u.set 1 r8.1.length).set 18 r8.2) 17 (base7 + 3 * (W + 1))
    dsimp only [u8]; omega
  have hu8_11 : u8.getD 11 0 = w4 := by
    dsimp only [u8]; rw [getD_set_ne_b rfl, getD_set_ne_b rfl, getD_set_ne_b rfl]; exact h11
  have hu8_18 : u8.getD 18 0 = r8.2 := by
    dsimp only [u8]; rw [getD_set_ne_b rfl]; exact getD_set_same32 (by simp [hc.1]) rfl _
  have hand := bEmitAnd_runs emit (B := B) (.regAdd 11 0) (.regAdd 18 0) (safe_regAdd_b rfl) (safe_regAdd_b rfl)
    (x := x) (hdr := hdr) (gs := r8.1) (u := u8) (peak := peak) (hu8_c19.mono_b rfl)
    (by dsimp only [u8]; rw [getD_set_ne_b rfl, getD_set_ne_b rfl]; exact getD_set_same32 hc.1 rfl _)
    (by dsimp only [WireExpr.eval]; rw [hu8_11]; omega)
    (by dsimp only [WireExpr.eval]; rw [hu8_18]; omega) (by omega)
  dsimp only [WireExpr.eval] at hand; rw [hu8_11, hu8_18, Nat.add_zero, Nat.add_zero] at hand
  set r9 := sEmitAnd r8.1 w4 r8.2
  have hr9_1 : r9.1.length = r8.1.length + 1 := (sEmitAnd_len r8.1 w4 r8.2).1
  have hr9_2 : r9.2 = r8.1.length := (sEmitAnd_len r8.1 w4 r8.2).2
  set u9 := u8.set 1 r9.1.length
  have hu9_sum : u9.sum ≤ u.sum + 4 * B + 3 := by have := sum_set_le_add u8 1 r9.1.length; dsimp only [u9]; omega
  have hu9_1 : u9.getD 1 0 = r9.1.length := getD_set_same32 hu8_c19.1 rfl _
  have hcp11 := sCopy32_b (dst := 11) (src := 1) (tmp := 29) (x := x) (u := u9) (out := BuilderOut emit hdr r9.1) (peak := peak)
    hand.len_out rfl (by dsimp only [u9]; rw [getD_set_ne_b rfl]; exact hu8_c19.getD_zero_b rfl rfl) (by rw [hu9_1]; omega)
  rw [hu9_1] at hcp11
  have hs_cp11 := sum_set_le_add u9 11 r9.1.length
  have hdec11 := sDecOne32_b (j := 11) (x := x) (u := u9.set 11 r9.1.length) (out := BuilderOut emit hdr r9.1) (peak := peak)
    hcp11.len_out rfl (by omega)
  rw [getD_set_same32 hand.len_out rfl, List.set_set] at hdec11
  rw [show r9.1.length - 1 = r9.2 by omega] at hdec11
  have hr9_part := (sSeq_runs hand (sSeq_runs hcp11 hdec11)).mono_s
    (show GateStep B + ((4 + 3 * r9.1.length) + 1) ≤ 2 * GateStep B by rw [gateStep_eq]; omega)
  set ua := u9.set 11 r9.2
  have hc12 := sClear32_b (j := 12) (x := x) (u := ua) (out := BuilderOut emit hdr r9.1)
    (peak := peak) hr9_part.len_out rfl hr9_part.sum_out
  have hc13 := sClear32_b (j := 13) (x := x) (u := ua.set 12 0) (out := BuilderOut emit hdr r9.1)
    (peak := peak) hc12.len_out rfl hc12.sum_out
  have hc14 := sClear32_b (j := 14) (x := x) (u := (ua.set 12 0).set 13 0)
    (out := BuilderOut emit hdr r9.1) (peak := peak) hc13.len_out rfl hc13.sum_out
  have hc15 := sClear32_b (j := 15) (x := x) (u := ((ua.set 12 0).set 13 0).set 14 0)
    (out := BuilderOut emit hdr r9.1) (peak := peak) hc14.len_out rfl hc14.sum_out
  have hc17 := sClear32_b (j := 17) (x := x) (u := (((ua.set 12 0).set 13 0).set 14 0).set 15 0)
    (out := BuilderOut emit hdr r9.1) (peak := peak) hc15.len_out rfl hc15.sum_out
  have hc18 := sClear32_b (j := 18) (x := x)
    (u := ((((ua.set 12 0).set 13 0).set 14 0).set 15 0).set 17 0)
    (out := BuilderOut emit hdr r9.1) (peak := peak) hc17.len_out rfl hc17.sum_out
  have hclrs := (sSeq_runs hc12 (sSeq_runs hc13 (sSeq_runs hc14 (sSeq_runs hc15 (sSeq_runs hc17 hc18))))).mono_s
    (show 1 + (1 + (1 + (1 + (1 + 1)))) ≤ GateStep B by omega)
  set u_out := (((((ua.set 12 0).set 13 0).set 14 0).set 15 0).set 17 0).set 18 0
  have hall := sSeq_runs (sSeq_runs hcp17 hR8') (sSeq_runs hr9_part hclrs)
  have hp_out : RepParams x W T u_out := by
    refine ((((((hp.set_ne_b rfl _).set_ne_b rfl _).set_ne_b rfl _).set_ne_b rfl _).set_ne_b
      rfl _).set_ne_b rfl _).set_ne_b rfl _ |>.set_ne_b rfl _ |>.set_ne_b rfl _ |>.set_ne_b rfl _
      |>.set_ne_b rfl _
  exact ⟨u_out, hall.mono_s (le_of_eq (suffix89_final_cost W B)), suffix89_clean12 hc _ _ _ _ _, hp_out,
    (getD_set5_ne_b rfl rfl rfl rfl rfl ..).trans ((getD_set2_ne_b rfl rfl ..).trans hu9_1),
    (getD_set5_ne_b rfl rfl rfl rfl rfl ..).trans ((getD_set_ne_b rfl _).trans (getD_set_same32 hand.len_out rfl _))⟩

attribute [irreducible] bPassSuffix89

private theorem sCompileVerifierTuple_spec (Q : Nat) (accTable : List Bool)
    (leadsTable : List (List Nat)) (opTable : List (List Bool))
    (c_V k_V c_w k_w : Nat) (x : Word)
    {W' P' T' : Nat}
    {r1' r2' r3' : List sGateT × List Nat}
    {r4' : List sGateT × Nat}
    {r5' : List sGateT × (sWireState × List Nat)}
    {r6' : List sGateT × Nat}
    {accWires' : List Nat}
    {r7' : List sGateT × List Nat}
    {r8' r9' : List sGateT × Nat}
    (hW' : W' = c_w * (x.length + 1) ^ k_w)
    (hP' : P' = 2 * x.length + 1)
    (hT' : T' = c_V * (P' + W' + 1) ^ k_V)
    (hr1' : r1' = sEmitList sBaseGates (List.range W') (sEmitInput (2 * W')))
    (hr2' : r2' = sEmitList r1'.1 (List.range W') fun g i => sEmitInput (2 * W') g (W' + i))
    (hr3' : r3' = sEmitList r2'.1 (List.range (W' - 1)) fun g i =>
      let s1 := sEmitNot g (r2'.2.getD i 0)
      let s2 := sEmitAnd s1.1 (r2'.2.getD (i + 1) 0) s1.2
      sEmitNot s2.1 s2.2)
    (hr4' : r4' = sEmitAll r3'.1 r3'.2)
    (hr5' : r5' = ((sTableauIterStep Q accTable leadsTable opTable T')^[T']) (r4'.1, (sWst0 Q x W' T', [])))
    (hr6' : r6' = sEmitAcceptFromTable Q accTable r5'.1 r5'.2.1.1 r5'.2.1.2.1.2.1 r5'.2.1.2.2.2.1)
    (hacc' : accWires' = r5'.2.2 ++ [r6'.2])
    (hr7' : r7' = sEmitList r6'.1 (List.range (W' + 1)) fun g L =>
      let rSel :=
        if W' = 0 then sEmitAnd g 1 1
        else if L = 0 then sEmitNot g (r2'.2.getD 0 0)
        else if L < W' then
          let gn := sEmitNot g (r2'.2.getD L 0)
          sEmitAnd gn.1 (r2'.2.getD (L - 1) 0) gn.2
        else sEmitAnd g (r2'.2.getD (W' - 1) 0) 1
      let tL := c_V * (P' + L + 1) ^ k_V
      sEmitAnd rSel.1 rSel.2 (accWires'.getD tL 0))
    (hr8' : r8' = sEmitAny r7'.1 r7'.2)
    (hr9' : r9' = sEmitAnd r8'.1 r4'.2 r8'.2) :
    sCompileVerifierTuple Q accTable leadsTable opTable c_V k_V c_w k_w x = (2 * W', (r9'.1, r9'.2)) := by
  delta sCompileVerifierTuple
  extract_lets W pre P T M vc r1 r2 r3 r4 initSyms wTape₀ qTape₀ stateHot₀ wst₀ r5 r6 accWires r7 r8 r9
  have qW : W = W' := hW'.symm
  have qP : P = P' := (pre_length_eq x).trans hP'.symm
  have qT : T = T' := by dsimp only [T]; rw [qP, qW, hT']
  have qvc : vc = 2 * W' := by dsimp only [vc]; rw [qW]
  have q1 : r1 = r1' := by dsimp only [r1]; rw [qvc, qW, hr1']
  have q2 : r2 = r2' := by dsimp only [r2]; rw [qvc, q1, qW, hr2']
  have q3 : r3 = r3' := by dsimp only [r3]; rw [q2, qW, hr3']
  have q4 : r4 = r4' := by dsimp only [r4]; rw [q3, hr4']
  have qwst : wst₀ = sWst0 Q x W' T' := by
    dsimp only [wst₀, stateHot₀, wTape₀, qTape₀, initSyms, M, P, pre, r2, r1, vc]
    rw [qW, qT]
    exact sCompileVerifierTuple_wst0_eq Q x W' T'
  have q5 : r5 = r5' := by dsimp only [r5]; rw [qT, q4, qwst, hr5']
  have q6 : r6 = r6' := by dsimp only [r6]; rw [q5, hr6']
  have qacc : accWires = accWires' := by dsimp only [accWires]; rw [q5, q6, hacc']
  have q7 : r7 = r7' := by dsimp only [r7]; rw [q6, q2, qacc, qP, qW, hr7']
  have q8 : r8 = r8' := by dsimp only [r8]; rw [q7, hr8']
  have q9 : r9 = r9' := by dsimp only [r9]; rw [q8, q4, hr9']
  rw [qvc, q9]

attribute [irreducible] sCompileVerifierTuple

private def passBound (Q xlen W T : Nat) : Nat :=
  let M := (2 * xlen + 1) + W + T + 1
  T * iterStepGates Q T M + accGates Q + 14 * M + 16

private def passSteps (Q k_V xlen W T : Nat) : Nat :=
  let P := 2 * xlen + 1
  let M := P + W + T + 1
  let B := passBound Q xlen W T
  let PWK := (P + W + 2) ^ (k_V + 1)
  (W + 1) * ((k_V + 2) * (22 * PWK) + (T + 16) * GateStep B) +
    (22 * W + T * (iterCostUnits Q T M + 2) + 60 + 20 * ((Q + 1) * 9)) * GateStep B

private def bPass (Q : Nat) (accTable : List Bool)
    (leadsTable : List (List Nat)) (opTable : List (List Bool))
    (c_V k_V : Nat) (emit : Bool) : OBlock 1 :=
  (bPassPrefix emit).seq
    ((bPassTableau Q accTable leadsTable opTable emit).seq
      ((bPassSuffix67 Q accTable c_V k_V emit).seq (bPassSuffix89 emit)))

private theorem bPass_arith_bounds {Q W T M B g4 g5 g6 g7 g8 g9 : Nat}
    (hB : T * iterStepGates Q T M + accGates Q + 14 * M + 16 = B)
    (hWM : W + 2 ≤ M) (hTM : T ≤ M) (hg4 : g4 ≤ 2 + 6 * W)
    (hg5 : g5 = g4 + T * iterStepGates Q T M)
    (hg6 : g6 = g5 + accGates Q)
    (hg7 : g7 ≤ g6 + 3 * W + 2)
    (hg8 : g8 = g7 + 4 * (W + 1))
    (hg9 : g9 = g8 + 1) :
    2 * W ≤ B ∧ g9 ≤ B ∧ g8 ≤ B := by
  have : 2 * W ≤ 2 * M := Nat.mul_le_mul_left 2 (by omega)
  have : 2 + 6 * W ≤ 6 * M := by omega
  omega

private theorem bPass_arith_sum_19 {s u67s W M B g7 w4 g4 isg Q T : Nat}
    (hadd : s ≤ u67s + (W + 1))
    (hsz : u67s ≤ 10 * M + 3 * B + 1 + g7 + w4 + g4 + isg + 0)
    (hB : T * iterStepGates Q T M + accGates Q + 14 * M + 16 = B)
    (hg7 : g7 ≤ B) (hw4 : w4 ≤ B) (hg4 : g4 ≤ B) (hisg : isg ≤ B)
    (hWM : W + 2 ≤ M) :
    s ≤ 19 * B := by omega

private theorem bPass_arith_isg_le {Q T M B : Nat}
    (hB : T * iterStepGates Q T M + accGates Q + 14 * M + 16 = B) :
    (if T = 0 then 0 else iterStepGates Q T M) ≤ B := by
  split_ifs with hT0
  · exact Nat.zero_le B
  · have h1T : 1 ≤ T := Nat.pos_of_ne_zero hT0
    have := Nat.mul_le_mul_right (iterStepGates Q T M) h1T
    rw [Nat.one_mul] at this
    omega

private theorem bPass_arith_s89_bnd {Q W T M B g4 g5 g6 g7 : Nat}
    (hB : T * iterStepGates Q T M + accGates Q + 14 * M + 16 = B)
    (hWM : W + 2 ≤ M) (hg4 : g4 ≤ 2 + 6 * W)
    (hg5 : g5 = g4 + T * iterStepGates Q T M)
    (hg6 : g6 = g5 + accGates Q)
    (hg7 : g7 ≤ g6 + 3 * W + 2) :
    g6 + 3 * W + 1 ≤ B ∧ g7 + 4 * (W + 1) + 2 ≤ B := by
  omega

private theorem bPass_arith_s67_peak {B PWK peak : Nat}
    (hpeak : 80 * B + 6 * PWK + 200 ≤ peak) :
    70 * B + 6 * PWK + 128 ≤ peak := by
  omega

private theorem bPass_arith_s89_peak {B PWK peak : Nat}
    (hpeak : 80 * B + 6 * PWK + 200 ≤ peak) :
    ∀ {u67_sum : Nat}, u67_sum ≤ 19 * B → u67_sum + 14 * B + 32 ≤ peak := by
  intro u67_sum hu; omega

private theorem bPass_arith_cost {Q W T M B PWK k_V : Nat} :
    (14 * W + 10) * GateStep B +
      ((T * (iterCostUnits Q T M + 2) + 2) * GateStep B +
        (((W + 1) * ((k_V + 2) * (22 * PWK) + (T + 16) * GateStep B) +
          (34 + 20 * ((Q + 1) * 9)) * GateStep B) +
        (8 * W + 13) * GateStep B)) ≤
      (W + 1) * ((k_V + 2) * (22 * PWK) + (T + 16) * GateStep B) +
        (22 * W + T * (iterCostUnits Q T M + 2) + 60 + 20 * ((Q + 1) * 9)) * GateStep B := by
  set X := (W + 1) * ((k_V + 2) * (22 * PWK) + (T + 16) * GateStep B)
  set U := T * (iterCostUnits Q T M + 2)
  set C := 20 * ((Q + 1) * 9)
  set G := GateStep B
  calc (14 * W + 10) * G + ((U + 2) * G + ((X + (34 + C) * G) + (8 * W + 13) * G))
      = X + ((14 * W + 10) + (U + 2) + (34 + C) + (8 * W + 13)) * G := by ring
    _ ≤ X + (22 * W + U + 60 + C) * G := Nat.add_le_add_left (Nat.mul_le_mul_right G (by omega)) X

private theorem bPass_u67_sum {Q W T M B w4 r4l r6l r7l : Nat}
    {x : Word} {u67 : List Nat}
    (hB : T * iterStepGates Q T M + accGates Q + 14 * M + 16 = B)
    (hM : M = 2 * x.length + 1 + W + T + 1)
    (hWM : W + 2 ≤ M)
    (hc16 : CleanFrom 16 u67) (hp : RepParams x W T u67)
    (h1 : u67.getD 1 0 = r7l) (h11 : u67.getD 11 0 = w4) (h12 : u67.getD 12 0 = r4l)
    (h13 : u67.getD 13 0 = (if T = 0 then 0 else iterStepGates Q T M))
    (h14 : u67.getD 14 0 = W + 1) (h15 : u67.getD 15 0 = r6l)
    (hr6_bnd : r6l + 3 * W + 1 ≤ B) (hr7_B : r7l ≤ B) (hw4_B : w4 ≤ B) (hr4_B : r4l ≤ B)
    (hisg_B : (if T = 0 then 0 else iterStepGates Q T M) ≤ B) :
    u67.sum ≤ 19 * B := by
  set u67z := u67.set 14 0
  have hz_wb : RepWstBounded B u67z :=
    ⟨by dsimp [u67z]; rw [getD_set_same32 hc16.1 rfl]; exact Nat.zero_le 1,
     by dsimp [u67z]; rw [getD_set_ne_b rfl, h15]; omega,
     by dsimp [u67z]; rw [getD_set_ne_b rfl, hc16.getD_zero_b rfl rfl]; exact Nat.zero_le B,
     by dsimp [u67z]; rw [getD_set_ne_b rfl, hc16.getD_zero_b rfl rfl]; exact Nat.zero_le B⟩
  have hsz := repParams_clean19_sum ((hc16.set_lt_b rfl 0).mono_b rfl) (hp.set_ne_b rfl 0) hz_wb
  have hz1 : u67z.getD 1 0 = r7l := (getD_set_ne_b rfl _).trans h1
  have hz11 : u67z.getD 11 0 = w4 := (getD_set_ne_b rfl _).trans h11
  have hz12 : u67z.getD 12 0 = r4l := (getD_set_ne_b rfl _).trans h12
  have hz13 : u67z.getD 13 0 = (if T = 0 then 0 else iterStepGates Q T M) := (getD_set_ne_b rfl _).trans h13
  have hz18 : u67z.getD 18 0 = 0 := (getD_set_ne_b rfl _).trans (hc16.getD_zero_b rfl rfl)
  rw [hz1, hz11, hz12, hz13, hz18, ← hM] at hsz
  have hadd := sum_set_le_add u67z 14 (W + 1)
  rw [show u67z.set 14 (W + 1) = u67 from by dsimp [u67z]; rw [List.set_set]; exact set_eq_self_of_getD (by simp [hc16.1]) h14] at hadd
  exact bPass_arith_sum_19 hadd hsz hB hr7_B hw4_B hr4_B hisg_B hWM

private theorem bPass_arith_setup {Q W T M B PWK peak uSum r4l r5l : Nat}
    (hB : T * iterStepGates Q T M + accGates Q + 14 * M + 16 = B)
    (hWM : W + 2 ≤ M) (hTM : T ≤ M) (hhu : uSum ≤ 10 * M)
    (hr4 : r4l ≤ 2 + 6 * W) (hr5 : r5l = r4l + T * iterStepGates Q T M)
    (hpeak : 80 * B + 6 * PWK + 200 ≤ peak) :
    (uSum + 10 * B + 24 ≤ peak) ∧ (2 * M + 2 ≤ B) ∧ (r4l + T * iterStepGates Q T M ≤ B) ∧
    (70 * B + 128 ≤ peak) ∧ (T ≤ B) ∧ (r5l + accGates Q + 3 * W + 6 ≤ B) ∧ (r4l ≤ B) := by
  omega

private theorem bPass_runs (Q : Nat) (accTable : List Bool)
    (leadsTable : List (List Nat)) (opTable : List (List Bool))
    (c_V k_V c_w k_w : Nat) (emit : Bool)
    {x hdr : Word} {u : List Nat} {peak : Nat}
    (hc : CleanFrom 11 u)
    (hp : RepParams x (c_w * (x.length + 1) ^ k_w)
      (c_V * ((2 * x.length + 1) + (c_w * (x.length + 1) ^ k_w) + 1) ^ k_V) u)
    (h1 : u.getD 1 0 = 0)
    (hpeak :
      let W := c_w * (x.length + 1) ^ k_w
      let P := 2 * x.length + 1
      let T := c_V * (P + W + 1) ^ k_V
      80 * passBound Q x.length W T + 6 * (P + W + 2) ^ (k_V + 1) + 200 ≤ peak) :
    let W := c_w * (x.length + 1) ^ k_w
    let P := 2 * x.length + 1
    let T := c_V * (P + W + 1) ^ k_V
    let B := passBound Q x.length W T
    let tup := sCompileVerifierTuple Q accTable leadsTable opTable c_V k_V c_w k_w x
    ∃ u_out,
      SRuns 32 x (bPass Q accTable leadsTable opTable c_V k_V emit) u hdr
        (passSteps Q k_V x.length W T) peak
        u_out (BuilderOut emit hdr tup.2.1) ∧
      CleanFrom 12 u_out ∧
      RepParams x W T u_out ∧
      u_out.getD 6 0 = tup.1 ∧
      u_out.getD 1 0 = tup.2.1.length ∧
      u_out.getD 11 0 = tup.2.2 ∧
      tup.1 ≤ B ∧
      tup.2.1.length ≤ B ∧
      tup.2.2 ≤ B := by
  set W := c_w * (x.length + 1) ^ k_w
  set P := 2 * x.length + 1
  set T := c_V * (P + W + 1) ^ k_V
  set M := P + W + T + 1
  set B := passBound Q x.length W T
  have hB_def : T * iterStepGates Q T M + accGates Q + 14 * M + 16 = B := rfl
  have hWM : W + 2 ≤ M := by dsimp [M, P]; omega
  have hTM : T ≤ M := by dsimp [M]; omega
  have hu_sum : u.sum ≤ 10 * M := by
    have hs := repParams_clean11_sum hc hp
    rw [h1] at hs; change u.sum ≤ 0 + 10 * M at hs; omega
  set r1 := sEmitList sBaseGates (List.range W) (sEmitInput (2 * W))
  have hr1_len : r1.1.length = 2 + W := by
    have h1s := (sEmitList_range_fixed_spec sBaseGates W 1 0 (sEmitInput (2 * W))
      (fun g i _ => sEmitInput_len (2 * W) g i)).1
    rw [sBaseGates_len] at h1s; dsimp only [r1]; omega
  set r2 := sEmitList r1.1 (List.range W) fun g i => sEmitInput (2 * W) g (W + i)
  have hr2_2 : r2.2 = (List.range W).map (fun i => 2 + W + i) := by
    rw [(sEmitList_range_fixed_spec r1.1 W 1 0 _ (fun g i _ => sEmitInput_len (2 * W) g (W + i))).2, hr1_len]
    exact List.map_congr_left fun i _ => by omega
  set r3 := sEmitList r2.1 (List.range (W - 1)) fun g i =>
    let s1 := sEmitNot g (r2.2.getD i 0)
    let s2 := sEmitAnd s1.1 (r2.2.getD (i + 1) 0) s1.2
    sEmitNot s2.1 s2.2
  set r4 := sEmitAll r3.1 r3.2
  have ha0 := bPass_arith_setup hB_def hWM hTM hu_sum (Nat.le_refl (2 + 6 * W)) rfl hpeak
  obtain ⟨u_pre, hpre, hpre_c19, hpre_p, hpre_w, hpre_wb, hpre_1, hpre_11, hpre_12, hpre_13, hpre_18,
      hr4_len_le, hr4_2_le⟩ :=
    bPassPrefix_runs emit (B := B) (Q := Q) (x := x) (hdr := hdr) (W := W) (T := T) (u := u) (peak := peak)
      hc hp (by dsimp [M, P] at *; omega) ha0.2.1 (by dsimp [M, P] at *; omega)
  dsimp only at hpre hpre_1 hpre_11 hr4_len_le hr4_2_le
  have ha1 := bPass_arith_setup hB_def hWM hTM hu_sum hr4_len_le rfl hpeak
  obtain ⟨u_tab, htab, htab_c19, htab_p, htab_w, htab_wb, htab_1, htab_11, htab_12, htab_13, htab_18,
      hr5_len, hr5_acc⟩ :=
    bPassTableau_runs Q accTable leadsTable opTable emit (B := B) (w4 := r4.2)
      (x := x) (hdr := hdr) (W := W) (T := T) (gs4 := r4.1) (u := u_pre) (peak := peak)
      hpre_c19 hpre_p hpre_w hpre_wb hpre_1 hpre_11 hpre_12 hpre_13 hpre_18 hr4_2_le
      ha1.2.2.1 ha1.2.2.2.1
  set r5 := ((sTableauIterStep Q accTable leadsTable opTable T)^[T]) (r4.1, (sWst0 Q x W T, []))
  have hisg_le : (if T = 0 then 0 else iterStepGates Q T M) ≤ B := bPass_arith_isg_le hB_def
  have ha2 := bPass_arith_setup hB_def hWM hTM hu_sum hr4_len_le hr5_len hpeak
  obtain ⟨u67, hs67, h67_c16, h67_p, h67_1, h67_11, h67_12, h67_13, h67_14, h67_15, hr7_len_le, hr7_2⟩ :=
    bPassSuffix67_runs Q accTable c_V k_V emit (B := B) (W := W) (T := T)
      (w4 := r4.2) (g4 := r4.1.length) (isg := iterStepGates Q T M)
      (x := x) (hdr := hdr) (r2w := r2.2) (r5_wst := r5.2.1) (r5_acc := r5.2.2) (gs5 := r5.1)
      (u := u_tab) (peak := peak)
      htab_c19 htab_p htab_w htab_wb htab_1 htab_11 htab_12 htab_13 htab_18 hr2_2 hr5_acc
      hr5_len rfl hr4_2_le ha2.2.2.2.2.1 hisg_le ha2.2.2.2.2.2.1 (bPass_arith_s67_peak hpeak)
  dsimp only at hs67 h67_1 h67_15 hr7_len_le hr7_2
  set r6 := sEmitAcceptFromTable Q accTable r5.1 r5.2.1.1 r5.2.1.2.1.2.1 r5.2.1.2.2.2.1
  set accWires := r5.2.2 ++ [r6.2]
  set r7 := sEmitList r6.1 (List.range (W + 1)) fun g L =>
    let rSel :=
      if W = 0 then sEmitAnd g 1 1
      else if L = 0 then sEmitNot g (r2.2.getD 0 0)
      else if L < W then
        let gn := sEmitNot g (r2.2.getD L 0)
        sEmitAnd gn.1 (r2.2.getD (L - 1) 0) gn.2
      else sEmitAnd g (r2.2.getD (W - 1) 0) 1
    let tL := c_V * (P + L + 1) ^ k_V
    sEmitAnd rSel.1 rSel.2 (accWires.getD tL 0)
  have hr6_len : r6.1.length = r5.1.length + accGates Q :=
    (sEmitAcceptFromTable_len Q accTable r5.1 r5.2.1.1 r5.2.1.2.1.2.1 r5.2.1.2.2.2.1).1
  have hs89_bnds := bPass_arith_s89_bnd hB_def hWM hr4_len_le hr5_len hr6_len hr7_len_le
  have hr8_len : (sEmitAny r7.1 r7.2).1.length = r7.1.length + 4 * (W + 1) := by
    have h := (sEmitAny_map_range r7.1 (W + 1)
      (fun L => if 0 < W ∧ L = W then r6.1.length + 3 * W else r6.1.length + 3 * L + 1)).2.2
    rwa [hr7_2]
  set r8 := sEmitAny r7.1 r7.2
  set r9 := sEmitAnd r8.1 r4.2 r8.2
  have hbnd_tup : 2 * W ≤ B ∧ r9.1.length ≤ B ∧ r9.2 ≤ B :=
    let hb := bPass_arith_bounds hB_def hWM hTM hr4_len_le hr5_len hr6_len hr7_len_le hr8_len
      (sEmitAnd_len r8.1 r4.2 r8.2).1
    ⟨hb.1, hb.2.1, (sEmitAnd_len r8.1 r4.2 r8.2).2 ▸ hb.2.2⟩
  have hu67_sum : u67.sum ≤ 19 * B :=
    bPass_u67_sum hB_def rfl hWM h67_c16 h67_p h67_1 h67_11 h67_12 h67_13 h67_14 h67_15
      hs89_bnds.1 (le_trans (Nat.le_add_right _ (4 * (W + 1) + 2)) hs89_bnds.2) hr4_2_le ha2.2.2.2.2.2.2 hisg_le
  obtain ⟨u_out, hs89, hout_c12, hout_p, hout_1, hout_11⟩ :=
    bPassSuffix89_runs emit (B := B) (W := W) (T := T) (w4 := r4.2) (base7 := r6.1.length)
      (x := x) (hdr := hdr) (r7w := r7.2) (gs7 := r7.1) (u := u67) (peak := peak)
      h67_c16 h67_p h67_1 h67_11 h67_14 h67_15 hr7_2 hr4_2_le
      hs89_bnds.1 hs89_bnds.2 (bPass_arith_s89_peak hpeak hu67_sum)
  have htup_eq : sCompileVerifierTuple Q accTable leadsTable opTable c_V k_V c_w k_w x = (2 * W, (r9.1, r9.2)) :=
    sCompileVerifierTuple_spec Q accTable leadsTable opTable c_V k_V c_w k_w x
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hall := sSeq_runs hpre (sSeq_runs htab (sSeq_runs hs67 hs89))
  refine ⟨u_out, ?_, hout_c12, hout_p, htup_eq ▸ hout_p.r6, htup_eq ▸ hout_1, htup_eq ▸ hout_11,
    htup_eq ▸ hbnd_tup.1, htup_eq ▸ hbnd_tup.2.1, htup_eq ▸ hbnd_tup.2.2⟩
  change SRuns 32 x (bPass Q accTable leadsTable opTable c_V k_V emit) u hdr (passSteps Q k_V x.length W T) peak
    u_out (BuilderOut emit hdr (sCompileVerifierTuple Q accTable leadsTable opTable c_V k_V c_w k_w x).2.1)
  rw [htup_eq]; exact hall.mono_s bPass_arith_cost

attribute [irreducible] bPass

private def bEmitHeaderAndReset : OBlock 1 :=
  (sEmitUnary 32 6 31).seq
    ((sEmitUnary 32 1 31).seq
      ((sEmitUnary 32 11 31).seq
        ((clearSlot 35 1).seq (clearSlot 35 11))))

private theorem bEmitHeaderAndReset_runs {B W T v6 v1 v11 : Nat} {x : Word} {u : List Nat} {peak : Nat}
    (hc : CleanFrom 12 u) (hp : RepParams x W T u)
    (h6 : u.getD 6 0 = v6) (h1 : u.getD 1 0 = v1) (h11 : u.getD 11 0 = v11)
    (hv6 : v6 ≤ B) (hv1 : v1 ≤ B) (hv11 : v11 ≤ B)
    (hbndM : (2 * x.length + 1) + W + T + 1 ≤ B)
    (hpeak : 20 * B + 16 ≤ peak) :
    ∃ u_hdr,
      SRuns 32 x bEmitHeaderAndReset u []
        (9 * B + 14) peak u_hdr
        (OracleCircuit.unary v6 ++ OracleCircuit.unary v1 ++ OracleCircuit.unary v11) ∧
      CleanFrom 11 u_hdr ∧
      RepParams x W T u_hdr ∧
      u_hdr.getD 1 0 = 0 := by
  have ht31 : u.getD 31 0 = 0 := hc.getD_zero_b rfl rfl
  have hz : ∀ {j}, 12 ≤ j → j < 32 → u.getD j 0 = 0 := fun hj1 hj2 => hc.getD_zero hj1 hj2
  have hu_sum : u.sum ≤ 16 * B := by
    have hs := repParams_clean19_sum (hc.mono_b rfl) hp
      ⟨by rw [hz (by omega) (by omega)]; exact Nat.zero_le 1,
       by rw [hz (by omega) (by omega)], by rw [hz (by omega) (by omega)], by rw [hz (by omega) (by omega)]⟩
    rw [h1, h11, hz (by omega) (by omega), hz (by omega) (by omega), hz (by omega) (by omega)] at hs
    omega
  have emitU : ∀ src v out0, u.getD src 0 = v → v ≤ B → Nat.ble (src + 1) 32 = true → Nat.beq src 31 = false →
      SRuns 32 x (sEmitUnary 32 src 31) u out0 (3 * B + 4) peak u (out0 ++ OracleCircuit.unary v) := by
    intro src v out0 hsrc hv h32 hne
    have h := sEmitUnary_runs (U := 32) (src := src) (tmp := 31) (x := x) (u := u) (out := out0)
      (peak := peak) hc.1 (nat_lt_of_ble h32) (nat_lt_of_ble rfl) (nat_ne_of_beq hne) ht31 (by rw [hsrc]; omega)
    rw [hsrc] at h; exact h.mono_s (by omega)
  have he6 := emitU 6 v6 [] h6 hv6 rfl rfl
  rw [List.nil_append] at he6
  have he1 := emitU 1 v1 (OracleCircuit.unary v6) h1 hv1 rfl rfl
  have he11 := emitU 11 v11 (OracleCircuit.unary v6 ++ OracleCircuit.unary v1) h11 hv11 rfl rfl
  set hdr := OracleCircuit.unary v6 ++ OracleCircuit.unary v1 ++ OracleCircuit.unary v11
  have hc1 := sClear32_b (j := 1) (x := x) (u := u) (out := hdr)
    (peak := peak) hc.1 rfl (by omega)
  have hc11 := sClear32_b (j := 11) (x := x) (u := u.set 1 0) (out := hdr)
    (peak := peak) hc1.len_out rfl hc1.sum_out
  set u_hdr := (u.set 1 0).set 11 0
  have hu_hdr_c11 : CleanFrom 11 u_hdr := (hc.set_zero_any_b rfl).step_set_zero_b rfl
  have hall := sSeq_runs he6 (sSeq_runs he1 (sSeq_runs he11 (sSeq_runs hc1 hc11)))
  refine ⟨u_hdr, hall.mono_s (by omega), hu_hdr_c11,
    (hp.set_ne_b rfl 0).set_ne_b rfl 0,
    by dsimp only [u_hdr]; rw [getD_set_ne_b rfl, getD_set_same32 hc.1 rfl]⟩

attribute [irreducible] bEmitHeaderAndReset

private def transPeak (Q k_V k_w xlen W T : Nat) : Nat :=
  let P := 2 * xlen + 1
  let B := passBound Q xlen W T
  80 * B + 6 * (xlen + 2) ^ (k_w + 1) + 6 * (P + W + 2) ^ (k_V + 1) + 200

private def transCoreSteps (Q c_V k_V c_w k_w xlen : Nat) : Nat :=
  let W := c_w * (xlen + 1) ^ k_w
  let P := 2 * xlen + 1
  let T := c_V * (P + W + 1) ^ k_V
  let M := P + W + T + 1
  let B := passBound Q xlen W T
  let PK := (xlen + 2) ^ (k_w + 1) + (P + W + 2) ^ (k_V + 1)
  ((k_w + k_V + 2) * (44 * PK) + 60 * M + 85) +
    2 * passSteps Q k_V xlen W T + (9 * B + 14)

private def bTransCore (e_V c_V k_V c_w k_w : Nat) : OBlock 1 :=
  let p := decodeProgram e_V
  let Q := p.length
  let accTable := (List.range ((Q + 1) * 9)).map (sIsAcceptCell p)
  let leadsTable := (List.range (Q + 1)).map fun target =>
    (List.range ((Q + 1) * 9)).map fun idx => sCellLeadsToState p (idx / 9) ((idx % 9) / 3) (idx % 3) target
  let opTable := (List.range 10).map fun opIdx =>
    (List.range ((Q + 1) * 9)).map fun idx => sCellHasOp p (idx / 9) ((idx % 9) / 3) (idx % 3) (opIdx + 1)
  (bSetupWT c_V k_V c_w k_w).seq
    (bFinishParams.seq
      ((bPass Q accTable leadsTable opTable c_V k_V false).seq
        (bEmitHeaderAndReset.seq
          (bPass Q accTable leadsTable opTable c_V k_V true))))

private theorem bTransCore_runs (e_V c_V k_V c_w k_w : Nat) (x : Word) :
    let Q := (decodeProgram e_V).length
    let W := c_w * (x.length + 1) ^ k_w
    let P := 2 * x.length + 1
    let T := c_V * (P + W + 1) ^ k_V
    let peak := transPeak Q k_V k_w x.length W T
    ∃ u_fin,
      SRuns 32 x (bTransCore e_V c_V k_V c_w k_w) (x.length :: List.replicate 31 0) []
        (transCoreSteps Q c_V k_V c_w k_w x.length) peak
        u_fin (OracleCircuit.encode (compileOracleVerifier e_V c_V k_V c_w k_w x)) := by
  set p := decodeProgram e_V
  set Q := p.length
  set accTable := (List.range ((Q + 1) * 9)).map (sIsAcceptCell p)
  set leadsTable := (List.range (Q + 1)).map fun target =>
    (List.range ((Q + 1) * 9)).map fun idx => sCellLeadsToState p (idx / 9) ((idx % 9) / 3) (idx % 3) target
  set opTable := (List.range 10).map fun opIdx =>
    (List.range ((Q + 1) * 9)).map fun idx => sCellHasOp p (idx / 9) ((idx % 9) / 3) (idx % 3) (opIdx + 1)
  set W := c_w * (x.length + 1) ^ k_w
  set P := 2 * x.length + 1
  set T := c_V * (P + W + 1) ^ k_V
  set M := P + W + T + 1
  set B := passBound Q x.length W T
  set peak := transPeak Q k_V k_w x.length W T
  have hM_def : P + W + T + 1 = M := rfl
  have hB_def : T * iterStepGates Q T M + accGates Q + 14 * M + 16 = B := rfl
  have hpeak_def : 80 * B + 6 * (x.length + 2) ^ (k_w + 1) + 6 * (P + W + 2) ^ (k_V + 1) + 200 = peak := rfl
  obtain ⟨u1, h1_runs, h1_c10, h1_0, h1_1, h1_2, h1_3, h1_4, h1_5, h1_6, h1_7, h1_8, h1_9, h1_sum⟩ :=
    bSetupWT_runs c_V k_V c_w k_w (x := x) (peak := peak)
      (by change 16 * M + 6 * (x.length + 2) ^ (k_w + 1) + 6 * (P + W + 2) ^ (k_V + 1) ≤ peak; omega)
  obtain ⟨u2, h2_runs, h2_c11, h2_p, h2_1⟩ :=
    bFinishParams_runs (x := x) (W := W) (T := T) (u1 := u1) (peak := peak)
      h1_c10 h1_0 h1_1 h1_2 h1_3 h1_4 h1_5 h1_6 h1_7 h1_8 h1_9 h1_sum
      (by change 20 * M ≤ peak; omega)
  obtain ⟨u_p1, hp1_runs, hp1_c12, hp1_p, hp1_6, hp1_1, hp1_11, htup1_le, htup21_le, htup22_le⟩ :=
    bPass_runs Q accTable leadsTable opTable c_V k_V c_w k_w false
      (x := x) (hdr := []) (u := u2) (peak := peak)
      h2_c11 h2_p h2_1
      (by change 80 * B + 6 * (P + W + 2) ^ (k_V + 1) + 200 ≤ peak; omega)
  set tup := sCompileVerifierTuple Q accTable leadsTable opTable c_V k_V c_w k_w x
  change SRuns 32 x (bPass Q accTable leadsTable opTable c_V k_V false) u2 []
    (passSteps Q k_V x.length W T) peak u_p1 (BuilderOut false [] tup.2.1) at hp1_runs
  rw [builderOut_false [] tup.2.1] at hp1_runs
  obtain ⟨u_hdr, hhdr_runs, hhdr_c11, hhdr_p, hhdr_1⟩ :=
    bEmitHeaderAndReset_runs (B := B) (W := W) (T := T)
      (v6 := tup.1) (v1 := tup.2.1.length) (v11 := tup.2.2)
      (x := x) (u := u_p1) (peak := peak)
      hp1_c12 hp1_p hp1_6 hp1_1 hp1_11 htup1_le htup21_le htup22_le
      (by change M ≤ B; omega) (by omega)
  set hdr := OracleCircuit.unary tup.1 ++ OracleCircuit.unary tup.2.1.length ++ OracleCircuit.unary tup.2.2
  obtain ⟨u_fin, hp2_runs, _, _, _, _, _, _, _, _⟩ :=
    bPass_runs Q accTable leadsTable opTable c_V k_V c_w k_w true
      (x := x) (hdr := hdr) (u := u_hdr) (peak := peak)
      hhdr_c11 hhdr_p hhdr_1
      (by change 80 * B + 6 * (P + W + 2) ^ (k_V + 1) + 200 ≤ peak; omega)
  change SRuns 32 x (bPass Q accTable leadsTable opTable c_V k_V true) u_hdr hdr
    (passSteps Q k_V x.length W T) peak u_fin (BuilderOut true hdr tup.2.1) at hp2_runs
  have hout_eq : BuilderOut true hdr tup.2.1 =
      OracleCircuit.encode (compileOracleVerifier e_V c_V k_V c_w k_w x) := by
    rw [builderOut_true]
    exact (encode_sCompileOracleVerifier e_V c_V k_V c_w k_w x).symm
  rw [hout_eq] at hp2_runs
  have hall := sSeq_runs h1_runs (sSeq_runs h2_runs (sSeq_runs hp1_runs (sSeq_runs hhdr_runs hp2_runs)))
  refine ⟨u_fin, hall.mono_s ?_⟩
  unfold transCoreSteps
  dsimp only
  change ((k_w + k_V + 2) * (44 * ((x.length + 2) ^ (k_w + 1) + (P + W + 2) ^ (k_V + 1))) + 40 * M + 60) +
      ((20 * M + 25) + (passSteps Q k_V x.length W T + ((9 * B + 14) + passSteps Q k_V x.length W T))) ≤
    ((k_w + k_V + 2) * (44 * ((x.length + 2) ^ (k_w + 1) + (P + W + 2) ^ (k_V + 1))) + 60 * M + 85) +
      2 * passSteps Q k_V x.length W T + (9 * B + 14)
  omega

attribute [irreducible] bTransCore

private def bTransducer (e_V c_V k_V c_w k_w : Nat) : OBlock 1 :=
  (initStream 32).seq ((bTransCore e_V c_V k_V c_w k_w).seq (finishStream 32))

private def transTotalBound (e_V c_V k_V c_w k_w xlen ylen : Nat) : Nat :=
  let Q := (decodeProgram e_V).length
  let W := c_w * (xlen + 1) ^ k_w
  let P := 2 * xlen + 1
  let T := c_V * (P + W + 1) ^ k_V
  let peak := transPeak Q k_V k_w xlen W T
  (xlen + 2) * (2 * xlen + 5 * 35 + 12) +
    transCoreSteps Q c_V k_V c_w k_w xlen * UnitCost 32 peak xlen ylen +
    (ylen + 3 * xlen + 3 * peak + 2 * 35 + 12)

private theorem transTotalBound_mono_y {e_V c_V k_V c_w k_w xlen y1 y2 : Nat} (hy : y1 ≤ y2) :
    transTotalBound e_V c_V k_V c_w k_w xlen y1 ≤
      transTotalBound e_V c_V k_V c_w k_w xlen y2 := by
  unfold transTotalBound
  dsimp only
  have hu := unitCost_mono (U := 32) (xlen := xlen)
    (Nat.le_refl (transPeak (decodeProgram e_V).length k_V k_w xlen
      (c_w * (xlen + 1) ^ k_w)
      (c_V * ((2 * xlen + 1) + (c_w * (xlen + 1) ^ k_w) + 1) ^ k_V))) hy
  have hm := Nat.mul_le_mul_left
    (transCoreSteps (decodeProgram e_V).length c_V k_V c_w k_w xlen) hu
  omega

private theorem bTransducer_exec_aux (B_core : OBlock 1) {p : Program} {exits : Fin 1 → Nat}
    (hi : OInstalled ((initStream 32).seq (B_core.seq (finishStream 32))) p 0 exits)
    (A : Word → Bool) (x y : Word) {steps peak : Nat} {u_fin : List Nat}
    (hcore : SRuns 32 x B_core (x.length :: List.replicate 31 0) [] steps peak u_fin y) :
    ∃ t wt' qt',
      t ≤ (x.length + 2) * (2 * x.length + 5 * 35 + 12) +
        steps * UnitCost 32 peak x.length y.length +
        (y.length + 3 * x.length + 3 * peak + 2 * 35 + 12) ∧
      TapeEquiv wt' (BinaryMachine.initial y).2 ∧
      TapeEquiv qt' blank ∧
      OracleTapeMachine.run p A t (initial x) = (exits 0, (wt', qt')) := by
  have hi_init := hi.seq_left (Or.inl (by decide))
  have hi_rest := hi.seq_right
  have hi_core := hi_rest.seq_left (Or.inl (by decide))
  have hi_fin := hi_rest.seq_right
  set b1 := 0 + (initStream 32).len
  set b2 := b1 + B_core.len
  have hent_fin : oEntry (finishStream 32) b2 exits = b2 :=
    oEntry_of_pos (finishStream_len_pos 32) b2 exits
  have hent_rest : oEntry (B_core.seq (finishStream 32)) b1 exits = oEntry B_core b1 (exits1 b2) := by
    rw [oEntry_seq, hent_fin]
  rw [hent_fin] at hi_core; rw [hent_rest] at hi_init
  obtain ⟨t1, wt1, qt1, ht1, hwt1, hqt1, hrun1⟩ := initStream_exec hi_init (by decide) A x
  obtain ⟨t2, wt2, qt2, ht2, hwt2, hqt2, hrun2⟩ := hcore.exec p b1 (exits1 b2) A wt1 qt1 hi_core hwt1 hqt1
  have hu_fin_sum : u_fin.sum ≤ peak := hcore.sum_out
  obtain ⟨t3, wt', qt', ht3, heq_w, heq_q, hrun3⟩ := finishStream_exec hi_fin A hwt2 hqt2
  have ht1' : t1 ≤ (x.length + 2) * (2 * x.length + 5 * 35 + 12) := ht1
  have ht3' : t3 ≤ y.length + 3 * x.length + 3 * u_fin.sum + 2 * 35 + 12 := ht3
  exact ⟨t1 + (t2 + t3), wt', qt', by omega, heq_w, heq_q, run_seq hrun1 (run_seq hrun2 hrun3)⟩

private theorem bTransducer_exec (e_V c_V k_V c_w k_w : Nat) {p : Program} {exits : Fin 1 → Nat}
    (hi : OInstalled (bTransducer e_V c_V k_V c_w k_w) p 0 exits)
    (A : Word → Bool) (x : Word) :
    let y := OracleCircuit.encode (compileOracleVerifier e_V c_V k_V c_w k_w x)
    ∃ t wt' qt',
      t ≤ transTotalBound e_V c_V k_V c_w k_w x.length y.length ∧
      TapeEquiv wt' (BinaryMachine.initial y).2 ∧
      TapeEquiv qt' blank ∧
      OracleTapeMachine.run p A t (initial x) = (exits 0, (wt', qt')) :=
  let ⟨_, hcore⟩ := bTransCore_runs e_V c_V k_V c_w k_w x
  bTransducer_exec_aux (bTransCore e_V c_V k_V c_w k_w) hi A x _ hcore

attribute [irreducible] bTransducer

private theorem decodeProgram_pos_of_evalCode_some {e : Nat} {A : Word → Bool} {y : Word}
    {fuel : Nat} {b : Bool} (h : evalCode e A y fuel = some b) :
    0 < (decodeProgram e).length := by
  cases hp : decodeProgram e with
  | nil =>
      unfold evalCode OracleTapeMachine.evaluate at h
      rw [hp] at h
      have hm : ∀ s, machine [] s = .halt none := fun s => by simp [machine, OracleTapeMachine.lookup]
      rw [CircuitClosureOracle.run_halted [] A fuel (initial y) none (hm _)] at h
      simp [OracleFuel.output, hm] at h
  | cons _ _ => simp

private theorem iterStepGates_le (Q T M : Nat) :
    iterStepGates Q T M ≤ T * T + 8 * T + 280 * M + (Q + 14) * (15 * ((Q + 1) * 9)) + 160 := by
  have h := oracleMuxPrefix_le T
  unfold iterStepGates tabStepGates wtOff shOff oracleMuxGates accGates
  have ht4 : (T + 4) * T = T * T + 4 * T := by ring
  rw [ht4] at h
  have hq1 : (Q + 11) * (5 * ((Q + 1) * 9)) ≤ (Q + 11) * (15 * ((Q + 1) * 9)) :=
    Nat.mul_le_mul_left _ (by omega)
  have hq2 : (Q + 14) * (15 * ((Q + 1) * 9)) =
      (Q + 11) * (15 * ((Q + 1) * 9)) + 3 * (15 * ((Q + 1) * 9)) := by ring
  omega

private def PolyBounded (f : Nat → Nat) : Prop :=
  ∃ c k : Nat, ∀ n : Nat, f n ≤ c * (n + 1) ^ k

private theorem pbound_const (c : Nat) : PolyBounded (fun _ => c) :=
  ⟨c, 0, fun _ => by simp⟩

private theorem pbound_id : PolyBounded (fun n => n) :=
  ⟨1, 1, fun _ => by simp⟩

private theorem pbound_le {f g : Nat → Nat} (hle : ∀ n, f n ≤ g n) (hg : PolyBounded g) :
    PolyBounded f := by
  obtain ⟨c, k, h⟩ := hg
  exact ⟨c, k, fun n => le_trans (hle n) (h n)⟩

private theorem pbound_add {f g : Nat → Nat} (hf : PolyBounded f) (hg : PolyBounded g) :
    PolyBounded (fun n => f n + g n) := by
  obtain ⟨c₁, k₁, hf'⟩ := hf
  obtain ⟨c₂, k₂, hg'⟩ := hg
  refine ⟨c₁ + c₂, k₁ + k₂, fun n => ?_⟩
  have h1 : (n + 1) ^ k₁ ≤ (n + 1) ^ (k₁ + k₂) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : (n + 1) ^ k₂ ≤ (n + 1) ^ (k₁ + k₂) := Nat.pow_le_pow_right (by omega) (by omega)
  calc f n + g n ≤ c₁ * (n + 1) ^ k₁ + c₂ * (n + 1) ^ k₂ := Nat.add_le_add (hf' n) (hg' n)
    _ ≤ c₁ * (n + 1) ^ (k₁ + k₂) + c₂ * (n + 1) ^ (k₁ + k₂) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ h2)
    _ = (c₁ + c₂) * (n + 1) ^ (k₁ + k₂) := (Nat.add_mul _ _ _).symm

private theorem pbound_mul {f g : Nat → Nat} (hf : PolyBounded f) (hg : PolyBounded g) :
    PolyBounded (fun n => f n * g n) := by
  obtain ⟨c₁, k₁, hf'⟩ := hf
  obtain ⟨c₂, k₂, hg'⟩ := hg
  refine ⟨c₁ * c₂, k₁ + k₂, fun n => ?_⟩
  calc f n * g n ≤ (c₁ * (n + 1) ^ k₁) * (c₂ * (n + 1) ^ k₂) := Nat.mul_le_mul (hf' n) (hg' n)
    _ = (c₁ * c₂) * ((n + 1) ^ k₁ * (n + 1) ^ k₂) := Nat.mul_mul_mul_comm _ _ _ _
    _ = (c₁ * c₂) * (n + 1) ^ (k₁ + k₂) := by rw [← Nat.pow_add]

private theorem pbound_pow {f : Nat → Nat} (d : Nat) (hf : PolyBounded f) :
    PolyBounded (fun n => (f n) ^ d) := by
  obtain ⟨c, k, hf'⟩ := hf
  refine ⟨c ^ d, k * d, fun n => ?_⟩
  calc (f n) ^ d ≤ (c * (n + 1) ^ k) ^ d := Nat.pow_le_pow_left (hf' n) d
    _ = c ^ d * ((n + 1) ^ k) ^ d := Nat.mul_pow _ _ _
    _ = c ^ d * (n + 1) ^ (k * d) := by rw [← Nat.pow_mul]

private theorem transTotal_plus_sat_poly (e_V c_V k_V c_w k_w c_sat k_sat C_y K_y : Nat) :
    let fY := fun n => C_y * (n + 1) ^ K_y
    ∃ c_L k_L : Nat, ∀ n : Nat,
      transTotalBound e_V c_V k_V c_w k_w n (fY n) + c_sat * (fY n + 1) ^ k_sat ≤
        c_L * (n + 1) ^ k_L := by
  let Q := (decodeProgram e_V).length
  let fY (n : Nat) := C_y * (n + 1) ^ K_y
  let fW (n : Nat) := c_w * (n + 1) ^ k_w
  let fP (n : Nat) := 2 * n + 1
  let fT (n : Nat) := c_V * (fP n + fW n + 1) ^ k_V
  let fM (n : Nat) := fP n + fW n + fT n + 1
  have hY : PolyBounded fY := ⟨C_y, K_y, fun _ => Nat.le_refl _⟩
  have hW : PolyBounded fW := ⟨c_w, k_w, fun _ => Nat.le_refl _⟩
  have hP : PolyBounded fP := pbound_add (pbound_mul (pbound_const 2) pbound_id) (pbound_const 1)
  have hT : PolyBounded fT :=
    pbound_mul (pbound_const c_V) (pbound_pow k_V (pbound_add (pbound_add hP hW) (pbound_const 1)))
  have hM : PolyBounded fM := pbound_add (pbound_add (pbound_add hP hW) hT) (pbound_const 1)
  have hISG : PolyBounded (fun n => iterStepGates Q (fT n) (fM n)) :=
    pbound_le (fun n => iterStepGates_le Q (fT n) (fM n))
      (pbound_add
        (pbound_add
          (pbound_add
            (pbound_add (pbound_mul hT hT) (pbound_mul (pbound_const 8) hT))
            (pbound_mul (pbound_const 280) hM))
          (pbound_const ((Q + 14) * (15 * ((Q + 1) * 9)))))
        (pbound_const 160))
  have hB : PolyBounded (fun n => passBound Q n (fW n) (fT n)) :=
    pbound_add
      (pbound_add
        (pbound_add (pbound_mul hT hISG) (pbound_const (accGates Q)))
        (pbound_mul (pbound_const 14) hM))
      (pbound_const 16)
  have hGS : PolyBounded (fun n => GateStep (passBound Q n (fW n) (fT n))) :=
    pbound_le (fun n => le_of_eq (gateStep_eq _))
      (pbound_mul (pbound_const 200) (pbound_add hB (pbound_const 1)))
  have hXW := pbound_pow (k_w + 1) (pbound_add pbound_id (pbound_const 2))
  have hPWK := pbound_pow (k_V + 1) (pbound_add (pbound_add hP hW) (pbound_const 2))
  have hPK := pbound_add hXW hPWK
  have hPeak : PolyBounded (fun n => transPeak Q k_V k_w n (fW n) (fT n)) :=
    pbound_add
      (pbound_add
        (pbound_add (pbound_mul (pbound_const 80) hB) (pbound_mul (pbound_const 6) hXW))
        (pbound_mul (pbound_const 6) hPWK))
      (pbound_const 200)
  have hICU : PolyBounded (fun n => iterCostUnits Q (fT n) (fM n)) :=
    pbound_add
      (pbound_add
        (pbound_add
          (pbound_add
            (pbound_mul (pbound_mul (pbound_const 10) hT) hT)
            (pbound_mul (pbound_const 32) hT))
          (pbound_const ((Q + 13) * (60 * ((Q + 1) * 9)))))
        (pbound_mul (pbound_const 300) (pbound_add (pbound_mul (pbound_const 2) hM) (pbound_const 1))))
      (pbound_const 166)
  have hPassSteps : PolyBounded (fun n => passSteps Q k_V n (fW n) (fT n)) :=
    pbound_add
      (pbound_mul (pbound_add hW (pbound_const 1))
        (pbound_add
          (pbound_mul (pbound_const (k_V + 2)) (pbound_mul (pbound_const 22) hPWK))
          (pbound_mul (pbound_add hT (pbound_const 16)) hGS)))
      (pbound_mul
        (pbound_add
          (pbound_add
            (pbound_add (pbound_mul (pbound_const 22) hW) (pbound_mul hT (pbound_add hICU (pbound_const 2))))
            (pbound_const 60))
          (pbound_const (20 * ((Q + 1) * 9))))
        hGS)
  have hCoreSteps : PolyBounded (fun n => transCoreSteps Q c_V k_V c_w k_w n) :=
    pbound_add
      (pbound_add
        (pbound_add
          (pbound_add
            (pbound_mul (pbound_const (k_w + k_V + 2)) (pbound_mul (pbound_const 44) hPK))
            (pbound_mul (pbound_const 60) hM))
          (pbound_const 85))
        (pbound_mul (pbound_const 2) hPassSteps))
      (pbound_add (pbound_mul (pbound_const 9) hB) (pbound_const 14))
  have hUnit : PolyBounded (fun n => UnitCost 32 (transPeak Q k_V k_w n (fW n) (fT n)) n (fY n)) :=
    pbound_add
      (pbound_add
        (pbound_add
          (pbound_mul
            (pbound_mul (pbound_const 4) (pbound_add hPeak (pbound_const 1)))
            (pbound_add
              (pbound_add (pbound_mul (pbound_const 40) hPeak) (pbound_const (25 * 35)))
              (pbound_const 40)))
          (pbound_mul (pbound_const 2) hY))
        (pbound_mul (pbound_const 2) pbound_id))
      (pbound_const 16)
  have hInit := pbound_mul (pbound_add pbound_id (pbound_const 2))
    (pbound_add (pbound_add (pbound_mul (pbound_const 2) pbound_id) (pbound_const (5 * 35))) (pbound_const 12))
  have hFin := pbound_add
    (pbound_add
      (pbound_add
        (pbound_add hY (pbound_mul (pbound_const 3) pbound_id))
        (pbound_mul (pbound_const 3) hPeak))
      (pbound_const (2 * 35)))
    (pbound_const 12)
  have hTrans : PolyBounded (fun n => transTotalBound e_V c_V k_V c_w k_w n (fY n)) :=
    pbound_add (pbound_add hInit (pbound_mul hCoreSteps hUnit)) hFin
  have hSat := pbound_mul (pbound_const c_sat) (pbound_pow k_sat (pbound_add hY (pbound_const 1)))
  exact pbound_add hTrans hSat

/-! ## Section 4: Unconditional `HasOracleTableauTransducer` and Class-Level (`O09`) -/

private theorem hasOracleTableauTransducer_of_block (e_V c_V k_V c_w k_w e_sat c_sat k_sat : Nat)
    (B_tr : OBlock 1)
    (hexec : ∀ {p : Program} {exits : Fin 1 → Nat}, OInstalled B_tr p 0 exits →
      ∀ (A : Word → Bool) (x : Word),
        let y := OracleCircuit.encode (compileOracleVerifier e_V c_V k_V c_w k_w x)
        ∃ t wt' qt', t ≤ transTotalBound e_V c_V k_V c_w k_w x.length y.length ∧
          TapeEquiv wt' (BinaryMachine.initial y).2 ∧ TapeEquiv qt' blank ∧
          OracleTapeMachine.run p A t (initial x) = (exits 0, (wt', qt'))) :
    ∃ e_L c_L k_L : Nat, ∀ (A : Word → Bool) (x : Word) (b : Bool),
      evalCode e_sat A (OracleCircuit.encode (compileOracleVerifier e_V c_V k_V c_w k_w x))
        (c_sat * ((OracleCircuit.encode (compileOracleVerifier e_V c_V k_V c_w k_w x)).length + 1) ^ k_sat) = some b →
      evalCode e_L A x (c_L * (x.length + 1) ^ k_L) = some b := by
  obtain ⟨C_y, K_y, hy_bnd⟩ := compileOracleVerifier_size_bound e_V c_V k_V c_w k_w
  obtain ⟨c_L, k_L, hpoly⟩ := transTotal_plus_sat_poly e_V c_V k_V c_w k_w c_sat k_sat C_y K_y
  let pre := B_tr.rows 0 (exits1 B_tr.len)
  let p_sat := decodeProgram e_sat
  let full := pre ++ relocateProg pre.length p_sat
  refine ⟨Encodable.encode full, c_L, k_L, fun A x b heval => ?_⟩
  set y := OracleCircuit.encode (compileOracleVerifier e_V c_V k_V c_w k_w x)
  set t_sat := c_sat * (y.length + 1) ^ k_sat
  have hp_pos : 0 < p_sat.length := decodeProgram_pos_of_evalCode_some heval
  have hpre_len : pre.length = B_tr.len := B_tr.rows_length 0 (exits1 B_tr.len)
  have hi : OInstalled B_tr full 0 (exits1 B_tr.len) :=
    ⟨fun _ => by simp only [exits1, full, List.length_append, relocateProg_length, hpre_len]; omega,
     by simp only [Nat.zero_add, full, List.length_append, relocateProg_length, hpre_len]; omega,
     fun j hj => by simp only [Nat.zero_add, full, pre]; exact List.getElem?_append_left (hpre_len.symm ▸ hj)⟩
  obtain ⟨t_tr, wt', qt', ht_tr, heq_w, heq_q, hrun_tr⟩ := hexec hi A x
  dsimp only [exits1] at hrun_tr; rw [← hpre_len] at hrun_tr
  have hrun_full : OracleTapeMachine.run full A (t_tr + t_sat) (initial x) =
      (pre.length + (OracleTapeMachine.run p_sat A t_sat (0, (wt', qt'))).1,
       (OracleTapeMachine.run p_sat A t_sat (0, (wt', qt'))).2) := by
    rw [run_add, hrun_tr, show (pre.length, (wt', qt')) = (pre.length + 0, (wt', qt')) by simp]
    exact run_append_relocate pre p_sat A t_sat 0 (wt', qt')
  have hrc := run_congr p_sat A t_sat (⟨rfl, heq_w, heq_q⟩ : ConfigEquiv (0, (wt', qt')) (initial y))
  have heval_sum : evalCode (Encodable.encode full) A x (t_tr + t_sat) = some b := by
    unfold evalCode OracleTapeMachine.evaluate
    rw [decodeProgram_encode, hrun_full, output_append_relocate, Prod.mk.eta, output_congr p_sat hrc]
    exact heval
  exact evalCode_mono (le_trans (Nat.add_le_add (le_trans ht_tr (transTotalBound_mono_y (hy_bnd x)))
    (Nat.mul_le_mul_left c_sat (Nat.pow_le_pow_left (Nat.add_le_add_right (hy_bnd x) 1) k_sat)))
    (hpoly x.length)) heval_sum

/-- Unconditional physical 2-tape `OracleTapeMachine` tableau transducer (Part 3). -/
theorem hasOracleTableauTransducer : HasOracleTableauTransducer :=
  hasOracleTableauTransducer_of_pointwise fun e_V c_V k_V c_w k_w e_sat c_sat k_sat =>
    hasOracleTableauTransducer_of_block e_V c_V k_V c_w k_w e_sat c_sat k_sat
      (bTransducer e_V c_V k_V c_w k_w) (bTransducer_exec e_V c_V k_V c_w k_w)

/-- Unconditional characterization of relativized `NP^A ⊆ P^A` via `satBool A ∈ P^A`. -/
theorem inPA_satBool_iff (A : Word → Bool) :
    InPA A (satBool A) ↔ ∀ L : Word → Bool, InNPA A L → InPA A L :=
  inPA_satBool_iff_collapse hasOracleTableauTransducer A

/-- Unconditional characterization of relativized `NP^A ⊆ P^A` via polynomial-time
decidability of `OracleCircuit.Sat A`. -/
theorem inPA_oracleCircuitSat_iff (A : Word → Bool) :
    (∃ e c k : Nat, ∀ x : Word, ∃ b : Bool,
      evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
      (b = true ↔ OracleCircuit.Sat A x)) ↔
    ∀ L : Word → Bool, InNPA A L → InPA A L :=
  (inPA_satBool_iff_collapsingOracle A).symm.trans (inPA_satBool_iff A)

/-- Unconditional equivalence between `CollapsingOracle A` and `NP^A ⊆ P^A`. -/
theorem collapsingOracle_iff (A : Word → Bool) :
    CollapsingOracle A ↔ ∀ L : Word → Bool, InNPA A L → InPA A L :=
  inPA_oracleCircuitSat_iff A

/-- Unconditional class-level contravariant non-uniformity (`O09`): no single oracle machine `e`
solves `OracleCircuit.Sat A` across all class-collapsing oracles `A` (`NP^A ⊆ P^A`),
even when the polynomial clock `(c, k)` depends arbitrarily on `A`. -/
theorem no_uniform_class_collapsing_solver_unconditional :
    ¬ ∃ e : Nat, ∀ A : Word → Bool, (∀ L : Word → Bool, InNPA A L → InPA A L) →
      ∃ c k : Nat, ∀ x : Word, ∃ b : Bool,
        evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
        (b = true ↔ OracleCircuit.Sat A x) :=
  no_uniform_class_collapsing_solver hasOracleTableauTransducer

end PNP.OraclePhysicalTransducer



