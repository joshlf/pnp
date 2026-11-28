import PNP.BinaryBlock
import PNP.ClockedSearch

/-!
# Pure-`Nat` Minsky Register Machines and Counted `BinaryBlock` Compilers

Defines a flat `Nat`-encoded Minsky register machine semantics (`RawRegProg`, `regStep`, `regRun`),
embeds `ClockedSearch.Program`, and builds two compositional, step-counted compilers into 1-tape
`BinaryBlock` Turing-machine blocks:
- **Left-of-input unary arena & slot gadgets:** Represents `S` register values in unary separated
  by blank cells to the left of a `some false` sentinel, with verified `skipSlot`, `growSlot`,
  `wipeSlot`, `shiftSlotLeft`, `shiftSlotRight`, `incSlot`, `decSlot`, and `wipeArena` blocks.
- **Unbounded compiler (`compileUnbounded` / `compileUnboundedProg`):** Compiles any `r`-register
  program into a uniform-stride `BinaryBlock` table with explicit step upper bounds in terms of
  register runtime `T_reg` and peak register sum `maxRegSum`.
- **Input-preserving fuel-bounded compiler (`compileFuelBounded` / `perturbationProgram`):**
  Copies the input length into a fuel slot via a bubble-shift initializer (`initPreserveX`) while
  preserving `x` intact on the tape, decrements fuel on each simulated step, and branches cleanly
  between early halting (`true`) and fallback execution of `tail`, together with full `Primrec`
  proofs for the compiler.
-/
namespace PNP.RegisterMachineBlock
open PNP.BinaryMachine PNP.BinarySubroutineComposition PNP.BinaryBlock PNP.ClockedSearch

/-- Flat `Nat`-encoded register machine instruction `(op, (nextA, nextB))`: `0` = halt, `2j+1` = inc `j`, `2j+2` = dec-jump `j`. -/
abbrev RawRegInstr := Nat × (Nat × Nat)
/-- Register machine program represented as a list of `RawRegInstr`. -/
abbrev RawRegProg := List RawRegInstr
/-- Register machine configuration `(pc, regs)` pairing program counter with register values. -/
abbrev RegConfig := Nat × List Nat

/-- Construct a halt instruction `(0, (0, 0))`. -/
def mkHalt : RawRegInstr := (0, (0, 0))
/-- Construct an increment instruction for register `j` jumping to `next`. -/
def mkInc (j next : Nat) : RawRegInstr := (2 * j + 1, (next, 0))
/-- Construct a decrement-and-branch instruction for register `j` jumping to `ifZero` or `ifPos`. -/
def mkDec (j ifZero ifPos : Nat) : RawRegInstr := (2 * j + 2, (ifZero, ifPos))

/-- Single-step semantics of `RawRegProg` over `r` registers, returning `none` on halt or out-of-bounds. -/
def regStep (r : Nat) (prog : RawRegProg) (pc : Nat) (regs : List Nat) : Option RegConfig :=
  match prog[pc]? with
  | none => none
  | some (op, (nextA, nextB)) =>
    if op = 0 then none
    else
      let j := (op - 1) / 2
      if j < r then
        if op % 2 = 1 then some (nextA, regs.set j (regs.getD j 0 + 1))
        else if regs.getD j 0 = 0 then some (nextA, regs)
        else some (nextB, regs.set j (regs.getD j 0 - 1))
      else none

/-- Configuration-level wrapper around `regStep r prog`. -/
def regStepCfg (r : Nat) (prog : RawRegProg) (c : RegConfig) : Option RegConfig :=
  regStep r prog c.1 c.2

/-- Run `regStepCfg r prog` for up to `fuel` steps via `ClockedSearch.run`. -/
def regRun (r : Nat) (prog : RawRegProg) (fuel : Nat) (c : RegConfig) : RegConfig × Nat :=
  ClockedSearch.run (regStepCfg r prog) fuel c

private theorem pc_lt_of_regStepCfg_some {r : Nat} {prog : RawRegProg} {c c' : RegConfig}
    (hs : regStepCfg r prog c = some c') : c.1 < prog.length := by
  unfold regStepCfg regStep at hs
  by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hs; cases hs

private theorem not_halt_of_lt {op r : Nat} (h0 : op ≠ 0) (hj : (op - 1) / 2 < r) :
    ¬ (op = 0 ∨ r ≤ (op - 1) / 2) := fun h => h.elim h0 (Nat.not_le_of_lt hj)

private theorem regStepCfg_some_cases {r : Nat} {prog : RawRegProg} {c c' : RegConfig}
    (hs : regStepCfg r prog c = some c') :
    ∃ (hpc : c.1 < prog.length) (op na nb : Nat),
      prog[c.1] = (op, (na, nb)) ∧
      ¬ (op = 0 ∨ r ≤ (op - 1) / 2) ∧ (op - 1) / 2 < r ∧
      ((op % 2 = 1 ∧ c' = (na, c.2.set ((op - 1) / 2) (c.2.getD ((op - 1) / 2) 0 + 1))) ∨
       (op % 2 ≠ 1 ∧ c.2.getD ((op - 1) / 2) 0 = 0 ∧ c' = (na, c.2)) ∨
       (op % 2 ≠ 1 ∧ 0 < c.2.getD ((op - 1) / 2) 0 ∧ c' = (nb, c.2.set ((op - 1) / 2) (c.2.getD ((op - 1) / 2) 0 - 1)))) := by
  have hpc := pc_lt_of_regStepCfg_some hs
  unfold regStepCfg regStep at hs
  rw [List.getElem?_eq_getElem hpc] at hs
  rcases hins : prog[c.1] with ⟨op, na, nb⟩
  rw [hins] at hs; dsimp only at hs
  split at hs; · cases hs
  split at hs
  · split at hs
    · cases hs; exact ⟨hpc, op, na, nb, hins, not_halt_of_lt ‹_› ‹_›, ‹_›, Or.inl ⟨‹_›, rfl⟩⟩
    · split at hs
      · cases hs; exact ⟨hpc, op, na, nb, hins, not_halt_of_lt ‹_› ‹_›, ‹_›, Or.inr (Or.inl ⟨‹_›, ‹_›, rfl⟩)⟩
      · cases hs; exact ⟨hpc, op, na, nb, hins, not_halt_of_lt ‹_› ‹_›, ‹_›, Or.inr (Or.inr ⟨‹_›, Nat.pos_of_ne_zero ‹_›, rfl⟩)⟩
  · cases hs

/-- Every valid `regStep` transition preserves the length of the register list. -/
theorem regStep_length {r : Nat} {prog : RawRegProg} {pc pc' : Nat} {regs regs' : List Nat}
    (h : regStep r prog pc regs = some (pc', regs')) : regs'.length = regs.length := by
  obtain ⟨_, _, _, _, _, _, _, ⟨_, hc'⟩ | ⟨_, _, hc'⟩ | ⟨_, _, hc'⟩⟩ := regStepCfg_some_cases (c := (pc, regs)) h
  all_goals cases hc'; simp only [List.length_set]

/-- Translate a typed `ClockedSearch.Instruction L R` into a flat `RawRegInstr`. -/
def encodeClockedInstr {L R : Nat} : ClockedSearch.Instruction L R → RawRegInstr
  | .halt => mkHalt
  | .inc reg next => mkInc reg.val next.val
  | .decJump reg ifZero ifPos => mkDec reg.val ifZero.val ifPos.val

/-- Translate a typed `ClockedSearch.Program L R` into a `RawRegProg`. -/
def ofClockedProgram {L R : Nat} (p : ClockedSearch.Program L R) : RawRegProg :=
  (List.finRange L).map fun i => encodeClockedInstr (p i)

/-- Translate a typed `ClockedSearch.RegisterConfig L R` into a flat `RegConfig`. -/
def ofClockedConfig {L R : Nat} (c : ClockedSearch.RegisterConfig L R) : RegConfig :=
  (c.pc.val, (List.finRange R).map c.values)

private theorem encode_op_arith (j : Nat) :
    2 * j + 1 ≠ 0 ∧ (2 * j + 1 - 1) / 2 = j ∧ (2 * j + 1) % 2 = 1 ∧
    2 * j + 2 ≠ 0 ∧ (2 * j + 2 - 1) / 2 = j ∧ (2 * j + 2) % 2 = 0 :=
  ⟨Nat.succ_ne_zero _, Nat.mul_div_right j Nat.two_pos, Nat.mul_add_mod 2 j 1,
   Nat.succ_ne_zero _, Nat.mul_add_div Nat.two_pos j 1, Nat.mul_add_mod 2 j 2⟩

private theorem map_finRange_set {R : Nat} (f : Fin R → Nat) (reg : Fin R) (g : Nat → Nat) :
    ((List.finRange R).map f).set reg.val (g (f reg)) = (List.finRange R).map fun i => if i = reg then g (f i) else f i := by
  apply List.ext_getElem (by simp)
  intro i _ hi2
  simp only [List.getElem_set, List.getElem_map, List.getElem_finRange]
  by_cases hij : reg.val = i
  · subst hij; simp
  · have hne : (⟨i, by simpa using hi2⟩ : Fin R) ≠ reg := fun he => hij (congrArg Fin.val he).symm
    simp [hij, hne]

private theorem map_finRange_getElem? {R : Nat} {α : Type*} (f : Fin R → α) (i : Fin R) :
    ((List.finRange R).map f)[i.val]? = some (f i) := by
  have hi : i.val < (List.finRange R).length := by rw [List.length_finRange]; exact i.isLt
  rw [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem_finRange]; rfl

/-- Single-step simulation equivalence between `ClockedSearch.registerStep` and `regStepCfg`. -/
theorem regStep_ofClocked {L R : Nat} (p : ClockedSearch.Program L R)
    (c : ClockedSearch.RegisterConfig L R) :
    regStepCfg R (ofClockedProgram p) (ofClockedConfig c) =
      (ClockedSearch.registerStep p c).map ofClockedConfig := by
  unfold regStepCfg regStep ofClockedConfig ClockedSearch.registerStep
  rw [ofClockedProgram, map_finRange_getElem?]
  cases hp : p c.pc with
  | halt => rfl
  | inc reg next =>
    obtain ⟨hne0, hdiv, hmod, _⟩ := encode_op_arith reg.val
    have hget : ((List.finRange R).map c.values).getD reg.val 0 = c.values reg := by
      rw [List.getD_eq_getElem?_getD, map_finRange_getElem?]; rfl
    simp only [encodeClockedInstr, mkInc, hne0, ↓reduceIte, hdiv, reg.isLt, hmod, hget,
      Option.map_some, map_finRange_set (g := (· + 1))]
  | decJump reg z pos =>
    obtain ⟨_, _, _, hne0, hdiv, hmod⟩ := encode_op_arith reg.val
    have hget : ((List.finRange R).map c.values).getD reg.val 0 = c.values reg := by
      rw [List.getD_eq_getElem?_getD, map_finRange_getElem?]; rfl
    simp only [encodeClockedInstr, mkDec, hne0, ↓reduceIte, hdiv, reg.isLt, hmod, Nat.zero_ne_one, hget]
    by_cases hz : c.values reg = 0
    · simp only [hz, ↓reduceIte, Option.map_some]
    · simp only [hz, ↓reduceIte, Option.map_some, map_finRange_set (g := (· - 1))]

/-- Multi-step simulation lifting `ClockedSearch.Executes` along `ofClockedConfig`. -/
theorem executes_ofClocked {L R : Nat} (p : ClockedSearch.Program L R)
    {a b : ClockedSearch.RegisterConfig L R} {t : Nat}
    (h : Executes (ClockedSearch.registerStep p) a t b) :
    Executes (regStepCfg R (ofClockedProgram p)) (ofClockedConfig a) t (ofClockedConfig b) := by
  induction h with
  | refl => exact Executes.refl _
  | next hs _ ih =>
    refine Executes.next ?_ ih
    rw [regStep_ofClocked, hs]; rfl

/-! ## Left-of-Input Unary Arena and Compositional `BinaryBlock` Gadgets -/

/-- Unary tape encoding of a single register value `u`: `u` copies of `some true` followed by `none`. -/
def slot (u : Nat) : List Symbol := List.replicate u (some true) ++ [none]

/-- Concatenated unary tape encoding of a list of register values. -/
def arena : List Nat → List Symbol
  | [] => []
  | u :: us => slot u ++ arena us

/-- View a left-extension list `xs` and right tape `R` as a `TapeData` positioned at `xs.head?`. -/
def leftView (xs R : List Symbol) : TapeData := (xs.tail, xs.head?.getD none, R)

/-- The arena of an empty register list is empty. -/
@[simp] theorem arena_nil : arena [] = [] := rfl
/-- Unfolding equation for `arena (u :: us)`. -/
@[simp] theorem arena_cons (u : Nat) (us : List Nat) : arena (u :: us) = slot u ++ arena us := rfl

/-- `arena` distributes over list append. -/
theorem arena_append (xs ys : List Nat) : arena (xs ++ ys) = arena xs ++ arena ys := by
  induction xs with | nil => rfl | cons u xs ih => simp only [List.cons_append, arena_cons, ih, List.append_assoc]

/-- Tape length of `slot u` is `u + 1`. -/
theorem slot_length (u : Nat) : (slot u).length = u + 1 := by simp [slot]

/-- Tape length of `arena regs` is `regs.sum + regs.length`. -/
theorem arena_length (regs : List Nat) : (arena regs).length = regs.sum + regs.length := by
  induction regs with
  | nil => rfl
  | cons u us ih =>
    rw [arena_cons, List.length_append, slot_length, ih, List.sum_cons, List.length_cons]
    simp +arith only

/-- No cell in `slot u` holds the sentinel symbol `some false`. -/
theorem slot_nonFalse {u : Nat} {s : Symbol} (hs : s ∈ slot u) : s ≠ some false := by
  simp only [slot, List.mem_append, List.mem_replicate, List.mem_singleton] at hs
  rcases hs with ⟨_, rfl⟩ | rfl <;> intro h <;> cases h

/-- No cell in `arena regs` holds the sentinel symbol `some false`. -/
theorem arena_nonFalse {regs : List Nat} {s : Symbol} (hs : s ∈ arena regs) : s ≠ some false := by
  induction regs with
  | nil => cases hs
  | cons u us ih =>
    rcases List.mem_append.mp hs with h1 | h2
    · exact slot_nonFalse h1
    · exact ih h2

/-- The arena of `n` zero registers consists of `n` blank (`none`) cells. -/
theorem arena_zeros (n : Nat) : arena (List.replicate n 0) = List.replicate n none := by
  induction n with | zero => rfl | succ n ih => simp [List.replicate_succ, slot, ih]

/-- Head symbol of `leftView (a :: xs) R` is `a`. -/
@[simp] theorem leftView_head_cons (a : Symbol) (xs R : List Symbol) :
    (leftView (a :: xs) R).2.1 = a := rfl

/-- Moving left from `leftView (a :: xs) R` shifts `a` onto the right tape `R`. -/
theorem left_leftView_cons (a : Symbol) (xs R : List Symbol) :
    left (leftView (a :: xs) R) = leftView xs (a :: R) := by cases xs <;> rfl

/-- Writing symbol `s` at `leftView (a :: xs) R` replaces the head `a` with `s`. -/
theorem write_leftView_cons (s a : Symbol) (xs R : List Symbol) :
    write s (leftView (a :: xs) R) = leftView (s :: xs) R := rfl

/-- `leftView` of `B` blank cells places `B - 1` blanks on the left and `none` under the head. -/
theorem leftView_blanks (B : Nat) (R : List Symbol) :
    leftView (List.replicate B none) R = (List.replicate (B - 1) none, none, R) := by
  cases B <;> rfl

/-- Sequential composition of `n` copies of a single-exit `Block 1`. -/
def repSeq : Nat → Block 1 → Block 1
  | 0, _ => Block.nop
  | n + 1, B => B.seq (repSeq n B)

/-- Row length of `repSeq n B` equals `n * B.len`. -/
@[simp] theorem repSeq_len (n : Nat) (B : Block 1) : (repSeq n B).len = n * B.len := by
  induction n with
  | zero => exact (Nat.zero_mul _).symm
  | succ n ih => rw [repSeq, Block.seq_len, ih, Nat.succ_mul, Nat.add_comm]

/-- `Block 1` scanning right past non-`some false` cells until landing on the `some false` sentinel. -/
def returnSentinel : Block 1 := Block.loop (Block.branch3 (1, 2) (0, 4) (1, 2))
/-- `Block 1` scanning left across one unary register slot (`some true`s terminated by `none`). -/
def skipSlot : Block 1 := Block.loop (Block.branch3 (0, 1) (0, 1) (1, 1))
/-- `Block 1` appending one `some true` to the current unary slot by overwriting its `none` delimiter and moving left. -/
def growSlot : Block 1 := (Block.loop (Block.branch3 (0, 5) (0, 5) (1, 1))).seq (Block.atom 1)
/-- `Block 1` erasing all `some true` marks in one unary slot to `none` while moving left across it. -/
def wipeSlot : Block 1 :=
  Block.loop ((Block.branch3 (0, 1) (0, 1) (1, 3)).seq2
    (Block.nop.retarget (fun _ => 0)) ((Block.atom 1).retarget (fun _ => 1)))
/-- `Block 1` shifting one unary slot one cell to the left. -/
def shiftSlotLeft : Block 1 :=
  (Block.branch3 (0, 1) (0, 1) (1, 3)).seq2 Block.nop ((Block.atom 1).seq growSlot)
/-- `Block 1` shifting one unary slot one cell to the right. -/
def shiftSlotRight : Block 1 :=
  (Block.branch3 (0, 2) (0, 2) (1, 3)).seq2 Block.nop
    ((Block.atom 2).seq ((Block.loop (Block.branch3 (0, 5) (0, 5) (1, 2))).seq (Block.atom 2)))

/-- Row length of `returnSentinel` is `1`. -/
@[simp] theorem returnSentinel_len : returnSentinel.len = 1 := rfl
/-- Row length of `skipSlot` is `1`. -/
@[simp] theorem skipSlot_len : skipSlot.len = 1 := rfl
/-- Row length of `growSlot` is `2`. -/
@[simp] theorem growSlot_len : growSlot.len = 2 := rfl
/-- Row length of `wipeSlot` is `2`. -/
@[simp] theorem wipeSlot_len : wipeSlot.len = 2 := rfl
/-- Row length of `shiftSlotLeft` is `4`. -/
@[simp] theorem shiftSlotLeft_len : shiftSlotLeft.len = 4 := rfl
/-- Row length of `shiftSlotRight` is `4`. -/
@[simp] theorem shiftSlotRight_len : shiftSlotRight.len = 4 := rfl

private theorem _root_.PNP.BinaryBlock.Installed.sl {k : Nat} {B₁ : Block 1} {B₂ : Block (k + 1)} {p : BinaryMachine.Program} {b : Nat} {e : Fin (k + 1) → Nat}
    (h : Installed (B₁.seq B₂) p b e) :
    Installed B₁ p b (exits1 (entry B₂ (b + B₁.len) e)) := h.seq_left (Or.inl (Nat.succ_pos k))

private theorem _root_.PNP.BinaryBlock.Installed.slp {k : Nat} {B₁ : Block 1} {B₂ : Block (k + 1)}
    {p : BinaryMachine.Program} {b : Nat} {e : Fin (k + 1) → Nat}
    (h : Installed (B₁.seq B₂) p b e) (hp : 0 < B₂.len) :
    Installed B₁ p b (exits1 (b + B₁.len)) :=
  entry_of_pos hp (b + B₁.len) e ▸ h.seq_left (Or.inl (Nat.succ_pos k))

private theorem _root_.PNP.BinaryBlock.Installed.s2p {k : Nat} {B : Block 2} {C₀ C₁ : Block (k + 1)}
    {p : BinaryMachine.Program} {b : Nat} {e : Fin (k + 1) → Nat}
    (h : Installed (B.seq2 C₀ C₁) p b e) (h0 : 0 < C₀.len) (h1 : 0 < C₁.len) :
    Installed B p b (exits2 (b + B.len) (b + B.len + C₀.len)) ∧
    Installed C₀ p (b + B.len) e ∧ Installed C₁ p (b + B.len + C₀.len) e := by
  have ⟨hb, hc0, hc1⟩ := h.seq2_parts (Or.inl (Nat.succ_pos k)) (Or.inl (Nat.succ_pos k))
  rw [entry_of_pos h0, entry_of_pos h1] at hb
  exact ⟨hb, hc0, hc1⟩

private theorem _root_.PNP.BinaryBlock.Installed.s2z {k : Nat} {B : Block 2} {C₀ C₁ : Block (k + 1)}
    {p : BinaryMachine.Program} {b : Nat} {e : Fin (k + 1) → Nat}
    (h : Installed (B.seq2 C₀ C₁) p b e) (h0 : C₀.len = 0) (h1 : 0 < C₁.len) :
    Installed B p b (exits2 (e 0) (b + B.len)) ∧ Installed C₁ p (b + B.len) e := by
  have ⟨hb, _, hc1⟩ := h.seq2_parts (Or.inl (Nat.succ_pos k)) (Or.inl (Nat.succ_pos k))
  have he0 : entry C₀ (b + B.len) e = e 0 := by unfold entry; simp only [h0, ↓reduceIte, Nat.succ_pos]; rfl
  have hb' : Installed B p b (exits2 (e 0) (b + B.len)) := by
    simpa only [he0, entry_of_pos h1, h0, Nat.add_zero] using hb
  exact ⟨hb', by simpa only [h0, Nat.add_zero] using hc1⟩

private theorem seq_len_pos_r {k : Nat} {B₁ : Block 1} {B₂ : Block k} (h : 0 < B₂.len) : 0 < (B₁.seq B₂).len :=
  Nat.add_pos_right _ h
private theorem seq2_len_pos {k : Nat} {B : Block 2} {C₀ C₁ : Block k} (h : 0 < B.len) : 0 < (B.seq2 C₀ C₁).len :=
  Nat.add_pos_left (Nat.add_pos_left h _) _

private theorem entry_repSeq_eq {n m : Nat} (B : Block 1) (b : Nat) (h : n = m) :
    entry (repSeq n B) b (exits1 (b + (repSeq m B).len)) = b := by
  subst h; unfold entry; split
  · rename_i hz; simp only [exits1_app, hz, Nat.add_zero, Nat.zero_lt_one, ↓reduceDIte]
  · rfl

private theorem repSeq_entry_succ (n : Nat) (B : Block 1) (hB : 0 < B.len) (b : Nat) (e : Fin 1 → Nat) :
    entry (repSeq (n + 1) B) b e = b :=
  entry_of_pos (Nat.add_pos_left hB _) b e

private theorem repSeq_cast {n m : Nat} {B : Block 1} {p : BinaryMachine.Program} {b : Nat} {e : Fin 1 → Nat}
    (h : n = m) (hi : Installed (repSeq m B) p b e) : Installed (repSeq n B) p b e := h ▸ hi

private theorem rep_append_cons {α : Type*} (k : Nat) (a : α) (R : List α) :
    List.replicate k a ++ a :: R = List.replicate (k + 1) a ++ R := by
  rw [List.replicate_succ', List.append_assoc]; rfl

/-- Exact step count and final tape configuration of `returnSentinel` scanning to `some false`. -/
theorem returnSentinel_exec {p : BinaryMachine.Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed returnSentinel p base exits) (L mid R : List Symbol)
    (hmid : ∀ s ∈ mid, s ≠ some false) :
    let ys := mid ++ some false :: R
    Executes (step p) (base, L, ys.head?.getD none, ys.tail) (mid.length + 1)
      (exits 0, mid.reverse ++ L, some false, R) := by
  have hb : Installed (Block.branch3 (1, 2) (0, 4) (1, 2)) p base (exits2 (exits 0) base) :=
    h.loop Nat.zero_lt_one
  induction mid generalizing L with
  | nil => exact Block.branch3_exec hb (t := (L, some false, R)) (t' := (L, some false, R)) rfl
  | cons s mid ih =>
    let ys' := mid ++ some false :: R
    have h1 : Executes (step p) (base, L, s, ys') 1 (base, s :: L, ys'.head?.getD none, ys'.tail) := by
      rcases s with _ | false | true
      · exact Block.branch3_exec hb (t := (L, none, ys')) rfl
      · exact False.elim (hmid _ List.mem_cons_self rfl)
      · exact Block.branch3_exec hb (t := (L, some true, ys')) rfl
    have h2 := ih (s :: L) (fun a ha => hmid a (List.mem_cons_of_mem _ ha))
    rw [List.length_cons, Nat.add_comm _ 1, List.reverse_cons, List.append_assoc]
    have := execComp h1 h2; exact this

/-- Exact step count (`u + 1`) and tape effect of `skipSlot` crossing `slot u`. -/
theorem skipSlot_exec {p : BinaryMachine.Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed skipSlot p base exits) (u : Nat) (rest R : List Symbol) :
    Executes (step p) (base, leftView (slot u ++ rest) R) (u + 1)
      (exits 0, leftView rest ((slot u).reverse ++ R)) := by
  have hb : Installed (Block.branch3 (0, 1) (0, 1) (1, 1)) p base (exits2 (exits 0) base) :=
    h.loop Nat.zero_lt_one
  induction u generalizing R with
  | zero =>
    exact Block.branch3_exec hb (t := leftView (none :: rest) R)
      (t' := leftView rest (none :: R)) (congrArg some (left_leftView_cons none rest R))
  | succ u ih =>
    have h1 : Executes (step p) (base, leftView (some true :: (slot u ++ rest)) R) 1
        (base, leftView (slot u ++ rest) (some true :: R)) :=
      Block.branch3_exec hb (congrArg some (left_leftView_cons _ _ _))
    have h2 := ih (some true :: R)
    have hr : (slot (u + 1)).reverse ++ R = (slot u).reverse ++ some true :: R := by
      simp only [slot, List.replicate_succ, List.cons_append, List.reverse_cons, List.append_assoc, List.nil_append]
    rw [hr, Nat.add_comm (u + 1) 1]
    have := execComp h1 h2; exact this

/-- Exact step count and tape effect of `repSeq regs.length skipSlot` crossing `arena regs`. -/
theorem rep_skipSlot_exec {p : BinaryMachine.Program} : ∀ (regs : List Nat) {base : Nat}
    {exits : Fin 1 → Nat} (_h : Installed (repSeq regs.length skipSlot) p base exits)
    (rest R : List Symbol),
    Executes (step p) (entry (repSeq regs.length skipSlot) base exits, leftView (arena regs ++ rest) R)
      (arena regs).length (exits 0, leftView rest ((arena regs).reverse ++ R)) := by
  intro regs
  induction regs with
  | nil => intro base exits _ rest R; exact Executes.refl _
  | cons u us ih =>
    intro base exits h rest R
    have h1 := skipSlot_exec h.sl u (arena us ++ rest) R
    have h2 := ih h.seq_right rest ((slot u).reverse ++ R)
    rw [List.length_cons, repSeq_entry_succ _ _ Nat.zero_lt_one, arena_cons, List.append_assoc,
      List.length_append, slot_length, List.reverse_append, List.append_assoc]
    have := execComp h1 h2; exact this

/-- Exact step count (`u + 2`) and tape effect of `growSlot` incrementing `slot u` in place. -/
theorem growSlot_exec {p : BinaryMachine.Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed growSlot p base exits) (u : Nat) (rest R : List Symbol) :
    Executes (step p) (base, leftView (slot u ++ rest) R) (u + 2)
      (exits 0, leftView rest (List.replicate (u + 1) (some true) ++ R)) := by
  have hl := (h.slp Nat.zero_lt_one).loop Nat.zero_lt_one
  have hloop : ∀ (k : Nat) (R' : List Symbol),
      Executes (step p) (base, leftView (slot k ++ rest) R') (k + 1)
        (base + 1, leftView (some true :: rest) (List.replicate k (some true) ++ R')) := by
    intro k; induction k with
    | zero =>
      intro R'
      exact Block.branch3_exec hl (t := leftView (none :: rest) R')
        (t' := leftView (some true :: rest) R') rfl
    | succ k ih =>
      intro R'
      have hs : Executes (step p) (base, leftView (some true :: (slot k ++ rest)) R') 1
          (base, leftView (slot k ++ rest) (some true :: R')) :=
        Block.branch3_exec hl (congrArg some (left_leftView_cons _ _ _))
      have h2 := ih (some true :: R')
      rw [rep_append_cons] at h2
      rw [Nat.add_comm (k + 1) 1]
      exact execComp hs h2
  have h1 := hloop u R
  have h2 := Block.atom_exec h.seq_right (t := leftView (some true :: rest) (List.replicate u (some true) ++ R))
    (t' := leftView rest (some true :: (List.replicate u (some true) ++ R)))
    (congrArg some (left_leftView_cons _ _ _))
  have := execComp h1 h2; exact this

/-- Exact step count (`2 * u + 1`) and tape effect of `wipeSlot` blanking `slot u`. -/
theorem wipeSlot_exec {p : BinaryMachine.Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed wipeSlot p base exits) (u : Nat) (rest R : List Symbol) :
    Executes (step p) (base, leftView (slot u ++ rest) R) (2 * u + 1)
      (exits 0, leftView rest (List.replicate (u + 1) none ++ R)) := by
  obtain ⟨hb, hc1⟩ := (h.loop Nat.zero_lt_two).s2z rfl Nat.zero_lt_one
  induction u generalizing R with
  | zero =>
    exact Block.branch3_exec hb (t := leftView (none :: rest) R)
      (t' := leftView rest (none :: R)) (congrArg some (left_leftView_cons none rest R))
  | succ u ih =>
    have hs1 := Block.branch3_exec hb (t := leftView (some true :: (slot u ++ rest)) R)
      (t' := leftView (none :: (slot u ++ rest)) R) rfl
    have hs2 := Block.atom_exec hc1.retarget (t := leftView (none :: (slot u ++ rest)) R)
      (t' := leftView (slot u ++ rest) (none :: R)) (congrArg some (left_leftView_cons _ _ _))
    have h12 : Executes (step p) (base, leftView (some true :: (slot u ++ rest)) R) 2
        (base, leftView (slot u ++ rest) (none :: R)) := execComp hs1 hs2
    have h3 := ih (none :: R)
    rw [rep_append_cons] at h3
    rw [Nat.mul_succ, Nat.add_right_comm, Nat.add_comm _ 2]
    exact execComp h12 h3

/-- Step-bounded execution specification of `repSeq regs.length wipeSlot` blanking `arena regs`. -/
theorem rep_wipeSlot_exec {p : BinaryMachine.Program} : ∀ (regs : List Nat) {base : Nat}
    {exits : Fin 1 → Nat} (_h : Installed (repSeq regs.length wipeSlot) p base exits)
    (rest R : List Symbol),
    ∃ t, t ≤ 2 * regs.sum + regs.length ∧
      Executes (step p) (entry (repSeq regs.length wipeSlot) base exits, leftView (arena regs ++ rest) R)
        t (exits 0, leftView rest (List.replicate (arena regs).length none ++ R)) := by
  intro regs
  induction regs with
  | nil => intro base exits _ rest R; exact ⟨0, Nat.le_refl 0, Executes.refl _⟩
  | cons u us ih =>
    intro base exits h rest R
    have h1 := wipeSlot_exec h.sl u (arena us ++ rest) R
    obtain ⟨t2, ht2, h2⟩ := ih h.seq_right rest (List.replicate (u + 1) none ++ R)
    refine ⟨(2 * u + 1) + t2, ?_, ?_⟩
    · simp only [List.sum_cons, List.length_cons]
      have := Nat.add_le_add_left ht2 (2 * u + 1); simp +arith only at this ⊢; exact this
    · rw [List.length_cons, repSeq_entry_succ _ _ Nat.zero_lt_two, arena_cons, List.append_assoc,
        List.length_append, slot_length, Nat.add_comm (u + 1), List.replicate_add, List.append_assoc]
      have := execComp h1 h2; exact this

/-- Helper tape layout produced when slots `ws` have been shifted left by one cell (`none` before `1^w`). -/
def shiftedSlots : List Nat → List Symbol
  | [] => []
  | w :: ws => (none :: List.replicate w (some true)) ++ shiftedSlots ws

/-- Appending a trailing `none` to `shiftedSlots ws` recovers `none :: arena ws`. -/
theorem shiftedSlots_append_none (ws : List Nat) : shiftedSlots ws ++ [none] = none :: arena ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [shiftedSlots, List.cons_append, List.append_assoc]
    rw [ih]; simp only [arena_cons, slot, List.append_assoc]; rfl

/-- No cell in `shiftedSlots ws` holds `some false`. -/
theorem shiftedSlots_nonFalse {ws : List Nat} {s : Symbol} (hs : s ∈ shiftedSlots ws) : s ≠ some false := by
  have hm : s ∈ none :: arena ws := shiftedSlots_append_none ws ▸ List.mem_append_left _ hs
  rcases List.mem_cons.mp hm with rfl | ha
  · intro h; cases h
  · exact arena_nonFalse ha

/-- Step-bounded execution specification of `shiftSlotLeft` on a single slot `u`. -/
theorem shiftSlotLeft_exec {p : BinaryMachine.Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed shiftSlotLeft p base exits) (u : Nat) (rest R : List Symbol) :
    ∃ t, 1 ≤ t ∧ t ≤ u + 4 ∧ Executes (step p) (base, leftView (slot u ++ rest) R) t
      (exits 0, leftView rest ((none :: List.replicate u (some true)).reverse ++ R)) := by
  obtain ⟨hb, hc1⟩ := h.s2z rfl (Nat.succ_pos 2)
  cases u with
  | zero =>
    exact ⟨1, Nat.le_refl 1, Nat.succ_le_succ (Nat.zero_le 3),
      Block.branch3_exec hb (t := leftView (none :: rest) R)
        (t' := leftView rest (none :: R)) (congrArg some (left_leftView_cons none rest R))⟩
  | succ k =>
    have hs1 := Block.branch3_exec hb (t := leftView (some true :: (slot k ++ rest)) R)
      (t' := leftView (none :: (slot k ++ rest)) R) rfl
    have hs2 := Block.atom_exec (hc1.slp Nat.zero_lt_two)
      (t := leftView (none :: (slot k ++ rest)) R)
      (t' := leftView (slot k ++ rest) (none :: R)) (congrArg some (left_leftView_cons _ _ _))
    have hs3 := growSlot_exec hc1.seq_right k rest (none :: R)
    have hrep : (none :: List.replicate (k + 1) (some true)).reverse ++ R =
        List.replicate (k + 1) (some true) ++ none :: R := by
      simp only [List.reverse_cons, List.reverse_replicate, List.append_assoc, List.singleton_append]
    refine ⟨1 + (1 + (k + 2)), Nat.le_add_right 1 _, by simp +arith only, ?_⟩
    rw [hrep]; exact execComp hs1 (execComp hs2 hs3)

/-- Step-bounded execution specification of `repSeq ws.length shiftSlotLeft` shifting all slots in `ws` left by one cell. -/
theorem rep_shiftSlotLeft_exec {p : BinaryMachine.Program} : ∀ (ws : List Nat) {base : Nat}
    {exits : Fin 1 → Nat} (_h : Installed (repSeq ws.length shiftSlotLeft) p base exits)
    (rest R : List Symbol),
    ∃ t, t ≤ ws.sum + 4 * ws.length ∧
      Executes (step p) (entry (repSeq ws.length shiftSlotLeft) base exits, leftView (arena ws ++ rest) R)
        t (exits 0, leftView rest ((shiftedSlots ws).reverse ++ R)) := by
  intro ws
  induction ws with
  | nil => intro base exits _ rest R; exact ⟨0, Nat.le_refl 0, Executes.refl _⟩
  | cons w ws ih =>
    intro base exits h rest R
    obtain ⟨t1, _, ht1, h1⟩ := shiftSlotLeft_exec h.sl w (arena ws ++ rest) R
    obtain ⟨t2, ht2, h2⟩ := ih h.seq_right rest ((none :: List.replicate w (some true)).reverse ++ R)
    refine ⟨t1 + t2, ?_, ?_⟩
    · simp only [List.sum_cons, List.length_cons]
      have := Nat.add_le_add ht1 ht2; simp +arith only at this ⊢; exact this
    · rw [List.length_cons, repSeq_entry_succ _ _ (Nat.succ_pos 3), arena_cons, List.append_assoc,
        shiftedSlots, List.reverse_append, List.append_assoc]
      have := execComp h1 h2; exact this

/-- Reversing `arena ws` and appending `none` yields `none :: arena ws.reverse`. -/
theorem arena_reverse_append_none (ws : List Nat) :
    (arena ws).reverse ++ [none] = none :: arena ws.reverse := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have hr : (slot w).reverse = none :: List.replicate w (some true) := by simp [slot]
    calc (arena (w :: ws)).reverse ++ [none]
        = ((arena ws).reverse ++ [none]) ++ List.replicate w (some true) ++ [none] := by
          simp [arena, hr, List.append_assoc]
      _ = none :: (arena ws.reverse ++ slot w) := by rw [ih]; simp [slot, List.append_assoc]
      _ = none :: arena (w :: ws).reverse := by simp [arena_append]

/-- Step-bounded execution specification of `shiftSlotRight` shifting a reversed slot `w` right by one cell. -/
theorem shiftSlotRight_exec {p : BinaryMachine.Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed shiftSlotRight p base exits) (w : Nat) (L : List Symbol) (r0 : Symbol) (rt : List Symbol) :
    let ys := slot w ++ r0 :: rt
    ∃ t, 1 ≤ t ∧ t ≤ w + 4 ∧ Executes (step p) (base, L, ys.head?.getD none, ys.tail) t
      (exits 0, slot w ++ L, r0, rt) := by
  obtain ⟨hb, hc1⟩ := h.s2z rfl (Nat.succ_pos 2)
  cases w with
  | zero =>
    exact ⟨1, Nat.le_refl 1, Nat.succ_le_succ (Nat.zero_le 3),
      Block.branch3_exec hb (t := (L, none, r0 :: rt)) (t' := (none :: L, r0, rt)) rfl⟩
  | succ d =>
    have hs1 := Block.branch3_exec hb (t := (L, some true, slot d ++ r0 :: rt))
      (t' := (L, none, slot d ++ r0 :: rt)) rfl
    have hrest := hc1.seq_right
    have hl := (hrest.slp Nat.zero_lt_one).loop Nat.zero_lt_one
    have hs2 := Block.atom_exec (hc1.slp Nat.zero_lt_two) (t := (L, none, slot d ++ r0 :: rt))
      (t' := (none :: L, (slot d ++ r0 :: rt).head?.getD none, (slot d ++ r0 :: rt).tail)) rfl
    have hscan : ∀ (m : Nat) (L' : List Symbol),
        Executes (step p) (base + 1 + 1, L', (slot m ++ r0 :: rt).head?.getD none, (slot m ++ r0 :: rt).tail) (m + 1)
          (base + 1 + 1 + 1, List.replicate m (some true) ++ L', some true, r0 :: rt) := by
      intro m; induction m with
      | zero =>
        intro L'
        exact Block.branch3_exec hl (t := (L', none, r0 :: rt)) (t' := (L', some true, r0 :: rt)) rfl
      | succ m ihm =>
        intro L'
        have hs : Executes (step p) (base + 1 + 1, L', some true, slot m ++ r0 :: rt) 1
            (base + 1 + 1, some true :: L', (slot m ++ r0 :: rt).head?.getD none, (slot m ++ r0 :: rt).tail) :=
          Block.branch3_exec hl rfl
        have h2 := ihm (some true :: L')
        rw [rep_append_cons] at h2
        rw [Nat.add_comm (m + 1) 1]
        exact execComp hs h2
    have hs3 := hscan d (none :: L)
    have hs4 := Block.atom_exec hrest.seq_right (t := (List.replicate d (some true) ++ none :: L, some true, r0 :: rt))
      (t' := (some true :: (List.replicate d (some true) ++ none :: L), r0, rt)) rfl
    have hslot : some true :: (List.replicate d (some true) ++ none :: L) = slot (d + 1) ++ L := by
      simp only [slot, List.replicate_succ, List.cons_append, List.append_assoc]; rfl
    rw [hslot] at hs4
    exact ⟨1 + (1 + ((d + 1) + 1)), Nat.le_add_right 1 _, by simp +arith only,
      execComp hs1 (execComp hs2 (execComp hs3 hs4))⟩

/-- Step-bounded execution specification of `repSeq ws.length shiftSlotRight` shifting `arena ws` right by one cell. -/
theorem rep_shiftSlotRight_exec {p : BinaryMachine.Program} : ∀ (ws : List Nat) {base : Nat}
    {exits : Fin 1 → Nat} (_h : Installed (repSeq ws.length shiftSlotRight) p base exits)
    (L : List Symbol) (r0 : Symbol) (rt : List Symbol),
    let ys := arena ws ++ r0 :: rt
    ∃ t, t ≤ ws.sum + 4 * ws.length ∧
      Executes (step p) (entry (repSeq ws.length shiftSlotRight) base exits, L, ys.head?.getD none, ys.tail)
        t (exits 0, arena ws.reverse ++ L, r0, rt) := by
  intro ws
  induction ws with
  | nil => intro base exits _ L r0 rt; exact ⟨0, Nat.le_refl 0, Executes.refl _⟩
  | cons w ws ih =>
    intro base exits h L r0 rt
    let ytail := arena ws ++ r0 :: rt
    have hne : ytail = ytail.head?.getD none :: ytail.tail := by
      cases hy : ytail with | nil => simp [ytail] at hy | cons _ _ => rfl
    obtain ⟨t1, _, ht1, h1⟩ := shiftSlotRight_exec h.sl w L (ytail.head?.getD none) ytail.tail
    obtain ⟨t2, ht2, h2⟩ := ih h.seq_right (slot w ++ L) r0 rt
    refine ⟨t1 + t2, ?_, ?_⟩
    · simp only [List.sum_cons, List.length_cons]
      have := Nat.add_le_add ht1 ht2; simp +arith only at this ⊢; exact this
    · rw [List.length_cons, repSeq_entry_succ _ _ (Nat.succ_pos 3)]
      have hys : arena (w :: ws) ++ r0 :: rt = slot w ++ (ytail.head?.getD none :: ytail.tail) := by
        rw [← hne, arena_cons, List.append_assoc]
      rw [hys, List.reverse_cons, arena_append, arena_cons, arena_nil, List.append_nil, List.append_assoc]
      have := execComp h1 h2; exact this

/-- List of `n` blank (`none`) tape symbols. -/
abbrev blanks (n : Nat) : List Symbol := List.replicate n none

/-- `Block 1` erasing all `S` register slots left of the sentinel and blanking the sentinel itself. -/
def wipeArena (S : Nat) : Block 1 :=
  (Block.atom 1).seq ((repSeq S wipeSlot).seq (returnSentinel.seq (Block.atom 3)))

/-- Row length formula for `wipeArena S`. -/
@[simp] theorem wipeArena_len (S : Nat) : (wipeArena S).len = 1 + (S * 2 + 2) := by simp [wipeArena]

private theorem wipeArena_bound {s len tw : Nat} (htw : tw ≤ 2 * s + len) :
    1 + (tw + ((s + len + 1 + 1) + 1)) ≤ 3 * s + 2 * len + 4 := by
  have := Nat.add_le_add_right htw (s + len + 4); simp +arith only at this ⊢; exact this

/-- Step-bounded execution specification of `wipeArena S`, restoring blanks to the left of `R₀`. -/
theorem wipeArena_exec {p : BinaryMachine.Program} {S base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (wipeArena S) p base exits) (regs : List Nat) (hS : regs.length = S)
    (B : Nat) (R₀ : List Symbol) :
    ∃ t nl, 1 ≤ t ∧ t ≤ 3 * regs.sum + 2 * S + 4 ∧
      Executes (step p) (base, arena regs ++ blanks B, some false, R₀) t
        (exits 0, blanks nl, none, R₀) := by
  subst hS
  have hs1 := Block.atom_exec (h.slp (seq_len_pos_r Nat.zero_lt_two))
    (t := (arena regs ++ blanks B, some false, R₀))
    (t' := leftView (arena regs ++ blanks B) (some false :: R₀)) rfl
  obtain ⟨tw, htw, hsw⟩ := rep_wipeSlot_exec regs (h.seq_right.slp Nat.zero_lt_two) (blanks B) (some false :: R₀)
  rw [entry_repSeq_eq _ _ rfl, leftView_blanks] at hsw
  let M := (arena regs).length
  let mid : List Symbol := blanks (M + 1)
  have hmid : ∀ s ∈ mid, s ≠ some false := fun s hs => by rw [(List.mem_replicate.mp hs).2]; intro h; cases h
  have hs_ret := returnSentinel_exec (h.seq_right.seq_right.slp Nat.zero_lt_one) (blanks (B - 1)) mid R₀ hmid
  have hrep : mid.reverse ++ blanks (B - 1) = blanks (M + 1 + (B - 1)) := by
    rw [List.reverse_replicate, ← List.replicate_add]
  have hs3 := Block.atom_exec h.seq_right.seq_right.seq_right
    (t := (mid.reverse ++ blanks (B - 1), some false, R₀))
    (t' := (blanks (M + 1 + (B - 1)), none, R₀)) (by rw [← hrep]; rfl)
  have hml : mid.length = regs.sum + regs.length + 1 := by simp only [mid, blanks, List.length_replicate, M, arena_length]
  refine ⟨1 + (tw + ((mid.length + 1) + 1)), M + 1 + (B - 1), Nat.le_add_right 1 _, ?_, ?_⟩
  · rw [hml]; exact wipeArena_bound htw
  exact execComp hs1 (execComp hsw (execComp hs_ret hs3))

/-- `Block 1` incrementing register slot `j` in an `S`-slot arena (shifting slots `> j` left by 1) and returning to the sentinel. -/
def incSlot (S j : Nat) : Block 1 :=
  (Block.atom 1).seq ((repSeq j skipSlot).seq
    (growSlot.seq ((repSeq (S - 1 - j) shiftSlotLeft).seq returnSentinel)))

/-- Row length formula for `incSlot S j`. -/
@[simp] theorem incSlot_len (S j : Nat) : (incSlot S j).len = 1 + (j * 1 + (2 + ((S - 1 - j) * 4 + 1))) := by
  simp [incSlot]

private theorem split_regs : ∀ (regs : List Nat) {j : Nat} (hj : j < regs.length),
    regs = regs.take j ++ regs[j] :: regs.drop (j + 1) ∧
    regs.set j (regs.getD j 0 + 1) = regs.take j ++ (regs[j] + 1) :: regs.drop (j + 1) ∧
    regs.set j (regs.getD j 0 - 1) = regs.take j ++ (regs[j] - 1) :: regs.drop (j + 1) ∧
    (regs.take j).length = j ∧ (regs.drop (j + 1)).length = regs.length - 1 - j ∧
    (regs.take j).sum + regs[j] + (regs.drop (j + 1)).sum = regs.sum := by
  intro regs
  induction regs with
  | nil => intro j hj; exact absurd hj (Nat.not_lt_zero _)
  | cons r0 rs ih =>
    intro j hj
    cases j with
    | zero => simp
    | succ j =>
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih (Nat.lt_of_succ_lt_succ hj)
      have hget : (r0 :: rs).getD (j + 1) 0 = rs.getD j 0 := rfl
      refine ⟨congrArg (r0 :: ·) h1, hget ▸ congrArg (r0 :: ·) h2,
        hget ▸ congrArg (r0 :: ·) h3, congrArg (· + 1) h4, ?_, ?_⟩
      · simpa only [List.drop_succ_cons, List.length_cons, Nat.add_sub_cancel, Nat.sub_sub, Nat.add_comm 1 j] using h5
      · simp only [List.take_succ_cons, List.drop_succ_cons, List.getElem_cons_succ, List.sum_cons]
        rw [Nat.add_assoc r0, Nat.add_assoc r0, h6]

private theorem sum_inc_eq {a b c d : Nat} (h : a + b + c = d) : a + (b + 1 + c) = d + 1 := by
  simp +arith only [← h]

private theorem j_add_4sub_le {S j : Nat} (hj : j < S) : j + 4 * (S - 1 - j) ≤ 4 * S := by
  have h1 := Nat.add_le_add_right (Nat.le_mul_of_pos_left j (Nat.succ_pos 3)) (4 * (S - 1 - j))
  rw [← Nat.mul_add, Nat.add_sub_of_le (Nat.le_sub_one_of_lt hj)] at h1
  exact Nat.le_trans h1 (Nat.mul_le_mul_left 4 (Nat.sub_le S 1))

private theorem incSlot_bound {S j ps u qs rs tsh : Nat} (hj : j < S) (hsum : ps + u + qs = rs)
    (htsh : tsh ≤ qs + 4 * (S - 1 - j)) :
    1 + (ps + j + (u + 2 + (tsh + (rs + S + 1 + 1)))) ≤ 2 * rs + 5 * S + 5 := by
  have h1 := Nat.add_le_add htsh (j_add_4sub_le hj)
  simp +arith only [← hsum] at h1 ⊢; exact h1

/-- Step-bounded execution specification of `incSlot S j` updating `regs[j] ↦ regs[j] + 1`. -/
theorem incSlot_exec {p : BinaryMachine.Program} {S j base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (incSlot S j) p base exits) (regs : List Nat) (hS : regs.length = S) (hj : j < S)
    (B : Nat) (R₀ : List Symbol) :
    ∃ t, 1 ≤ t ∧ t ≤ 2 * regs.sum + 5 * S + 5 ∧
      Executes (step p) (base, arena regs ++ blanks B, some false, R₀) t
        (exits 0, arena (regs.set j (regs.getD j 0 + 1)) ++ blanks (B - 1), some false, R₀) := by
  have hj' : j < regs.length := hS ▸ hj
  obtain ⟨hsplit, hsetInc, _, htl, hdl, hsum⟩ := split_regs regs hj'
  set pre := regs.take j; set u := regs[j]; set post := regs.drop (j + 1)
  have hpos_r2 : 0 < (growSlot.seq ((repSeq (S - 1 - j) shiftSlotLeft).seq returnSentinel)).len :=
    Nat.add_pos_left Nat.zero_lt_two _
  have hr1 := h.seq_right; have hr2 := hr1.seq_right; have hr3 := hr2.seq_right
  have harena : arena regs ++ blanks B =
      arena pre ++ (slot u ++ (arena post ++ blanks B)) := by
    conv_lhs => rw [hsplit]
    simp only [arena_append, arena_cons, List.append_assoc]
  have hs1 := Block.atom_exec (h.slp (seq_len_pos_r hpos_r2))
    (t := (arena regs ++ blanks B, some false, R₀))
    (t' := leftView (arena pre ++ (slot u ++ (arena post ++ blanks B))) (some false :: R₀))
    (by rw [← harena]; rfl)
  have hsk' := repSeq_cast htl (hr1.slp hpos_r2)
  have hs2 := rep_skipSlot_exec pre hsk' (slot u ++ (arena post ++ blanks B)) (some false :: R₀)
  rw [entry_repSeq_eq _ _ htl] at hs2
  have hs3 := growSlot_exec (hr2.slp (seq_len_pos_r Nat.zero_lt_one)) u
    (arena post ++ blanks B) ((arena pre).reverse ++ some false :: R₀)
  have hdlS : post.length = S - 1 - j := hS ▸ hdl
  have hsh' := repSeq_cast hdlS (hr3.slp Nat.zero_lt_one)
  obtain ⟨tsh, htsh, hs4⟩ := rep_shiftSlotLeft_exec post hsh' (blanks B)
    (List.replicate (u + 1) (some true) ++ ((arena pre).reverse ++ some false :: R₀))
  rw [entry_repSeq_eq _ _ hdlS, leftView_blanks] at hs4
  let mid : List Symbol := none :: ((shiftedSlots post).reverse ++ (List.replicate (u + 1) (some true) ++ (arena pre).reverse))
  have hmid : ∀ s ∈ mid, s ≠ some false := by
    intro s hs
    simp only [mid, List.mem_cons, List.mem_append, List.mem_reverse, List.mem_replicate] at hs
    rcases hs with rfl | h1 | ⟨_, rfl⟩ | h3
    · intro h; cases h
    · exact shiftedSlots_nonFalse h1
    · intro h; cases h
    · exact arena_nonFalse h3
  have hs5 := returnSentinel_exec hr3.seq_right (blanks (B - 1)) mid R₀ hmid
  have hys : ((blanks (B - 1), none,
      (shiftedSlots post).reverse ++ (List.replicate (u + 1) (some true) ++ ((arena pre).reverse ++ some false :: R₀))) : TapeData) =
      (blanks (B - 1), (mid ++ some false :: R₀).head?.getD none, (mid ++ some false :: R₀).tail) := by
    simp only [mid, List.cons_append, List.head?_cons, Option.getD_some, List.tail_cons, List.append_assoc]
  rw [hys] at hs4
  have hrev : mid.reverse = arena (regs.set j (regs.getD j 0 + 1)) := by
    calc mid.reverse
        = arena pre ++ List.replicate (u + 1) (some true) ++ (shiftedSlots post ++ [none]) := by
          simp [mid, List.append_assoc]
      _ = arena pre ++ (slot (u + 1) ++ arena post) := by
          rw [shiftedSlots_append_none]; simp [slot, List.append_assoc]
      _ = arena (regs.set j (regs.getD j 0 + 1)) := by rw [hsetInc, arena_append, arena_cons]
  rw [hrev] at hs5
  have hmid_len : mid.length = regs.sum + S + 1 := by
    have h := congrArg List.length hrev
    rw [List.length_reverse, arena_length, List.length_set, hS] at h
    have hsum_set : (regs.set j (regs.getD j 0 + 1)).sum = regs.sum + 1 := by
      rw [hsetInc, List.sum_append, List.sum_cons]; exact sum_inc_eq hsum
    rw [h, hsum_set, Nat.add_right_comm]
  have hp_len : (arena pre).length = pre.sum + j := by rw [arena_length, htl]
  refine ⟨1 + ((arena pre).length + ((u + 2) + (tsh + (mid.length + 1)))), Nat.le_add_right 1 _, ?_, ?_⟩
  · rw [hp_len, hmid_len]; exact incSlot_bound hj hsum (hdlS ▸ htsh)
  · exact execComp hs1 (execComp hs2 (execComp hs3 (execComp hs4 hs5)))

/-- Positive-branch tail of `decSlot S j`: shifts slots `> j` right by 1, closes the gap, and returns to the sentinel. -/
def decPosTail (S j : Nat) : Block 1 :=
  (repSeq (S - j) skipSlot).seq ((Block.atom 2).seq ((Block.atom 2).seq
    ((repSeq (S - 1 - j) shiftSlotRight).seq ((Block.atom 3).seq returnSentinel))))

/-- Two-exit `Block 2` decrementing register slot `j`: exits on `0` if `regs[j] = 0`, or decrements and exits on `1` if `regs[j] > 0`. -/
def decSlot (S j : Nat) : Block 2 :=
  (Block.atom 1).seq ((repSeq j skipSlot).seq
    ((Block.branch3 (0, 2) (0, 2) (1, 1)).seq2
      (returnSentinel.retarget (fun _ => 0))
      ((decPosTail S j).retarget (fun _ => 1))))

/-- Row length formula for `decPosTail S j`. -/
@[simp] theorem decPosTail_len (S j : Nat) :
    (decPosTail S j).len = (S - j) * 1 + (1 + (1 + ((S - 1 - j) * 4 + (1 + 1)))) := by simp [decPosTail]
/-- Row length formula for `decSlot S j`. -/
@[simp] theorem decSlot_len (S j : Nat) :
    (decSlot S j).len = 1 + (j * 1 + (1 + 1 + (decPosTail S j).len)) := by simp [decSlot]

private theorem decPosTail_len_pos (S j : Nat) : 0 < (decPosTail S j).len :=
  Nat.add_pos_right _ (Nat.add_pos_left Nat.zero_lt_one _)

private theorem decZero_bound {S j ps u qs rs : Nat} (hj : j < S) (hsum : ps + u + qs = rs) :
    1 + (ps + j + (1 + (ps + j + 1))) ≤ 2 * rs + 5 * S + 6 := by
  have hps : ps ≤ rs := hsum ▸ Nat.le_trans (Nat.le_add_right ps u) (Nat.le_add_right _ qs)
  have h1 := Nat.add_le_add (Nat.mul_le_mul_left 2 hps) (Nat.mul_le_mul_left 2 (Nat.le_of_lt hj))
  have h2 := Nat.le_trans h1 (Nat.add_le_add_left (Nat.mul_le_mul_right S (by decide : 2 ≤ 5)) _)
  simp +arith only at h2 ⊢; exact Nat.le_trans h2 (Nat.le_add_right _ 3)

private theorem sub_add_one_of_lt {S j : Nat} (hj : j < S) : S - 1 - j + 1 = S - j := by
  rw [Nat.sub_sub, Nat.add_comm 1 j, ← Nat.sub_sub, Nat.sub_add_cancel (Nat.sub_pos_of_lt hj)]

private theorem decPos_bound {S j k ps qs rs tshr : Nat} (hj : j < S) (hsum : ps + (k + 1) + qs = rs)
    (htshr : tshr ≤ qs + 4 * (S - 1 - j)) :
    1 + (ps + j + (1 + (k + qs + (S - j) + (1 + (1 + (tshr + (1 + (1 + k + (ps + j) + 1)))))))) ≤
      2 * rs + 5 * S + 6 := by
  have h1 := Nat.add_le_add (Nat.add_le_add htshr (j_add_4sub_le hj))
    (Nat.le_of_eq (Nat.add_sub_of_le (Nat.le_of_lt hj)))
  simp +arith only [← hsum] at h1 ⊢
  exact Nat.le_trans h1 (Nat.le_add_right _ 1)

/-- Step-bounded execution specification of `decSlot S j` on the zero branch (`regs[j] = 0`, exit `0`). -/
theorem decSlot_exec_zero {p : BinaryMachine.Program} {S j base : Nat} {exits : Fin 2 → Nat}
    (h : Installed (decSlot S j) p base exits) (regs : List Nat) (hS : regs.length = S) (hj : j < S)
    (hz : regs.getD j 0 = 0) (B : Nat) (R₀ : List Symbol) :
    ∃ t, 1 ≤ t ∧ t ≤ 2 * regs.sum + 5 * S + 6 ∧
      Executes (step p) (base, arena regs ++ blanks B, some false, R₀) t
        (exits 0, arena regs ++ blanks B, some false, R₀) := by
  have hj' : j < regs.length := hS ▸ hj
  obtain ⟨hsplit, _, _, htl, _, hsum⟩ := split_regs regs hj'
  have hu0 : regs[j] = 0 := by simpa [List.getD_eq_getElem?_getD, hj'] using hz
  set pre := regs.take j; set post := regs.drop (j + 1)
  have hr1 := h.seq_right
  obtain ⟨hb, hc0, _⟩ := hr1.seq_right.s2p Nat.zero_lt_one (decPosTail_len_pos S j)
  have harena : arena regs ++ blanks B =
      arena pre ++ (none :: (arena post ++ blanks B)) := by
    conv_lhs => rw [hsplit, hu0]
    simp only [arena_append, arena_cons, slot, List.replicate_zero, List.nil_append, List.cons_append, List.append_assoc]
  have hs1 := Block.atom_exec (h.slp (seq_len_pos_r (seq2_len_pos Nat.zero_lt_one)))
    (t := (arena regs ++ blanks B, some false, R₀))
    (t' := leftView (arena pre ++ (none :: (arena post ++ blanks B))) (some false :: R₀))
    (by rw [← harena]; rfl)
  have hsk' := repSeq_cast htl (hr1.slp (seq2_len_pos Nat.zero_lt_one))
  have hs2 := rep_skipSlot_exec pre hsk' (none :: (arena post ++ blanks B)) (some false :: R₀)
  rw [entry_repSeq_eq _ _ htl] at hs2
  let ys := (arena pre).reverse ++ some false :: R₀
  have hs3 := Block.branch3_exec hb (t := leftView (none :: (arena post ++ blanks B)) ys)
    (t' := (none :: (arena post ++ blanks B), ys.head?.getD none, ys.tail)) rfl
  have hmid : ∀ s ∈ (arena pre).reverse, s ≠ some false := fun s hs => arena_nonFalse (List.mem_reverse.mp hs)
  have hs4 := returnSentinel_exec hc0.retarget (none :: (arena post ++ blanks B)) (arena pre).reverse R₀ hmid
  have hfin : ((arena pre).reverse).reverse ++ (none :: (arena post ++ blanks B)) =
      arena regs ++ blanks B := by rw [List.reverse_reverse, harena]
  rw [hfin] at hs4
  have hp_len : (arena pre).length = pre.sum + j := by rw [arena_length, htl]
  refine ⟨1 + ((arena pre).length + (1 + ((arena pre).reverse.length + 1))), Nat.le_add_right 1 _, ?_, ?_⟩
  · rw [List.length_reverse, hp_len]; exact decZero_bound hj hsum
  · exact execComp hs1 (execComp hs2 (execComp hs3 hs4))

/-- Step-bounded execution specification of `decSlot S j` on the positive branch (`regs[j] > 0`, exit `1`). -/
theorem decSlot_exec_pos {p : BinaryMachine.Program} {S j base : Nat} {exits : Fin 2 → Nat}
    (h : Installed (decSlot S j) p base exits) (regs : List Nat) (hS : regs.length = S) (hj : j < S)
    (hpos : 0 < regs.getD j 0) (B : Nat) (R₀ : List Symbol) :
    ∃ t B', 1 ≤ t ∧ t ≤ 2 * regs.sum + 5 * S + 6 ∧
      Executes (step p) (base, arena regs ++ blanks B, some false, R₀) t
        (exits 1, arena (regs.set j (regs.getD j 0 - 1)) ++ blanks B', some false, R₀) := by
  have hj' : j < regs.length := hS ▸ hj
  obtain ⟨hsplit, _, hsetDec, htl, hdl, hsum⟩ := split_regs regs hj'
  have hupos : 0 < regs[j] := by simpa [List.getD_eq_getElem?_getD, hj'] using hpos
  obtain ⟨k, hk⟩ : ∃ k, regs[j] = k + 1 := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hupos)
  set pre := regs.take j; set post := regs.drop (j + 1)
  have hr1 := h.seq_right
  obtain ⟨hb, _, hc1⟩ := hr1.seq_right.s2p Nat.zero_lt_one (decPosTail_len_pos S j)
  have htail := hc1.retarget; have ht1 := htail.seq_right; have ht2 := ht1.seq_right
  have ht3 := ht2.seq_right; have ht4 := ht3.seq_right
  have harena : arena regs ++ blanks B =
      arena pre ++ (some true :: (arena (k :: post) ++ blanks B)) := by
    conv_lhs => rw [hsplit, hk]
    simp only [arena_append, arena_cons, slot, List.replicate_succ, List.cons_append, List.append_assoc]
  have hs1 := Block.atom_exec (h.slp (seq_len_pos_r (seq2_len_pos Nat.zero_lt_one)))
    (t := (arena regs ++ blanks B, some false, R₀))
    (t' := leftView (arena pre ++ (some true :: (arena (k :: post) ++ blanks B))) (some false :: R₀))
    (by rw [← harena]; rfl)
  have hsk' := repSeq_cast htl (hr1.slp (seq2_len_pos Nat.zero_lt_one))
  have hs2 := rep_skipSlot_exec pre hsk' (some true :: (arena (k :: post) ++ blanks B)) (some false :: R₀)
  rw [entry_repSeq_eq _ _ htl] at hs2
  have hs3 := Block.branch3_exec hb
    (t := leftView (some true :: (arena (k :: post) ++ blanks B)) ((arena pre).reverse ++ some false :: R₀))
    (t' := leftView (arena (k :: post) ++ blanks B) (some true :: ((arena pre).reverse ++ some false :: R₀)))
    (congrArg some (left_leftView_cons _ _ _))
  have hkp_len : (k :: post).length = S - j := (List.length_cons).trans ((congrArg (· + 1) (hS ▸ hdl)).trans (sub_add_one_of_lt hj))
  have hsk2' := repSeq_cast hkp_len (htail.slp (Nat.add_pos_left Nat.zero_lt_one _))
  have hs4 := rep_skipSlot_exec (k :: post) hsk2' (blanks B)
    (some true :: ((arena pre).reverse ++ some false :: R₀))
  rw [entry_repSeq_eq _ _ hkp_len, leftView_blanks] at hs4
  let R_rem := List.replicate k (some true) ++ (some true :: ((arena pre).reverse ++ some false :: R₀))
  have hr_post : (arena (k :: post)).reverse ++ (some true :: ((arena pre).reverse ++ some false :: R₀)) =
      none :: (arena post.reverse ++ R_rem) := by
    have h1 : (arena (k :: post)).reverse = ((arena post).reverse ++ [none]) ++ List.replicate k (some true) := by
      simp [arena_cons, slot, List.append_assoc]
    rw [h1, arena_reverse_append_none]
    simp only [R_rem, List.cons_append, List.append_assoc]
  rw [hr_post] at hs4
  let ys_pr := arena post.reverse ++ R_rem
  have hs5 := Block.atom_exec (ht1.slp (Nat.add_pos_left Nat.zero_lt_one _))
    (t := (blanks (B - 1), none, none :: ys_pr))
    (t' := (none :: blanks (B - 1), none, ys_pr)) rfl
  have hs6 := Block.atom_exec (ht2.slp (seq_len_pos_r Nat.zero_lt_two))
    (t := (none :: blanks (B - 1), none, ys_pr))
    (t' := (none :: none :: blanks (B - 1), ys_pr.head?.getD none, ys_pr.tail)) rfl
  have hpr_len : post.reverse.length = S - 1 - j := List.length_reverse.trans (hS ▸ hdl)
  have hshr' := repSeq_cast hpr_len (ht3.slp Nat.zero_lt_two)
  let R_after_k := List.replicate k (some true) ++ ((arena pre).reverse ++ some false :: R₀)
  have hR_rem : ys_pr = arena post.reverse ++ some true :: R_after_k := by
    simp only [ys_pr, R_rem, R_after_k, rep_append_cons, List.replicate_succ, List.cons_append]
  have hB2 : (none : Symbol) :: (none : Symbol) :: blanks (B - 1) = blanks (B - 1 + 2) := rfl
  obtain ⟨tshr, htshr, hs7⟩ := rep_shiftSlotRight_exec post.reverse hshr'
    (blanks (B - 1 + 2)) (some true) R_after_k
  rw [entry_repSeq_eq _ _ hpr_len, ← hR_rem, List.reverse_reverse] at hs7
  have hs8 := Block.atom_exec (ht4.slp Nat.zero_lt_one)
    (t := (arena post ++ blanks (B - 1 + 2), some true, R_after_k))
    (t' := (arena post ++ blanks (B - 1 + 2), none, R_after_k)) rfl
  let mid : List Symbol := none :: (List.replicate k (some true) ++ (arena pre).reverse)
  have hmid : ∀ s ∈ mid, s ≠ some false := by
    intro s hs
    simp only [mid, List.mem_cons, List.mem_append, List.mem_replicate, List.mem_reverse] at hs
    rcases hs with rfl | ⟨_, rfl⟩ | h3
    · intro h; cases h
    · intro h; cases h
    · exact arena_nonFalse h3
  have hs9 := returnSentinel_exec ht4.seq_right (arena post ++ blanks (B - 1 + 2)) mid R₀ hmid
  have hmid_eq : ((arena post ++ blanks (B - 1 + 2), none, R_after_k) : TapeData) =
      (arena post ++ blanks (B - 1 + 2), (mid ++ some false :: R₀).head?.getD none,
        (mid ++ some false :: R₀).tail) := by
    simp only [mid, R_after_k, List.cons_append, List.head?_cons, Option.getD_some, List.tail_cons, List.append_assoc]
  rw [hB2] at hs6; rw [hmid_eq] at hs8
  have hfin : mid.reverse ++ (arena post ++ blanks (B - 1 + 2)) =
      arena (regs.set j (regs.getD j 0 - 1)) ++ blanks (B - 1 + 2) := by
    have hk_sub : regs[j] - 1 = k := hk ▸ Nat.add_sub_cancel k 1
    rw [hsetDec, hk_sub]
    simp [mid, arena_append, arena_cons, slot, List.append_assoc]
  rw [hfin] at hs9
  have hp_len : (arena pre).length = pre.sum + j := by rw [arena_length, htl]
  have hkp_al : (arena (k :: post)).length = k + post.sum + (S - j) := by
    rw [arena_length, hkp_len, List.sum_cons]
  have hm_len : mid.length = 1 + k + (pre.sum + j) := by
    rw [List.length_cons, List.length_append, List.length_replicate, List.length_reverse, hp_len, Nat.add_comm _ 1, Nat.add_assoc]
  have hpr_sum : post.reverse.sum = post.sum := List.sum_reverse post
  refine ⟨1 + ((arena pre).length + (1 + ((arena (k :: post)).length + (1 + (1 + (tshr + (1 + (mid.length + 1)))))))),
    B - 1 + 2, Nat.le_add_right 1 _, ?_, ?_⟩
  · rw [hp_len, hkp_al, hm_len]; exact decPos_bound hj (hk ▸ hsum) (hpr_sum ▸ hpr_len ▸ htshr)
  · exact execComp hs1 (execComp hs2 (execComp hs3 (execComp hs4
      (execComp hs5 (execComp hs6 (execComp hs7 (execComp hs8 hs9)))))))

/-! ## Uniform-Stride Instruction Tables and `compileUnbounded` -/

/-- Pad any `Block k` with no-op halt rows up to uniform stride `W ≥ B.len`. -/
def padBlock {k : Nat} (W : Nat) (B : Block k) (h : B.len ≤ W) : Block k where
  len := W
  rows base exits := B.rows base exits ++ List.replicate (W - B.len) (constRow base 6)
  rows_length _ _ := by rw [List.length_append, B.rows_length, List.length_replicate, Nat.add_sub_of_le h]

/-- Installing `padBlock W B hle` implies `B` itself is installed at the same base and exits. -/
theorem Installed.of_padBlock {k W : Nat} {B : Block k} {hle : B.len ≤ W} {p : BinaryMachine.Program}
    {base : Nat} {exits : Fin k → Nat} (h : Installed (padBlock W B hle) p base exits) :
    Installed B p base exits :=
  ⟨h.1, Nat.le_trans (Nat.add_le_add_left hle base) h.2.1, fun j hj => by
    rw [h.2.2 j (Nat.lt_of_lt_of_le hj hle)]
    exact List.getElem?_append_left ((B.rows_length _ _).symm ▸ hj)⟩

/-- Concatenate `M` uniform-stride (`W`-row) instruction blocks generated by `mkSlot`. -/
def slotTable (W M : Nat) (mkSlot : Nat → Nat → BinaryMachine.Program) (base : Nat) :
    BinaryMachine.Program :=
  ((List.range M).map fun i => mkSlot i (base + i * W)).flatten

/-- Total row length of `slotTable W M mkSlot base` equals `M * W`. -/
theorem slotTable_length (W M : Nat) (mkSlot : Nat → Nat → BinaryMachine.Program) (base : Nat)
    (hW : ∀ i < M, (mkSlot i (base + i * W)).length = W) :
    (slotTable W M mkSlot base).length = M * W := by
  induction M with
  | zero => exact (Nat.zero_mul W).symm
  | succ M ih =>
    rw [slotTable, List.range_succ, List.map_append, List.flatten_append, List.length_append]
    simp only [List.map_singleton, List.flatten_singleton]
    change (slotTable W M mkSlot base).length + (mkSlot M (base + M * W)).length = (M + 1) * W
    rw [ih (fun i hi => hW i (Nat.lt_succ_of_lt hi)), hW M (Nat.lt_succ_self M), Nat.succ_mul]

/-- Row indexing lemma for `slotTable W M mkSlot base` at slot `i < M`, offset `j < W`. -/
theorem slotTable_get (W M : Nat) (mkSlot : Nat → Nat → BinaryMachine.Program) (base : Nat)
    (hW : ∀ i < M, (mkSlot i (base + i * W)).length = W) {i j : Nat} (hi : i < M) (hj : j < W) :
    (slotTable W M mkSlot base)[i * W + j]? = (mkSlot i (base + i * W))[j]? := by
  induction M with
  | zero => exact absurd hi (Nat.not_lt_zero _)
  | succ M ih =>
    rw [slotTable, List.range_succ, List.map_append, List.flatten_append]
    simp only [List.map_singleton, List.flatten_singleton]
    have hlen : (slotTable W M mkSlot base).length = M * W :=
      slotTable_length W M mkSlot base (fun k hk => hW k (Nat.lt_succ_of_lt hk))
    change (slotTable W M mkSlot base ++ mkSlot M (base + M * W))[i * W + j]? = _
    by_cases hiM : i < M
    · have hlt : i * W + j < M * W :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) ((Nat.succ_mul i W).symm ▸ Nat.mul_le_mul_right W hiM)
      rw [List.getElem?_append_left (hlen.symm ▸ hlt)]
      exact ih (fun k hk => hW k (Nat.lt_succ_of_lt hk)) hiM
    · have heq : i = M := Nat.le_antisymm (Nat.le_of_lt_succ hi) (Nat.le_of_not_lt hiM)
      subst heq
      rw [List.getElem?_append_right (hlen.symm ▸ Nat.le_add_right _ _), hlen, Nat.add_sub_cancel_left]

/-- `Block 1` scanning right across the input bits `x` and converting them into unary `some true`s before writing the sentinel. -/
def scanConvertX : Block 1 :=
  Block.loop ((Block.branch3 (0, 4) (1, 5) (1, 5)).seq2
    (Block.nop.retarget (fun _ => 0)) ((Block.atom 2).retarget (fun _ => 1)))

/-- `Block 1` initializing an `(r + 1)`-slot arena with input length `|x|` in register `0` and `0` in remaining registers. -/
def initUnbounded (r : Nat) : Block 1 :=
  (repSeq (r + 1) (Block.atom 1)).seq ((repSeq (r + 1) (Block.atom 2)).seq scanConvertX)

/-- Row length of `scanConvertX` is `2`. -/
@[simp] theorem scanConvertX_len : scanConvertX.len = 2 := rfl
/-- Row length formula for `initUnbounded r`. -/
@[simp] theorem initUnbounded_len (r : Nat) : (initUnbounded r).len = (r + 1) * 1 + ((r + 1) * 1 + 2) := by
  simp [initUnbounded]

/-- Stepping left `m` times from an empty left tape produces `m` blank cells. -/
theorem rep_atom1_blanks {p : BinaryMachine.Program} : ∀ (m : Nat) {base : Nat} {exits : Fin 1 → Nat}
    (_h : Installed (repSeq m (Block.atom 1)) p base exits) (R : List Symbol),
    Executes (step p) (entry (repSeq m (Block.atom 1)) base exits, [], none, R) m
      (exits 0, [], none, blanks m ++ R) := by
  intro m
  induction m with
  | zero => intro base exits _ R; exact Executes.refl _
  | succ m ih =>
    intro base exits h R
    have h1 := Block.atom_exec h.sl (t := ([], none, R)) (t' := ([], none, none :: R)) rfl
    have h2 := ih h.seq_right (none :: R)
    rw [rep_append_cons] at h2
    rw [repSeq_entry_succ _ _ Nat.zero_lt_one]
    have h12 := execComp h1 h2; rw [Nat.add_comm 1 m] at h12; exact h12

/-- Stepping right `m` times across `m` blanks restores the head to `r0`. -/
theorem rep_atom2_blanks {p : BinaryMachine.Program} : ∀ (m : Nat) {base : Nat} {exits : Fin 1 → Nat}
    (_h : Installed (repSeq m (Block.atom 2)) p base exits) (L : List Symbol) (r0 : Symbol) (rt : List Symbol),
    let ys := blanks m ++ r0 :: rt
    Executes (step p) (entry (repSeq m (Block.atom 2)) base exits, L, ys.head?.getD none, ys.tail) m
      (exits 0, blanks m ++ L, r0, rt) := by
  intro m
  induction m with
  | zero => intro base exits _ L r0 rt; exact Executes.refl _
  | succ m ih =>
    intro base exits h L r0 rt
    let ym := blanks m ++ r0 :: rt
    have h1 := Block.atom_exec h.sl (t := (L, none, ym))
      (t' := (none :: L, ym.head?.getD none, ym.tail)) rfl
    have h2 := ih h.seq_right (none :: L) r0 rt
    rw [rep_append_cons] at h2
    rw [repSeq_entry_succ _ _ Nat.zero_lt_one]
    have h12 := execComp h1 h2; rw [Nat.add_comm 1 m] at h12; exact h12

/-- Exact execution specification (`2 * |xs| + 1` steps) of `scanConvertX` on binary word `xs`. -/
theorem scanConvertX_exec {p : BinaryMachine.Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed scanConvertX p base exits) (xs : Word) :
    ∀ (L : List Symbol),
      Executes (step p) (base, L, (xs.map some).head?.getD none, (xs.map some).tail) (2 * xs.length + 1)
        (exits 0, List.replicate xs.length (some true) ++ L, some false, []) := by
  obtain ⟨hb, hc1⟩ := (h.loop Nat.zero_lt_two).s2z rfl Nat.zero_lt_one
  induction xs with
  | nil => intro L; exact Block.branch3_exec hb (t := (L, none, [])) (t' := (L, some false, [])) rfl
  | cons b xs ih =>
    intro L
    have hs2 := Block.atom_exec hc1.retarget (t := (L, some true, xs.map some))
      (t' := (some true :: L, (xs.map some).head?.getD none, (xs.map some).tail)) rfl
    have h12 : Executes (step p) (base, L, some b, xs.map some) 2
        (base, some true :: L, (xs.map some).head?.getD none, (xs.map some).tail) := by
      cases b
      · exact execComp (Block.branch3_exec hb (t := (L, some false, xs.map some)) rfl) hs2
      · exact execComp (Block.branch3_exec hb (t := (L, some true, xs.map some)) rfl) hs2
    have h3 := ih (some true :: L)
    rw [rep_append_cons] at h3
    rw [List.length_cons, Nat.mul_succ, Nat.add_right_comm, Nat.add_comm _ 2]
    exact execComp h12 h3

/-- Exact execution specification of `initUnbounded r` preparing `arena (|x| :: 0^r)` left of the sentinel. -/
theorem initUnbounded_exec {p : BinaryMachine.Program} {r base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (initUnbounded r) p base exits) (x : Word) :
    Executes (step p) (base, (initial x).2) (2 * r + 2 * x.length + 3)
      (exits 0, arena (x.length :: List.replicate r 0), some false, []) := by
  have hl := h.slp (seq_len_pos_r Nat.zero_lt_two)
  have hr1 := h.seq_right
  let xh := (x.map some).head?.getD none
  let xt := (x.map some).tail
  have hfirst := Block.atom_exec hl.sl (t := ([], xh, xt)) (t' := ([], none, xh :: xt)) rfl
  have hrem := rep_atom1_blanks r hl.seq_right (xh :: xt)
  have hs1 : Executes (step p) (base, [], xh, xt) (1 + r)
      (base + (repSeq (r + 1) (Block.atom 1)).len, [], none, blanks r ++ xh :: xt) := execComp hfirst hrem
  have hs2 := rep_atom2_blanks (r + 1) (hr1.slp Nat.zero_lt_two) [] xh xt
  rw [repSeq_entry_succ _ _ Nat.zero_lt_one, List.append_nil] at hs2
  have hs3 := scanConvertX_exec hr1.seq_right x (blanks (r + 1))
  have har : List.replicate x.length (some true) ++ blanks (r + 1) = arena (x.length :: List.replicate r 0) := by
    rw [arena_cons, arena_zeros r]; simp only [slot, blanks, List.replicate_succ, List.append_assoc, List.singleton_append]
  rw [har] at hs3
  have ht : 1 + r + (r + 1 + (2 * x.length + 1)) = 2 * r + 2 * x.length + 3 := by simp +arith only
  exact ht ▸ execComp hs1 (execComp hs2 hs3)

/-- Initial register vector for unbounded compilation: `[n, 0, ..., 0]` of length `r`. -/
def initUnboundedRegs : Nat → Nat → List Nat
  | 0, _ => []
  | r + 1, n => n :: List.replicate r 0

/-- Uniform row stride `5 * S + 4` allocated to each instruction in `compileUnbounded`. -/
def unboundedStride (S : Nat) : Nat := 5 * S + 4

/-- Unpadded `Block 2` implementing a single `RawRegInstr` over an `S`-slot arena for `r` registers. -/
def rawUnboundedInstr (S r : Nat) (ins : RawRegInstr) : Block 2 :=
  if ins.1 = 0 ∨ r ≤ (ins.1 - 1) / 2 then (Block.atom 4).retarget (fun _ => 0)
  else if ins.1 % 2 = 1 then (incSlot S ((ins.1 - 1) / 2)).retarget (fun _ => 0)
  else decSlot S ((ins.1 - 1) / 2)

private theorem incSlot_len_le {S j : Nat} (hj : j < S) : (incSlot S j).len ≤ 5 * S + 4 := by
  rw [incSlot_len, show 1 + (j * 1 + (2 + ((S - 1 - j) * 4 + 1))) = (j + 4 * (S - 1 - j)) + 4 by simp +arith only]
  exact Nat.add_le_add_right (Nat.le_trans (j_add_4sub_le hj) (Nat.mul_le_mul_right S (Nat.le_succ 4))) 4

private theorem decSlot_len_le {S j : Nat} (hj : j < S) : (decSlot S j).len ≤ 5 * S + 4 := by
  obtain ⟨S', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le j) hj))
  rw [decSlot_len, decPosTail_len, Nat.succ_sub_one,
    show 1 + (j * 1 + (1 + 1 + ((S' + 1 - j) * 1 + (1 + (1 + ((S' - j) * 4 + (1 + 1))))))) =
      (j + (S' + 1 - j)) + 4 * (S' - j) + 7 by simp +arith only,
    Nat.add_sub_of_le (Nat.le_of_lt hj), show 5 * (S' + 1) + 4 = (S' + 1) + 4 * S' + 8 by simp +arith only]
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 4 (Nat.sub_le S' j)) _) (Nat.le_succ 7)

/-- Every `rawUnboundedInstr S r ins` (`r < S`) fits within `unboundedStride S` rows. -/
theorem rawUnboundedInstr_len_le (S r : Nat) (hSr : r < S) (ins : RawRegInstr) :
    (rawUnboundedInstr S r ins).len ≤ unboundedStride S := by
  unfold rawUnboundedInstr unboundedStride
  split_ifs with h0 h1
  · exact Nat.le_add_left 1 _
  · exact incSlot_len_le (Nat.lt_trans (Nat.lt_of_not_ge fun h => h0 (Or.inr h)) hSr)
  · exact decSlot_len_le (Nat.lt_trans (Nat.lt_of_not_ge fun h => h0 (Or.inr h)) hSr)

/-- Stride-padded `Block 2` for one instruction in `compileUnbounded`. -/
def paddedUnboundedInstr (S r : Nat) (hSr : r < S) (ins : RawRegInstr) : Block 2 :=
  padBlock (unboundedStride S) (rawUnboundedInstr S r ins) (rawUnboundedInstr_len_le S r hSr ins)

/-- Base row address of the instruction table inside `compileUnbounded`. -/
abbrev unboundedIBase (r base : Nat) : Nat := base + (initUnbounded r).len
/-- Base row address of the trailing `wipeArena` block inside `compileUnbounded`. -/
abbrev unboundedWBase (r progLen base : Nat) : Nat :=
  unboundedIBase r base + progLen * unboundedStride (r + 1)
/-- Jump target row for program counter `q` (instruction `q` if in bounds, else `unboundedWBase`). -/
abbrev unboundedTgt (r progLen base q : Nat) : Nat :=
  if q < progLen then unboundedIBase r base + q * unboundedStride (r + 1)
  else unboundedWBase r progLen base
/-- Two-exit jump vector for one `RawRegInstr` in `compileUnbounded`. -/
abbrev unboundedExits (r progLen base : Nat) (ins : RawRegInstr) : Fin 2 → Nat :=
  if ins.1 = 0 ∨ r ≤ (ins.1 - 1) / 2 then
    exits2 (unboundedWBase r progLen base) (unboundedWBase r progLen base)
  else exits2 (unboundedTgt r progLen base ins.2.1) (unboundedTgt r progLen base ins.2.2)

/-- Compile an `r`-register `RawRegProg` into a single-exit `Block 1` (`initUnbounded` + instruction table + `wipeArena`). -/
def compileUnbounded (r : Nat) (prog : RawRegProg) : Block 1 where
  len := (initUnbounded r).len + prog.length * unboundedStride (r + 1) + (wipeArena (r + 1)).len
  rows base exits :=
    let mkSlot := fun idx b_i =>
      (paddedUnboundedInstr (r + 1) r (Nat.lt_succ_self r) (prog.getD idx mkHalt)).rows b_i
        (unboundedExits r prog.length base (prog.getD idx mkHalt))
    (initUnbounded r).rows base (exits1 (unboundedTgt r prog.length base 0)) ++
      slotTable (unboundedStride (r + 1)) prog.length mkSlot (unboundedIBase r base) ++
      (wipeArena (r + 1)).rows (unboundedWBase r prog.length base) exits
  rows_length base exits := by
    dsimp only
    rw [List.length_append, List.length_append, (initUnbounded r).rows_length,
      (wipeArena (r + 1)).rows_length, slotTable_length]
    intro idx _
    exact (paddedUnboundedInstr (r + 1) r (Nat.lt_succ_self r) (prog.getD idx mkHalt)).rows_length _ _

private theorem installed_part {k : Nat} {B : Block k} {p pre post : BinaryMachine.Program}
    {base b' L : Nat} {ex : Fin k → Nat}
    (hb : b' = base + pre.length) (hL : L = pre.length + B.len + post.length)
    (hlen : base + L ≤ p.length)
    (hget : ∀ j < L, p[base + j]? = (pre ++ B.rows b' ex ++ post)[j]?)
    (hex : ∀ i, ex i < p.length) :
    Installed B p b' ex := by
  subst hb hL
  exact ⟨hex, Nat.add_assoc base pre.length B.len ▸ Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right _ post.length) base) hlen,
   fun j hj => by
    have hr := hget (pre.length + j) (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj pre.length) (Nat.le_add_right _ post.length))
    rw [← Nat.add_assoc] at hr
    rw [hr, List.getElem?_append_left (by rw [List.length_append, B.rows_length]; exact Nat.add_lt_add_left hj _),
      List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]⟩

private theorem slotTable_slot_installed {k W M base preLen pc : Nat}
    {p pre post : BinaryMachine.Program} {mkSlot : Nat → Nat → BinaryMachine.Program}
    {B : Block k} {hle : B.len ≤ W} {ex : Fin k → Nat}
    (hget : ∀ j < preLen + M * W + post.length, p[base + j]? = ((pre ++ slotTable W M mkSlot (base + preLen)) ++ post)[j]?)
    (hpre : pre.length = preLen) (hmkW : ∀ i < M, (mkSlot i (base + preLen + i * W)).length = W)
    (hslot : mkSlot pc (base + preLen + pc * W) = (padBlock W B hle).rows (base + preLen + pc * W) ex)
    (hpc : pc < M) (hex : ∀ i, ex i < p.length) (hble : base + preLen + M * W ≤ p.length) :
    Installed B p (base + preLen + pc * W) ex := by
  have hst := slotTable_length W M mkSlot (base + preLen) hmkW
  apply Installed.of_padBlock (W := W) (hle := hle)
  refine ⟨hex, ?_, fun j hj => ?_⟩
  · change base + preLen + pc * W + W ≤ p.length
    rw [Nat.add_assoc (base + preLen), ← Nat.succ_mul]
    exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right W hpc) _) hble
  · have hlt_st : pc * W + j < M * W :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) ((Nat.succ_mul pc W).symm ▸ Nat.mul_le_mul_right W hpc)
    have hr := hget (preLen + (pc * W + j))
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hlt_st preLen) (Nat.le_add_right _ _))
    rw [← Nat.add_assoc base preLen, ← Nat.add_assoc (base + preLen)] at hr
    rw [hr, List.getElem?_append_left (by rw [List.length_append, hpre, hst]; exact Nat.add_lt_add_left hlt_st preLen),
      List.getElem?_append_right (hpre.symm ▸ Nat.le_add_right _ _), hpre, Nat.add_sub_cancel_left,
      slotTable_get W M mkSlot (base + preLen) hmkW hpc hj, hslot]

/-- Decomposition of `Installed (compileUnbounded r prog)` into installed initializer, per-instruction blocks, and trailing `wipeArena`. -/
theorem Installed.compileUnbounded_parts {r : Nat} {prog : RawRegProg} {p : BinaryMachine.Program}
    {base : Nat} {exits : Fin 1 → Nat} (h : Installed (compileUnbounded r prog) p base exits) :
    Installed (initUnbounded r) p base (exits1 (unboundedTgt r prog.length base 0)) ∧
    Installed (wipeArena (r + 1)) p (unboundedWBase r prog.length base) exits ∧
    ∀ pc < prog.length,
      Installed (rawUnboundedInstr (r + 1) r (prog.getD pc mkHalt)) p
        (unboundedIBase r base + pc * unboundedStride (r + 1))
        (unboundedExits r prog.length base (prog.getD pc mkHalt)) := by
  let mkSlot := fun idx b_i =>
    (paddedUnboundedInstr (r + 1) r (Nat.lt_succ_self r) (prog.getD idx mkHalt)).rows b_i
      (unboundedExits r prog.length base (prog.getD idx mkHalt))
  have hmkW : ∀ idx < prog.length, (mkSlot idx (unboundedIBase r base + idx * unboundedStride (r + 1))).length =
      unboundedStride (r + 1) :=
    fun idx _ => (paddedUnboundedInstr (r + 1) r (Nat.lt_succ_self r) (prog.getD idx mkHalt)).rows_length _ _
  let st := slotTable (unboundedStride (r + 1)) prog.length mkSlot (unboundedIBase r base)
  have hst_len : st.length = prog.length * unboundedStride (r + 1) :=
    slotTable_length (unboundedStride (r + 1)) prog.length mkSlot (unboundedIBase r base) hmkW
  obtain ⟨hex, hble, hget⟩ := h
  have hwipe_lt : unboundedWBase r prog.length base < p.length := by
    have h1 : unboundedWBase r prog.length base + (wipeArena (r + 1)).len ≤ p.length := by
      simp only [compileUnbounded, unboundedWBase, unboundedIBase, Nat.add_assoc] at hble ⊢; exact hble
    exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.add_pos_left Nat.zero_lt_one _)) h1
  have htgt_lt : ∀ q, unboundedTgt r prog.length base q < p.length := fun q => by
    dsimp only [unboundedTgt]; split_ifs with hq
    · exact Nat.lt_trans (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hq (Nat.add_pos_right _ (Nat.succ_pos 3))) _) hwipe_lt
    · exact hwipe_lt
  let iRows := (initUnbounded r).rows base (exits1 (unboundedTgt r prog.length base 0))
  let wRows := (wipeArena (r + 1)).rows (unboundedWBase r prog.length base) exits
  have hiLen : iRows.length = (initUnbounded r).len := (initUnbounded r).rows_length _ _
  have hwLen : wRows.length = (wipeArena (r + 1)).len := (wipeArena (r + 1)).rows_length _ _
  refine ⟨?_, ?_, fun pc hpc => ?_⟩
  · exact installed_part (pre := []) (post := st ++ wRows) (Nat.add_zero base).symm
      (by simp only [compileUnbounded, List.length_nil, Nat.zero_add, List.length_append, hst_len, hwLen, Nat.add_assoc])
      hble (fun j hj => by rw [hget j hj]; simp only [compileUnbounded, List.nil_append, List.append_assoc, st, wRows]; rfl)
      (fun _ => htgt_lt 0)
  · exact installed_part (pre := iRows ++ st) (post := [])
      (by simp only [unboundedWBase, unboundedIBase, List.length_append, hiLen, hst_len, Nat.add_assoc])
      (by simp only [compileUnbounded, List.length_append, List.length_nil, hiLen, hst_len, Nat.add_zero])
      hble (fun j hj => by rw [hget j hj]; simp only [compileUnbounded, List.append_nil, iRows, st]; rfl) hex
  · exact slotTable_slot_installed (post := wRows)
      (fun j hj => hget j (by rw [hwLen] at hj; exact hj)) hiLen hmkW rfl hpc
      (fun | ⟨0, _⟩ => by dsimp only [unboundedExits]; split_ifs <;> [exact hwipe_lt; exact htgt_lt _] | ⟨_ + 1, _⟩ => by dsimp only [unboundedExits]; split_ifs <;> [exact hwipe_lt; exact htgt_lt _])
      (Nat.le_of_lt hwipe_lt)

private theorem list_getD_append_zero : ∀ (regs : List Nat) {j : Nat} (_hj : j < regs.length),
    (regs ++ [0]).getD j 0 = regs.getD j 0 ∧
    ∀ v, (regs ++ [0]).set j v = regs.set j v ++ [0] := by
  intro regs
  induction regs with
  | nil => intro j hj; exact absurd hj (Nat.not_lt_zero _)
  | cons r0 rs ih =>
    intro j hj
    cases j with
    | zero => exact ⟨rfl, fun _ => rfl⟩
    | succ j =>
      obtain ⟨h1, h2⟩ := ih (Nat.lt_of_succ_lt_succ hj)
      exact ⟨h1, fun v => congrArg (r0 :: ·) (h2 v)⟩

private theorem regStepCfg_none_halt_cond {r : Nat} {prog : RawRegProg} {c : RegConfig}
    (hcf : regStepCfg r prog c = none) (hpc : c.1 < prog.length) :
    (prog[c.1]).1 = 0 ∨ r ≤ ((prog[c.1]).1 - 1) / 2 := by
  by_contra hact
  have h1 : (prog[c.1]).1 ≠ 0 := fun h0 => hact (Or.inl h0)
  have h2 : ((prog[c.1]).1 - 1) / 2 < r := Nat.lt_of_not_ge fun hge => hact (Or.inr hge)
  have hsome : regStepCfg r prog c ≠ none := by
    unfold regStepCfg regStep
    rw [List.getElem?_eq_getElem hpc]; dsimp only
    rcases hins : prog[c.1] with ⟨op, na, nb⟩
    rw [hins] at h1 h2; simp only [h1, ↓reduceIte, h2]; split_ifs <;> simp
  exact hsome hcf

private theorem list_getD_eq {α : Type*} (l : List α) (d : α) {i : Nat} (hi : i < l.length) :
    l.getD i d = l[i] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl

private theorem unb_step_bound {t' t1 ts s M r' : Nat} (hs : s ≤ M)
    (ht1 : t1 ≤ 2 * s + 5 * (r' + 2) + 6)
    (hts : ts ≤ t' * (2 * M + 5 * (r' + 2) + 6) + (3 * M + 2 * (r' + 2) + 5)) :
    t1 + ts ≤ (t' + 1) * (2 * M + 5 * (r' + 2) + 6) + (3 * M + 2 * (r' + 2) + 5) := by
  have h1 := Nat.add_le_add (Nat.le_trans ht1 (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hs) _) _)) hts
  rw [Nat.succ_mul]; simp +arith only at h1 ⊢; exact h1

private theorem unb_final_bound {T M n r' ts : Nat}
    (hts : ts ≤ T * (2 * M + 5 * (r' + 2) + 6) + (3 * M + 2 * (r' + 2) + 5)) :
    (2 * (r' + 1) + 2 * n + 3) + ts ≤ 16 * (T + 1) * (M + n + (r' + 1) + 4) := by
  have h1 : 2 * M + 5 * (r' + 2) + 6 ≤ 16 * (M + n + (r' + 1) + 4) := by
    have := Nat.add_le_add (Nat.mul_le_mul_right M (by decide : 2 ≤ 16)) (Nat.mul_le_mul_right r' (by decide : 5 ≤ 16))
    simp +arith only at this ⊢
  have h2 : (2 * (r' + 1) + 2 * n + 3) + (3 * M + 2 * (r' + 2) + 5) ≤ 16 * (M + n + (r' + 1) + 4) := by
    have := Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right M (by decide : 3 ≤ 16))
      (Nat.mul_le_mul_right n (by decide : 2 ≤ 16))) (Nat.mul_le_mul_right r' (by decide : 4 ≤ 16))
    simp +arith only at this ⊢
  have h3 : (2 * (r' + 1) + 2 * n + 3) + ts ≤ T * (16 * (M + n + (r' + 1) + 4)) + 16 * (M + n + (r' + 1) + 4) := by
    have ha := Nat.add_le_add_left hts (2 * (r' + 1) + 2 * n + 3)
    rw [Nat.add_left_comm] at ha
    exact Nat.le_trans ha (Nat.add_le_add (Nat.mul_le_mul_left T h1) h2)
  rw [← Nat.succ_mul, ← Nat.mul_assoc, Nat.mul_comm (T + 1) 16] at h3
  exact h3

private theorem unb_base_bound {tw s M r' : Nat} (hs : s ≤ M) (htw : tw ≤ 3 * s + 2 * (r' + 2) + 4) :
    1 + tw ≤ 0 * (2 * M + 5 * (r' + 2) + 6) + (3 * M + 2 * (r' + 2) + 5) := by
  have := Nat.le_trans htw (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 3 hs) _) 4)
  simp +arith only at this ⊢; exact this

private theorem unb_r0_bound {n maxRegSum tw c : Nat} (hc : c ≤ 1) (htw : tw ≤ 3 * n + 6) :
    (2 * 0 + 2 * n + 3) + (c + tw) ≤ 16 * (0 + 1) * (maxRegSum + n + 0 + 4) := by
  have h1 := Nat.add_le_add hc (Nat.le_trans htw (Nat.add_le_add_right (Nat.mul_le_mul_right n (by decide : 3 ≤ 14)) 6))
  simp +arith only at h1 ⊢; exact Nat.le_trans h1 (by simp +arith only)

private theorem compileUnbounded_len_pos (r : Nat) (prog : RawRegProg) : 0 < (compileUnbounded r prog).len :=
  Nat.add_pos_right _ (Nat.add_pos_left Nat.zero_lt_one _)

/-- Step-counted simulation theorem for `compileUnbounded r prog` given halting time `T_reg` and peak register sum `maxRegSum`. -/
theorem compileUnbounded_exec {r : Nat} {prog : RawRegProg} {p : BinaryMachine.Program}
    {base : Nat} {exits : Fin 1 → Nat} (h : Installed (compileUnbounded r prog) p base exits)
    (x : Word) {T_reg maxRegSum : Nat}
    (hhalt : HaltsIn (regStepCfg r prog) (0, initUnboundedRegs r x.length) T_reg)
    (hmax : ∀ u ≤ T_reg, (regRun r prog u (0, initUnboundedRegs r x.length)).1.2.sum ≤ maxRegSum) :
    ∃ T_phys nl, T_reg ≤ T_phys ∧
      T_phys ≤ 16 * (T_reg + 1) * (maxRegSum + x.length + r + 4) ∧
      Executes (step p) (entry (compileUnbounded r prog) base exits, (initial x).2) T_phys
        (exits 0, blanks nl, none, []) := by
  rw [entry_of_pos (compileUnbounded_len_pos r prog)]
  obtain ⟨hinit, hwipe, hinstr⟩ := Installed.compileUnbounded_parts h
  have hs_init := initUnbounded_exec hinit x
  cases r with
  | zero =>
    obtain ⟨cf, hex0, _⟩ := hhalt
    have hT0 : T_reg = 0 := by
      cases hex0 with
      | refl => rfl
      | next hs _ =>
        unfold regStepCfg regStep at hs
        rcases hp : prog[0]? with _ | ⟨op, a, b⟩ <;> simp [hp] at hs
    subst hT0
    have h0_to_wipe : Executes (step p) (unboundedTgt 0 prog.length base 0, arena [x.length], some false, [])
        (if 0 < prog.length then 1 else 0)
        (unboundedWBase 0 prog.length base, arena [x.length], some false, []) := by
      dsimp only [unboundedTgt]
      split_ifs with hp0
      · have hi0 := hinstr 0 hp0
        simp only [Nat.zero_mul, Nat.add_zero, unboundedExits, Nat.zero_le, or_true, ↓reduceIte,
          rawUnboundedInstr] at hi0
        exact Block.atom_exec hi0.retarget (t := (arena [x.length], some false, []))
          (t' := (arena [x.length], some false, [])) rfl
      · exact Executes.refl _
    obtain ⟨tw, nl, _, htw, hs_wipe⟩ := wipeArena_exec hwipe [x.length] rfl 0 []
    simp only [blanks, List.replicate_zero, List.append_nil] at hs_wipe
    simp only [exits1_app] at hs_init
    refine ⟨(2 * 0 + 2 * x.length + 3) + ((if 0 < prog.length then 1 else 0) + tw), nl, Nat.zero_le _, ?_,
      execComp hs_init (execComp h0_to_wipe hs_wipe)⟩
    have hc : (if 0 < prog.length then 1 else 0) ≤ 1 := by split_ifs <;> [exact Nat.le_refl 1; exact Nat.zero_le 1]
    exact unb_r0_bound hc (by simpa only [List.sum_cons, List.sum_nil, Nat.add_zero] using htw)
  | succ r' =>
    have hinit_pad : x.length :: List.replicate (r' + 1) 0 = initUnboundedRegs (r' + 1) x.length ++ [0] := by
      simp [initUnboundedRegs, List.replicate_succ']
    rw [hinit_pad] at hs_init; simp only [exits1_app] at hs_init
    obtain ⟨cf, hex, hcf_none⟩ := hhalt
    have hsim : ∀ {c cf' : RegConfig} {t : Nat} (he : Executes (regStepCfg (r' + 1) prog) c t cf')
        (_hcf : regStepCfg (r' + 1) prog cf' = none)
        (hc_len : c.2.length = r' + 1)
        (hbnd : ∀ u ≤ t, (regRun (r' + 1) prog u c).1.2.sum ≤ maxRegSum) (B : Nat),
        ∃ ts nl, t ≤ ts ∧
          ts ≤ t * (2 * maxRegSum + 5 * (r' + 2) + 6) + (3 * maxRegSum + 2 * (r' + 2) + 5) ∧
          Executes (step p) (unboundedTgt (r' + 1) prog.length base c.1,
            arena (c.2 ++ [0]) ++ blanks B, some false, []) ts
            (exits 0, blanks nl, none, []) := by
      intro c cf' t he
      induction he with
      | refl c =>
        intro hcf hc_len hbnd B
        have hc_sum : c.2.sum ≤ maxRegSum := hbnd 0 (Nat.zero_le _)
        have hpad_len : (c.2 ++ [0]).length = r' + 2 := by rw [List.length_append, hc_len]; rfl
        have hpad_sum : (c.2 ++ [0]).sum = c.2.sum := by simp
        obtain ⟨tw, nl, _, htw, hs_wipe⟩ := wipeArena_exec hwipe (c.2 ++ [0]) hpad_len B []
        by_cases hpc : c.1 < prog.length
        · have hi := hinstr c.1 hpc
          have hhalt_cond := regStepCfg_none_halt_cond hcf hpc
          rw [list_getD_eq prog mkHalt hpc] at hi
          simp only [unboundedExits, hhalt_cond, ↓reduceIte, rawUnboundedInstr] at hi
          have hs0 := Block.atom_exec hi.retarget (t := (arena (c.2 ++ [0]) ++ blanks B, some false, []))
            (t' := (arena (c.2 ++ [0]) ++ blanks B, some false, [])) rfl
          have h_tgt : unboundedTgt (r' + 1) prog.length base c.1 =
              unboundedIBase (r' + 1) base + c.1 * unboundedStride (r' + 2) := by simp only [unboundedTgt, hpc, ↓reduceIte]
          rw [← h_tgt] at hs0
          exact ⟨1 + tw, nl, Nat.zero_le _, unb_base_bound hc_sum (hpad_sum ▸ htw), execComp hs0 hs_wipe⟩
        · have h_tgt : unboundedTgt (r' + 1) prog.length base c.1 = unboundedWBase (r' + 1) prog.length base := by
            simp only [unboundedTgt, hpc, ↓reduceIte]
          rw [← h_tgt] at hs_wipe
          exact ⟨tw, nl, Nat.zero_le _, Nat.le_trans (Nat.le_add_left tw 1) (unb_base_bound hc_sum (hpad_sum ▸ htw)), hs_wipe⟩
      | @next c c' cf' t' hs he' ih =>
        intro hcf hc_len hbnd B
        have hc_sum : c.2.sum ≤ maxRegSum := hbnd 0 (Nat.zero_le _)
        have hc'_len : c'.2.length = r' + 1 := (regStep_length hs).trans hc_len
        have hbnd' : ∀ u ≤ t', (regRun (r' + 1) prog u c').1.2.sum ≤ maxRegSum := fun u hu => by
          have := hbnd (u + 1) (Nat.add_le_add_right hu 1)
          simpa only [regRun, ClockedSearch.run, hs] using this
        obtain ⟨hpc, op, na, nb, hins, hcond, hjr, hcase⟩ := regStepCfg_some_cases hs
        have h_tgt : unboundedTgt (r' + 1) prog.length base c.1 =
            unboundedIBase (r' + 1) base + c.1 * unboundedStride (r' + 2) := by simp only [unboundedTgt, hpc, ↓reduceIte]
        have hi := hinstr c.1 hpc
        rw [list_getD_eq prog mkHalt hpc, hins] at hi
        simp only [unboundedExits, hcond, ↓reduceIte, rawUnboundedInstr] at hi
        have hjS : (op - 1) / 2 < r' + 2 := Nat.lt_succ_of_lt hjr
        have hpad_len : (c.2 ++ [0]).length = r' + 2 := by rw [List.length_append, hc_len]; rfl
        have hpad_sum : (c.2 ++ [0]).sum = c.2.sum := by simp
        obtain ⟨hgd, hset⟩ := list_getD_append_zero c.2 (hc_len ▸ hjr)
        have hstep : ∃ t1 B1, 1 ≤ t1 ∧ t1 ≤ 2 * c.2.sum + 5 * (r' + 2) + 6 ∧
            Executes (step p) (unboundedIBase (r' + 1) base + c.1 * unboundedStride (r' + 2),
              arena (c.2 ++ [0]) ++ blanks B, some false, []) t1
              (unboundedTgt (r' + 1) prog.length base c'.1, arena (c'.2 ++ [0]) ++ blanks B1, some false, []) := by
          rcases hcase with ⟨hmod, rfl⟩ | ⟨hmod, hz, rfl⟩ | ⟨hmod, hpos, rfl⟩
          · simp only [hmod, ↓reduceIte] at hi
            obtain ⟨t1, ht1_lo, ht1_hi, hs1⟩ := incSlot_exec hi.retarget (c.2 ++ [0]) hpad_len hjS B []
            rw [hgd, hset] at hs1; exact ⟨t1, B - 1, ht1_lo, Nat.le_succ_of_le (hpad_sum ▸ ht1_hi), hs1⟩
          · simp only [hmod, ↓reduceIte] at hi
            obtain ⟨t1, ht1_lo, ht1_hi, hs1⟩ := decSlot_exec_zero hi (c.2 ++ [0]) hpad_len hjS (hgd.trans hz) B []
            exact ⟨t1, B, ht1_lo, hpad_sum ▸ ht1_hi, hs1⟩
          · simp only [hmod, ↓reduceIte] at hi
            obtain ⟨t1, B', ht1_lo, ht1_hi, hs1⟩ := decSlot_exec_pos hi (c.2 ++ [0]) hpad_len hjS (hgd.symm ▸ hpos) B []
            rw [hgd, hset] at hs1; exact ⟨t1, B', ht1_lo, hpad_sum ▸ ht1_hi, hs1⟩
        obtain ⟨t1, B1, ht1_lo, ht1_hi, hs1⟩ := hstep
        obtain ⟨ts, nl, hts_lo, hts_hi, hs_rest⟩ := ih hcf hc'_len hbnd' B1
        exact ⟨t1 + ts, nl, Nat.add_comm ts t1 ▸ Nat.add_le_add hts_lo ht1_lo,
          unb_step_bound hc_sum ht1_hi hts_hi, h_tgt ▸ execComp hs1 hs_rest⟩
    obtain ⟨ts, nl, hts_lo, hts_hi, hs_sim⟩ := hsim hex hcf_none (by simp [initUnboundedRegs]) hmax 0
    simp only [blanks, List.replicate_zero, List.append_nil] at hs_sim
    exact ⟨(2 * (r' + 1) + 2 * x.length + 3) + ts, nl, Nat.le_trans hts_lo (Nat.le_add_left ts _),
      unb_final_bound hts_hi, execComp hs_init hs_sim⟩

/-- Complete `BinaryMachine.Program` compiling `compileUnbounded r prog` followed by halting with constant output `b`. -/
def compileUnboundedProg (r : Nat) (prog : RawRegProg) (b : Bool) : BinaryMachine.Program :=
  ((compileUnbounded r prog).seq (Block.haltBool b)).toProgram

/-- Evaluation soundness of `compileUnboundedProg`: returns `some b` within the explicit polynomial bound in `(r, |x|, T_reg, maxRegSum)`. -/
theorem compileUnboundedProg_eval (r : Nat) (prog : RawRegProg) (b : Bool) (x : Word)
    {T_reg maxRegSum : Nat}
    (hhalt : HaltsIn (regStepCfg r prog) (0, initUnboundedRegs r x.length) T_reg)
    (hmax : ∀ u ≤ T_reg, (regRun r prog u (0, initUnboundedRegs r x.length)).1.2.sum ≤ maxRegSum) :
    ∃ T_total, T_reg + 1 ≤ T_total ∧
      T_total ≤ 16 * (T_reg + 1) * (maxRegSum + x.length + r + 4) + 1 ∧
      (∀ fuel, T_total ≤ fuel → evaluate (compileUnboundedProg r prog b) x fuel = some b) ∧
      (∀ fuel, fuel < T_total → evaluate (compileUnboundedProg r prog b) x fuel = none) := by
  let B0 := (compileUnbounded r prog).seq (Block.haltBool b)
  have hinst : Installed B0 (compileUnboundedProg r prog b) 0 Fin.elim0 := Installed.toProgram B0
  have h1 := hinst.seq_left (Or.inr Nat.zero_lt_two)
  have h2 := hinst.seq_right
  obtain ⟨Tp, nl, hlo, hhi, hex1⟩ := compileUnbounded_exec h1 x hhalt hmax
  rw [entry_of_pos (compileUnbounded_len_pos r prog), exits1_app, entry_of_pos Nat.zero_lt_two, Nat.zero_add] at hex1
  rw [Nat.zero_add] at h2
  obtain ⟨hex2, hobs⟩ := Block.haltBool_exec b h2 (blanks nl, none, [])
  have hfull : Executes (step (compileUnboundedProg r prog b)) (initial x) (Tp + 1)
      ((compileUnbounded r prog).len + 1, write (some b) (blanks nl, none, [])) := execComp hex1 hex2
  have hhalts : HaltsIn (step (compileUnboundedProg r prog b)) (initial x) (Tp + 1) :=
    ⟨_, hfull, haltOutput_halts _ _ hobs⟩
  refine ⟨Tp + 1, Nat.add_le_add_right hlo 1, Nat.add_le_add_right hhi 1,
    fun fuel hf => evaluate_of_executes_halt hf hfull hobs,
    fun fuel hf => timeout _ _ _ fun u hu hh =>
      Nat.not_lt_of_ge hu (haltsIn_unique _ _ hh hhalts ▸ hf)⟩

/-! ## Input-Preserving Fuel Initializer and `compileFuelBounded` -/

/-- `Block 1` opening a 2-cell blank bubble immediately to the left of input `x`. -/
def setupBubble : Block 1 := (Block.atom 1).seq ((Block.atom 1).seq (Block.atom 2))
/-- `Block 1` scanning left across copied input bits until the bubble blank delimiter. -/
def skipBitsLeft : Block 1 := Block.loop (Block.branch3 (0, 1) (1, 1) (1, 1))
/-- `Block 1` extending the left unary counter of `some true`s by one cell. -/
def growOnesLeft : Block 1 := Block.loop (Block.branch3 (0, 5) (0, 5) (1, 1))
/-- `Block 1` scanning right across the unary counter of `some true`s to its right delimiter. -/
def skipOnesRight : Block 1 := Block.loop (Block.branch3 (0, 2) (0, 2) (1, 2))
/-- `Block 1` scanning right across copied input bits back to the active bubble blank. -/
def skipBitsRight : Block 1 := Block.loop (Block.branch3 (0, 3) (1, 2) (1, 2))
/-- `Block 1` scanning left across the unary counter without modifying it. -/
def skipOnesStay : Block 1 := Block.loop (Block.branch3 (0, 3) (0, 3) (1, 1))

/-- `Block 1` incrementing the left-of-bubble unary length counter and returning to the bubble. -/
def incBubbleCounter : Block 1 :=
  skipBitsLeft.seq (growOnesLeft.seq (skipOnesRight.seq skipBitsRight))

/-- `Block 1` shifting one input bit one cell left across the bubble. -/
def bubbleShiftBit : Block 1 :=
  (Block.branch3 (0, 3) (0, 3) (1, 3)).seq2
    ((Block.atom 1).seq (Block.atom 4)) ((Block.atom 1).seq (Block.atom 5))

/-- `Block 1` bubble-shifting every bit of input `x` left while counting `|x|` in unary to its left. -/
def bubbleLoop : Block 1 :=
  Block.loop ((Block.atom 2).seq ((Block.branch3 (0, 3) (1, 4) (1, 5)).seq2
    (Block.nop.retarget (fun _ => 0)) ((bubbleShiftBit.seq incBubbleCounter).retarget (fun _ => 1))))

/-- `Block 1` restoring one input bit one cell right across the bubble. -/
def restoreShiftBit : Block 1 :=
  (Block.branch3 (0, 3) (0, 3) (1, 3)).seq2
    ((Block.atom 2).seq ((Block.atom 4).seq (Block.atom 1)))
    ((Block.atom 2).seq ((Block.atom 5).seq (Block.atom 1)))

/-- `Block 1` restoring all bits of input `x` back to their original positions on the right. -/
def restoreLoop : Block 1 :=
  Block.loop ((Block.atom 1).seq ((Block.branch3 (0, 3) (1, 4) (1, 5)).seq2
    (Block.nop.retarget (fun _ => 0)) (restoreShiftBit.retarget (fun _ => 1))))

/-- `Block 1` padding `r` zero register slots to the left of the unary `|x|` fuel counter and placing the sentinel. -/
def padFuelArena (r : Nat) : Block 1 :=
  (Block.atom 1).seq (skipOnesStay.seq ((repSeq r (Block.atom 1)).seq
    ((repSeq (r + 1) (Block.atom 2)).seq (skipOnesRight.seq (Block.atom 4)))))

/-- Input-preserving initializer `Block 1` creating the `(r + 2)`-slot arena `[|x|, 0, ..., 0]` to the left of `x` without modifying `x`. -/
def initPreserveX (r : Nat) : Block 1 :=
  setupBubble.seq (bubbleLoop.seq ((Block.atom 1).seq (restoreLoop.seq (padFuelArena r))))

/-- Row length of `setupBubble` is `3`. -/
@[simp] theorem setupBubble_len : setupBubble.len = 3 := rfl
/-- Row length of `skipBitsLeft` is `1`. -/
@[simp] theorem skipBitsLeft_len : skipBitsLeft.len = 1 := rfl
/-- Row length of `growOnesLeft` is `1`. -/
@[simp] theorem growOnesLeft_len : growOnesLeft.len = 1 := rfl
/-- Row length of `skipOnesRight` is `1`. -/
@[simp] theorem skipOnesRight_len : skipOnesRight.len = 1 := rfl
/-- Row length of `skipBitsRight` is `1`. -/
@[simp] theorem skipBitsRight_len : skipBitsRight.len = 1 := rfl
/-- Row length of `skipOnesStay` is `1`. -/
@[simp] theorem skipOnesStay_len : skipOnesStay.len = 1 := rfl
/-- Row length of `incBubbleCounter` is `4`. -/
@[simp] theorem incBubbleCounter_len : incBubbleCounter.len = 4 := rfl
/-- Row length of `bubbleShiftBit` is `5`. -/
@[simp] theorem bubbleShiftBit_len : bubbleShiftBit.len = 5 := rfl
/-- Row length of `bubbleLoop` is `11`. -/
@[simp] theorem bubbleLoop_len : bubbleLoop.len = 11 := rfl
/-- Row length of `restoreShiftBit` is `7`. -/
@[simp] theorem restoreShiftBit_len : restoreShiftBit.len = 7 := rfl
/-- Row length of `restoreLoop` is `9`. -/
@[simp] theorem restoreLoop_len : restoreLoop.len = 9 := rfl
/-- Row length formula for `padFuelArena r`. -/
@[simp] theorem padFuelArena_len (r : Nat) : (padFuelArena r).len = 1 + (1 + (r * 1 + ((r + 1) * 1 + (1 + 1)))) := by
  simp [padFuelArena]
/-- Row length formula for `initPreserveX r`. -/
@[simp] theorem initPreserveX_len (r : Nat) : (initPreserveX r).len = 3 + (11 + (1 + (9 + (padFuelArena r).len))) := by
  simp [initPreserveX]

/-- Execution specification of `skipBitsLeft` scanning left across `pref`. -/
theorem skipBitsLeft_exec {p : BinaryMachine.Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed skipBitsLeft p base exits) (pref : Word) (rest R : List Symbol) :
    Executes (step p) (base, leftView ((pref.map some).reverse ++ none :: rest) R) (pref.length + 1)
      (exits 0, leftView rest (none :: (pref.map some) ++ R)) := by
  have hb := h.loop Nat.zero_lt_one
  induction pref using List.reverseRecOn generalizing R with
  | nil =>
    exact Block.branch3_exec hb (t := leftView (none :: rest) R)
      (t' := leftView rest (none :: R)) (congrArg some (left_leftView_cons none rest R))
  | append_singleton ps b ih =>
    have hs1 : Executes (step p) (base, leftView (some b :: ((ps.map some).reverse ++ none :: rest)) R) 1
        (base, leftView ((ps.map some).reverse ++ none :: rest) (some b :: R)) := by
      cases b <;> exact Block.branch3_exec hb (congrArg some (left_leftView_cons _ _ _))
    have hs2 := ih (some b :: R)
    have h12 := execComp hs1 hs2; rw [Nat.add_comm 1 (ps.length + 1)] at h12
    simpa only [List.map_append, List.map_singleton, List.reverse_append, List.reverse_singleton,
      List.nil_append, List.length_append, List.length_singleton, List.cons_append, List.append_assoc] using h12

/-- Execution specification of `growOnesLeft` appending a `some true` to `k` unary ones. -/
theorem growOnesLeft_exec {p : BinaryMachine.Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed growOnesLeft p base exits) (k : Nat) (R : List Symbol) :
    Executes (step p) (base, leftView (List.replicate k (some true)) R) (k + 1)
      (exits 0, [], some true, List.replicate k (some true) ++ R) := by
  have hb := h.loop Nat.zero_lt_one
  induction k generalizing R with
  | zero => exact Block.branch3_exec hb (t := ([], none, R)) (t' := ([], some true, R)) rfl
  | succ k ih =>
    have hs1 : Executes (step p) (base, leftView (some true :: List.replicate k (some true)) R) 1
        (base, leftView (List.replicate k (some true)) (some true :: R)) :=
      Block.branch3_exec hb (congrArg some (left_leftView_cons _ _ _))
    have hs2 := ih (some true :: R)
    rw [rep_append_cons] at hs2
    exact Nat.add_comm 1 (k + 1) ▸ execComp hs1 hs2

/-- Execution specification of `skipOnesRight` scanning right across `k` unary ones. -/
theorem skipOnesRight_exec {p : BinaryMachine.Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed skipOnesRight p base exits) (k : Nat) (L : List Symbol) (r0 : Symbol) (rt : List Symbol) :
    let ys := List.replicate k (some true) ++ none :: r0 :: rt
    Executes (step p) (base, L, ys.head?.getD none, ys.tail) (k + 1)
      (exits 0, none :: (List.replicate k (some true) ++ L), r0, rt) := by
  have hb := h.loop Nat.zero_lt_one
  induction k generalizing L with
  | zero => exact Block.branch3_exec hb (t := (L, none, r0 :: rt)) (t' := (none :: L, r0, rt)) rfl
  | succ k ih =>
    let yk := List.replicate k (some true) ++ none :: r0 :: rt
    have hs1 : Executes (step p) (base, L, some true, yk) 1
        (base, some true :: L, yk.head?.getD none, yk.tail) := Block.branch3_exec hb rfl
    have hs2 := ih (some true :: L)
    rw [rep_append_cons] at hs2
    exact Nat.add_comm 1 (k + 1) ▸ execComp hs1 hs2

/-- Execution specification of `skipBitsRight` scanning right across copied word `w`. -/
theorem skipBitsRight_exec {p : BinaryMachine.Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed skipBitsRight p base exits) (w : Word) (L R : List Symbol) :
    let ys := (w.map some) ++ none :: R
    Executes (step p) (base, L, ys.head?.getD none, ys.tail) (w.length + 1)
      (exits 0, (w.map some).reverse ++ L, none, R) := by
  have hb := h.loop Nat.zero_lt_one
  induction w generalizing L with
  | nil => exact Block.branch3_exec hb (t := (L, none, R)) (t' := (L, none, R)) rfl
  | cons b ws ih =>
    let yw := (ws.map some) ++ none :: R
    have hs1 : Executes (step p) (base, L, some b, yw) 1 (base, some b :: L, yw.head?.getD none, yw.tail) := by
      cases b <;> exact Block.branch3_exec hb rfl
    have hs2 := ih (some b :: L)
    rw [List.length_cons, Nat.add_comm _ 1, List.map_cons, List.reverse_cons, List.append_assoc]
    exact execComp hs1 hs2

/-- Execution specification of `skipOnesStay` scanning left across `k` unary ones and stopping on the leading blank. -/
theorem skipOnesStay_exec {p : BinaryMachine.Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed skipOnesStay p base exits) (k : Nat) (R : List Symbol) :
    Executes (step p) (base, leftView (List.replicate k (some true)) R) (k + 1)
      (exits 0, [], none, List.replicate k (some true) ++ R) := by
  have hb := h.loop Nat.zero_lt_one
  induction k generalizing R with
  | zero => exact Block.branch3_exec hb (t := ([], none, R)) (t' := ([], none, R)) rfl
  | succ k ih =>
    have hs1 : Executes (step p) (base, leftView (some true :: List.replicate k (some true)) R) 1
        (base, leftView (List.replicate k (some true)) (some true :: R)) :=
      Block.branch3_exec hb (congrArg some (left_leftView_cons _ _ _))
    have hs2 := ih (some true :: R)
    rw [rep_append_cons] at hs2
    exact Nat.add_comm 1 (k + 1) ▸ execComp hs1 hs2

private theorem bubbleLoop_bound {np ns tr : Nat} (htr : tr ≤ ns * (4 * (np + 1 + ns) + 12) + 2) :
    (1 + (1 + (3 + ((np + 1 + 1) + ((np + 1) + ((np + 2) + (np + 1 + 1))))))) + tr ≤
      (ns + 1) * (4 * (np + (ns + 1)) + 12) + 2 := by
  have h1 := Nat.add_le_add (Nat.mul_le_mul_left 4 (Nat.le_add_right np (ns + 1))) htr
  rw [Nat.succ_mul]; simp +arith only [show np + 1 + ns = np + (ns + 1) from by simp +arith only] at h1 ⊢; exact h1

/-- Step-bounded execution specification of `bubbleLoop` counting and shifting input suffix `suff`. -/
theorem bubbleLoop_exec {p : BinaryMachine.Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed bubbleLoop p base exits) (nr : Nat) :
    ∀ (suff pref : Word),
      ∃ t, t ≤ suff.length * (4 * (pref.length + suff.length) + 12) + 2 ∧
        Executes (step p) (base, (pref.map some).reverse ++ none :: List.replicate pref.length (some true),
          none, (suff.map some) ++ blanks nr) t
          (exits 0, none :: (((pref ++ suff).map some).reverse ++ none ::
            List.replicate (pref.length + suff.length) (some true)), none, blanks (nr - 1)) := by
  have hbody := h.loop (Nat.succ_pos 10)
  have ha2 := hbody.slp (Nat.succ_pos 9)
  obtain ⟨hb0, hc1⟩ := hbody.seq_right.s2z rfl (Nat.succ_pos 8)
  have hstep := hc1.retarget; have hinc := hstep.seq_right
  obtain ⟨hbs, hc_f, hc_t⟩ := (hstep.slp (Nat.succ_pos 3)).s2p Nat.zero_lt_two Nat.zero_lt_two
  have hi1 := hinc.seq_right; have hi2 := hi1.seq_right
  intro suff
  induction suff with
  | nil =>
    intro pref
    let Lp := (pref.map some).reverse ++ none :: List.replicate pref.length (some true)
    have hbnr : right (Lp, none, blanks nr) = (none :: Lp, none, blanks (nr - 1)) := by cases nr <;> rfl
    have hs1 := Block.atom_exec ha2 (t := (Lp, none, blanks nr))
      (t' := (none :: Lp, none, blanks (nr - 1))) (congrArg some hbnr)
    have hs2 : Executes (step p) (base + 1, none :: Lp, none, blanks (nr - 1)) 1
        (exits 0, none :: Lp, none, blanks (nr - 1)) := Block.branch3_exec hb0 rfl
    exact ⟨2, Nat.le_add_left 2 _, by simpa only [List.append_nil, List.nil_append, List.map_nil, List.length_nil, Nat.add_zero] using execComp hs1 hs2⟩
  | cons b suff' ih =>
    intro pref
    let Lp := (pref.map some).reverse ++ none :: List.replicate pref.length (some true)
    let Rs := (suff'.map some) ++ blanks nr
    have hs1 := Block.atom_exec ha2 (t := (Lp, none, some b :: Rs)) (t' := (none :: Lp, some b, Rs)) rfl
    have hs2 : Executes (step p) (base + 1, none :: Lp, some b, Rs) 1 (base + 1 + 1, none :: Lp, some b, Rs) := by
      cases b <;> exact Block.branch3_exec hb0 rfl
    have hs3 : Executes (step p) (base + 1 + 1, none :: Lp, some b, Rs) 3 (base + 1 + 1 + 5, Lp, some b, none :: Rs) := by
      cases b
      · exact execComp (Block.branch3_exec hbs (t := (none :: Lp, some false, Rs)) rfl) (execComp (Block.atom_exec (hc_f.slp Nat.zero_lt_one) rfl) (Block.atom_exec hc_f.seq_right rfl))
      · exact execComp (Block.branch3_exec hbs (t := (none :: Lp, some true, Rs)) rfl) (execComp (Block.atom_exec (hc_t.slp Nat.zero_lt_one) rfl) (Block.atom_exec hc_t.seq_right rfl))
    let p1 := pref ++ [b]
    have hlv : ((Lp, some b, none :: Rs) : TapeData) =
        leftView ((p1.map some).reverse ++ none :: List.replicate pref.length (some true)) (none :: Rs) := by
      simp [p1, Lp, leftView]
    rw [hlv] at hs3
    have hs4 := skipBitsLeft_exec (hinc.slp (Nat.succ_pos 2)) p1 (List.replicate pref.length (some true)) (none :: Rs)
    have hs5 := growOnesLeft_exec (hi1.slp Nat.zero_lt_two) pref.length (none :: (p1.map some) ++ none :: Rs)
    let w1 := (p1.map some) ++ none :: Rs
    have hw1 : w1 = w1.head?.getD none :: w1.tail := by cases pref <;> rfl
    have hs6 := skipOnesRight_exec (hi2.slp Nat.zero_lt_one) (pref.length + 1) [] (w1.head?.getD none) w1.tail
    have hys6 : (([] : List Symbol), some true, List.replicate pref.length (some true) ++ (none :: (p1.map some) ++ none :: Rs)) =
        ([], (List.replicate (pref.length + 1) (some true) ++ none :: w1.head?.getD none :: w1.tail).head?.getD none,
          (List.replicate (pref.length + 1) (some true) ++ none :: w1.head?.getD none :: w1.tail).tail) := by
      rw [← hw1]; simp only [w1, List.replicate_succ, List.cons_append, List.head?_cons, Option.getD_some, List.tail_cons]
    rw [hys6] at hs5
    have hs7 := skipBitsRight_exec hi2.seq_right p1 (none :: List.replicate (pref.length + 1) (some true)) Rs
    rw [List.append_nil] at hs6
    have h1_7 : Executes (step p) (base, Lp, none, some b :: Rs)
        (1 + (1 + (3 + ((p1.length + 1) + ((pref.length + 1) + ((pref.length + 2) + (p1.length + 1)))))))
        (base, (p1.map some).reverse ++ none :: List.replicate (pref.length + 1) (some true), none, Rs) :=
      execComp hs1 (execComp hs2 (execComp hs3 (execComp hs4 (execComp hs5 (execComp hs6 hs7)))))
    obtain ⟨t_rem, ht_rem, hs8⟩ := ih p1
    have hp1_len : p1.length = pref.length + 1 := by simp [p1]
    have hp1_app : p1 ++ suff' = pref ++ (b :: suff') := by simp [p1]
    have hp1_sum : pref.length + 1 + suff'.length = pref.length + (b :: suff').length := by
      rw [List.length_cons, Nat.add_assoc, Nat.add_comm 1]
    refine ⟨(1 + (1 + (3 + ((p1.length + 1) + ((pref.length + 1) + ((pref.length + 2) + (p1.length + 1))))))) + t_rem,
      ?_, ?_⟩
    · simp only [hp1_len, List.length_cons] at ht_rem ⊢; exact bubbleLoop_bound ht_rem
    · rw [hp1_len, hp1_app, hp1_sum] at hs8
      exact execComp h1_7 hs8

/-- Execution specification of `restoreLoop` shifting all bits of `rem` back into place. -/
theorem restoreLoop_exec {p : BinaryMachine.Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed restoreLoop p base exits) (n : Nat) :
    ∀ (rem done : Word),
      Executes (step p) (base, (rem.map some).reverse ++ none :: List.replicate n (some true),
        none, (done.map some) ++ [none]) (6 * rem.length + 2)
        (exits 0, List.replicate n (some true), none, none :: ((rem ++ done).map some) ++ [none]) := by
  have hbody := h.loop (Nat.succ_pos 8)
  have ha1 := hbody.slp (Nat.succ_pos 7)
  obtain ⟨hb0, hc1⟩ := hbody.seq_right.s2z rfl (Nat.succ_pos 6)
  obtain ⟨hbs, hc_f, hc_t⟩ := hc1.retarget.s2p (Nat.succ_pos 2) (Nat.succ_pos 2)
  intro rem
  induction rem using List.reverseRecOn with
  | nil =>
    intro done
    let Rd := (done.map some) ++ [none]
    have hs1 := Block.atom_exec ha1 (t := (none :: List.replicate n (some true), none, Rd))
      (t' := (List.replicate n (some true), none, none :: Rd)) rfl
    have hs2 : Executes (step p) (base + 1, List.replicate n (some true), none, none :: Rd) 1
        (exits 0, List.replicate n (some true), none, none :: Rd) := Block.branch3_exec hb0 rfl
    have h12 : Executes (step p) (base, none :: List.replicate n (some true), none, Rd) 2
        (exits 0, List.replicate n (some true), none, none :: Rd) := execComp hs1 hs2
    exact h12
  | append_singleton ps b ih =>
    intro done
    let Lp := (ps.map some).reverse ++ none :: List.replicate n (some true)
    let Rd := (done.map some) ++ [none]
    have hs1 := Block.atom_exec ha1 (t := (some b :: Lp, none, Rd)) (t' := (Lp, some b, none :: Rd)) rfl
    have hs2 : Executes (step p) (base + 1, Lp, some b, none :: Rd) 1 (base + 1 + 1, Lp, some b, none :: Rd) := by
      cases b <;> exact Block.branch3_exec hb0 rfl
    have hs3 : Executes (step p) (base + 1 + 1, Lp, some b, none :: Rd) 4 (base, Lp, none, some b :: Rd) := by
      cases b
      · exact execComp (Block.branch3_exec hbs (t := (Lp, some false, none :: Rd)) rfl) (execComp (Block.atom_exec (hc_f.slp Nat.zero_lt_two) rfl)
          (execComp (Block.atom_exec (hc_f.seq_right.slp Nat.zero_lt_one) rfl) (Block.atom_exec hc_f.seq_right.seq_right rfl)))
      · exact execComp (Block.branch3_exec hbs (t := (Lp, some true, none :: Rd)) rfl) (execComp (Block.atom_exec (hc_t.slp Nat.zero_lt_two) rfl)
          (execComp (Block.atom_exec (hc_t.seq_right.slp Nat.zero_lt_one) rfl) (Block.atom_exec hc_t.seq_right.seq_right rfl)))
    have hs4 := ih (b :: done)
    have h6 : 6 + (6 * ps.length + 2) = 6 * (ps ++ [b]).length + 2 := by
      rw [List.length_append, List.length_singleton]; simp +arith only
    have happ : ps ++ (b :: done) = (ps ++ [b]) ++ done := by simp
    have hall := execComp (execComp hs1 (execComp hs2 hs3)) hs4
    rw [h6, happ] at hall
    have hL : ((ps ++ [b]).map some).reverse ++ none :: List.replicate n (some true) = some b :: Lp := by
      simp only [Lp, List.map_append, List.map_singleton, List.reverse_append, List.reverse_singleton, List.nil_append, List.cons_append]
    rw [hL]; exact hall

private theorem initPreserveX_bound {n r tb : Nat} (htb : tb ≤ n * (4 * n + 12) + 2) :
    3 + (tb + (1 + ((6 * n + 2) + (1 + ((n + 1) + (r + ((r + 1) + ((n + 1) + 1)))))))) ≤
      4 * n ^ 2 + 20 * n + 2 * r + 14 := by
  simp +arith only [Nat.pow_two, Nat.mul_add, Nat.mul_left_comm n 4 n, Nat.mul_comm n 12] at htb ⊢; exact Nat.le_trans htb (Nat.le_succ _)

/-- Step-bounded execution specification (`≤ 4 |x|^2 + 20 |x| + 2 r + 14`) of `initPreserveX r` preserving `x` intact. -/
theorem initPreserveX_exec {p : BinaryMachine.Program} {r base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (initPreserveX r) p base exits) (x : Word) :
    ∃ t, t ≤ 4 * x.length ^ 2 + 20 * x.length + 2 * r + 14 ∧
      Executes (step p) (base, (initial x).2) t
        (exits 0, arena ([0, x.length] ++ List.replicate r 0), some false, (x.map some) ++ [none]) := by
  have hr1 := h.seq_right; have hr2 := hr1.seq_right; have hr3 := hr2.seq_right; have hpad := hr3.seq_right
  have hsb := h.slp (Nat.add_pos_left (Nat.succ_pos 10) _)
  let xh := (x.map some).head?.getD none
  let xt := (x.map some).tail
  let nr₀ := if x.isEmpty then 1 else 0
  have hxh : xh :: xt = (x.map some) ++ blanks nr₀ := by cases x <;> simp [xh, xt, nr₀, blanks]
  have hs_setup : Executes (step p) (base, (initial x).2) 3 (base + 3, [none], none, (x.map some) ++ blanks nr₀) :=
    hxh ▸ execComp (Block.atom_exec (hsb.slp Nat.zero_lt_two) rfl)
      (execComp (Block.atom_exec (hsb.seq_right.slp Nat.zero_lt_one) rfl) (Block.atom_exec hsb.seq_right.seq_right rfl))
  obtain ⟨tb, htb, hs_bub⟩ := bubbleLoop_exec (hr1.slp (Nat.add_pos_left Nat.zero_lt_one _)) nr₀ x []
  have hnr1 : nr₀ - 1 = 0 := by cases x <;> rfl
  simp only [List.nil_append, List.length_nil, Nat.zero_add, List.map_nil, List.reverse_nil,
    List.replicate_zero, hnr1, blanks] at hs_bub htb
  have hs_mid := Block.atom_exec (hr2.slp (Nat.add_pos_left (Nat.succ_pos 8) _))
    (t := (none :: ((x.map some).reverse ++ none :: List.replicate x.length (some true)), none, []))
    (t' := ((x.map some).reverse ++ none :: List.replicate x.length (some true), none, [none])) rfl
  have hs_rest := restoreLoop_exec (hr3.slp (Nat.add_pos_left Nat.zero_lt_one _)) x.length x []
  simp only [List.append_nil, List.map_nil, List.nil_append] at hs_rest
  have hpr1 := hpad.seq_right; have hpr2 := hpr1.seq_right; have hpr3 := hpr2.seq_right; have hpr4 := hpr3.seq_right
  let R2 := none :: ((x.map some) ++ [none])
  have hps1 := Block.atom_exec (hpad.slp (Nat.add_pos_left Nat.zero_lt_one _))
    (t := (List.replicate x.length (some true), none, R2))
    (t' := leftView (List.replicate x.length (some true)) (none :: R2)) rfl
  have hps2 := skipOnesStay_exec (hpr1.slp (seq_len_pos_r (seq_len_pos_r Nat.zero_lt_two))) x.length (none :: R2)
  let y1 := List.replicate x.length (some true) ++ none :: R2
  have hps3 := rep_atom1_blanks r (hpr2.slp (seq_len_pos_r Nat.zero_lt_two)) y1
  rw [entry_repSeq_eq _ _ rfl] at hps3
  have hps4 := rep_atom2_blanks (r + 1) (hpr3.slp Nat.zero_lt_two) [] (y1.head?.getD none) y1.tail
  rw [repSeq_entry_succ _ _ Nat.zero_lt_one, List.append_nil] at hps4
  have hps6 := skipOnesRight_exec (hpr4.slp Nat.zero_lt_one) x.length (blanks (r + 1)) none ((x.map some) ++ [none])
  have har : none :: (List.replicate x.length (some true) ++ blanks (r + 1)) =
      arena ([0, x.length] ++ List.replicate r 0) := by
    rw [List.cons_append, List.cons_append, List.nil_append, arena_cons, arena_cons, arena_zeros r]
    simp only [slot, blanks, List.replicate_zero, List.nil_append, List.singleton_append, List.replicate_succ, List.append_assoc]
  have hps7 := Block.atom_exec hpr4.seq_right
    (t := (none :: (List.replicate x.length (some true) ++ blanks (r + 1)), none, (x.map some) ++ [none]))
    (t' := (arena ([0, x.length] ++ List.replicate r 0), some false, (x.map some) ++ [none]))
    (by rw [← har]; rfl)
  have hy1 : y1 = y1.head?.getD none :: y1.tail := by
    cases hy : y1 with | nil => simp [y1] at hy | cons _ _ => rfl
  have hy1_bl : (([] : List Symbol), none, blanks r ++ y1) =
      ([], (blanks (r + 1) ++ y1.head?.getD none :: y1.tail).head?.getD none,
        (blanks (r + 1) ++ y1.head?.getD none :: y1.tail).tail) := by
    rw [← hy1]; rfl
  rw [hy1_bl] at hps3
  have hy1_s6 : ((blanks (r + 1), y1.head?.getD none, y1.tail) : TapeData) =
      (blanks (r + 1), (List.replicate x.length (some true) ++ none :: none :: ((x.map some) ++ [none])).head?.getD none,
        (List.replicate x.length (some true) ++ none :: none :: ((x.map some) ++ [none])).tail) := rfl
  rw [hy1_s6] at hps4
  refine ⟨3 + (tb + (1 + ((6 * x.length + 2) + (1 + ((x.length + 1) + (r + ((r + 1) + ((x.length + 1) + 1)))))))),
    initPreserveX_bound htb, ?_⟩
  exact execComp hs_setup (execComp hs_bub (execComp hs_mid (execComp hs_rest
    (execComp hps1 (execComp hps2 (execComp hps3 (execComp hps4 (execComp hps6 hps7))))))))

/-- Build a `Fin 3 → Nat` exit map from three concrete row targets `(e0, e1, e2)`. -/
def exits3 (e0 e1 e2 : Nat) : Fin 3 → Nat
  | ⟨0, _⟩ => e0
  | ⟨1, _⟩ => e1
  | ⟨_ + 2, _⟩ => e2

/-- Projection `exits3 e0 e1 e2 0 = e0`. -/
@[simp] theorem exits3_0 (e0 e1 e2 : Nat) : exits3 e0 e1 e2 0 = e0 := rfl
/-- Projection `exits3 e0 e1 e2 1 = e1`. -/
@[simp] theorem exits3_1 (e0 e1 e2 : Nat) : exits3 e0 e1 e2 1 = e1 := rfl
/-- Projection `exits3 e0 e1 e2 2 = e2`. -/
@[simp] theorem exits3_2 (e0 e1 e2 : Nat) : exits3 e0 e1 e2 2 = e2 := rfl

/-- Uniform row stride `10 * S + 8` allocated to each fuel-guarded instruction in `compileFuelBounded`. -/
abbrev fuelStride (S : Nat) : Nat := 10 * S + 8

/-- Unpadded `Block 3` executing one `RawRegInstr` guarded by decrementing the fuel slot (`exit 0` = timeout, `exit 1/2` = next PC). -/
def rawFuelInstr (S r : Nat) (ins : RawRegInstr) : Block 3 :=
  if ins.1 = 0 ∨ r ≤ (ins.1 - 1) / 2 then (Block.atom 4).retarget (fun _ => 1)
  else
    let j := (ins.1 - 1) / 2
    (decSlot S 1).seq2 (Block.nop.retarget (fun _ => 0))
      (if ins.1 % 2 = 1 then (incSlot S (j + 2)).retarget (fun _ => 1)
       else (decSlot S (j + 2)).retarget (fun | ⟨0, _⟩ => 1 | ⟨_ + 1, _⟩ => 2))

private theorem fuel_pair_len_le {a b S : Nat} (ha : a ≤ 5 * S + 4) (hb : b ≤ 5 * S + 4) :
    a + 0 + b ≤ 10 * S + 8 := by
  rw [Nat.add_zero, show 10 * S + 8 = (5 * S + 4) + (5 * S + 4) by simp +arith only]
  exact Nat.add_le_add ha hb

/-- Every `rawFuelInstr (r + 2) r ins` fits within `fuelStride (r + 2)` rows. -/
theorem rawFuelInstr_len_le (S r : Nat) (hS : S = r + 2) (ins : RawRegInstr) :
    (rawFuelInstr S r ins).len ≤ fuelStride S := by
  subst hS; unfold rawFuelInstr fuelStride
  split_ifs with h0 h1
  · exact Nat.le_add_left 1 _
  · simp only [Block.seq2_len, Block.retarget_len, Block.nop_len]
    exact fuel_pair_len_le (decSlot_len_le (Nat.lt_succ_of_le (Nat.le_add_left 1 r)))
      (incSlot_len_le (Nat.add_lt_add_right (Nat.lt_of_not_ge fun h => h0 (Or.inr h)) 2))
  · simp only [Block.seq2_len, Block.retarget_len, Block.nop_len]
    exact fuel_pair_len_le (decSlot_len_le (Nat.lt_succ_of_le (Nat.le_add_left 1 r)))
      (decSlot_len_le (Nat.add_lt_add_right (Nat.lt_of_not_ge fun h => h0 (Or.inr h)) 2))

/-- Stride-padded `Block 3` for one fuel-guarded instruction in `compileFuelBounded`. -/
def paddedFuelInstr (r : Nat) (ins : RawRegInstr) : Block 3 :=
  padBlock (fuelStride (r + 2)) (rawFuelInstr (r + 2) r ins) (rawFuelInstr_len_le (r + 2) r rfl ins)

/-- Base row address of the fuel-guarded instruction table inside `compileFuelBounded`. -/
abbrev fuelIBase (r base : Nat) : Nat := base + (initPreserveX r).len
/-- Base row address of the timeout cleanup (`wipeArena`) block inside `compileFuelBounded`. -/
abbrev fuelWBase (r progLen base : Nat) : Nat :=
  fuelIBase r base + progLen * fuelStride (r + 2)
/-- Base row address of the halted-early exit stub inside `compileFuelBounded`. -/
abbrev fuelHBase (r progLen base : Nat) : Nat :=
  fuelWBase r progLen base + ((wipeArena (r + 2)).len + 1)
/-- Jump target row for PC `q` in `compileFuelBounded` (instruction `q` if in bounds, else `fuelHBase`). -/
abbrev fuelTgt (r progLen base q : Nat) : Nat :=
  if q < progLen then fuelIBase r base + q * fuelStride (r + 2)
  else fuelHBase r progLen base
/-- Three-exit jump vector `(timeout, nextA, nextB)` for one instruction in `compileFuelBounded`. -/
abbrev fuelExits (r progLen base : Nat) (ins : RawRegInstr) : Fin 3 → Nat :=
  let wB := fuelWBase r progLen base
  let hB := fuelHBase r progLen base
  if ins.1 = 0 ∨ r ≤ (ins.1 - 1) / 2 then exits3 wB hB hB
  else exits3 wB (fuelTgt r progLen base ins.2.1) (fuelTgt r progLen base ins.2.2)

/-- Compile an `r`-register `RawRegProg` into a 2-exit fuel-bounded `Block 2` (`exit 0` = timed out with `x` restored, `exit 1` = halted within `|x|` steps). -/
def compileFuelBounded (r : Nat) (prog : RawRegProg) : Block 2 where
  len := (initPreserveX r).len + prog.length * fuelStride (r + 2) + ((wipeArena (r + 2)).len + 1) + 1
  rows base exits :=
    let mkSlot := fun idx b_i =>
      (paddedFuelInstr r (prog.getD idx mkHalt)).rows b_i (fuelExits r prog.length base (prog.getD idx mkHalt))
    (initPreserveX r).rows base (exits1 (fuelTgt r prog.length base 0)) ++
      slotTable (fuelStride (r + 2)) prog.length mkSlot (fuelIBase r base) ++
      ((wipeArena (r + 2)).seq (Block.atom 2)).rows (fuelWBase r prog.length base) (exits1 (exits 0)) ++
      (Block.atom 2).rows (fuelHBase r prog.length base) (exits1 (exits 1))
  rows_length base exits := by
    dsimp only
    rw [List.length_append, List.length_append, List.length_append,
      (initPreserveX r).rows_length, ((wipeArena (r + 2)).seq (Block.atom 2)).rows_length,
      (Block.atom 2).rows_length, slotTable_length]
    · rfl
    · intro idx _; exact (paddedFuelInstr r (prog.getD idx mkHalt)).rows_length _ _

/-- Decomposition of `Installed (compileFuelBounded r prog)` into installed initializer, instruction slots, timeout wipe, and halt stub. -/
theorem Installed.compileFuelBounded_parts {r : Nat} {prog : RawRegProg} {p : BinaryMachine.Program}
    {base : Nat} {exits : Fin 2 → Nat} (h : Installed (compileFuelBounded r prog) p base exits) :
    Installed (initPreserveX r) p base (exits1 (fuelTgt r prog.length base 0)) ∧
    Installed ((wipeArena (r + 2)).seq (Block.atom 2)) p (fuelWBase r prog.length base) (exits1 (exits 0)) ∧
    Installed (Block.atom 2) p (fuelHBase r prog.length base) (exits1 (exits 1)) ∧
    ∀ pc < prog.length,
      Installed (rawFuelInstr (r + 2) r (prog.getD pc mkHalt)) p
        (fuelIBase r base + pc * fuelStride (r + 2))
        (fuelExits r prog.length base (prog.getD pc mkHalt)) := by
  let mkSlot := fun idx b_i =>
    (paddedFuelInstr r (prog.getD idx mkHalt)).rows b_i (fuelExits r prog.length base (prog.getD idx mkHalt))
  have hmkW : ∀ idx < prog.length, (mkSlot idx (fuelIBase r base + idx * fuelStride (r + 2))).length =
      fuelStride (r + 2) :=
    fun idx _ => (paddedFuelInstr r (prog.getD idx mkHalt)).rows_length _ _
  let st := slotTable (fuelStride (r + 2)) prog.length mkSlot (fuelIBase r base)
  have hst_len : st.length = prog.length * fuelStride (r + 2) :=
    slotTable_length (fuelStride (r + 2)) prog.length mkSlot (fuelIBase r base) hmkW
  obtain ⟨hex, hble, hget⟩ := h
  have hhB_lt : fuelHBase r prog.length base < p.length := by
    have h1 : fuelHBase r prog.length base + 1 ≤ p.length := by
      simp only [compileFuelBounded, fuelHBase, fuelWBase, fuelIBase, Nat.add_assoc] at hble ⊢; exact hble
    exact Nat.lt_of_succ_le h1
  have hwB_lt : fuelWBase r prog.length base < p.length :=
    Nat.lt_trans (Nat.lt_add_of_pos_right (Nat.succ_pos _)) hhB_lt
  have htgt_lt : ∀ q, fuelTgt r prog.length base q < p.length := fun q => by
    dsimp only [fuelTgt]; split_ifs with hq
    · exact Nat.lt_trans (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hq (Nat.add_pos_right _ (Nat.succ_pos 7))) _) hwB_lt
    · exact hhB_lt
  let iRows := (initPreserveX r).rows base (exits1 (fuelTgt r prog.length base 0))
  let wRows := ((wipeArena (r + 2)).seq (Block.atom 2)).rows (fuelWBase r prog.length base) (exits1 (exits 0))
  let hRows := (Block.atom 2).rows (fuelHBase r prog.length base) (exits1 (exits 1))
  have hiLen : iRows.length = (initPreserveX r).len := (initPreserveX r).rows_length _ _
  have hwLen : wRows.length = (wipeArena (r + 2)).len + 1 := ((wipeArena (r + 2)).seq (Block.atom 2)).rows_length _ _
  have hhLen : hRows.length = 1 := (Block.atom 2).rows_length _ _
  refine ⟨?_, ?_, ?_, fun pc hpc => ?_⟩
  · exact installed_part (pre := []) (post := st ++ wRows ++ hRows) (Nat.add_zero base).symm
      (by simp only [compileFuelBounded, List.length_nil, Nat.zero_add, List.length_append, hst_len, hwLen, hhLen, Nat.add_assoc])
      hble (fun j hj => by rw [hget j hj]; simp only [compileFuelBounded, List.nil_append, List.append_assoc, st, wRows, hRows]; rfl)
      (fun _ => htgt_lt 0)
  · exact installed_part (pre := iRows ++ st) (post := hRows)
      (by simp only [fuelWBase, fuelIBase, List.length_append, hiLen, hst_len, Nat.add_assoc])
      (by simp only [compileFuelBounded, List.length_append, hiLen, hst_len, hhLen, Block.seq_len, Block.atom_len])
      hble (fun j hj => by rw [hget j hj]; rfl) (fun _ => hex 0)
  · exact installed_part (pre := iRows ++ st ++ wRows) (post := [])
      (by simp only [fuelHBase, fuelWBase, fuelIBase, List.length_append, hiLen, hst_len, hwLen, Nat.add_assoc])
      (by simp only [compileFuelBounded, List.length_append, List.length_nil, hiLen, hst_len, hwLen, Block.atom_len, Nat.add_zero])
      hble (fun j hj => by rw [hget j hj]; simp only [compileFuelBounded, List.append_nil, iRows, st, wRows]; rfl)
      (fun _ => hex 1)
  · exact slotTable_slot_installed (post := wRows ++ hRows)
      (fun j hj => by
        rw [List.length_append, hwLen, hhLen, ← Nat.add_assoc] at hj
        rw [hget j hj]; simp only [compileFuelBounded, List.append_assoc, wRows, hRows]; rfl)
      hiLen hmkW rfl hpc
      (fun | ⟨0, _⟩ => by dsimp only [fuelExits]; split_ifs <;> exact hwB_lt | ⟨1, _⟩ => by dsimp only [fuelExits]; split_ifs <;> [exact hhB_lt; exact htgt_lt _] | ⟨_ + 2, _⟩ => by dsimp only [fuelExits]; split_ifs <;> [exact hhB_lt; exact htgt_lt _])
      (Nat.le_of_lt hwB_lt)

private theorem fuelSlots_ops (F : Nat) (regs : List Nat) (j v : Nat) :
    (0 :: F :: regs).getD 1 0 = F ∧
    (0 :: F :: regs).set 1 v = 0 :: v :: regs ∧
    (0 :: F :: regs).getD (j + 2) 0 = regs.getD j 0 ∧
    (0 :: F :: regs).set (j + 2) v = 0 :: F :: regs.set j v :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem sum_set_inc_dec {regs : List Nat} {j : Nat} (hj : j < regs.length) :
    (regs.set j (regs.getD j 0 + 1)).sum = regs.sum + 1 ∧
    (regs.set j (regs.getD j 0 - 1)).sum ≤ regs.sum := by
  obtain ⟨_, hinc, hdec, _, _, hsum⟩ := split_regs regs hj
  refine ⟨by rw [hinc, List.sum_append, List.sum_cons]; exact sum_inc_eq hsum, ?_⟩
  rw [hdec, List.sum_append, List.sum_cons, ← hsum, Nat.add_assoc]
  exact Nat.add_le_add_left (Nat.add_le_add_right (Nat.sub_le _ 1) _) _

private theorem right_R0_eq (L : List Symbol) (s : Symbol) (x : Word) :
    right (L, s, (x.map some) ++ [none]) =
      (s :: L, (initial x).2.2.1, (initial x).2.2.2 ++ blanks (if x.isEmpty then 0 else 1)) := by
  cases x <;> rfl

/-- Padding the initial tape with leading and trailing blank cells represents the exact same `BinaryMachine` configuration. -/
theorem toConfig_padded_initial (q nl nr : Nat) (x : Word) :
    toConfig (q, blanks nl, (initial x).2.2.1, (initial x).2.2.2 ++ blanks nr) =
      toConfig (q, (initial x).2) := by
  simpa [initial, blanks] using
    PNP.BinaryTapeCongruence.padding q [] (initial x).2.2.2 (initial x).2.2.1 nl nr

private theorem fuel_wipe_bound {t1 s n r : Nat} (hs : s ≤ n) (ht1 : t1 ≤ 3 * s + 2 * (r + 2) + 4) :
    t1 + 1 ≤ 3 * n + 2 * r + 9 := by
  have := Nat.le_trans ht1 (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 3 hs) _) 4)
  simp +arith only at this ⊢; exact this

private theorem fuel_none_bound (F n r : Nat) :
    1 + 1 ≤ F * (4 * n + 10 * r + 32) + (5 * n + 7 * r + 25) :=
  Nat.le_trans (Nat.le_trans (by decide : 1 + 1 ≤ 25) (Nat.le_add_left 25 _)) (Nat.le_add_left _ _)

private theorem fuel_zero_bound {td tw s n r : Nat} (hs : s ≤ n)
    (htd : td ≤ 2 * s + 5 * (r + 2) + 6) (htw : tw ≤ 3 * n + 2 * r + 9) :
    td + tw ≤ 0 * (4 * n + 10 * r + 32) + (5 * n + 7 * r + 25) := by
  have h1 := Nat.le_trans htd (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hs) _) 6)
  have h2 := Nat.add_le_add h1 htw; simp +arith only at h2 ⊢; exact h2

private theorem fuel_op_bound {top F s n r : Nat} (hs : F + 1 + s ≤ n)
    (htop : top ≤ 2 * (F + s) + 5 * (r + 2) + 6) : top ≤ 2 * n + 5 * r + 16 := by
  have hFs : F + s ≤ n := Nat.le_trans (Nat.add_le_add_right (Nat.le_succ F) s) hs
  have := Nat.le_trans htop (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hFs) _) 6)
  simp +arith only at this ⊢; exact this

private theorem fuel_step_bound {F td1 top ts s n r : Nat} (hs : F + 1 + s ≤ n)
    (htd1 : td1 ≤ 2 * (F + 1 + s) + 5 * (r + 2) + 6) (htop : top ≤ 2 * n + 5 * r + 16)
    (hts : ts ≤ F * (4 * n + 10 * r + 32) + (5 * n + 7 * r + 25)) :
    (td1 + top) + ts ≤ (F + 1) * (4 * n + 10 * r + 32) + (5 * n + 7 * r + 25) := by
  have h1 := Nat.le_trans htd1 (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hs) _) 6)
  have h2 := Nat.add_le_add (Nat.add_le_add h1 htop) hts
  rw [Nat.succ_mul]; simp +arith only at h2 ⊢; exact h2

private theorem rawFuel_c1_pos (r op : Nat) :
    0 < (if op % 2 = 1 then (incSlot (r + 2) ((op - 1) / 2 + 2)).retarget (fun _ => (1 : Fin 3))
         else (decSlot (r + 2) ((op - 1) / 2 + 2)).retarget (fun | ⟨0, _⟩ => 1 | ⟨_ + 1, _⟩ => 2)).len := by
  split_ifs <;> exact Nat.add_pos_left Nat.zero_lt_one _

private theorem fuel_final_bound {plen r n ti ts : Nat}
    (hti : ti ≤ 4 * n ^ 2 + 20 * n + 2 * r + 14)
    (hts : ts ≤ n * (4 * n + 10 * r + 32) + (5 * n + 7 * r + 25)) :
    ti + ts ≤ 10 * (plen + r + 2) * (n + 2) ^ 2 := by
  have hsum := Nat.add_le_add hti hts
  simp +arith only [Nat.pow_two, Nat.mul_add, Nat.mul_left_comm n 4 n, Nat.mul_left_comm n 10 r, Nat.mul_comm n 32] at hsum
  have hpoly : 10 * (r + 2) * (n + 2) ^ 2 =
      10 * (r * (n * n)) + 40 * (n * r) + 40 * r + 20 * (n * n) + 80 * n + 80 := by
    simp +arith only [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_left_comm, Nat.mul_assoc, Nat.mul_comm r n]; ac_rfl
  have hmid : 8 * (n * n) + 10 * (n * r) + 57 * n + 9 * r + 39 ≤ 10 * (r + 2) * (n + 2) ^ 2 := by
    rw [hpoly]
    have h1 := Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right (n * n) (by decide : 8 ≤ 20))
      (Nat.mul_le_mul_right (n * r) (by decide : 10 ≤ 40)))
      (Nat.add_le_add (Nat.mul_le_mul_right n (by decide : 57 ≤ 80)) (Nat.mul_le_mul_right r (by decide : 9 ≤ 40)))
    simp +arith only at h1 ⊢
  have hle_r : 10 * (r + 2) * (n + 2) ^ 2 ≤ 10 * (plen + r + 2) * (n + 2) ^ 2 :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 10 (Nat.add_le_add_right (Nat.le_add_left r plen) 2))
  exact Nat.le_trans (Nat.le_trans (by simp +arith only at hsum ⊢; exact hsum) hmid) hle_r

/-- Exact branching simulation theorem for `compileFuelBounded r prog`: exits on `1` iff `prog` halts in `≤ |x|` steps, else restores `x` and exits on `0`. -/
theorem compileFuelBounded_exec {r : Nat} {prog : RawRegProg} {p : BinaryMachine.Program}
    {base : Nat} {exits : Fin 2 → Nat} (h : Installed (compileFuelBounded r prog) p base exits)
    (x : Word) :
    let c₀ : RegConfig := (0, List.replicate r 0)
    if haltingTest (regStepCfg r prog) c₀ x.length = true then
      ∃ t L' nr, t ≤ 10 * (prog.length + r + 2) * (x.length + 2) ^ 2 ∧
        Executes (step p) (entry (compileFuelBounded r prog) base exits, (initial x).2) t
          (exits 1, L', (initial x).2.2.1, (initial x).2.2.2 ++ blanks nr)
    else
      ∃ t nl nr, t ≤ 10 * (prog.length + r + 2) * (x.length + 2) ^ 2 ∧
        Executes (step p) (entry (compileFuelBounded r prog) base exits, (initial x).2) t
          (exits 0, blanks nl, (initial x).2.2.1, (initial x).2.2.2 ++ blanks nr) ∧
        toConfig (exits 0, blanks nl, (initial x).2.2.1, (initial x).2.2.2 ++ blanks nr) =
          toConfig (exits 0, (initial x).2) := by
  rw [entry_of_pos (Nat.succ_pos _)]
  obtain ⟨hinit, hwipe2, hhalt1, hinstr⟩ := Installed.compileFuelBounded_parts h
  let R₀ := (x.map some) ++ [none]
  let nr := if x.isEmpty then 0 else 1
  have hwipe := hwipe2.slp Nat.zero_lt_one
  have hw_a2 := hwipe2.seq_right
  have hwipe_exit : ∀ (slots : List Nat), slots.length = r + 2 → slots.sum ≤ x.length → ∀ (B : Nat),
      ∃ tw nl, tw ≤ 3 * x.length + 2 * r + 9 ∧
        Executes (step p) (fuelWBase r prog.length base, arena slots ++ blanks B, some false, R₀) tw
          (exits 0, blanks nl, (initial x).2.2.1, (initial x).2.2.2 ++ blanks nr) := by
    intro slots hsl hss B
    obtain ⟨t1, nl0, _, ht1, hs1⟩ := wipeArena_exec hwipe slots hsl B R₀
    have hs2 := Block.atom_exec hw_a2 (t := (blanks nl0, none, R₀))
      (t' := (blanks (nl0 + 1), (initial x).2.2.1, (initial x).2.2.2 ++ blanks nr))
      (congrArg some (right_R0_eq (blanks nl0) none x))
    exact ⟨t1 + 1, nl0 + 1, fuel_wipe_bound hss ht1, execComp hs1 hs2⟩
  have h_none : ∀ (F : Nat) (c : RegConfig) (B : Nat), regStepCfg r prog c = none →
      ∃ ts L', ts ≤ F * (4 * x.length + 10 * r + 32) + (5 * x.length + 7 * r + 25) ∧
        Executes (step p) (fuelTgt r prog.length base c.1,
          arena (0 :: F :: c.2) ++ blanks B, some false, R₀) ts
          (exits 1, L', (initial x).2.2.1, (initial x).2.2.2 ++ blanks nr) := by
    intro F c B hcf
    have hs_end := Block.atom_exec hhalt1
      (t := (arena (0 :: F :: c.2) ++ blanks B, some false, R₀))
      (t' := (some false :: (arena (0 :: F :: c.2) ++ blanks B), (initial x).2.2.1, (initial x).2.2.2 ++ blanks nr))
      (congrArg some (right_R0_eq _ (some false) x))
    by_cases hpc : c.1 < prog.length
    · have hi := hinstr c.1 hpc
      have hhalt_cond := regStepCfg_none_halt_cond hcf hpc
      rw [list_getD_eq prog mkHalt hpc] at hi
      simp only [fuelExits, hhalt_cond, ↓reduceIte, rawFuelInstr] at hi
      have hs0 := Block.atom_exec hi.retarget
        (t := (arena (0 :: F :: c.2) ++ blanks B, some false, R₀))
        (t' := (arena (0 :: F :: c.2) ++ blanks B, some false, R₀)) rfl
      have h_tgt : fuelTgt r prog.length base c.1 = fuelIBase r base + c.1 * fuelStride (r + 2) := by
        simp only [fuelTgt, hpc, ↓reduceIte]
      rw [← h_tgt] at hs0
      exact ⟨1 + 1, _, fuel_none_bound F x.length r, execComp hs0 hs_end⟩
    · have h_tgt : fuelTgt r prog.length base c.1 = fuelHBase r prog.length base := by simp only [fuelTgt, hpc, ↓reduceIte]
      rw [← h_tgt] at hs_end
      exact ⟨1, _, Nat.le_trans (Nat.le_succ 1) (fuel_none_bound F x.length r), hs_end⟩
  have hsim : ∀ (F : Nat) (c : RegConfig), c.2.length = r → F + c.2.sum ≤ x.length → ∀ (B : Nat),
      ∃ ts L', ts ≤ F * (4 * x.length + 10 * r + 32) + (5 * x.length + 7 * r + 25) ∧
        Executes (step p) (fuelTgt r prog.length base c.1,
          arena (0 :: F :: c.2) ++ blanks B, some false, R₀) ts
          (if haltingTest (regStepCfg r prog) c F then exits 1 else exits 0,
            L', (initial x).2.2.1, (initial x).2.2.2 ++ blanks nr) ∧
        (haltingTest (regStepCfg r prog) c F = false → ∃ nl, L' = blanks nl) := by
    intro F
    induction F with
    | zero =>
      intro c hcl hsum B
      cases hs : regStepCfg r prog c with
      | none =>
        have hht : haltingTest (regStepCfg r prog) c 0 = true := by simp [haltingTest, ClockedSearch.run, hs]
        obtain ⟨ts, L', hts, hex⟩ := h_none 0 c B hs
        exact ⟨ts, L', hts, by rw [hht]; exact hex, fun h => by rw [hht] at h; cases h⟩
      | some c' =>
        have hht : haltingTest (regStepCfg r prog) c 0 = false := by simp [haltingTest, ClockedSearch.run, hs]
        obtain ⟨hpc, op, na, nb, hins, hcond, _, _⟩ := regStepCfg_some_cases hs
        have h_tgt : fuelTgt r prog.length base c.1 = fuelIBase r base + c.1 * fuelStride (r + 2) := by
          simp only [fuelTgt, hpc, ↓reduceIte]
        have hi := hinstr c.1 hpc
        rw [list_getD_eq prog mkHalt hpc, hins] at hi
        simp only [fuelExits, hcond, ↓reduceIte, rawFuelInstr] at hi
        obtain ⟨hd1, _⟩ := hi.s2z rfl (rawFuel_c1_pos r op)
        have hsl_len : (0 :: 0 :: c.2).length = r + 2 := by simp [hcl]
        have hsl_sum : (0 :: 0 :: c.2).sum = c.2.sum := by simp
        obtain ⟨td, _, htd, hsd⟩ := decSlot_exec_zero hd1 (0 :: 0 :: c.2) hsl_len (Nat.lt_succ_of_le (Nat.le_add_left 1 r))
          rfl B R₀
        rw [hsl_sum] at htd
        have hc_le : c.2.sum ≤ x.length := Nat.zero_add c.2.sum ▸ hsum
        obtain ⟨tw, nl, htw, hsw⟩ := hwipe_exit (0 :: 0 :: c.2) hsl_len (hsl_sum.symm ▸ hc_le) B
        exact ⟨td + tw, blanks nl, fuel_zero_bound hc_le htd htw,
          by rw [hht]; exact h_tgt ▸ execComp hsd hsw, fun _ => ⟨nl, rfl⟩⟩
    | succ F ih =>
      intro c hcl hsum B
      cases hs : regStepCfg r prog c with
      | none =>
        have hht : haltingTest (regStepCfg r prog) c (F + 1) = true := by
          rw [haltingTest, run_of_halted _ _ _ hs]; simp [hs]
        obtain ⟨ts, L', hts, hex⟩ := h_none (F + 1) c B hs
        exact ⟨ts, L', hts, by rw [hht]; exact hex, fun h => by rw [hht] at h; cases h⟩
      | some c' =>
        have hht : haltingTest (regStepCfg r prog) c (F + 1) = haltingTest (regStepCfg r prog) c' F := by
          simp [haltingTest, ClockedSearch.run, hs]
        rw [hht]
        have hc'_len : c'.2.length = r := (regStep_length hs).trans hcl
        obtain ⟨hpc, op, na, nb, hins, hcond, hjr, hcase⟩ := regStepCfg_some_cases hs
        have h_tgt : fuelTgt r prog.length base c.1 = fuelIBase r base + c.1 * fuelStride (r + 2) := by
          simp only [fuelTgt, hpc, ↓reduceIte]
        have hi := hinstr c.1 hpc
        rw [list_getD_eq prog mkHalt hpc, hins] at hi
        simp only [fuelExits, hcond, ↓reduceIte, rawFuelInstr] at hi
        obtain ⟨hd1, hc1⟩ := hi.s2z rfl (rawFuel_c1_pos r op)
        have hsl_len : (0 :: (F + 1) :: c.2).length = r + 2 := by simp [hcl]
        have hsl_sum : (0 :: (F + 1) :: c.2).sum = F + 1 + c.2.sum := by simp [Nat.add_assoc]
        obtain ⟨td1, B1, _, htd1, hsd1⟩ := decSlot_exec_pos hd1 (0 :: (F + 1) :: c.2) hsl_len
          (Nat.lt_succ_of_le (Nat.le_add_left 1 r)) (Nat.succ_pos F) B R₀
        rw [hsl_sum] at htd1
        have hset1 : (0 :: (F + 1) :: c.2).set 1 ((0 :: (F + 1) :: c.2).getD 1 0 - 1) = 0 :: F :: c.2 := rfl
        rw [hset1] at hsd1
        have hsl1_len : (0 :: F :: c.2).length = r + 2 := by simp [hcl]
        have hsl1_sum : (0 :: F :: c.2).sum = F + c.2.sum := by simp
        obtain ⟨hsum_inc, hsum_dec⟩ := sum_set_inc_dec (regs := c.2) (j := (op - 1) / 2) (hcl ▸ hjr)
        have hj2 : (op - 1) / 2 + 2 < r + 2 := Nat.add_lt_add_right hjr 2
        have hFs_le : F + c.2.sum ≤ x.length := Nat.le_trans (Nat.add_le_add_right (Nat.le_succ F) _) hsum
        have hstep_done : ∃ top B2, top ≤ 2 * x.length + 5 * r + 16 ∧ F + c'.2.sum ≤ x.length ∧
            Executes (step p) (fuelIBase r base + c.1 * fuelStride (r + 2) + (decSlot (r + 2) 1).len,
              arena (0 :: F :: c.2) ++ blanks B1, some false, R₀) top
              (fuelTgt r prog.length base c'.1, arena (0 :: F :: c'.2) ++ blanks B2, some false, R₀) := by
          rcases hcase with ⟨hmod, rfl⟩ | ⟨hmod, hz, rfl⟩ | ⟨hmod, hpos, rfl⟩
          · simp only [hmod, ↓reduceIte] at hc1
            obtain ⟨_, _, hjg', hjs'⟩ := fuelSlots_ops F c.2 ((op - 1) / 2) (c.2.getD ((op - 1) / 2) 0 + 1)
            obtain ⟨top, _, htop, hsop⟩ := incSlot_exec hc1.retarget (0 :: F :: c.2) hsl1_len hj2 B1 R₀
            rw [hjg', hjs'] at hsop; rw [hsl1_sum] at htop
            exact ⟨top, B1 - 1, fuel_op_bound hsum (Nat.le_succ_of_le htop),
              by dsimp only; rw [hsum_inc, ← Nat.add_assoc, Nat.add_right_comm F c.2.sum 1]; exact hsum, hsop⟩
          · simp only [hmod, ↓reduceIte] at hc1
            obtain ⟨_, _, hjg', _⟩ := fuelSlots_ops F c.2 ((op - 1) / 2) 0
            obtain ⟨top, _, htop, hsop⟩ := decSlot_exec_zero hc1.retarget (0 :: F :: c.2) hsl1_len hj2 (hjg'.trans hz) B1 R₀
            exact ⟨top, B1, fuel_op_bound hsum (hsl1_sum ▸ htop), hFs_le, hsop⟩
          · simp only [hmod, ↓reduceIte] at hc1
            obtain ⟨_, _, hjg', hjs'⟩ := fuelSlots_ops F c.2 ((op - 1) / 2) (c.2.getD ((op - 1) / 2) 0 - 1)
            obtain ⟨top, B2, _, htop, hsop⟩ := decSlot_exec_pos hc1.retarget (0 :: F :: c.2) hsl1_len hj2 (hjg'.symm ▸ hpos) B1 R₀
            rw [hjg', hjs'] at hsop
            exact ⟨top, B2, fuel_op_bound hsum (hsl1_sum ▸ htop), Nat.le_trans (Nat.add_le_add_left hsum_dec F) hFs_le, hsop⟩
        obtain ⟨top, B2, htop, hc'_sum, hsop⟩ := hstep_done
        have h12 : Executes (step p) (fuelTgt r prog.length base c.1,
            arena (0 :: (F + 1) :: c.2) ++ blanks B, some false, R₀) (td1 + top)
            (fuelTgt r prog.length base c'.1, arena (0 :: F :: c'.2) ++ blanks B2, some false, R₀) :=
          h_tgt ▸ execComp hsd1 hsop
        obtain ⟨ts, L', hts, hs_rem, hbl⟩ := ih c' hc'_len hc'_sum B2
        exact ⟨(td1 + top) + ts, L', fuel_step_bound hsum htd1 htop hts, execComp h12 hs_rem, hbl⟩
  obtain ⟨t_init, ht_init, hs_init⟩ := initPreserveX_exec hinit x
  obtain ⟨ts, L', hts, hs_rem, hbl⟩ := hsim x.length (0, List.replicate r 0) (by simp) (by simp) 0
  simp only [blanks, List.replicate_zero, List.append_nil] at hs_rem
  dsimp only
  split_ifs with htest
  · simp only [htest, ↓reduceIte] at hs_rem
    exact ⟨t_init + ts, L', nr, fuel_final_bound ht_init hts, execComp hs_init hs_rem⟩
  · have htf : haltingTest (regStepCfg r prog) (0, List.replicate r 0) x.length = false :=
      Bool.eq_false_iff.mpr htest
    obtain ⟨nl, rfl⟩ := hbl htf
    simp only [htf, Bool.false_eq_true, ↓reduceIte] at hs_rem
    exact ⟨t_init + ts, nl, nr, fuel_final_bound ht_init hts, execComp hs_init hs_rem,
      toConfig_padded_initial (exits 0) nl nr x⟩

/-- Perturbed `BinaryMachine.Program` running `compileFuelBounded r prog` first: returns `true` if `prog` halts within `|x|` steps, else runs `tail` on `x`. -/
def perturbationProgram (r : Nat) (prog : RawRegProg) (tail : BinaryMachine.Program) :
    BinaryMachine.Program :=
  (compileFuelBounded r prog).branchProgram tail true

private theorem compileFuelBounded_entry_zero (r : Nat) (prog : RawRegProg) (e : Fin 2 → Nat) :
    entry (compileFuelBounded r prog) 0 e = 0 := entry_of_pos (Nat.succ_pos _) 0 e

/-- Halting branch of `perturbationProgram`: if `prog` halts within `|x|` steps, evaluates to `some true` within the quadratic fuel bound. -/
theorem perturbationProgram_halted_eval {r : Nat} {prog : RawRegProg} {tail : BinaryMachine.Program}
    {x : Word} {fuel : Nat}
    (hhalt : haltingTest (regStepCfg r prog) (0, List.replicate r 0) x.length = true)
    (hfuel : 10 * (prog.length + r + 2) * (x.length + 2) ^ 2 + 1 ≤ fuel) :
    evaluate (perturbationProgram r prog tail) x fuel = some true := by
  have hex := compileFuelBounded_exec (branchProgram_installed (compileFuelBounded r prog) tail true).1 x
  simp only [hhalt, ↓reduceIte] at hex
  obtain ⟨t, L', nr, ht, he⟩ := hex
  rw [compileFuelBounded_entry_zero, exits2_one] at he
  exact branchProgram_exit1_eval (t := t) (Nat.le_trans (Nat.add_le_add_right ht 1) hfuel) he

/-- Timeout branch of `perturbationProgram`: if `prog` does not halt within `|x|` steps, evaluates to the exact result of `tail` on `x` with additive quadratic overhead. -/
theorem perturbationProgram_timeout_eval {r : Nat} {prog : RawRegProg} {tail : BinaryMachine.Program}
    {x : Word} {t₁ fuel : Nat} {ans : Bool}
    (htimeout : haltingTest (regStepCfg r prog) (0, List.replicate r 0) x.length = false)
    (hev : evaluate tail x t₁ = some ans)
    (hfuel : 10 * (prog.length + r + 2) * (x.length + 2) ^ 2 + t₁ ≤ fuel) :
    evaluate (perturbationProgram r prog tail) x fuel = some ans := by
  have hex := compileFuelBounded_exec (branchProgram_installed (compileFuelBounded r prog) tail true).1 x
  simp only [htimeout, Bool.false_eq_true, ↓reduceIte] at hex
  obtain ⟨t, nl, nr, ht, he, hcfg⟩ := hex
  rw [compileFuelBounded_entry_zero, exits2_zero] at he; rw [exits2_zero] at hcfg
  exact branchProgram_exit0_eval (t₀ := t) (Nat.le_trans (Nat.add_le_add_right ht t₁) hfuel) he
    (hcfg.trans (by simp [shiftConfig, initial])) hev

/-! ## Primitive Recursiveness of `compileFuelBounded` and `perturbationProgram` -/
section PrimrecComp
open Primrec

private theorem nat_pair_primrec : Primrec₂ Nat.pair :=
  (Primrec.encode (α := Nat × Nat)).of_eq fun _ => rfl

private theorem list_replicate_primrec {α : Type*} [Primcodable α] : Primrec₂ (@List.replicate α) :=
  ((list_map fst (snd.comp fst).to₂).comp
    ((list_range.comp fst).pair snd)).to₂.of_eq fun n x => by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.range_succ, ih, List.replicate_succ']

/-- Decode a packed `Nat` into a `Fin k → Nat` exit map (for `k ≤ 3`). -/
def unpackExits : (k : Nat) → Nat → Fin k → Nat
  | 0, _ => Fin.elim0
  | 1, e => exits1 e
  | 2, e => exits2 e.unpair.1 e.unpair.2
  | 3, e => exits3 e.unpair.1 e.unpair.2.unpair.1 e.unpair.2.unpair.2
  | _ + 4, _ => fun _ => 0

/-- Pack a `Fin k → Nat` exit map (for `k ≤ 3`) into a single `Nat`. -/
def packExits : {k : Nat} → (Fin k → Nat) → Nat
  | 0, _ => 0
  | 1, ex => ex 0
  | 2, ex => Nat.pair (ex 0) (ex 1)
  | 3, ex => Nat.pair (ex 0) (Nat.pair (ex 1) (ex 2))
  | _ + 4, _ => 0

private theorem not_add4_le3 {k : Nat} (h : k + 4 ≤ 3) : False :=
  Nat.not_succ_le_zero k (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h)))

private theorem unpack_pack {k : Nat} (hk : k ≤ 3) (ex : Fin k → Nat) :
    unpackExits k (packExits ex) = ex := by
  rcases k with _ | _ | _ | _ | k
  · funext i; exact i.elim0
  · funext ⟨i, hi⟩; cases Nat.lt_one_iff.mp hi; rfl
  · funext ⟨i, hi⟩; rcases i with _ | i
    · simp only [unpackExits, packExits, Nat.unpair_pair]; rfl
    · cases Nat.lt_one_iff.mp (Nat.lt_of_succ_lt_succ hi); simp only [unpackExits, packExits, Nat.unpair_pair]; rfl
  · funext ⟨i, hi⟩; rcases i with _ | _ | i
    · simp only [unpackExits, packExits, Nat.unpair_pair]; rfl
    · simp only [unpackExits, packExits, Nat.unpair_pair]; rfl
    · cases Nat.lt_one_iff.mp (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hi))
      simp only [unpackExits, packExits, Nat.unpair_pair]; rfl
  · exact False.elim (not_add4_le3 hk)

private theorem unpackExits_primrec {k : Nat} (hk : k ≤ 3) (i : Fin k) :
    Primrec (fun e : Nat => unpackExits k e i) := by
  rcases k with _ | _ | _ | _ | k
  · exact i.elim0
  · exact Primrec.id
  · rcases i with ⟨_ | _, _⟩
    · exact fst.comp unpair
    · exact snd.comp unpair
  · rcases i with ⟨_ | _ | _, _⟩
    · exact fst.comp unpair
    · exact fst.comp (unpair.comp (snd.comp unpair))
    · exact snd.comp (unpair.comp (snd.comp unpair))
  · exact False.elim (not_add4_le3 hk)

private theorem packExits_primrec {α : Type*} [Primcodable α] {k : Nat} (hk : k ≤ 3)
    {ex : α → Fin k → Nat} (hex : ∀ i : Fin k, Primrec (fun a => ex a i)) :
    Primrec (fun a => packExits (ex a)) := by
  rcases k with _ | _ | _ | _ | k
  · exact const 0
  · exact hex 0
  · exact nat_pair_primrec.comp (hex 0) (hex 1)
  · exact nat_pair_primrec.comp (hex 0) (nat_pair_primrec.comp (hex 1) (hex 2))
  · exact False.elim (not_add4_le3 hk)

/-- Predicate asserting that a `Nat`-indexed family of `Block k` (`k ≤ 3`) has primitive-recursive `len` and `rows`. -/
def BlockPrim {k : Nat} (_hk : k ≤ 3) (B : Nat → Block k) : Prop :=
  Primrec (fun a => (B a).len) ∧
  Primrec₂ (fun a (be : Nat) => (B a).rows be.unpair.1 (unpackExits k be.unpair.2))

private theorem BlockPrim.rows_app {α : Type*} [Primcodable α] {k : Nat} {hk : k ≤ 3}
    {B : Nat → Block k} (hB : BlockPrim hk B) {f : α → Nat} (hf : Primrec f)
    {b : α → Nat} (hb : Primrec b) {ex : α → Fin k → Nat}
    (hex : ∀ i : Fin k, Primrec (fun a => ex a i)) :
    Primrec (fun a => (B (f a)).rows (b a) (ex a)) :=
  (hB.2.comp hf (nat_pair_primrec.comp hb (packExits_primrec hk hex))).of_eq fun a => by
    simp only [Nat.unpair_pair, unpack_pack hk]

private theorem BlockPrim.entry_app {α : Type*} [Primcodable α] {k : Nat} {hk : k ≤ 3}
    {B : Nat → Block k} (hB : BlockPrim hk B) {f : α → Nat} (hf : Primrec f)
    {b : α → Nat} (hb : Primrec b) {ex : α → Fin k → Nat}
    (hex : ∀ i : Fin k, Primrec (fun a => ex a i)) :
    Primrec (fun a => entry (B (f a)) (b a) (ex a)) := by
  by_cases hk0 : 0 < k
  · exact (ite (Primrec.eq.comp (hB.1.comp hf) (const 0))
      (hex ⟨0, hk0⟩) hb).of_eq fun a => by simp [entry, hk0]
  · exact hb.of_eq fun a => by simp [entry, hk0]

private abbrev BP1 (B : Nat → Block 1) := BlockPrim (by decide : 1 ≤ 3) B
private abbrev BP2 (B : Nat → Block 2) := BlockPrim (by decide : 2 ≤ 3) B

private theorem bp_comp {k : Nat} {hk : k ≤ 3} {B : Nat → Block k} (hB : BlockPrim hk B)
    {g : Nat → Nat} (hg : Primrec g) : BlockPrim hk (fun a => B (g a)) :=
  ⟨hB.1.comp hg, hB.2.comp (hg.comp fst) snd⟩

private theorem bp_nop : BP1 (fun _ => Block.nop) :=
  ⟨const 0, const []⟩

private theorem bp_atom (op : Nat) : BP1 (fun _ => Block.atom op) :=
  ⟨const 1, list_cons.comp
    (constRow_primrec.comp (snd.comp (unpair.comp snd)) (const op))
    (const [])⟩

private theorem bp_branch3 {k : Nat} {hk : k ≤ 3} (b0 b1 b2 : Fin k × Nat) :
    BlockPrim hk (fun _ => Block.branch3 b0 b1 b2) := by
  have mkI : ∀ (bi : Fin k × Nat),
      Primrec (fun p : Nat × Nat => (unpackExits k p.2.unpair.2 bi.1, bi.2)) := fun bi =>
    ((unpackExits_primrec hk bi.1).comp (snd.comp (unpair.comp snd))).pair
      (const bi.2)
  exact ⟨const 1, list_cons.comp
    (branchRow_primrec.comp ((mkI b0).pair ((mkI b1).pair (mkI b2)))) (const [])⟩

private theorem bp_retarget {m k : Nat} {hm : m ≤ 3} {hk : k ≤ 3} (f : Fin m → Fin k)
    {B : Nat → Block m} (hB : BlockPrim hm B) : BlockPrim hk (fun a => (B a).retarget f) :=
  ⟨hB.1, hB.rows_app fst (fst.comp (unpair.comp snd))
    fun i => (unpackExits_primrec hk (f i)).comp (snd.comp (unpair.comp snd))⟩

private theorem bp_loop {B : Nat → Block 2} (hB : BP2 B) :
    BP1 (fun a => (B a).loop) :=
  ⟨hB.1, hB.rows_app fst (fst.comp (unpair.comp snd))
    fun | ⟨0, _⟩ => snd.comp (unpair.comp snd)
        | ⟨_ + 1, _⟩ => fst.comp (unpair.comp snd)⟩

private theorem bp_seq {k : Nat} {hk : k ≤ 3} {B₁ : Nat → Block 1} {B₂ : Nat → Block k}
    (h1 : BP1 B₁) (h2 : BlockPrim hk B₂) :
    BlockPrim hk (fun a => (B₁ a).seq (B₂ a)) := by
  let b : Nat × Nat → Nat := fun p => p.2.unpair.1
  have hb : Primrec b := fst.comp (unpair.comp snd)
  have hb2 : Primrec (fun p : Nat × Nat => b p + (B₁ p.1).len) :=
    nat_add.comp hb (h1.1.comp fst)
  have hex : ∀ i : Fin k, Primrec (fun p : Nat × Nat => unpackExits k p.2.unpair.2 i) :=
    fun i => (unpackExits_primrec hk i).comp (snd.comp (unpair.comp snd))
  have hent2 := h2.entry_app fst hb2 hex
  exact ⟨nat_add.comp h1.1 h2.1,
    list_append.comp (h1.rows_app fst hb (fun _ => hent2))
      (h2.rows_app fst hb2 hex)⟩

private theorem bp_seq2 {k : Nat} {hk : k ≤ 3} {B : Nat → Block 2} {C₀ C₁ : Nat → Block k}
    (hB : BP2 B) (h0 : BlockPrim hk C₀) (h1 : BlockPrim hk C₁) :
    BlockPrim hk (fun a => (B a).seq2 (C₀ a) (C₁ a)) := by
  have hb : Primrec (fun p : Nat × Nat => p.2.unpair.1) :=
    fst.comp (unpair.comp snd)
  have hb0 : Primrec (fun p : Nat × Nat => p.2.unpair.1 + (B p.1).len) :=
    nat_add.comp hb (hB.1.comp fst)
  have hb1 : Primrec (fun p : Nat × Nat => p.2.unpair.1 + (B p.1).len + (C₀ p.1).len) :=
    nat_add.comp hb0 (h0.1.comp fst)
  have hex : ∀ i : Fin k, Primrec (fun p : Nat × Nat => unpackExits k p.2.unpair.2 i) :=
    fun i => (unpackExits_primrec hk i).comp (snd.comp (unpair.comp snd))
  have hent0 := h0.entry_app fst hb0 hex
  have hent1 := h1.entry_app fst hb1 hex
  exact ⟨nat_add.comp (nat_add.comp hB.1 h0.1) h1.1,
    list_append.comp
      (list_append.comp
        (hB.rows_app fst hb (fun | ⟨0, _⟩ => hent0 | ⟨_ + 1, _⟩ => hent1))
        (h0.rows_app fst hb0 hex))
      (h1.rows_app fst hb1 hex)⟩

private theorem bp_ite {k : Nat} {hk : k ≤ 3} {c : Nat → Prop} [DecidablePred c] (hc : PrimrecPred c)
    {B₁ B₂ : Nat → Block k} (h1 : BlockPrim hk B₁) (h2 : BlockPrim hk B₂) :
    BlockPrim hk (fun a => if c a then B₁ a else B₂ a) :=
  ⟨Primrec.of_eq (ite hc h1.1 h2.1) fun a => by dsimp only; split_ifs <;> rfl,
    Primrec.of_eq (ite (hc.comp fst) h1.2 h2.2) fun ⟨a, _⟩ => by dsimp only; split_ifs <;> rfl⟩

private theorem bp_pad {k : Nat} {hk : k ≤ 3} {W : Nat → Nat} (hW : Primrec W)
    {B : Nat → Block k} (hB : BlockPrim hk B) (hle : ∀ a, (B a).len ≤ W a) :
    BlockPrim hk (fun a => padBlock (W a) (B a) (hle a)) :=
  ⟨hW, list_append.comp hB.2
    (list_replicate_primrec.comp
      (nat_sub.comp (hW.comp fst) (hB.1.comp fst))
      (constRow_primrec.comp (fst.comp (unpair.comp snd)) (const 6)))⟩

private theorem repSeq_rows_eq (B : Block 1) (hpos : 0 < B.len) :
    ∀ (m base e0 : Nat),
      (repSeq m B).rows base (exits1 e0) =
        (List.range m).flatMap fun i =>
          B.rows (base + i * B.len) (exits1 (if i + 1 < m then base + (i + 1) * B.len else e0)) := by
  intro m
  induction m with
  | zero => intro _ _; rfl
  | succ m ih =>
    intro base e0
    rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    simp only [repSeq, Block.seq, Nat.zero_mul, Nat.add_zero, Nat.zero_add]
    have hent : entry (repSeq m B) (base + B.len) (exits1 e0) =
        if 1 < m + 1 then base + B.len else e0 := by
      cases m with
      | zero => rfl
      | succ m' =>
        rw [repSeq_entry_succ _ _ hpos]; simp only [Nat.succ_lt_succ_iff, Nat.succ_pos, ↓reduceIte]
    rw [hent, ih (base + B.len) e0]
    congr 1
    · congr 1; simp only [Nat.one_mul]
    · apply List.flatMap_congr
      intro i _
      simp only [Nat.succ_eq_add_one]
      rw [show base + (i + 1) * B.len = base + B.len + i * B.len by rw [Nat.succ_mul, Nat.add_right_comm, Nat.add_assoc],
        show base + (i + 1 + 1) * B.len = base + B.len + (i + 1) * B.len by rw [Nat.succ_mul (i + 1), Nat.add_right_comm, Nat.add_assoc]]
      simp only [Nat.add_lt_add_iff_right]

private theorem bp_repSeq {B : Block 1} (hB : BP1 (fun _ => B))
    {m : Nat → Nat} (hm : Primrec m) : BP1 (fun a => repSeq (m a) B) := by
  by_cases hpos : 0 < B.len
  · let Q := (Nat × Nat) × Nat
    have hbase_i : Primrec (fun q : Q => q.1.2.unpair.1 + q.2 * B.len) :=
      nat_add.comp (fst.comp (unpair.comp (snd.comp fst))) (nat_mul.comp snd (const B.len))
    have hnext_i : Primrec (fun q : Q => if q.2 + 1 < m q.1.1 then q.1.2.unpair.1 + (q.2 + 1) * B.len else q.1.2.unpair.2) :=
      ite (nat_lt.comp (succ.comp snd) (hm.comp (fst.comp fst)))
        (nat_add.comp (fst.comp (unpair.comp (snd.comp fst))) (nat_mul.comp (succ.comp snd) (const B.len)))
        (snd.comp (unpair.comp (snd.comp fst)))
    exact ⟨(nat_mul.comp hm (const B.len)).of_eq fun a => (repSeq_len (m a) B).symm,
      (list_flatMap (list_range.comp (hm.comp fst)) (hB.rows_app (const 0) hbase_i (fun _ => hnext_i)).to₂).of_eq fun ⟨a, be⟩ =>
        (repSeq_rows_eq B hpos (m a) be.unpair.1 be.unpair.2).symm⟩
  · have h0 : B.len = 0 := Nat.eq_zero_of_not_pos hpos
    exact ⟨(const 0).of_eq fun a => by simp [repSeq_len, h0],
      (const []).of_eq fun ⟨a, be⟩ => (List.eq_nil_of_length_eq_zero
        (((repSeq (m a) B).rows_length _ _).trans (by simp [repSeq_len, h0]))).symm⟩

private theorem bp_returnSentinel : BP1 (fun _ => returnSentinel) :=
  bp_loop (bp_branch3 (1, 2) (0, 4) (1, 2))
private theorem bp_skipSlot : BP1 (fun _ => skipSlot) :=
  bp_loop (bp_branch3 (0, 1) (0, 1) (1, 1))
private theorem bp_growSlot : BP1 (fun _ => growSlot) :=
  bp_seq (bp_loop (bp_branch3 (0, 5) (0, 5) (1, 1))) (bp_atom 1)
private theorem bp_wipeSlot : BP1 (fun _ => wipeSlot) :=
  bp_loop (bp_seq2 (bp_branch3 (0, 1) (0, 1) (1, 3))
    (bp_retarget _ bp_nop) (bp_retarget _ (bp_atom 1)))
private theorem bp_shiftSlotLeft : BP1 (fun _ => shiftSlotLeft) :=
  bp_seq2 (bp_branch3 (0, 1) (0, 1) (1, 3))
    bp_nop (bp_seq (bp_atom 1) bp_growSlot)
private theorem bp_shiftSlotRight : BP1 (fun _ => shiftSlotRight) :=
  bp_seq2 (bp_branch3 (0, 2) (0, 2) (1, 3)) bp_nop
    (bp_seq (bp_atom 2)
      (bp_seq (bp_loop (bp_branch3 (0, 5) (0, 5) (1, 2))) (bp_atom 2)))

private theorem bp_wipeArena : BP1 wipeArena :=
  bp_seq (bp_atom 1)
    (bp_seq (bp_repSeq bp_wipeSlot Primrec.id)
      (bp_seq bp_returnSentinel (bp_atom 3)))

private theorem bp_incSlot : BP1 (fun z => incSlot z.unpair.1 z.unpair.2) :=
  bp_seq (bp_atom 1)
    (bp_seq (bp_repSeq bp_skipSlot (snd.comp unpair))
      (bp_seq bp_growSlot
        (bp_seq
          (bp_repSeq bp_shiftSlotLeft
            (nat_sub.comp
              (nat_sub.comp (fst.comp unpair) (const 1))
              (snd.comp unpair)))
          bp_returnSentinel)))

private theorem bp_decPosTail : BP1 (fun z => decPosTail z.unpair.1 z.unpair.2) :=
  bp_seq
    (bp_repSeq bp_skipSlot
      (nat_sub.comp (fst.comp unpair) (snd.comp unpair)))
    (bp_seq (bp_atom 2)
      (bp_seq (bp_atom 2)
        (bp_seq
          (bp_repSeq bp_shiftSlotRight
            (nat_sub.comp
              (nat_sub.comp (fst.comp unpair) (const 1))
              (snd.comp unpair)))
          (bp_seq (bp_atom 3) bp_returnSentinel))))

private theorem bp_decSlot : BP2 (fun z => decSlot z.unpair.1 z.unpair.2) :=
  bp_seq (bp_atom 1)
    (bp_seq (bp_repSeq bp_skipSlot (snd.comp unpair))
      (bp_seq2 (bp_branch3 (0, 2) (0, 2) (1, 1))
        (bp_retarget _ bp_returnSentinel)
        (bp_retarget _ bp_decPosTail)))

private theorem bp_setupBubble : BP1 (fun _ => setupBubble) :=
  bp_seq (bp_atom 1) (bp_seq (bp_atom 1) (bp_atom 2))
private theorem bp_skipBitsLeft : BP1 (fun _ => skipBitsLeft) :=
  bp_loop (bp_branch3 (0, 1) (1, 1) (1, 1))
private theorem bp_growOnesLeft : BP1 (fun _ => growOnesLeft) :=
  bp_loop (bp_branch3 (0, 5) (0, 5) (1, 1))
private theorem bp_skipOnesRight : BP1 (fun _ => skipOnesRight) :=
  bp_loop (bp_branch3 (0, 2) (0, 2) (1, 2))
private theorem bp_skipBitsRight : BP1 (fun _ => skipBitsRight) :=
  bp_loop (bp_branch3 (0, 3) (1, 2) (1, 2))
private theorem bp_skipOnesStay : BP1 (fun _ => skipOnesStay) :=
  bp_loop (bp_branch3 (0, 3) (0, 3) (1, 1))
private theorem bp_incBubbleCounter : BP1 (fun _ => incBubbleCounter) :=
  bp_seq bp_skipBitsLeft
    (bp_seq bp_growOnesLeft (bp_seq bp_skipOnesRight bp_skipBitsRight))
private theorem bp_bubbleShiftBit : BP1 (fun _ => bubbleShiftBit) :=
  bp_seq2 (bp_branch3 (0, 3) (0, 3) (1, 3))
    (bp_seq (bp_atom 1) (bp_atom 4)) (bp_seq (bp_atom 1) (bp_atom 5))
private theorem bp_bubbleLoop : BP1 (fun _ => bubbleLoop) :=
  bp_loop (bp_seq (bp_atom 2)
    (bp_seq2 (bp_branch3 (0, 3) (1, 4) (1, 5))
      (bp_retarget _ bp_nop)
      (bp_retarget _ (bp_seq bp_bubbleShiftBit bp_incBubbleCounter))))
private theorem bp_restoreShiftBit : BP1 (fun _ => restoreShiftBit) :=
  bp_seq2 (bp_branch3 (0, 3) (0, 3) (1, 3))
    (bp_seq (bp_atom 2) (bp_seq (bp_atom 4) (bp_atom 1)))
    (bp_seq (bp_atom 2) (bp_seq (bp_atom 5) (bp_atom 1)))
private theorem bp_restoreLoop : BP1 (fun _ => restoreLoop) :=
  bp_loop (bp_seq (bp_atom 1)
    (bp_seq2 (bp_branch3 (0, 3) (1, 4) (1, 5))
      (bp_retarget _ bp_nop)
      (bp_retarget _ bp_restoreShiftBit)))

private theorem bp_padFuelArena : BP1 padFuelArena :=
  bp_seq (bp_atom 1)
    (bp_seq bp_skipOnesStay
      (bp_seq (bp_repSeq (bp_atom 1) Primrec.id)
        (bp_seq (bp_repSeq (bp_atom 2) succ)
          (bp_seq bp_skipOnesRight (bp_atom 4)))))

private theorem bp_initPreserveX : BP1 initPreserveX :=
  bp_seq bp_setupBubble
    (bp_seq bp_bubbleLoop
      (bp_seq (bp_atom 1) (bp_seq bp_restoreLoop bp_padFuelArena)))

private abbrev packRInstr (r : Nat) (ins : RawRegInstr) : Nat :=
  Nat.pair r (Nat.pair ins.1 (Nat.pair ins.2.1 ins.2.2))

private abbrev unpackRInstr (z : Nat) : Nat × RawRegInstr :=
  (z.unpair.1, (z.unpair.2.unpair.1, (z.unpair.2.unpair.2.unpair.1, z.unpair.2.unpair.2.unpair.2)))

private theorem BlockPrim.of_eq {k : Nat} {hk : k ≤ 3} {B₁ B₂ : Nat → Block k}
    (h : BlockPrim hk B₁) (heq : ∀ a, B₁ a = B₂ a) : BlockPrim hk B₂ :=
  ⟨Primrec.of_eq h.1 fun a => by rw [heq],
    Primrec.of_eq h.2 fun ⟨a, _⟩ => by dsimp only; rw [heq]⟩

private theorem bp_paddedFuelInstr :
    BlockPrim (by decide) (fun z => paddedFuelInstr (unpackRInstr z).1 (unpackRInstr z).2) := by
  have hr := fst.comp unpair
  have hop := fst.comp (unpair.comp (snd.comp unpair))
  have hj := nat_div.comp (nat_sub.comp hop (const 1)) (const 2)
  have hS := nat_add.comp hr (const 2)
  have hSj2 := nat_pair_primrec.comp hS (nat_add.comp hj (const 2))
  have hS1 := nat_pair_primrec.comp hS (const 1)
  have hcond0 := PrimrecPred.or (Primrec.eq.comp hop (const 0)) (nat_le.comp hr hj)
  have hcond1 := Primrec.eq.comp (nat_mod.comp hop (const 2)) (const 1)
  have hraw : BlockPrim (by decide)
      (fun z => rawFuelInstr ((unpackRInstr z).1 + 2) (unpackRInstr z).1 (unpackRInstr z).2) :=
    bp_ite hcond0
      (bp_retarget _ (bp_atom 4))
      (bp_seq2
        ((bp_comp bp_decSlot hS1).of_eq fun _ => by simp only [Nat.unpair_pair])
        (bp_retarget _ bp_nop)
        (bp_ite hcond1
          (bp_retarget _
            ((bp_comp bp_incSlot hSj2).of_eq fun _ => by simp only [Nat.unpair_pair]))
          (bp_retarget _
            ((bp_comp bp_decSlot hSj2).of_eq fun _ => by simp only [Nat.unpair_pair]))))
  exact bp_pad (nat_add.comp (nat_mul.comp (const 10) hS) (const 8)) hraw
    (fun _ => rawFuelInstr_len_le _ _ rfl _)

/-- Primitive-recursiveness of `(compileFuelBounded rp.1 rp.2).len`. -/
theorem compileFuelBounded_len_primrec :
    Primrec (fun rp : Nat × RawRegProg => (compileFuelBounded rp.1 rp.2).len) := by
  have hr : Primrec (fun rp : Nat × RawRegProg => rp.1) := fst
  have hS := nat_add.comp hr (const 2)
  exact nat_add.comp (nat_add.comp (nat_add.comp (bp_initPreserveX.1.comp hr)
    (nat_mul.comp (list_length.comp snd) (nat_add.comp (nat_mul.comp (const 10) hS) (const 8))))
    (nat_add.comp (bp_wipeArena.1.comp hS) (const 1))) (const 1)

private theorem fuelTgt_primrec {γ : Type*} [Primcodable γ] {r plen base q : γ → Nat}
    (hr : Primrec r) (hplen : Primrec plen) (hbase : Primrec base) (hq : Primrec q) :
    Primrec (fun g => fuelTgt (r g) (plen g) (base g) (q g)) := by
  have hS := nat_add.comp hr (const 2)
  have hstr := nat_add.comp (nat_mul.comp (const 10) hS) (const 8)
  have hiB := nat_add.comp hbase (bp_initPreserveX.1.comp hr)
  have hwB := nat_add.comp hiB (nat_mul.comp hplen hstr)
  exact ite (nat_lt.comp hq hplen) (nat_add.comp hiB (nat_mul.comp hq hstr))
    (nat_add.comp hwB (nat_add.comp (bp_wipeArena.1.comp hS) (const 1)))

private theorem compileFuelBounded_rows_packed_primrec :
    Primrec₂ (fun (rp : Nat × RawRegProg) (be : Nat) =>
      (compileFuelBounded rp.1 rp.2).rows be.unpair.1
        (exits2 be.unpair.2.unpair.1 be.unpair.2.unpair.2)) := by
  let P := (Nat × RawRegProg) × Nat
  have hr : Primrec (fun p : P => p.1.1) := fst.comp fst
  have hprog : Primrec (fun p : P => p.1.2) := snd.comp fst
  have hplen := list_length.comp hprog
  have hbase : Primrec (fun p : P => p.2.unpair.1) := fst.comp (unpair.comp snd)
  have he0 : Primrec (fun p : P => p.2.unpair.2.unpair.1) := fst.comp (unpair.comp (snd.comp (unpair.comp snd)))
  have he1 : Primrec (fun p : P => p.2.unpair.2.unpair.2) := snd.comp (unpair.comp (snd.comp (unpair.comp snd)))
  have hS := nat_add.comp hr (const 2)
  have hstr := nat_add.comp (nat_mul.comp (const 10) hS) (const 8)
  have hiB := nat_add.comp hbase (bp_initPreserveX.1.comp hr)
  have hwB := nat_add.comp hiB (nat_mul.comp hplen hstr)
  have hhB := nat_add.comp hwB (nat_add.comp (bp_wipeArena.1.comp hS) (const 1))
  have hpart1 := bp_initPreserveX.rows_app hr hbase (fun _ => fuelTgt_primrec hr hplen hbase (const 0))
  have hpart3 := (bp_seq bp_wipeArena (bp_atom 2)).rows_app hS hwB (fun _ => he0)
  have hpart4 := (bp_atom 2).rows_app (const 0) hhB (fun _ => he1)
  let Q := P × Nat
  have hins : Primrec (fun q : Q => q.1.1.2.getD q.2 mkHalt) := (list_getD mkHalt).comp (hprog.comp fst) snd
  have hop := fst.comp hins; have hna := fst.comp (snd.comp hins); have hnb := snd.comp (snd.comp hins)
  have hz := nat_pair_primrec.comp (hr.comp fst) (nat_pair_primrec.comp hop (nat_pair_primrec.comp hna hnb))
  have hbi := nat_add.comp (hiB.comp fst) (nat_mul.comp snd (hstr.comp fst))
  have hcond := PrimrecPred.or (Primrec.eq.comp hop (const 0)) (nat_le.comp (hr.comp fst) (nat_div.comp (nat_sub.comp hop (const 1)) (const 2)))
  have htgtA := fuelTgt_primrec (hr.comp fst) (hplen.comp fst) (hbase.comp fst) hna
  have htgtB := fuelTgt_primrec (hr.comp fst) (hplen.comp fst) (hbase.comp fst) hnb
  have hexQ : ∀ i : Fin 3, Primrec (fun q : Q => fuelExits q.1.1.1 q.1.1.2.length q.1.2.unpair.1 (q.1.1.2.getD q.2 mkHalt) i) := by
    rintro ⟨_ | _ | _, _⟩
    · exact (hwB.comp fst).of_eq fun _ => by dsimp only [fuelExits]; split_ifs <;> rfl
    · exact (ite hcond (hhB.comp fst) htgtA).of_eq fun _ => by dsimp only [fuelExits]; split_ifs <;> rfl
    · exact (ite hcond (hhB.comp fst) htgtB).of_eq fun _ => by dsimp only [fuelExits]; split_ifs <;> rfl
  have hslot : Primrec₂ (fun (p : P) (idx : Nat) =>
      (paddedFuelInstr p.1.1 (p.1.2.getD idx mkHalt)).rows
        (fuelIBase p.1.1 p.2.unpair.1 + idx * fuelStride (p.1.1 + 2))
        (fuelExits p.1.1 p.1.2.length p.2.unpair.1 (p.1.2.getD idx mkHalt))) :=
    (bp_paddedFuelInstr.rows_app hz hbi hexQ).of_eq fun ⟨_, _⟩ => by simp only [Nat.unpair_pair, Prod.mk.eta]
  have hpart2 := list_flatten.comp (list_map (list_range.comp hplen) hslot)
  exact (list_append.comp (list_append.comp (list_append.comp hpart1 hpart2) hpart3) hpart4).of_eq fun ⟨⟨_, _⟩, _⟩ => rfl

/-- Primitive-recursiveness of `(compileFuelBounded rp.1 rp.2).rows`. -/
theorem compileFuelBounded_rows_primrec :
    Primrec₂ (fun (rp : Nat × RawRegProg) (be : Nat × (Nat × Nat)) =>
      (compileFuelBounded rp.1 rp.2).rows be.1 (exits2 be.2.1 be.2.2)) :=
  (Primrec₂.comp compileFuelBounded_rows_packed_primrec fst
    (nat_pair_primrec.comp (fst.comp snd) (nat_pair_primrec.comp (fst.comp (snd.comp snd)) (snd.comp (snd.comp snd))))).of_eq
    fun ⟨_, _, _, _⟩ => by simp only [Nat.unpair_pair]

/-- Binary primitive-recursiveness of `perturbationProgram` as a function of `((r, prog), tail)`. -/
theorem perturbationProgram_primrec :
    Primrec₂ (fun (rp : Nat × RawRegProg) (tail : BinaryMachine.Program) => perturbationProgram rp.1 rp.2 tail) :=
  branchProgram_primrec (fun rp : Nat × RawRegProg => compileFuelBounded rp.1 rp.2) true compileFuelBounded_len_primrec <|
    (Primrec₂.comp compileFuelBounded_rows_packed_primrec Primrec.id
      (nat_pair_primrec.comp (const 0) (nat_pair_primrec.comp (nat_add.comp compileFuelBounded_len_primrec (const 2))
        compileFuelBounded_len_primrec))).of_eq fun _ => by simp only [Nat.unpair_pair, id_eq]

end PrimrecComp

end PNP.RegisterMachineBlock
