import PNP.BinaryBlock
import PNP.ClockedSearch

/-! Pure-`Nat` Minsky register machine semantics and counted compilers into `BinaryBlock`. -/
namespace PNP.RegisterMachineBlock
open PNP.BinaryMachine PNP.BinarySubroutineComposition PNP.BinaryBlock PNP.ClockedSearch

abbrev RawRegInstr := Nat × (Nat × Nat)
abbrev RawRegProg := List RawRegInstr
abbrev RegConfig := Nat × List Nat

def mkHalt : RawRegInstr := (0, (0, 0))
def mkInc (j next : Nat) : RawRegInstr := (2 * j + 1, (next, 0))
def mkDec (j ifZero ifPos : Nat) : RawRegInstr := (2 * j + 2, (ifZero, ifPos))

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

def regStepCfg (r : Nat) (prog : RawRegProg) (c : RegConfig) : Option RegConfig :=
  regStep r prog c.1 c.2

def regRun (r : Nat) (prog : RawRegProg) (fuel : Nat) (c : RegConfig) : RegConfig × Nat :=
  ClockedSearch.run (regStepCfg r prog) fuel c

theorem regStep_length {r : Nat} {prog : RawRegProg} {pc pc' : Nat} {regs regs' : List Nat}
    (h : regStep r prog pc regs = some (pc', regs')) : regs'.length = regs.length := by
  unfold regStep at h
  rcases hm : prog[pc]? with _ | ⟨op, nextA, nextB⟩ <;> rw [hm] at h
  · simp at h
  · dsimp only at h
    split_ifs at h <;> simp only [Option.some.injEq, Prod.mk.injEq] at h <;> rcases h with ⟨_, rfl⟩ <;> simp

def encodeClockedInstr {L R : Nat} : ClockedSearch.Instruction L R → RawRegInstr
  | .halt => mkHalt
  | .inc reg next => mkInc reg.val next.val
  | .decJump reg ifZero ifPos => mkDec reg.val ifZero.val ifPos.val

def ofClockedProgram {L R : Nat} (p : ClockedSearch.Program L R) : RawRegProg :=
  (List.finRange L).map fun i => encodeClockedInstr (p i)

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

theorem regStep_ofClocked {L R : Nat} (p : ClockedSearch.Program L R)
    (c : ClockedSearch.RegisterConfig L R) :
    regStepCfg R (ofClockedProgram p) (ofClockedConfig c) =
      (ClockedSearch.registerStep p c).map ofClockedConfig := by
  have hpc : (ofClockedProgram p)[c.pc.val]? = some (encodeClockedInstr (p c.pc)) := by simp [ofClockedProgram]
  unfold regStepCfg regStep ofClockedConfig ClockedSearch.registerStep
  rw [hpc]
  cases hp : p c.pc with
  | halt => simp [encodeClockedInstr, mkHalt]
  | inc reg next =>
    obtain ⟨hne0, hdiv, hmod, _⟩ := encode_op_arith reg.val
    have hget : ((List.finRange R).map c.values).getD reg.val 0 = c.values reg := by simp [List.getD_eq_getElem?_getD, reg.isLt]
    simp only [encodeClockedInstr, mkInc, hne0, ↓reduceIte, hdiv, reg.isLt, hmod, hget, Option.map_some, map_finRange_set (g := (· + 1))]
  | decJump reg z pos =>
    obtain ⟨_, _, _, hne0, hdiv, hmod⟩ := encode_op_arith reg.val
    have hget : ((List.finRange R).map c.values).getD reg.val 0 = c.values reg := by simp [List.getD_eq_getElem?_getD, reg.isLt]
    simp only [encodeClockedInstr, mkDec, hne0, ↓reduceIte, hdiv, reg.isLt, hmod, Nat.zero_ne_one, hget]
    split_ifs with hz
    · simp
    · simp only [Option.map_some, map_finRange_set (g := (· - 1))]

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

def slot (u : Nat) : List Symbol := List.replicate u (some true) ++ [none]

def arena : List Nat → List Symbol
  | [] => []
  | u :: us => slot u ++ arena us

def leftView (xs R : List Symbol) : TapeData := (xs.tail, xs.head?.getD none, R)

@[simp] theorem arena_nil : arena [] = [] := rfl
@[simp] theorem arena_cons (u : Nat) (us : List Nat) : arena (u :: us) = slot u ++ arena us := rfl

theorem arena_append (xs ys : List Nat) : arena (xs ++ ys) = arena xs ++ arena ys := by
  induction xs with | nil => rfl | cons u xs ih => simp [arena, ih, List.append_assoc]

theorem slot_length (u : Nat) : (slot u).length = u + 1 := by simp [slot]

theorem arena_length (regs : List Nat) : (arena regs).length = regs.sum + regs.length := by
  induction regs with
  | nil => rfl
  | cons u us ih => simp [arena, slot_length, ih]; omega

theorem slot_nonFalse {u : Nat} {s : Symbol} (hs : s ∈ slot u) : s ≠ some false := by
  simp only [slot, List.mem_append, List.mem_replicate, List.mem_singleton] at hs
  rcases hs with ⟨_, rfl⟩ | rfl <;> decide

theorem arena_nonFalse {regs : List Nat} {s : Symbol} (hs : s ∈ arena regs) : s ≠ some false := by
  induction regs with
  | nil => simp at hs
  | cons u us ih =>
    simp only [arena, List.mem_append] at hs
    rcases hs with h1 | h2; exact slot_nonFalse h1; exact ih h2

theorem arena_zeros (n : Nat) : arena (List.replicate n 0) = List.replicate n none := by
  induction n with | zero => rfl | succ n ih => simp [List.replicate_succ, slot, ih]

@[simp] theorem leftView_head_cons (a : Symbol) (xs R : List Symbol) :
    (leftView (a :: xs) R).2.1 = a := rfl

theorem left_leftView_cons (a : Symbol) (xs R : List Symbol) :
    left (leftView (a :: xs) R) = leftView xs (a :: R) := by cases xs <;> rfl

theorem write_leftView_cons (s a : Symbol) (xs R : List Symbol) :
    write s (leftView (a :: xs) R) = leftView (s :: xs) R := rfl

theorem leftView_blanks (B : Nat) (R : List Symbol) :
    leftView (List.replicate B none) R = (List.replicate (B - 1) none, none, R) := by
  cases B <;> simp [leftView, List.replicate_succ]

def repSeq : Nat → Block 1 → Block 1
  | 0, _ => Block.nop
  | n + 1, B => B.seq (repSeq n B)

@[simp] theorem repSeq_len (n : Nat) (B : Block 1) : (repSeq n B).len = n * B.len := by
  induction n with | zero => simp [repSeq] | succ n ih => simp [repSeq, ih, Nat.succ_mul]; omega

def returnSentinel : Block 1 := Block.loop (Block.branch3 (1, 2) (0, 4) (1, 2))
def skipSlot : Block 1 := Block.loop (Block.branch3 (0, 1) (0, 1) (1, 1))
def growSlot : Block 1 := (Block.loop (Block.branch3 (0, 5) (0, 5) (1, 1))).seq (Block.atom 1)
def wipeSlot : Block 1 :=
  Block.loop ((Block.branch3 (0, 1) (0, 1) (1, 3)).seq2
    (Block.nop.retarget (fun _ => 0)) ((Block.atom 1).retarget (fun _ => 1)))
def shiftSlotLeft : Block 1 :=
  (Block.branch3 (0, 1) (0, 1) (1, 3)).seq2 Block.nop ((Block.atom 1).seq growSlot)
def shiftSlotRight : Block 1 :=
  (Block.branch3 (0, 2) (0, 2) (1, 3)).seq2 Block.nop
    ((Block.atom 2).seq ((Block.loop (Block.branch3 (0, 5) (0, 5) (1, 2))).seq (Block.atom 2)))

@[simp] theorem returnSentinel_len : returnSentinel.len = 1 := rfl
@[simp] theorem skipSlot_len : skipSlot.len = 1 := rfl
@[simp] theorem growSlot_len : growSlot.len = 2 := rfl
@[simp] theorem wipeSlot_len : wipeSlot.len = 2 := rfl
@[simp] theorem shiftSlotLeft_len : shiftSlotLeft.len = 4 := rfl
@[simp] theorem shiftSlotRight_len : shiftSlotRight.len = 4 := rfl

private theorem _root_.PNP.BinaryBlock.Installed.sl {k : Nat} {B₁ : Block 1} {B₂ : Block (k + 1)} {p : BinaryMachine.Program} {b : Nat} {e : Fin (k + 1) → Nat}
    (h : Installed (B₁.seq B₂) p b e) :
    Installed B₁ p b (exits1 (entry B₂ (b + B₁.len) e)) := h.seq_left (Or.inl (Nat.succ_pos k))
private theorem _root_.PNP.BinaryBlock.Installed.s2 {k : Nat} {B : Block 2} {C₀ C₁ : Block (k + 1)} {p : BinaryMachine.Program} {b : Nat} {e : Fin (k + 1) → Nat}
    (h : Installed (B.seq2 C₀ C₁) p b e) :
    Installed B p b (exits2 (entry C₀ (b + B.len) e) (entry C₁ (b + B.len + C₀.len) e)) ∧
    Installed C₀ p (b + B.len) e ∧ Installed C₁ p (b + B.len + C₀.len) e :=
  h.seq2_parts (Or.inl (Nat.succ_pos k)) (Or.inl (Nat.succ_pos k))

theorem returnSentinel_exec {p : BinaryMachine.Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed returnSentinel p base exits) (L mid R : List Symbol)
    (hmid : ∀ s ∈ mid, s ≠ some false) :
    let ys := mid ++ some false :: R
    Executes (step p) (base, L, ys.head?.getD none, ys.tail) (mid.length + 1)
      (exits 0, mid.reverse ++ L, some false, R) := by
  have hb : Installed (Block.branch3 (1, 2) (0, 4) (1, 2)) p base (exits2 (exits 0) base) :=
    h.loop (by decide)
  induction mid generalizing L with
  | nil =>
    simpa [action, write] using Block.branch3_exec hb (t := (L, some false, R)) rfl
  | cons s mid ih =>
    have hs : s = none ∨ s = some true := by
      rcases s with _ | false | true
      · exact Or.inl rfl
      · exact False.elim (hmid _ List.mem_cons_self rfl)
      · exact Or.inr rfl
    let ys' := mid ++ some false :: R
    have h1 : Executes (step p) (base, L, s, ys') 1 (base, s :: L, ys'.head?.getD none, ys'.tail) := by
      rcases hs with rfl | rfl
      · simpa [action, right] using Block.branch3_exec hb (t := (L, none, ys')) rfl
      · simpa [action, right] using Block.branch3_exec hb (t := (L, some true, ys')) rfl
    have h2 := ih (s :: L) (fun a ha => hmid a (List.mem_cons_of_mem _ ha))
    simpa [List.length_cons, Nat.add_comm 1, List.reverse_cons, List.append_assoc] using execComp h1 h2

theorem skipSlot_exec {p : BinaryMachine.Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed skipSlot p base exits) (u : Nat) (rest R : List Symbol) :
    Executes (step p) (base, leftView (slot u ++ rest) R) (u + 1)
      (exits 0, leftView rest ((slot u).reverse ++ R)) := by
  have hb : Installed (Block.branch3 (0, 1) (0, 1) (1, 1)) p base (exits2 (exits 0) base) :=
    h.loop (by decide)
  induction u generalizing R with
  | zero =>
    have hstep := Block.branch3_exec hb (t := leftView (none :: rest) R)
      (t' := left (leftView (none :: rest) R)) (by simp [action])
    rw [left_leftView_cons] at hstep; simpa [slot] using hstep
  | succ u ih =>
    have h1 : Executes (step p) (base, leftView (some true :: (slot u ++ rest)) R) 1
        (base, leftView (slot u ++ rest) (some true :: R)) := by
      have hstep := Block.branch3_exec hb (t := leftView (some true :: (slot u ++ rest)) R)
        (t' := left (leftView (some true :: (slot u ++ rest)) R)) (by simp [action])
      rw [left_leftView_cons] at hstep; simpa using hstep
    have h2 := ih (some true :: R)
    simpa [slot, List.replicate_succ, Nat.add_comm 1, List.reverse_cons, List.append_assoc] using execComp h1 h2

theorem rep_skipSlot_exec {p : BinaryMachine.Program} : ∀ (regs : List Nat) {base : Nat}
    {exits : Fin 1 → Nat} (_h : Installed (repSeq regs.length skipSlot) p base exits)
    (rest R : List Symbol),
    Executes (step p) (entry (repSeq regs.length skipSlot) base exits, leftView (arena regs ++ rest) R)
      (arena regs).length (exits 0, leftView rest ((arena regs).reverse ++ R))
  | [], _, _, _, rest, R => by simpa [repSeq] using Executes.refl _
  | u :: us, base, exits, h, rest, R => by
    have h1 := skipSlot_exec (h.sl) u (arena us ++ rest) R
    have h2 := rep_skipSlot_exec us h.seq_right rest ((slot u).reverse ++ R)
    have hent : entry (repSeq (u :: us).length skipSlot) base exits = base := by simp [repSeq, entry]
    rw [hent, arena_cons, List.append_assoc]
    simpa [arena_cons, slot_length, List.length_append, List.reverse_append, List.append_assoc] using execComp h1 h2

theorem growSlot_exec {p : BinaryMachine.Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed growSlot p base exits) (u : Nat) (rest R : List Symbol) :
    Executes (step p) (base, leftView (slot u ++ rest) R) (u + 2)
      (exits 0, leftView rest (List.replicate (u + 1) (some true) ++ R)) := by
  have hl := (h.sl).loop (by decide)
  have hr := h.seq_right
  have hloop : ∀ (k : Nat) (R' : List Symbol),
      Executes (step p) (base, leftView (slot k ++ rest) R') (k + 1)
        (base + 1, leftView (some true :: rest) (List.replicate k (some true) ++ R')) := by
    intro k; induction k with
    | zero =>
      intro R'
      have hs := Block.branch3_exec hl (t := leftView (none :: rest) R')
        (t' := write (some true) (leftView (none :: rest) R')) (by simp [action])
      simpa [slot, write_leftView_cons, entry] using hs
    | succ k ih =>
      intro R'
      have hs := Block.branch3_exec hl (t := leftView (some true :: (slot k ++ rest)) R')
        (t' := left (leftView (some true :: (slot k ++ rest)) R')) (by simp [action])
      rw [left_leftView_cons] at hs
      have h2 := ih (some true :: R')
      have hrep : List.replicate k (some true) ++ some true :: R' = List.replicate (k + 1) (some true) ++ R' := by
        simp [List.replicate_succ']
      rw [hrep] at h2
      simpa [slot, List.replicate_succ, Nat.add_comm 1] using execComp hs h2
  have h1 := hloop u R
  have h2 := Block.atom_exec hr (t := leftView (some true :: rest) (List.replicate u (some true) ++ R))
    (t' := left (leftView (some true :: rest) (List.replicate u (some true) ++ R))) (by simp [action])
  rw [left_leftView_cons] at h2
  have hrep : some true :: (List.replicate u (some true) ++ R) = List.replicate (u + 1) (some true) ++ R := by
    simp [List.replicate_succ]
  rw [hrep] at h2
  simpa using execComp h1 h2

theorem wipeSlot_exec {p : BinaryMachine.Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed wipeSlot p base exits) (u : Nat) (rest R : List Symbol) :
    Executes (step p) (base, leftView (slot u ++ rest) R) (2 * u + 1)
      (exits 0, leftView rest (List.replicate (u + 1) none ++ R)) := by
  have hbody := h.loop (by decide)
  obtain ⟨hb, _, hc1⟩ := hbody.s2
  induction u generalizing R with
  | zero =>
    have hs := Block.branch3_exec hb (t := leftView (none :: rest) R)
      (t' := left (leftView (none :: rest) R)) (by simp [action])
    rw [left_leftView_cons] at hs
    simpa [slot, entry] using hs
  | succ u ih =>
    have hs1 := Block.branch3_exec hb (t := leftView (some true :: (slot u ++ rest)) R)
      (t' := write none (leftView (some true :: (slot u ++ rest)) R)) (by simp [action])
    rw [write_leftView_cons] at hs1
    have hs2 := Block.atom_exec hc1.retarget (t := leftView (none :: (slot u ++ rest)) R)
      (t' := left (leftView (none :: (slot u ++ rest)) R)) (by simp [action])
    rw [left_leftView_cons] at hs2
    have h12 : Executes (step p) (base, leftView (some true :: (slot u ++ rest)) R) 2
        (base, leftView (slot u ++ rest) (none :: R)) := by simpa [entry] using execComp hs1 hs2
    have h3 := ih (none :: R)
    have hrep : List.replicate (u + 1) none ++ none :: R = List.replicate (u + 2) none ++ R := by
      simp [List.replicate_succ']
    rw [hrep] at h3
    simpa [slot, List.replicate_succ, Nat.mul_succ, Nat.add_assoc, Nat.add_comm 2] using execComp h12 h3

theorem rep_wipeSlot_exec {p : BinaryMachine.Program} : ∀ (regs : List Nat) {base : Nat}
    {exits : Fin 1 → Nat} (_h : Installed (repSeq regs.length wipeSlot) p base exits)
    (rest R : List Symbol),
    ∃ t, t ≤ 2 * regs.sum + regs.length ∧
      Executes (step p) (entry (repSeq regs.length wipeSlot) base exits, leftView (arena regs ++ rest) R)
        t (exits 0, leftView rest (List.replicate (arena regs).length none ++ R))
  | [], _, _, _, rest, R => ⟨0, by simp, by simpa [repSeq] using Executes.refl _⟩
  | u :: us, base, exits, h, rest, R => by
    have h1 := wipeSlot_exec (h.sl) u (arena us ++ rest) R
    obtain ⟨t2, ht2, h2⟩ := rep_wipeSlot_exec us h.seq_right rest (List.replicate (u + 1) none ++ R)
    have hent : entry (repSeq (u :: us).length wipeSlot) base exits = base := by simp [repSeq, entry]
    refine ⟨(2 * u + 1) + t2, by simp; omega, ?_⟩
    rw [hent, arena_cons, List.append_assoc]
    simpa [arena_cons, slot_length, List.replicate_add, List.append_assoc, Nat.add_comm (u + 1)] using execComp h1 h2

def shiftedSlots : List Nat → List Symbol
  | [] => []
  | w :: ws => (none :: List.replicate w (some true)) ++ shiftedSlots ws

theorem shiftedSlots_append_none (ws : List Nat) : shiftedSlots ws ++ [none] = none :: arena ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp only [shiftedSlots, List.cons_append, List.append_assoc]; rw [ih]; simp [arena, slot, List.append_assoc]

theorem shiftedSlots_nonFalse {ws : List Nat} {s : Symbol} (hs : s ∈ shiftedSlots ws) : s ≠ some false := by
  have hm : s ∈ none :: arena ws := shiftedSlots_append_none ws ▸ List.mem_append_left _ hs
  rcases List.mem_cons.mp hm with rfl | ha
  · decide
  · exact arena_nonFalse ha

theorem shiftSlotLeft_exec {p : BinaryMachine.Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed shiftSlotLeft p base exits) (u : Nat) (rest R : List Symbol) :
    ∃ t, 1 ≤ t ∧ t ≤ u + 4 ∧ Executes (step p) (base, leftView (slot u ++ rest) R) t
      (exits 0, leftView rest ((none :: List.replicate u (some true)).reverse ++ R)) := by
  obtain ⟨hb, _, hc1⟩ := h.s2
  cases u with
  | zero =>
    have hs := Block.branch3_exec hb (t := leftView (none :: rest) R)
      (t' := left (leftView (none :: rest) R)) (by simp [action])
    rw [left_leftView_cons] at hs
    exact ⟨1, by omega, by omega, by simpa [slot, entry] using hs⟩
  | succ k =>
    have hs1 := Block.branch3_exec hb (t := leftView (some true :: (slot k ++ rest)) R)
      (t' := write none (leftView (some true :: (slot k ++ rest)) R)) (by simp [action])
    rw [write_leftView_cons] at hs1
    have hs2 := Block.atom_exec (hc1.sl)
      (t := leftView (none :: (slot k ++ rest)) R)
      (t' := left (leftView (none :: (slot k ++ rest)) R)) (by simp [action])
    rw [left_leftView_cons] at hs2
    have hs3 := growSlot_exec hc1.seq_right k rest (none :: R)
    refine ⟨1 + (1 + (k + 2)), by omega, by omega, ?_⟩
    have h123 := execComp (by simpa [entry, Nat.add_assoc] using hs1)
      (execComp (by simpa [entry, Nat.add_assoc] using hs2) (by simpa [entry, Nat.add_assoc] using hs3))
    have hrep : (none :: List.replicate (k + 1) (some true)).reverse ++ R =
        List.replicate (k + 1) (some true) ++ none :: R := by simp [List.append_assoc]
    rw [hrep]
    simpa [slot, List.replicate_succ] using h123

theorem rep_shiftSlotLeft_exec {p : BinaryMachine.Program} : ∀ (ws : List Nat) {base : Nat}
    {exits : Fin 1 → Nat} (_h : Installed (repSeq ws.length shiftSlotLeft) p base exits)
    (rest R : List Symbol),
    ∃ t, t ≤ ws.sum + 4 * ws.length ∧
      Executes (step p) (entry (repSeq ws.length shiftSlotLeft) base exits, leftView (arena ws ++ rest) R)
        t (exits 0, leftView rest ((shiftedSlots ws).reverse ++ R))
  | [], _, _, _, rest, R => ⟨0, by simp, by simpa [repSeq, shiftedSlots] using Executes.refl _⟩
  | w :: ws, base, exits, h, rest, R => by
    obtain ⟨t1, _, ht1, h1⟩ := shiftSlotLeft_exec (h.sl) w (arena ws ++ rest) R
    obtain ⟨t2, ht2, h2⟩ := rep_shiftSlotLeft_exec ws h.seq_right rest ((none :: List.replicate w (some true)).reverse ++ R)
    have hent : entry (repSeq (w :: ws).length shiftSlotLeft) base exits = base := by simp [repSeq, entry]
    refine ⟨t1 + t2, by simp; omega, ?_⟩
    rw [hent, arena_cons, List.append_assoc]
    simpa [shiftedSlots, List.reverse_append, List.append_assoc] using execComp h1 h2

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

theorem shiftSlotRight_exec {p : BinaryMachine.Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed shiftSlotRight p base exits) (w : Nat) (L : List Symbol) (r0 : Symbol) (rt : List Symbol) :
    let ys := slot w ++ r0 :: rt
    ∃ t, 1 ≤ t ∧ t ≤ w + 4 ∧ Executes (step p) (base, L, ys.head?.getD none, ys.tail) t
      (exits 0, slot w ++ L, r0, rt) := by
  obtain ⟨hb, _, hc1⟩ := h.s2
  cases w with
  | zero =>
    have hs := Block.branch3_exec hb (t := (L, none, r0 :: rt)) (t' := right (L, none, r0 :: rt))
      (by simp [action])
    exact ⟨1, by omega, by omega, by simpa [slot, right, entry] using hs⟩
  | succ d =>
    have hs1 := Block.branch3_exec hb (t := (L, some true, slot d ++ r0 :: rt))
      (t' := (L, none, slot d ++ r0 :: rt)) (by simp [action, write])
    have ha2 := hc1.sl
    have hrest := hc1.seq_right
    have hl := (hrest.sl).loop (by decide)
    have haEnd := hrest.seq_right
    have hs2 := Block.atom_exec ha2 (t := (L, none, slot d ++ r0 :: rt))
      (t' := right (L, none, slot d ++ r0 :: rt)) (by simp [action])
    have hscan : ∀ (m : Nat) (L' : List Symbol),
        Executes (step p) (base + 2, L', (slot m ++ r0 :: rt).head?.getD none, (slot m ++ r0 :: rt).tail) (m + 1)
          (base + 3, List.replicate m (some true) ++ L', some true, r0 :: rt) := by
      intro m; induction m with
      | zero =>
        intro L'
        have hs := Block.branch3_exec hl (t := (L', none, r0 :: rt))
          (t' := (L', some true, r0 :: rt)) (by simp [action, write])
        simpa [slot, entry, Nat.add_assoc] using hs
      | succ m ihm =>
        intro L'
        have hs := Block.branch3_exec hl (t := (L', some true, slot m ++ r0 :: rt))
          (t' := (some true :: L', (slot m ++ r0 :: rt).head?.getD none, (slot m ++ r0 :: rt).tail))
          (by simp [action, right])
        have h2 := ihm (some true :: L')
        have hrep : List.replicate m (some true) ++ some true :: L' = List.replicate (m + 1) (some true) ++ L' := by
          simp [List.replicate_succ']
        rw [hrep] at h2
        simpa [slot, List.replicate_succ, Nat.add_assoc, Nat.add_comm 1] using execComp hs h2
    have hs3 := hscan d (none :: L)
    have hs4 := Block.atom_exec haEnd (t := (List.replicate d (some true) ++ none :: L, some true, r0 :: rt))
      (t' := (some true :: (List.replicate d (some true) ++ none :: L), r0, rt)) (by simp [action, right])
    have hslot : some true :: (List.replicate d (some true) ++ none :: L) = slot (d + 1) ++ L := by
      simp [slot, List.replicate_succ]
    refine ⟨1 + (1 + ((d + 1) + 1)), by omega, by omega, ?_⟩
    have hs1' : Executes (step p) (base, L, some true, slot d ++ r0 :: rt) 1
        (base + 1, L, none, slot d ++ r0 :: rt) := by simpa [entry] using hs1
    have hs2' : Executes (step p) (base + 1, L, none, slot d ++ r0 :: rt) 1
        (base + 2, none :: L, (slot d ++ r0 :: rt).head?.getD none, (slot d ++ r0 :: rt).tail) := by
      simpa [entry, right, Nat.add_assoc] using hs2
    have hs4' : Executes (step p) (base + 3, List.replicate d (some true) ++ none :: L, some true, r0 :: rt) 1
        (exits 0, slot (d + 1) ++ L, r0, rt) := by rw [← hslot]; simpa [Nat.add_assoc] using hs4
    simpa [slot, List.replicate_succ] using execComp hs1' (execComp hs2' (execComp hs3 hs4'))

theorem rep_shiftSlotRight_exec {p : BinaryMachine.Program} : ∀ (ws : List Nat) {base : Nat}
    {exits : Fin 1 → Nat} (_h : Installed (repSeq ws.length shiftSlotRight) p base exits)
    (L : List Symbol) (r0 : Symbol) (rt : List Symbol),
    let ys := arena ws ++ r0 :: rt
    ∃ t, t ≤ ws.sum + 4 * ws.length ∧
      Executes (step p) (entry (repSeq ws.length shiftSlotRight) base exits, L, ys.head?.getD none, ys.tail)
        t (exits 0, arena ws.reverse ++ L, r0, rt)
  | [], _, _, _, L, r0, rt => ⟨0, by simp, by simpa [repSeq] using Executes.refl _⟩
  | w :: ws, base, exits, h, L, r0, rt => by
    let ytail := arena ws ++ r0 :: rt
    have hne : ytail = ytail.head?.getD none :: ytail.tail := by
      cases hy : ytail with | nil => simp [ytail] at hy | cons _ _ => rfl
    obtain ⟨t1, _, ht1, h1⟩ := shiftSlotRight_exec (h.sl) w L
      (ytail.head?.getD none) ytail.tail
    obtain ⟨t2, ht2, h2⟩ := rep_shiftSlotRight_exec ws h.seq_right (slot w ++ L) r0 rt
    have hent : entry (repSeq (w :: ws).length shiftSlotRight) base exits = base := by simp [repSeq, entry]
    refine ⟨t1 + t2, by simp; omega, ?_⟩
    rw [hent]
    have hys : arena (w :: ws) ++ r0 :: rt = slot w ++ (ytail.head?.getD none :: ytail.tail) := by
      rw [← hne]; simp [arena, ytail, List.append_assoc]
    rw [hys]
    simpa [arena_append, List.append_assoc] using execComp h1 h2

private theorem entry_repSeq_eq (n : Nat) (B : Block 1) (b e : Nat) (he : e = b + (repSeq n B).len) :
    entry (repSeq n B) b (exits1 e) = b := by
  subst he; unfold entry; split <;> rename_i h <;> simp_all

abbrev blanks (n : Nat) : List Symbol := List.replicate n none

def wipeArena (S : Nat) : Block 1 :=
  (Block.atom 1).seq ((repSeq S wipeSlot).seq (returnSentinel.seq (Block.atom 3)))

@[simp] theorem wipeArena_len (S : Nat) : (wipeArena S).len = 1 + (S * 2 + 2) := by simp [wipeArena]

private theorem wipeArena_bound {s len tw : Nat} (htw : tw ≤ 2 * s + len) :
    1 + (tw + ((s + len + 1 + 1) + 1)) ≤ 3 * s + 2 * len + 4 := by omega

theorem wipeArena_exec {p : BinaryMachine.Program} {S base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (wipeArena S) p base exits) (regs : List Nat) (hS : regs.length = S)
    (B : Nat) (R₀ : List Symbol) :
    ∃ t nl, 1 ≤ t ∧ t ≤ 3 * regs.sum + 2 * S + 4 ∧
      Executes (step p) (base, arena regs ++ blanks B, some false, R₀) t
        (exits 0, blanks nl, none, R₀) := by
  subst hS
  have ha1 := h.sl
  have hr1 := h.seq_right
  have hw := hr1.sl
  have hr2 := hr1.seq_right
  have hret := hr2.sl
  have ha3 := hr2.seq_right
  have hs1 := Block.atom_exec ha1 (t := (arena regs ++ blanks B, some false, R₀))
    (t' := leftView (arena regs ++ blanks B) (some false :: R₀)) (by simp [action, left, leftView])
  obtain ⟨tw, htw, hsw⟩ := rep_wipeSlot_exec regs hw (blanks B) (some false :: R₀)
  rw [entry_repSeq_eq _ _ _ _ (by simp [entry]), leftView_blanks] at hsw
  let M := (arena regs).length
  let mid : List Symbol := blanks (M + 1)
  have hmid : ∀ s ∈ mid, s ≠ some false := by
    intro s hs; simp [mid, blanks] at hs; subst hs; decide
  have hs_ret := returnSentinel_exec hret (blanks (B - 1)) mid R₀ hmid
  have hmid_ys : ((blanks (B - 1), none, blanks M ++ some false :: R₀) : TapeData) =
      (blanks (B - 1), (mid ++ some false :: R₀).head?.getD none, (mid ++ some false :: R₀).tail) := by
    simp [mid, blanks, List.replicate_succ]
  rw [hmid_ys] at hsw
  have hs3 := Block.atom_exec ha3
    (t := (mid.reverse ++ blanks (B - 1), some false, R₀))
    (t' := (mid.reverse ++ blanks (B - 1), none, R₀)) (by simp [action, write])
  have hrep : mid.reverse ++ blanks (B - 1) = blanks (M + 1 + (B - 1)) := by
    simp [mid, blanks]
  have hM : M = regs.sum + regs.length := arena_length regs
  have hml : mid.length = regs.sum + regs.length + 1 := by rw [List.length_replicate, hM]
  refine ⟨1 + (tw + ((mid.length + 1) + 1)), M + 1 + (B - 1), Nat.le_add_right 1 _, ?_, ?_⟩
  · rw [hml]; exact wipeArena_bound htw
  exact execComp (by simpa [entry, Nat.add_assoc] using hs1)
    (execComp (by simpa [entry, Nat.add_assoc] using hsw)
      (execComp (by simpa [entry, Nat.add_assoc] using hs_ret) (by rw [← hrep]; simpa [Nat.add_assoc] using hs3)))

def incSlot (S j : Nat) : Block 1 :=
  (Block.atom 1).seq ((repSeq j skipSlot).seq
    (growSlot.seq ((repSeq (S - 1 - j) shiftSlotLeft).seq returnSentinel)))

@[simp] theorem incSlot_len (S j : Nat) : (incSlot S j).len = 1 + (j * 1 + (2 + ((S - 1 - j) * 4 + 1))) := by
  simp [incSlot]

private theorem split_regs : ∀ (regs : List Nat) {j : Nat} (hj : j < regs.length),
    regs = regs.take j ++ regs[j] :: regs.drop (j + 1) ∧
    regs.set j (regs.getD j 0 + 1) = regs.take j ++ (regs[j] + 1) :: regs.drop (j + 1) ∧
    regs.set j (regs.getD j 0 - 1) = regs.take j ++ (regs[j] - 1) :: regs.drop (j + 1) ∧
    (regs.take j).length = j ∧ (regs.drop (j + 1)).length = regs.length - 1 - j ∧
    (regs.take j).sum + regs[j] + (regs.drop (j + 1)).sum = regs.sum
  | [], _, hj => by simp at hj
  | r0 :: rs, 0, _ => by simp
  | r0 :: rs, j + 1, hj => by
    obtain ⟨h1, h2, h3, h4, _, h6⟩ := split_regs rs (Nat.lt_of_succ_lt_succ hj)
    have hget : (r0 :: rs).getD (j + 1) 0 = rs.getD j 0 := rfl
    refine ⟨congrArg (r0 :: ·) h1, hget ▸ congrArg (r0 :: ·) h2,
      hget ▸ congrArg (r0 :: ·) h3, by simp [h4], by simp, by simp; omega⟩

private theorem sum_inc_eq {a b c d : Nat} (h : a + b + c = d) : a + (b + 1 + c) = d + 1 := by omega
private theorem incSlot_bound {S j ps u qs rs tsh : Nat} (hj : j < S) (hsum : ps + u + qs = rs)
    (htsh : tsh ≤ qs + 4 * (S - 1 - j)) :
    1 + (ps + j + (u + 2 + (tsh + (rs + S + 1 + 1)))) ≤ 2 * rs + 5 * S + 5 := by omega

theorem incSlot_exec {p : BinaryMachine.Program} {S j base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (incSlot S j) p base exits) (regs : List Nat) (hS : regs.length = S) (hj : j < S)
    (B : Nat) (R₀ : List Symbol) :
    ∃ t, 1 ≤ t ∧ t ≤ 2 * regs.sum + 5 * S + 5 ∧
      Executes (step p) (base, arena regs ++ blanks B, some false, R₀) t
        (exits 0, arena (regs.set j (regs.getD j 0 + 1)) ++ blanks (B - 1), some false, R₀) := by
  have hj' : j < regs.length := hS ▸ hj
  obtain ⟨hsplit, hsetInc, _, htl, hdl, hsum⟩ := split_regs regs hj'
  set pre := regs.take j; set u := regs[j]; set post := regs.drop (j + 1)
  have ha1 := h.sl
  have hr1 := h.seq_right
  have hsk := hr1.sl
  have hr2 := hr1.seq_right
  have hgr := hr2.sl
  have hr3 := hr2.seq_right
  have hsh := hr3.sl
  have hret := hr3.seq_right
  have harena : arena regs ++ blanks B =
      arena pre ++ (slot u ++ (arena post ++ blanks B)) := by
    conv_lhs => rw [hsplit]
    simp [arena_append, List.append_assoc]
  have hs1 := Block.atom_exec ha1 (t := (arena regs ++ blanks B, some false, R₀))
    (t' := leftView (arena pre ++ (slot u ++ (arena post ++ blanks B))) (some false :: R₀))
    (by rw [← harena]; simp [action, left, leftView])
  have hsk' : Installed (repSeq pre.length skipSlot) p (base + 1) _ := htl.symm ▸ hsk
  have hs2 := rep_skipSlot_exec pre hsk' (slot u ++ (arena post ++ blanks B)) (some false :: R₀)
  rw [entry_repSeq_eq _ _ _ _ (by simp [htl, entry])] at hs2
  have hs3 := growSlot_exec hgr u (arena post ++ blanks B) ((arena pre).reverse ++ some false :: R₀)
  have hdlS : post.length = S - 1 - j := hS ▸ hdl
  have hsh' : Installed (repSeq post.length shiftSlotLeft) p _ _ := hdlS.symm ▸ hsh
  obtain ⟨tsh, htsh, hs4⟩ := rep_shiftSlotLeft_exec post hsh' (blanks B)
    (List.replicate (u + 1) (some true) ++ ((arena pre).reverse ++ some false :: R₀))
  rw [entry_repSeq_eq _ _ _ _ (by simp [hdlS, entry]), leftView_blanks] at hs4
  let mid : List Symbol := none :: ((shiftedSlots post).reverse ++ (List.replicate (u + 1) (some true) ++ (arena pre).reverse))
  have hmid : ∀ s ∈ mid, s ≠ some false := by
    intro s hs
    simp only [mid, List.mem_cons, List.mem_append, List.mem_reverse, List.mem_replicate] at hs
    rcases hs with rfl | h1 | ⟨_, rfl⟩ | h3
    · decide
    · exact shiftedSlots_nonFalse h1
    · decide
    · exact arena_nonFalse h3
  have hs5 := returnSentinel_exec hret (blanks (B - 1)) mid R₀ hmid
  have hys : ((blanks (B - 1), none,
      (shiftedSlots post).reverse ++ (List.replicate (u + 1) (some true) ++ ((arena pre).reverse ++ some false :: R₀))) : TapeData) =
      (blanks (B - 1), (mid ++ some false :: R₀).head?.getD none, (mid ++ some false :: R₀).tail) := by
    simp [mid, List.append_assoc]
  rw [hys] at hs4
  have hrev : mid.reverse = arena (regs.set j (regs.getD j 0 + 1)) := by
    have hr_one : (List.replicate (u + 1) (some true)).reverse = List.replicate (u + 1) (some true) := by simp
    calc mid.reverse
        = arena pre ++ List.replicate (u + 1) (some true) ++ (shiftedSlots post ++ [none]) := by
          simp [mid, hr_one, List.append_assoc]
      _ = arena pre ++ (slot (u + 1) ++ arena post) := by
          rw [shiftedSlots_append_none]; simp [slot, List.append_assoc]
      _ = arena (regs.set j (regs.getD j 0 + 1)) := by rw [hsetInc, arena_append, arena_cons]
  have hmid_len : mid.length = regs.sum + S + 1 := by
    have h := congrArg List.length hrev
    rw [List.length_reverse, arena_length, List.length_set, hS] at h
    have hsum_set : (regs.set j (regs.getD j 0 + 1)).sum = regs.sum + 1 := by
      rw [hsetInc, List.sum_append, List.sum_cons]; exact sum_inc_eq hsum
    rw [h, hsum_set, Nat.add_right_comm]
  have hp_len : (arena pre).length = pre.sum + j := by rw [arena_length, htl]
  refine ⟨1 + ((arena pre).length + ((u + 2) + (tsh + (mid.length + 1)))), Nat.le_add_right 1 _, ?_, ?_⟩
  · rw [hp_len, hmid_len]; exact incSlot_bound hj hsum (hdlS ▸ htsh)
  · exact execComp (by simpa [entry, Nat.add_assoc] using hs1)
      (execComp (by simpa [htl, entry, Nat.add_assoc] using hs2)
        (execComp (by simpa [htl, entry, Nat.add_assoc] using hs3)
          (execComp (by simpa [htl, hdlS, entry, Nat.add_assoc] using hs4)
            (by rw [hrev] at hs5; simpa [htl, hdlS, entry, Nat.add_assoc] using hs5))))

def decPosTail (S j : Nat) : Block 1 :=
  (repSeq (S - j) skipSlot).seq ((Block.atom 2).seq ((Block.atom 2).seq
    ((repSeq (S - 1 - j) shiftSlotRight).seq ((Block.atom 3).seq returnSentinel))))

def decSlot (S j : Nat) : Block 2 :=
  (Block.atom 1).seq ((repSeq j skipSlot).seq
    ((Block.branch3 (0, 2) (0, 2) (1, 1)).seq2
      (returnSentinel.retarget (fun _ => 0))
      ((decPosTail S j).retarget (fun _ => 1))))

@[simp] theorem decPosTail_len (S j : Nat) :
    (decPosTail S j).len = (S - j) * 1 + (1 + (1 + ((S - 1 - j) * 4 + (1 + 1)))) := by simp [decPosTail]
@[simp] theorem decSlot_len (S j : Nat) :
    (decSlot S j).len = 1 + (j * 1 + (1 + 1 + (decPosTail S j).len)) := by simp [decSlot]

private theorem decZero_bound {S j ps u qs rs : Nat} (hj : j < S) (hsum : ps + u + qs = rs) :
    1 + (ps + j + (1 + (ps + j + 1))) ≤ 2 * rs + 5 * S + 6 := by omega
private theorem sub_add_one_of_lt {S j : Nat} (hj : j < S) : S - 1 - j + 1 = S - j := by omega
private theorem decPos_bound {S j k ps qs rs tshr : Nat} (hj : j < S) (hsum : ps + (k + 1) + qs = rs)
    (htshr : tshr ≤ qs + 4 * (S - 1 - j)) :
    1 + (ps + j + (1 + (k + qs + (S - j) + (1 + (1 + (tshr + (1 + (1 + k + (ps + j) + 1)))))))) ≤
      2 * rs + 5 * S + 6 := by omega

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
  have ha1 := h.sl
  have hr1 := h.seq_right
  have hsk := hr1.sl
  obtain ⟨hb, hc0, _⟩ := hr1.seq_right.s2
  have harena : arena regs ++ blanks B =
      arena pre ++ (none :: (arena post ++ blanks B)) := by
    conv_lhs => rw [hsplit, hu0]
    simp [arena_append, slot, List.append_assoc]
  have hs1 := Block.atom_exec ha1 (t := (arena regs ++ blanks B, some false, R₀))
    (t' := leftView (arena pre ++ (none :: (arena post ++ blanks B))) (some false :: R₀))
    (by rw [← harena]; simp [action, left, leftView])
  have hsk' : Installed (repSeq pre.length skipSlot) p (base + 1) _ := htl.symm ▸ hsk
  have hs2 := rep_skipSlot_exec pre hsk' (none :: (arena post ++ blanks B)) (some false :: R₀)
  rw [entry_repSeq_eq _ _ _ _ (by simp [htl, entry])] at hs2
  let ys := (arena pre).reverse ++ some false :: R₀
  have hys_ne : ys = ys.head?.getD none :: ys.tail := by
    cases hy : ys with | nil => simp [ys] at hy | cons _ _ => rfl
  have hs3 := Block.branch3_exec hb (t := leftView (none :: (arena post ++ blanks B)) ys)
    (t' := (none :: (arena post ++ blanks B), ys.head?.getD none, ys.tail))
    (by rw [hys_ne]; simp [action, leftView, right])
  have hmid : ∀ s ∈ (arena pre).reverse, s ≠ some false := fun s hs => arena_nonFalse (List.mem_reverse.mp hs)
  have hs4 := returnSentinel_exec hc0.retarget (none :: (arena post ++ blanks B)) (arena pre).reverse R₀ hmid
  have hp_len : (arena pre).length = pre.sum + j := by rw [arena_length, htl]
  refine ⟨1 + ((arena pre).length + (1 + ((arena pre).reverse.length + 1))), Nat.le_add_right 1 _, ?_, ?_⟩
  · rw [List.length_reverse, hp_len]; exact decZero_bound hj hsum
  · have hfin : ((arena pre).reverse).reverse ++ (none :: (arena post ++ blanks B)) =
        arena regs ++ blanks B := by simp [harena]
    exact execComp (by simpa [entry, Nat.add_assoc] using hs1)
      (execComp (by simpa [htl, entry, Nat.add_assoc] using hs2)
        (execComp (by simpa [htl, entry, Nat.add_assoc] using hs3)
          (by rw [hfin] at hs4; simpa [ys, htl, entry, Nat.add_assoc] using hs4)))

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
  have ha1 := h.sl
  have hr1 := h.seq_right
  have hsk := hr1.sl
  obtain ⟨hb, _, hc1⟩ := hr1.seq_right.s2
  have htail := hc1.retarget
  have hsk2 := htail.sl
  have ht1 := htail.seq_right
  have hr_a1 := ht1.sl
  have ht2 := ht1.seq_right
  have hr_a2 := ht2.sl
  have ht3 := ht2.seq_right
  have hshr := ht3.sl
  have ht4 := ht3.seq_right
  have hw_none := ht4.sl
  have hret := ht4.seq_right
  have harena : arena regs ++ blanks B =
      arena pre ++ (some true :: (arena (k :: post) ++ blanks B)) := by
    conv_lhs => rw [hsplit, hk]
    simp [arena_append, arena_cons, slot, List.replicate_succ, List.append_assoc]
  have hs1 := Block.atom_exec ha1 (t := (arena regs ++ blanks B, some false, R₀))
    (t' := leftView (arena pre ++ (some true :: (arena (k :: post) ++ blanks B))) (some false :: R₀))
    (by rw [← harena]; simp [action, left, leftView])
  have hsk' : Installed (repSeq pre.length skipSlot) p (base + 1) _ := htl.symm ▸ hsk
  have hs2 := rep_skipSlot_exec pre hsk' (some true :: (arena (k :: post) ++ blanks B)) (some false :: R₀)
  rw [entry_repSeq_eq _ _ _ _ (by simp [htl, entry])] at hs2
  have hs3 := Block.branch3_exec hb
    (t := leftView (some true :: (arena (k :: post) ++ blanks B)) ((arena pre).reverse ++ some false :: R₀))
    (t' := leftView (arena (k :: post) ++ blanks B) (some true :: ((arena pre).reverse ++ some false :: R₀)))
    (by simp [action, left_leftView_cons])
  have hkp_len : (k :: post).length = S - j := (List.length_cons).trans ((congrArg (· + 1) (hS ▸ hdl)).trans (sub_add_one_of_lt hj))
  have hsk2' : Installed (repSeq (k :: post).length skipSlot) p _ _ := hkp_len.symm ▸ hsk2
  have hs4 := rep_skipSlot_exec (k :: post) hsk2' (blanks B)
    (some true :: ((arena pre).reverse ++ some false :: R₀))
  rw [entry_repSeq_eq _ _ _ _ (by simp [hkp_len, entry]), leftView_blanks] at hs4
  let R_rem := List.replicate k (some true) ++ (some true :: ((arena pre).reverse ++ some false :: R₀))
  have hr_post : (arena (k :: post)).reverse ++ (some true :: ((arena pre).reverse ++ some false :: R₀)) =
      none :: (arena post.reverse ++ R_rem) := by
    have h1 : (arena (k :: post)).reverse = ((arena post).reverse ++ [none]) ++ List.replicate k (some true) := by
      simp [arena_cons, slot, List.append_assoc]
    rw [h1, arena_reverse_append_none]
    simp [R_rem, List.append_assoc]
  rw [hr_post] at hs4
  let ys_pr := arena post.reverse ++ R_rem
  have hys_ne : ys_pr = ys_pr.head?.getD none :: ys_pr.tail := by
    cases hy : ys_pr with | nil => simp [ys_pr, R_rem] at hy | cons _ _ => rfl
  have hs5 := Block.atom_exec hr_a1
    (t := (blanks (B - 1), none, none :: ys_pr))
    (t' := (none :: blanks (B - 1), none, ys_pr)) (by simp [action, right])
  have hs6 := Block.atom_exec hr_a2
    (t := (none :: blanks (B - 1), none, ys_pr))
    (t' := (none :: none :: blanks (B - 1), ys_pr.head?.getD none, ys_pr.tail))
    (by rw [hys_ne]; simp [action, right])
  have hpr_len : post.reverse.length = S - 1 - j := List.length_reverse.trans (hS ▸ hdl)
  have hshr' : Installed (repSeq post.reverse.length shiftSlotRight) p _ _ := hpr_len.symm ▸ hshr
  let R_after_k := List.replicate k (some true) ++ ((arena pre).reverse ++ some false :: R₀)
  have hR_rem : ys_pr = arena post.reverse ++ some true :: R_after_k := by
    simp only [ys_pr, R_rem, R_after_k]
    have hrep : List.replicate k (some true) ++ some true :: ((arena pre).reverse ++ some false :: R₀) =
        some true :: (List.replicate k (some true) ++ ((arena pre).reverse ++ some false :: R₀)) := by
      clear *-
      induction k with | zero => rfl | succ k ih => simp [List.replicate_succ, ih]
    rw [hrep]
  have hB2 : (none : Symbol) :: (none : Symbol) :: blanks (B - 1) = blanks (B - 1 + 2) := by
    simp [blanks, List.replicate_succ]
  obtain ⟨tshr, htshr, hs7⟩ := rep_shiftSlotRight_exec post.reverse hshr'
    (blanks (B - 1 + 2)) (some true) R_after_k
  rw [entry_repSeq_eq _ _ _ _ (by simp [hpr_len, entry]), ← hR_rem, List.reverse_reverse] at hs7
  have hs8 := Block.atom_exec hw_none
    (t := (arena post ++ blanks (B - 1 + 2), some true, R_after_k))
    (t' := (arena post ++ blanks (B - 1 + 2), none, R_after_k))
    (by simp [action, write])
  let mid : List Symbol := none :: (List.replicate k (some true) ++ (arena pre).reverse)
  have hmid : ∀ s ∈ mid, s ≠ some false := by
    intro s hs
    simp only [mid, List.mem_cons, List.mem_append, List.mem_replicate, List.mem_reverse] at hs
    rcases hs with rfl | ⟨_, rfl⟩ | h3
    · decide
    · decide
    · exact arena_nonFalse h3
  have hs9 := returnSentinel_exec hret (arena post ++ blanks (B - 1 + 2)) mid R₀ hmid
  have hmid_eq : ((arena post ++ blanks (B - 1 + 2), none, R_after_k) : TapeData) =
      (arena post ++ blanks (B - 1 + 2), (mid ++ some false :: R₀).head?.getD none,
        (mid ++ some false :: R₀).tail) := by simp [mid, R_after_k, List.append_assoc]
  rw [hB2] at hs6; rw [hmid_eq] at hs8
  have hfin : mid.reverse ++ (arena post ++ blanks (B - 1 + 2)) =
      arena (regs.set j (regs.getD j 0 - 1)) ++ blanks (B - 1 + 2) := by
    have hk_sub : regs[j] - 1 = k := hk ▸ Nat.add_sub_cancel k 1
    rw [hsetDec, hk_sub]
    have hrk : (List.replicate k (some true)).reverse = List.replicate k (some true) := by simp
    simp [mid, hrk, arena_append, arena_cons, slot, List.append_assoc]
  rw [hfin] at hs9
  have hp_len : (arena pre).length = pre.sum + j := by rw [arena_length, htl]
  have hkp_al : (arena (k :: post)).length = k + post.sum + (S - j) := by
    rw [arena_length, hkp_len]; simp
  have hm_len : mid.length = 1 + k + (pre.sum + j) := by
    rw [List.length_cons, List.length_append, List.length_replicate, List.length_reverse, hp_len, Nat.add_comm _ 1, Nat.add_assoc]
  have hpr_sum : post.reverse.sum = post.sum := List.sum_reverse post
  refine ⟨1 + ((arena pre).length + (1 + ((arena (k :: post)).length + (1 + (1 + (tshr + (1 + (mid.length + 1)))))))),
    B - 1 + 2, Nat.le_add_right 1 _, ?_, ?_⟩
  · rw [hp_len, hkp_al, hm_len]; exact decPos_bound hj (hk ▸ hsum) (hpr_sum ▸ hpr_len ▸ htshr)
  · exact execComp (by simpa [entry, Nat.add_assoc] using hs1)
      (execComp (by simpa [htl, entry, Nat.add_assoc] using hs2)
        (execComp (by simpa [htl, entry, Nat.add_assoc] using hs3)
          (execComp (by simpa [htl, hkp_len, entry, Nat.add_assoc] using hs4)
            (execComp (by simpa [htl, hkp_len, entry, Nat.add_assoc] using hs5)
              (execComp (by simpa [htl, hkp_len, entry, Nat.add_assoc] using hs6)
                (execComp (by simpa [htl, hkp_len, hpr_len, entry, Nat.add_assoc] using hs7)
                  (execComp (by simpa [htl, hkp_len, hpr_len, entry, Nat.add_assoc] using hs8)
                    (by simpa [htl, hkp_len, hpr_len, entry, Nat.add_assoc] using hs9))))))))

/-! ## Uniform-Stride Instruction Tables and `compileUnbounded` -/

def padBlock {k : Nat} (W : Nat) (B : Block k) (h : B.len ≤ W) : Block k where
  len := W
  rows base exits := B.rows base exits ++ List.replicate (W - B.len) (constRow base 6)
  rows_length _ _ := by rw [List.length_append, B.rows_length, List.length_replicate]; omega

theorem Installed.of_padBlock {k W : Nat} {B : Block k} {hle : B.len ≤ W} {p : BinaryMachine.Program}
    {base : Nat} {exits : Fin k → Nat} (h : Installed (padBlock W B hle) p base exits) :
    Installed B p base exits :=
  ⟨h.1, by have := h.2.1; simp [padBlock] at this; omega, fun j hj => by
    rw [h.2.2 j (by simp [padBlock]; omega)]; simp only [padBlock]
    exact List.getElem?_append_left (by rw [B.rows_length]; exact hj)⟩

def slotTable (W M : Nat) (mkSlot : Nat → Nat → BinaryMachine.Program) (base : Nat) :
    BinaryMachine.Program :=
  ((List.range M).map fun i => mkSlot i (base + i * W)).flatten

theorem slotTable_length (W M : Nat) (mkSlot : Nat → Nat → BinaryMachine.Program) (base : Nat)
    (hW : ∀ i < M, (mkSlot i (base + i * W)).length = W) :
    (slotTable W M mkSlot base).length = M * W := by
  induction M with
  | zero => simp [slotTable]
  | succ M ih =>
    rw [slotTable, List.range_succ, List.map_append, List.flatten_append, List.length_append]
    simp only [List.map_singleton, List.flatten_singleton]
    change (slotTable W M mkSlot base).length + (mkSlot M (base + M * W)).length = (M + 1) * W
    rw [ih (fun i hi => hW i (by omega)), hW M (by omega), Nat.succ_mul]

theorem slotTable_get (W M : Nat) (mkSlot : Nat → Nat → BinaryMachine.Program) (base : Nat)
    (hW : ∀ i < M, (mkSlot i (base + i * W)).length = W) {i j : Nat} (hi : i < M) (hj : j < W) :
    (slotTable W M mkSlot base)[i * W + j]? = (mkSlot i (base + i * W))[j]? := by
  induction M with
  | zero => omega
  | succ M ih =>
    rw [slotTable, List.range_succ, List.map_append, List.flatten_append]
    simp only [List.map_singleton, List.flatten_singleton]
    have hlen : (slotTable W M mkSlot base).length = M * W :=
      slotTable_length W M mkSlot base (fun k hk => hW k (by omega))
    change (slotTable W M mkSlot base ++ mkSlot M (base + M * W))[i * W + j]? = _
    by_cases hiM : i < M
    · have hlt : i * W + j < M * W := by
        calc i * W + j < i * W + W := Nat.add_lt_add_left hj _
          _ = (i + 1) * W := (Nat.succ_mul i W).symm
          _ ≤ M * W := Nat.mul_le_mul_right W hiM
      rw [List.getElem?_append_left (by omega)]
      exact ih (fun k hk => hW k (by omega)) hiM
    · have heq : i = M := by omega
      subst heq
      rw [List.getElem?_append_right (by omega)]
      simp [hlen]

def scanConvertX : Block 1 :=
  Block.loop ((Block.branch3 (0, 4) (1, 5) (1, 5)).seq2
    (Block.nop.retarget (fun _ => 0)) ((Block.atom 2).retarget (fun _ => 1)))

def initUnbounded (r : Nat) : Block 1 :=
  (repSeq (r + 1) (Block.atom 1)).seq ((repSeq (r + 1) (Block.atom 2)).seq scanConvertX)

@[simp] theorem scanConvertX_len : scanConvertX.len = 2 := rfl
@[simp] theorem initUnbounded_len (r : Nat) : (initUnbounded r).len = (r + 1) * 1 + ((r + 1) * 1 + 2) := by
  simp [initUnbounded]

theorem rep_atom1_blanks {p : BinaryMachine.Program} : ∀ (m : Nat) {base : Nat} {exits : Fin 1 → Nat}
    (_h : Installed (repSeq m (Block.atom 1)) p base exits) (R : List Symbol),
    Executes (step p) (entry (repSeq m (Block.atom 1)) base exits, [], none, R) m
      (exits 0, [], none, blanks m ++ R)
  | 0, _, _, _, R => by simpa [repSeq, blanks] using Executes.refl _
  | m + 1, base, exits, h, R => by
    have h1 := Block.atom_exec (h.sl) (t := ([], none, R))
      (t' := ([], none, none :: R)) (by simp [action, left])
    have h2 := rep_atom1_blanks m h.seq_right (none :: R)
    have hent : entry (repSeq (m + 1) (Block.atom 1)) base exits = base := by simp [repSeq, entry]
    have hrep : blanks m ++ none :: R = blanks (m + 1) ++ R := by simp [blanks, List.replicate_succ']
    rw [hent]; rw [hrep] at h2
    simpa [Nat.add_comm 1] using execComp h1 h2

theorem rep_atom2_blanks {p : BinaryMachine.Program} : ∀ (m : Nat) {base : Nat} {exits : Fin 1 → Nat}
    (_h : Installed (repSeq m (Block.atom 2)) p base exits) (L : List Symbol) (r0 : Symbol) (rt : List Symbol),
    let ys := blanks m ++ r0 :: rt
    Executes (step p) (entry (repSeq m (Block.atom 2)) base exits, L, ys.head?.getD none, ys.tail) m
      (exits 0, blanks m ++ L, r0, rt)
  | 0, _, _, _, L, r0, rt => by simpa [repSeq, blanks] using Executes.refl _
  | m + 1, base, exits, h, L, r0, rt => by
    let ym := blanks m ++ r0 :: rt
    have hne : ym = ym.head?.getD none :: ym.tail := by
      cases hy : ym with | nil => simp [ym] at hy | cons _ _ => rfl
    have h1 := Block.atom_exec (h.sl) (t := (L, none, ym))
      (t' := (none :: L, ym.head?.getD none, ym.tail)) (by rw [hne]; simp [action, right])
    have h2 := rep_atom2_blanks m h.seq_right (none :: L) r0 rt
    have hent : entry (repSeq (m + 1) (Block.atom 2)) base exits = base := by simp [repSeq, entry]
    have hrep : blanks m ++ none :: L = blanks (m + 1) ++ L := by simp [blanks, List.replicate_succ']
    rw [hent]; rw [hrep] at h2
    simpa [blanks, List.replicate_succ, ym, Nat.add_comm 1] using execComp h1 h2

theorem scanConvertX_exec {p : BinaryMachine.Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed scanConvertX p base exits) (xs : Word) :
    ∀ (L : List Symbol),
      Executes (step p) (base, L, (xs.map some).head?.getD none, (xs.map some).tail) (2 * xs.length + 1)
        (exits 0, List.replicate xs.length (some true) ++ L, some false, []) := by
  have hbody := h.loop (by decide)
  obtain ⟨hb, _, hc1⟩ := hbody.s2
  induction xs with
  | nil =>
    intro L
    have hs := Block.branch3_exec hb (t := (L, none, [])) (t' := (L, some false, [])) (by simp [action, write])
    simpa [entry] using hs
  | cons b xs ih =>
    intro L
    have hs1 := Block.branch3_exec hb (t := (L, some b, xs.map some))
      (t' := (L, some true, xs.map some)) (by cases b <;> simp [action, write])
    have hs2 := Block.atom_exec hc1.retarget (t := (L, some true, xs.map some))
      (t' := (some true :: L, (xs.map some).head?.getD none, (xs.map some).tail)) (by simp [action, right])
    have h12 : Executes (step p) (base, L, some b, xs.map some) 2
        (base, some true :: L, (xs.map some).head?.getD none, (xs.map some).tail) := by
      cases b <;> simpa [entry] using execComp hs1 hs2
    have h3 := ih (some true :: L)
    have hrep : List.replicate xs.length (some true) ++ some true :: L =
        List.replicate (xs.length + 1) (some true) ++ L := by simp [List.replicate_succ']
    rw [hrep] at h3
    simpa [List.length_cons, Nat.mul_succ, Nat.add_assoc, Nat.add_comm 2] using execComp h12 h3

theorem initUnbounded_exec {p : BinaryMachine.Program} {r base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (initUnbounded r) p base exits) (x : Word) :
    Executes (step p) (base, (initial x).2) (2 * r + 2 * x.length + 3)
      (exits 0, arena (x.length :: List.replicate r 0), some false, []) := by
  have hl := h.sl
  have hr1 := h.seq_right
  have hm := hr1.sl
  have hsc := hr1.seq_right
  let xh := (x.map some).head?.getD none
  let xt := (x.map some).tail
  have hfirst := Block.atom_exec (hl.sl) (t := ([], xh, xt))
    (t' := ([], none, xh :: xt)) (by simp [action, left])
  rw [entry_repSeq_eq _ _ _ _ (by simp [entry]; omega)] at hfirst
  have hrem := rep_atom1_blanks r hl.seq_right (xh :: xt)
  rw [entry_repSeq_eq _ _ _ _ (by simp [entry]; omega)] at hrem
  have hs2 := rep_atom2_blanks (r + 1) hm [] xh xt
  rw [entry_repSeq_eq _ _ _ _ (by simp [entry])] at hs2
  have hs1 : Executes (step p) (base, [], xh, xt) (r + 1)
      (base + (r + 1), [], none, blanks r ++ xh :: xt) := by
    have hrem' : Executes (step p) (base + 1, [], none, xh :: xt) r
        (base + (r + 1), [], none, blanks r ++ xh :: xt) := by
      simpa [entry, Nat.add_comm 1] using hrem
    simpa [Nat.add_comm 1] using execComp hfirst hrem'
  have hs1' : Executes (step p) (base, [], xh, xt) (r + 1)
      (base + (r + 1), [], (blanks (r + 1) ++ xh :: xt).head?.getD none, (blanks (r + 1) ++ xh :: xt).tail) := by
    simpa [blanks, List.replicate_succ] using hs1
  have hs3 := scanConvertX_exec hsc x (blanks (r + 1))
  have har : List.replicate x.length (some true) ++ blanks (r + 1) = arena (x.length :: List.replicate r 0) := by
    rw [arena_cons, arena_zeros r]; simp [slot, blanks, List.replicate_succ, List.append_assoc]
  rw [har] at hs3
  have hall := execComp hs1' (execComp (by simpa [entry, Nat.add_assoc] using hs2)
    (by simpa [xh, xt, Nat.add_assoc] using hs3))
  have ht : r + 1 + (r + 1 + (2 * x.length + 1)) = 2 * r + 2 * x.length + 3 := by omega
  rw [ht] at hall
  simpa [initial, xh, xt] using hall

def initUnboundedRegs : Nat → Nat → List Nat
  | 0, _ => []
  | r + 1, n => n :: List.replicate r 0

def unboundedStride (S : Nat) : Nat := 5 * S + 4

def rawUnboundedInstr (S r : Nat) (ins : RawRegInstr) : Block 2 :=
  if ins.1 = 0 ∨ r ≤ (ins.1 - 1) / 2 then (Block.atom 4).retarget (fun _ => 0)
  else if ins.1 % 2 = 1 then (incSlot S ((ins.1 - 1) / 2)).retarget (fun _ => 0)
  else decSlot S ((ins.1 - 1) / 2)

private theorem incSlot_len_le {S j : Nat} (hj : j < S) : (incSlot S j).len ≤ 5 * S + 4 := by simp only [incSlot_len]; omega
private theorem decSlot_len_le {S j : Nat} (hj : j < S) : (decSlot S j).len ≤ 5 * S + 4 := by simp only [decSlot_len, decPosTail_len]; omega

theorem rawUnboundedInstr_len_le (S r : Nat) (hSr : r < S) (ins : RawRegInstr) :
    (rawUnboundedInstr S r ins).len ≤ unboundedStride S := by
  unfold rawUnboundedInstr unboundedStride
  split_ifs with h0 h1
  · exact Nat.le_add_left 1 _
  · exact incSlot_len_le (Nat.lt_trans (Nat.lt_of_not_ge fun h => h0 (Or.inr h)) hSr)
  · exact decSlot_len_le (Nat.lt_trans (Nat.lt_of_not_ge fun h => h0 (Or.inr h)) hSr)

def paddedUnboundedInstr (S r : Nat) (hSr : r < S) (ins : RawRegInstr) : Block 2 :=
  padBlock (unboundedStride S) (rawUnboundedInstr S r ins) (rawUnboundedInstr_len_le S r hSr ins)

abbrev unboundedIBase (r base : Nat) : Nat := base + (initUnbounded r).len
abbrev unboundedWBase (r progLen base : Nat) : Nat :=
  unboundedIBase r base + progLen * unboundedStride (r + 1)
abbrev unboundedTgt (r progLen base q : Nat) : Nat :=
  if q < progLen then unboundedIBase r base + q * unboundedStride (r + 1)
  else unboundedWBase r progLen base
abbrev unboundedExits (r progLen base : Nat) (ins : RawRegInstr) : Fin 2 → Nat :=
  if ins.1 = 0 ∨ r ≤ (ins.1 - 1) / 2 then
    exits2 (unboundedWBase r progLen base) (unboundedWBase r progLen base)
  else exits2 (unboundedTgt r progLen base ins.2.1) (unboundedTgt r progLen base ins.2.2)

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
  · have : (pc + 1) * W ≤ M * W := Nat.mul_le_mul_right W hpc
    simp only [padBlock, Nat.succ_mul] at this ⊢; omega
  · simp only [padBlock] at hj
    have hlt_st : pc * W + j < M * W := by
      calc pc * W + j < pc * W + W := Nat.add_lt_add_left hj _
        _ = (pc + 1) * W := (Nat.succ_mul pc W).symm
        _ ≤ M * W := Nat.mul_le_mul_right W hpc
    have hr := hget (preLen + (pc * W + j)) (by omega)
    rw [show base + (preLen + (pc * W + j)) = base + preLen + pc * W + j by omega] at hr
    rw [hr, List.getElem?_append_left (by rw [List.length_append, hpre, hst]; omega),
      List.getElem?_append_right (by rw [hpre]; omega), hpre, Nat.add_sub_cancel_left,
      slotTable_get W M mkSlot (base + preLen) hmkW hpc hj, hslot]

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
  have hst_len := slotTable_length (unboundedStride (r + 1)) prog.length mkSlot (unboundedIBase r base) hmkW
  obtain ⟨hex, hble, hget⟩ := h
  simp only [compileUnbounded] at hble
  have hwipe_lt : unboundedWBase r prog.length base < p.length := by
    have : 0 < (wipeArena (r + 1)).len := by simp
    dsimp only [unboundedWBase, unboundedIBase]; omega
  have htgt_lt : ∀ q, unboundedTgt r prog.length base q < p.length := fun q => by
    dsimp only [unboundedTgt]; split_ifs with hq
    · have : q * unboundedStride (r + 1) < prog.length * unboundedStride (r + 1) :=
        Nat.mul_lt_mul_of_pos_right hq (by unfold unboundedStride; omega)
      dsimp only [unboundedWBase, unboundedIBase] at hwipe_lt ⊢; omega
    · exact hwipe_lt
  refine ⟨⟨fun _ => htgt_lt 0, by omega, fun j hj => ?_⟩,
    ⟨hex, by dsimp only [unboundedWBase, unboundedIBase]; omega, fun j hj => ?_⟩, fun pc hpc => ?_⟩
  · rw [hget j (by simp only [compileUnbounded]; omega)]
    simp only [compileUnbounded, List.append_assoc]
    exact List.getElem?_append_left (by rw [(initUnbounded r).rows_length]; exact hj)
  · have hr := hget ((initUnbounded r).len + prog.length * unboundedStride (r + 1) + j)
      (by simp only [compileUnbounded]; omega)
    rw [show base + ((initUnbounded r).len + prog.length * unboundedStride (r + 1) + j) =
      unboundedWBase r prog.length base + j by dsimp only [unboundedWBase, unboundedIBase]; omega] at hr
    rw [hr]; simp only [compileUnbounded]
    change (_ ++ _ ++ (wipeArena (r + 1)).rows (unboundedWBase r prog.length base) exits)[
      (initUnbounded r).len + prog.length * unboundedStride (r + 1) + j]? = _
    rw [List.getElem?_append_right (by rw [List.length_append, (initUnbounded r).rows_length, hst_len]; omega)]
    rw [List.length_append, (initUnbounded r).rows_length, hst_len]
    rw [Nat.add_sub_cancel_left]
  · exact slotTable_slot_installed (post := (wipeArena (r + 1)).rows (unboundedWBase r prog.length base) exits)
      (fun j hj => hget j (by simpa [compileUnbounded, (wipeArena (r + 1)).rows_length] using hj))
      ((initUnbounded r).rows_length _ _) hmkW rfl hpc
      (fun i => by dsimp only [unboundedExits]; split_ifs <;> rcases i with ⟨_ | _, _⟩ <;> simp only [exits2] <;> first | exact hwipe_lt | exact htgt_lt _)
      (by dsimp only [unboundedWBase, unboundedIBase] at hwipe_lt; omega)

private theorem list_getD_append_zero : ∀ (regs : List Nat) {j : Nat} (_hj : j < regs.length),
    (regs ++ [0]).getD j 0 = regs.getD j 0 ∧
    ∀ v, (regs ++ [0]).set j v = regs.set j v ++ [0]
  | [], _, hj => by simp at hj
  | _ :: _, 0, _ => by simp
  | r0 :: rs, j + 1, hj => by
    obtain ⟨h1, h2⟩ := list_getD_append_zero rs (Nat.lt_of_succ_lt_succ hj)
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

private theorem pc_lt_of_regStepCfg_some {r : Nat} {prog : RawRegProg} {c c' : RegConfig}
    (hs : regStepCfg r prog c = some c') : c.1 < prog.length := by
  unfold regStepCfg regStep at hs
  by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hs; simp at hs

private theorem not_halt_of_lt {op r : Nat} (h0 : op ≠ 0) (hj : (op - 1) / 2 < r) :
    ¬ (op = 0 ∨ r ≤ (op - 1) / 2) := fun h => h.elim h0 (Nat.not_le_of_lt hj)

private theorem unb_step_bound {t' t1 ts s M r' : Nat} (hs : s ≤ M)
    (ht1 : t1 ≤ 2 * s + 5 * (r' + 2) + 6)
    (hts : ts ≤ t' * (2 * M + 5 * (r' + 2) + 6) + (3 * M + 2 * (r' + 2) + 5)) :
    t1 + ts ≤ (t' + 1) * (2 * M + 5 * (r' + 2) + 6) + (3 * M + 2 * (r' + 2) + 5) := by
  rw [Nat.succ_mul]; omega

private theorem unb_final_bound {T M n r' ts : Nat}
    (hts : ts ≤ T * (2 * M + 5 * (r' + 2) + 6) + (3 * M + 2 * (r' + 2) + 5)) :
    (2 * (r' + 1) + 2 * n + 3) + ts ≤ 16 * (T + 1) * (M + n + (r' + 1) + 4) := by
  have h1 : T * (2 * M + 5 * (r' + 2) + 6) ≤ T * (16 * (M + n + (r' + 1) + 4)) := Nat.mul_le_mul_left T (by omega)
  have h2 : (2 * (r' + 1) + 2 * n + 3) + (3 * M + 2 * (r' + 2) + 5) ≤ 1 * (16 * (M + n + (r' + 1) + 4)) := by omega
  have h3 : (T + 1) * (16 * (M + n + (r' + 1) + 4)) = 16 * (T + 1) * (M + n + (r' + 1) + 4) := by
    rw [← Nat.mul_assoc, Nat.mul_comm (T + 1) 16]
  rw [← h3, Nat.add_mul]; omega

private theorem unb_base_bound {tw s M r' : Nat} (hs : s ≤ M) (htw : tw ≤ 3 * s + 2 * (r' + 2) + 4) :
    1 + tw ≤ 0 * (2 * M + 5 * (r' + 2) + 6) + (3 * M + 2 * (r' + 2) + 5) := by omega

theorem compileUnbounded_exec {r : Nat} {prog : RawRegProg} {p : BinaryMachine.Program}
    {base : Nat} {exits : Fin 1 → Nat} (h : Installed (compileUnbounded r prog) p base exits)
    (x : Word) {T_reg maxRegSum : Nat}
    (hhalt : HaltsIn (regStepCfg r prog) (0, initUnboundedRegs r x.length) T_reg)
    (hmax : ∀ u ≤ T_reg, (regRun r prog u (0, initUnboundedRegs r x.length)).1.2.sum ≤ maxRegSum) :
    ∃ T_phys nl, T_reg ≤ T_phys ∧
      T_phys ≤ 16 * (T_reg + 1) * (maxRegSum + x.length + r + 4) ∧
      Executes (step p) (entry (compileUnbounded r prog) base exits, (initial x).2) T_phys
        (exits 0, blanks nl, none, []) := by
  have hent : entry (compileUnbounded r prog) base exits = base :=
    entry_of_pos (by simp [compileUnbounded]) base exits
  rw [hent]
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
        simpa [action, write] using Block.atom_exec hi0.retarget
          (t := (arena [x.length], some false, [])) (t' := (arena [x.length], some false, [])) rfl
      · exact Executes.refl _
    obtain ⟨tw, nl, _, htw, hs_wipe⟩ := wipeArena_exec hwipe [x.length] rfl 0 []
    simp only [blanks, List.replicate_zero, List.append_nil] at hs_wipe
    simp only [exits1_app] at hs_init
    refine ⟨(2 * 0 + 2 * x.length + 3) + ((if 0 < prog.length then 1 else 0) + tw), nl, by omega, ?_,
      execComp hs_init (execComp h0_to_wipe hs_wipe)⟩
    have : [x.length].sum = x.length := by simp
    split_ifs <;> omega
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
        have hc_sum : c.2.sum ≤ maxRegSum := by simpa [regRun, ClockedSearch.run] using hbnd 0 (Nat.zero_le _)
        have hpad_len : (c.2 ++ [0]).length = r' + 2 := by simp [hc_len]
        have hpad_sum : (c.2 ++ [0]).sum = c.2.sum := by simp
        obtain ⟨tw, nl, _, htw, hs_wipe⟩ := wipeArena_exec hwipe (c.2 ++ [0]) hpad_len B []
        by_cases hpc : c.1 < prog.length
        · have hi := hinstr c.1 hpc
          have hget_pc : prog.getD c.1 mkHalt = prog[c.1] := by simp [List.getD_eq_getElem?_getD, hpc]
          have hhalt_cond := regStepCfg_none_halt_cond hcf hpc
          rw [hget_pc] at hi
          simp only [unboundedExits, hhalt_cond, ↓reduceIte, rawUnboundedInstr] at hi
          have hs0 := Block.atom_exec hi.retarget (t := (arena (c.2 ++ [0]) ++ blanks B, some false, []))
            (t' := (arena (c.2 ++ [0]) ++ blanks B, some false, [])) (by simp [action, write])
          have h_tgt : unboundedTgt (r' + 1) prog.length base c.1 =
              unboundedIBase (r' + 1) base + c.1 * unboundedStride (r' + 2) := by simp [unboundedTgt, hpc]
          rw [← h_tgt] at hs0
          exact ⟨1 + tw, nl, Nat.zero_le _, unb_base_bound hc_sum (hpad_sum ▸ htw), execComp hs0 hs_wipe⟩
        · have h_tgt : unboundedTgt (r' + 1) prog.length base c.1 = unboundedWBase (r' + 1) prog.length base := by
            simp [unboundedTgt, hpc]
          rw [← h_tgt] at hs_wipe
          exact ⟨tw, nl, Nat.zero_le _, Nat.le_trans (Nat.le_add_left tw 1) (unb_base_bound hc_sum (hpad_sum ▸ htw)), hs_wipe⟩
      | @next c c' cf' t' hs he' ih =>
        intro hcf hc_len hbnd B
        have hc_sum : c.2.sum ≤ maxRegSum := by simpa [regRun, ClockedSearch.run] using hbnd 0 (Nat.zero_le _)
        have hc'_len : c'.2.length = r' + 1 := (regStep_length hs).trans hc_len
        have hbnd' : ∀ u ≤ t', (regRun (r' + 1) prog u c').1.2.sum ≤ maxRegSum := fun u hu => by
          have := hbnd (u + 1) (Nat.add_le_add_right hu 1)
          simpa [regRun, ClockedSearch.run, hs] using this
        have hpc := pc_lt_of_regStepCfg_some hs
        have h_tgt : unboundedTgt (r' + 1) prog.length base c.1 =
            unboundedIBase (r' + 1) base + c.1 * unboundedStride (r' + 2) := by simp [unboundedTgt, hpc]
        have hi := hinstr c.1 hpc
        have hget_pc : prog.getD c.1 mkHalt = prog[c.1] := by simp [List.getD_eq_getElem?_getD, hpc]
        rw [hget_pc] at hi
        unfold regStepCfg regStep at hs
        rw [List.getElem?_eq_getElem hpc] at hs
        rcases hins : prog[c.1] with ⟨op, na, nb⟩
        rw [hins] at hs hi; dsimp only at hs
        by_cases hop0 : op = 0; · simp [hop0] at hs
        by_cases hjr : (op - 1) / 2 < r' + 1
        · have hcond := not_halt_of_lt hop0 hjr
          simp only [hop0, ↓reduceIte, hjr] at hs
          simp only [unboundedExits, hcond, ↓reduceIte, rawUnboundedInstr] at hi
          have hjS : (op - 1) / 2 < r' + 2 := Nat.lt_succ_of_lt hjr
          have hpad_len : (c.2 ++ [0]).length = r' + 2 := by simp [hc_len]
          have hpad_sum : (c.2 ++ [0]).sum = c.2.sum := by simp
          obtain ⟨hgd, hset⟩ := list_getD_append_zero c.2 (hc_len ▸ hjr)
          have hstep : ∃ t1 B1, 1 ≤ t1 ∧ t1 ≤ 2 * c.2.sum + 5 * (r' + 2) + 6 ∧
              Executes (step p) (unboundedIBase (r' + 1) base + c.1 * unboundedStride (r' + 2),
                arena (c.2 ++ [0]) ++ blanks B, some false, []) t1
                (unboundedTgt (r' + 1) prog.length base c'.1, arena (c'.2 ++ [0]) ++ blanks B1, some false, []) := by
            by_cases hmod : op % 2 = 1
            · simp only [hmod, ↓reduceIte, Option.some.injEq] at hs; subst hs
              simp only [hmod, ↓reduceIte] at hi
              obtain ⟨t1, ht1_lo, ht1_hi, hs1⟩ := incSlot_exec hi.retarget (c.2 ++ [0]) hpad_len hjS B []
              rw [hgd, hset] at hs1; exact ⟨t1, B - 1, ht1_lo, Nat.le_succ_of_le (hpad_sum ▸ ht1_hi), hs1⟩
            · simp only [hmod, ↓reduceIte] at hs hi
              by_cases hz : c.2.getD ((op - 1) / 2) 0 = 0
              · simp only [hz, ↓reduceIte, Option.some.injEq] at hs; subst hs
                obtain ⟨t1, ht1_lo, ht1_hi, hs1⟩ := decSlot_exec_zero hi (c.2 ++ [0]) hpad_len hjS (hgd.trans hz) B []
                exact ⟨t1, B, ht1_lo, hpad_sum ▸ ht1_hi, hs1⟩
              · simp only [hz, ↓reduceIte, Option.some.injEq] at hs; subst hs
                obtain ⟨t1, B', ht1_lo, ht1_hi, hs1⟩ := decSlot_exec_pos hi (c.2 ++ [0]) hpad_len hjS
                  (hgd.symm ▸ Nat.pos_of_ne_zero hz) B []
                rw [hgd, hset] at hs1; exact ⟨t1, B', ht1_lo, hpad_sum ▸ ht1_hi, hs1⟩
          obtain ⟨t1, B1, ht1_lo, ht1_hi, hs1⟩ := hstep
          obtain ⟨ts, nl, hts_lo, hts_hi, hs_rest⟩ := ih hcf hc'_len hbnd' B1
          exact ⟨t1 + ts, nl, Nat.add_comm ts t1 ▸ Nat.add_le_add hts_lo ht1_lo,
            unb_step_bound hc_sum ht1_hi hts_hi, h_tgt ▸ execComp hs1 hs_rest⟩
        · simp [hop0, hjr] at hs
    obtain ⟨ts, nl, hts_lo, hts_hi, hs_sim⟩ := hsim hex hcf_none (by simp [initUnboundedRegs]) hmax 0
    simp only [blanks, List.replicate_zero, List.append_nil] at hs_sim
    exact ⟨(2 * (r' + 1) + 2 * x.length + 3) + ts, nl, Nat.le_trans hts_lo (Nat.le_add_left ts _),
      unb_final_bound hts_hi, execComp hs_init hs_sim⟩

def compileUnboundedProg (r : Nat) (prog : RawRegProg) (b : Bool) : BinaryMachine.Program :=
  ((compileUnbounded r prog).seq (Block.haltBool b)).toProgram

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
  have h1 := hinst.seq_left (Or.inr (by simp))
  have h2 := hinst.seq_right
  obtain ⟨Tp, nl, hlo, hhi, hex1⟩ := compileUnbounded_exec h1 x hhalt hmax
  have hent1 : entry (compileUnbounded r prog) 0 (exits1 (entry (Block.haltBool b) (0 + (compileUnbounded r prog).len) Fin.elim0)) = 0 :=
    entry_of_pos (by simp [compileUnbounded]) _ _
  have hent2 : entry (Block.haltBool b) (0 + (compileUnbounded r prog).len) Fin.elim0 = (compileUnbounded r prog).len := by
    simp [entry]
  rw [hent1, exits1_app, hent2] at hex1
  simp only [Nat.zero_add] at h2
  obtain ⟨hex2, hobs⟩ := Block.haltBool_exec b h2 (blanks nl, none, [])
  have hfull : Executes (step (compileUnboundedProg r prog b)) (initial x) (Tp + 1)
      ((compileUnbounded r prog).len + 1, write (some b) (blanks nl, none, [])) :=
    execComp (by simpa [initial] using hex1) hex2
  have hhalts : HaltsIn (step (compileUnboundedProg r prog b)) (initial x) (Tp + 1) :=
    ⟨_, hfull, haltOutput_halts _ _ hobs⟩
  refine ⟨Tp + 1, by omega, by omega,
    fun fuel hf => evaluate_of_executes_halt hf hfull hobs,
    fun fuel hf => timeout _ _ _ fun u hu hh => by
      have := haltsIn_unique _ _ hh hhalts; omega⟩

/-! ## Input-Preserving Fuel Initializer and `compileFuelBounded` -/

def setupBubble : Block 1 := (Block.atom 1).seq ((Block.atom 1).seq (Block.atom 2))
def skipBitsLeft : Block 1 := Block.loop (Block.branch3 (0, 1) (1, 1) (1, 1))
def growOnesLeft : Block 1 := Block.loop (Block.branch3 (0, 5) (0, 5) (1, 1))
def skipOnesRight : Block 1 := Block.loop (Block.branch3 (0, 2) (0, 2) (1, 2))
def skipBitsRight : Block 1 := Block.loop (Block.branch3 (0, 3) (1, 2) (1, 2))
def skipOnesStay : Block 1 := Block.loop (Block.branch3 (0, 3) (0, 3) (1, 1))

def incBubbleCounter : Block 1 :=
  skipBitsLeft.seq (growOnesLeft.seq (skipOnesRight.seq skipBitsRight))

def bubbleShiftBit : Block 1 :=
  (Block.branch3 (0, 3) (0, 3) (1, 3)).seq2
    ((Block.atom 1).seq (Block.atom 4)) ((Block.atom 1).seq (Block.atom 5))

def bubbleLoop : Block 1 :=
  Block.loop ((Block.atom 2).seq ((Block.branch3 (0, 3) (1, 4) (1, 5)).seq2
    (Block.nop.retarget (fun _ => 0)) ((bubbleShiftBit.seq incBubbleCounter).retarget (fun _ => 1))))

def restoreShiftBit : Block 1 :=
  (Block.branch3 (0, 3) (0, 3) (1, 3)).seq2
    ((Block.atom 2).seq ((Block.atom 4).seq (Block.atom 1)))
    ((Block.atom 2).seq ((Block.atom 5).seq (Block.atom 1)))

def restoreLoop : Block 1 :=
  Block.loop ((Block.atom 1).seq ((Block.branch3 (0, 3) (1, 4) (1, 5)).seq2
    (Block.nop.retarget (fun _ => 0)) (restoreShiftBit.retarget (fun _ => 1))))

def padFuelArena (r : Nat) : Block 1 :=
  (Block.atom 1).seq (skipOnesStay.seq ((repSeq r (Block.atom 1)).seq
    ((repSeq (r + 1) (Block.atom 2)).seq (skipOnesRight.seq (Block.atom 4)))))

def initPreserveX (r : Nat) : Block 1 :=
  setupBubble.seq (bubbleLoop.seq ((Block.atom 1).seq (restoreLoop.seq (padFuelArena r))))

@[simp] theorem setupBubble_len : setupBubble.len = 3 := rfl
@[simp] theorem skipBitsLeft_len : skipBitsLeft.len = 1 := rfl
@[simp] theorem growOnesLeft_len : growOnesLeft.len = 1 := rfl
@[simp] theorem skipOnesRight_len : skipOnesRight.len = 1 := rfl
@[simp] theorem skipBitsRight_len : skipBitsRight.len = 1 := rfl
@[simp] theorem skipOnesStay_len : skipOnesStay.len = 1 := rfl
@[simp] theorem incBubbleCounter_len : incBubbleCounter.len = 4 := rfl
@[simp] theorem bubbleShiftBit_len : bubbleShiftBit.len = 5 := rfl
@[simp] theorem bubbleLoop_len : bubbleLoop.len = 11 := rfl
@[simp] theorem restoreShiftBit_len : restoreShiftBit.len = 7 := rfl
@[simp] theorem restoreLoop_len : restoreLoop.len = 9 := rfl
@[simp] theorem padFuelArena_len (r : Nat) : (padFuelArena r).len = 1 + (1 + (r * 1 + ((r + 1) * 1 + (1 + 1)))) := by
  simp [padFuelArena]
@[simp] theorem initPreserveX_len (r : Nat) : (initPreserveX r).len = 3 + (11 + (1 + (9 + (padFuelArena r).len))) := by
  simp [initPreserveX]

theorem skipBitsLeft_exec {p : BinaryMachine.Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed skipBitsLeft p base exits) (pref : Word) (rest R : List Symbol) :
    Executes (step p) (base, leftView ((pref.map some).reverse ++ none :: rest) R) (pref.length + 1)
      (exits 0, leftView rest (none :: (pref.map some) ++ R)) := by
  have hb := h.loop (by decide)
  induction pref using List.reverseRecOn generalizing R with
  | nil =>
    have hs := Block.branch3_exec hb (t := leftView (none :: rest) R)
      (t' := left (leftView (none :: rest) R)) (by simp [action])
    rw [left_leftView_cons] at hs; simpa using hs
  | append_singleton ps b ih =>
    have hs1 := Block.branch3_exec hb (t := leftView (some b :: ((ps.map some).reverse ++ none :: rest)) R)
      (t' := leftView ((ps.map some).reverse ++ none :: rest) (some b :: R))
      (by cases b <;> simp [action, left_leftView_cons])
    have hs1' : Executes (step p) (base, leftView (some b :: ((ps.map some).reverse ++ none :: rest)) R) 1
        (base, leftView ((ps.map some).reverse ++ none :: rest) (some b :: R)) := by
      cases b <;> simpa using hs1
    have hs2 := ih (some b :: R)
    simpa [List.map_append, List.reverse_append, List.append_assoc, Nat.add_comm 1, Nat.add_assoc] using
      execComp hs1' hs2

theorem growOnesLeft_exec {p : BinaryMachine.Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed growOnesLeft p base exits) (k : Nat) (R : List Symbol) :
    Executes (step p) (base, leftView (List.replicate k (some true)) R) (k + 1)
      (exits 0, [], some true, List.replicate k (some true) ++ R) := by
  have hb := h.loop (by decide)
  induction k generalizing R with
  | zero =>
    simpa [leftView, action, write] using Block.branch3_exec hb (t := ([], none, R)) (t' := ([], some true, R)) rfl
  | succ k ih =>
    have hs1 := Block.branch3_exec hb (t := leftView (some true :: List.replicate k (some true)) R)
      (t' := leftView (List.replicate k (some true)) (some true :: R))
      (by simp [action, left_leftView_cons])
    have hs2 := ih (some true :: R)
    have hrep : List.replicate k (some true) ++ some true :: R = List.replicate (k + 1) (some true) ++ R := by
      simp [List.replicate_succ']
    rw [hrep] at hs2
    simpa [List.replicate_succ, Nat.add_comm 1] using execComp hs1 hs2

theorem skipOnesRight_exec {p : BinaryMachine.Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed skipOnesRight p base exits) (k : Nat) (L : List Symbol) (r0 : Symbol) (rt : List Symbol) :
    let ys := List.replicate k (some true) ++ none :: r0 :: rt
    Executes (step p) (base, L, ys.head?.getD none, ys.tail) (k + 1)
      (exits 0, none :: (List.replicate k (some true) ++ L), r0, rt) := by
  have hb := h.loop (by decide)
  induction k generalizing L with
  | zero =>
    simpa [action, right] using Block.branch3_exec hb (t := (L, none, r0 :: rt)) (t' := (none :: L, r0, rt)) rfl
  | succ k ih =>
    let yk := List.replicate k (some true) ++ none :: r0 :: rt
    have hs1 := Block.branch3_exec hb (t := (L, some true, yk))
      (t' := (some true :: L, yk.head?.getD none, yk.tail)) (by simp [action, right])
    have hs2 := ih (some true :: L)
    have hrep : List.replicate k (some true) ++ some true :: L = List.replicate (k + 1) (some true) ++ L := by
      simp [List.replicate_succ']
    rw [hrep] at hs2
    simpa [List.replicate_succ, yk, Nat.add_comm 1] using execComp hs1 hs2

theorem skipBitsRight_exec {p : BinaryMachine.Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed skipBitsRight p base exits) (w : Word) (L R : List Symbol) :
    let ys := (w.map some) ++ none :: R
    Executes (step p) (base, L, ys.head?.getD none, ys.tail) (w.length + 1)
      (exits 0, (w.map some).reverse ++ L, none, R) := by
  have hb := h.loop (by decide)
  induction w generalizing L with
  | nil =>
    simpa [action, write] using Block.branch3_exec hb (t := (L, none, R)) (t' := (L, none, R)) rfl
  | cons b ws ih =>
    let yw := (ws.map some) ++ none :: R
    have hs1 := Block.branch3_exec hb (t := (L, some b, yw))
      (t' := (some b :: L, yw.head?.getD none, yw.tail)) (by cases b <;> simp [action, right])
    have hs1' : Executes (step p) (base, L, some b, yw) 1 (base, some b :: L, yw.head?.getD none, yw.tail) := by
      cases b <;> simpa using hs1
    have hs2 := ih (some b :: L)
    simpa [List.length_cons, List.reverse_cons, List.append_assoc, yw, Nat.add_comm 1] using execComp hs1' hs2

theorem skipOnesStay_exec {p : BinaryMachine.Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed skipOnesStay p base exits) (k : Nat) (R : List Symbol) :
    Executes (step p) (base, leftView (List.replicate k (some true)) R) (k + 1)
      (exits 0, [], none, List.replicate k (some true) ++ R) := by
  have hb := h.loop (by decide)
  induction k generalizing R with
  | zero =>
    simpa [leftView, action, write] using Block.branch3_exec hb (t := ([], none, R)) (t' := ([], none, R)) rfl
  | succ k ih =>
    have hs1 := Block.branch3_exec hb (t := leftView (some true :: List.replicate k (some true)) R)
      (t' := leftView (List.replicate k (some true)) (some true :: R))
      (by simp [action, left_leftView_cons])
    have hs2 := ih (some true :: R)
    have hrep : List.replicate k (some true) ++ some true :: R = List.replicate (k + 1) (some true) ++ R := by
      simp [List.replicate_succ']
    rw [hrep] at hs2
    simpa [List.replicate_succ, Nat.add_comm 1] using execComp hs1 hs2

private theorem bubbleLoop_bound {np ns tr : Nat} (htr : tr ≤ ns * (4 * (np + 1 + ns) + 12) + 2) :
    (1 + (1 + (3 + ((np + 1 + 1) + ((np + 1) + ((np + 2) + (np + 1 + 1))))))) + tr ≤
      (ns + 1) * (4 * (np + (ns + 1)) + 12) + 2 := by
  rw [Nat.succ_mul]; have h : np + 1 + ns = np + (ns + 1) := by omega
  rw [h] at htr; omega

theorem bubbleLoop_exec {p : BinaryMachine.Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed bubbleLoop p base exits) (nr : Nat) :
    ∀ (suff pref : Word),
      ∃ t, t ≤ suff.length * (4 * (pref.length + suff.length) + 12) + 2 ∧
        Executes (step p) (base, (pref.map some).reverse ++ none :: List.replicate pref.length (some true),
          none, (suff.map some) ++ blanks nr) t
          (exits 0, none :: (((pref ++ suff).map some).reverse ++ none ::
            List.replicate (pref.length + suff.length) (some true)), none, blanks (nr - 1)) := by
  have hbody := h.loop (by decide)
  have ha2 := hbody.sl
  obtain ⟨hb0, _, hc1⟩ := hbody.seq_right.s2
  have hstep := hc1.retarget
  have hsh := hstep.sl
  have hinc := hstep.seq_right
  obtain ⟨hbs, hc_f, hc_t⟩ := hsh.s2
  have hsbl := hinc.sl
  have hi1 := hinc.seq_right
  have hgol := hi1.sl
  have hi2 := hi1.seq_right
  have hsor := hi2.sl
  have hsbr := hi2.seq_right
  intro suff
  induction suff with
  | nil =>
    intro pref
    let Lp := (pref.map some).reverse ++ none :: List.replicate pref.length (some true)
    have hbnr : right (Lp, none, blanks nr) = (none :: Lp, none, blanks (nr - 1)) := by
      cases nr <;> simp [right, blanks, List.replicate_succ]
    have hs1 := Block.atom_exec ha2 (t := (Lp, none, blanks nr))
      (t' := (none :: Lp, none, blanks (nr - 1))) (by simp [action, hbnr])
    have hs2 := Block.branch3_exec hb0 (t := (none :: Lp, none, blanks (nr - 1)))
      (t' := (none :: Lp, none, blanks (nr - 1))) (by simp [action, write])
    exact ⟨2, by simp, by simpa [Lp, entry, Nat.add_assoc] using execComp hs1 hs2⟩
  | cons b suff' ih =>
    intro pref
    let Lp := (pref.map some).reverse ++ none :: List.replicate pref.length (some true)
    let Rs := (suff'.map some) ++ blanks nr
    have hs1 := Block.atom_exec ha2 (t := (Lp, none, some b :: Rs))
      (t' := (none :: Lp, some b, Rs)) (by simp [action, right])
    have hs2 : Executes (step p) (base + 1, none :: Lp, some b, Rs) 1 (base + 2, none :: Lp, some b, Rs) := by
      have hs := Block.branch3_exec hb0 (t := (none :: Lp, some b, Rs))
        (t' := (none :: Lp, some b, Rs)) (by cases b <;> simp [action, write])
      cases b <;> simpa [entry, Nat.add_assoc] using hs
    have hs3 : Executes (step p) (base + 2, none :: Lp, some b, Rs) 3 (base + 7, Lp, some b, none :: Rs) := by
      have h1 := Block.branch3_exec hbs (t := (none :: Lp, some b, Rs)) (t' := (none :: Lp, none, Rs)) (by cases b <;> simp [action, write])
      cases b with
      | false =>
        exact execComp (by simpa [entry, Nat.add_assoc] using h1) (execComp
          (by simpa [entry, Nat.add_assoc] using Block.atom_exec hc_f.sl (t := (none :: Lp, none, Rs)) (t' := (Lp, none, none :: Rs)) (by simp [action, left]))
          (by simpa [entry, Nat.add_assoc] using Block.atom_exec hc_f.seq_right (t := (Lp, none, none :: Rs)) (t' := (Lp, some false, none :: Rs)) (by simp [action, write])))
      | true =>
        exact execComp (by simpa [entry, Nat.add_assoc] using h1) (execComp
          (by simpa [entry, Nat.add_assoc] using Block.atom_exec hc_t.sl (t := (none :: Lp, none, Rs)) (t' := (Lp, none, none :: Rs)) (by simp [action, left]))
          (by simpa [entry, Nat.add_assoc] using Block.atom_exec hc_t.seq_right (t := (Lp, none, none :: Rs)) (t' := (Lp, some true, none :: Rs)) (by simp [action, write])))
    let p1 := pref ++ [b]
    have hlv : ((Lp, some b, none :: Rs) : TapeData) =
        leftView ((p1.map some).reverse ++ none :: List.replicate pref.length (some true)) (none :: Rs) := by
      simp [p1, Lp, leftView]
    have hs4 := skipBitsLeft_exec hsbl p1 (List.replicate pref.length (some true)) (none :: Rs)
    have hnil : List.replicate pref.length (some true) ++ [] = List.replicate pref.length (some true) := by simp
    have hs5 := growOnesLeft_exec hgol pref.length (none :: (p1.map some) ++ none :: Rs)
    let w1 := (p1.map some) ++ none :: Rs
    have hw1 : w1 = w1.head?.getD none :: w1.tail := by cases pref <;> rfl
    have hs6 := skipOnesRight_exec hsor (pref.length + 1) [] (w1.head?.getD none) w1.tail
    have hys6 : (([] : List Symbol), some true, List.replicate pref.length (some true) ++ (none :: (p1.map some) ++ none :: Rs)) =
        ([], (List.replicate (pref.length + 1) (some true) ++ none :: w1.head?.getD none :: w1.tail).head?.getD none,
          (List.replicate (pref.length + 1) (some true) ++ none :: w1.head?.getD none :: w1.tail).tail) := by
      rw [← hw1]; simp [w1, List.replicate_succ]
    have hs7 := skipBitsRight_exec hsbr p1 (none :: List.replicate (pref.length + 1) (some true)) Rs
    obtain ⟨t_rem, ht_rem, hs8⟩ := ih p1
    have hp1_len : p1.length = pref.length + 1 := by simp [p1]
    have hp1_app : p1 ++ suff' = pref ++ (b :: suff') := by simp [p1]
    have hp1_sum : pref.length + 1 + suff'.length = pref.length + (b :: suff').length := by
      rw [List.length_cons, Nat.add_assoc, Nat.add_comm 1]
    have h1_7 : Executes (step p) (base, Lp, none, some b :: Rs)
        (1 + (1 + (3 + ((p1.length + 1) + ((pref.length + 1) + ((pref.length + 2) + (p1.length + 1)))))))
        (base, (p1.map some).reverse ++ none :: List.replicate (pref.length + 1) (some true), none, Rs) := by
      rw [hlv] at hs3
      rw [hys6] at hs5
      have hs6' : Executes (step p)
          (base + 9, [], (List.replicate (pref.length + 1) (some true) ++ none :: w1.head?.getD none :: w1.tail).head?.getD none,
            (List.replicate (pref.length + 1) (some true) ++ none :: w1.head?.getD none :: w1.tail).tail)
          (pref.length + 2)
          (base + 10, none :: List.replicate (pref.length + 1) (some true), w1.head?.getD none, w1.tail) := by
        simpa [entry, Nat.add_assoc] using hs6
      have hs7' : Executes (step p)
          (base + 10, none :: List.replicate (pref.length + 1) (some true), w1.head?.getD none, w1.tail)
          (p1.length + 1)
          (base, (p1.map some).reverse ++ none :: List.replicate (pref.length + 1) (some true), none, Rs) := by
        simpa [w1, entry, Nat.add_assoc] using hs7
      exact execComp (by simpa [entry, Nat.add_assoc] using hs1)
        (execComp hs2 (execComp hs3
          (execComp (by simpa [entry, Nat.add_assoc] using hs4)
            (execComp (by simpa [entry, List.append_assoc, Nat.add_assoc] using hs5)
              (execComp hs6' hs7')))))
    refine ⟨(1 + (1 + (3 + ((p1.length + 1) + ((pref.length + 1) + ((pref.length + 2) + (p1.length + 1))))))) + t_rem,
      ?_, ?_⟩
    · simp only [hp1_len, List.length_cons] at ht_rem ⊢; exact bubbleLoop_bound ht_rem
    · rw [hp1_len] at hs8
      rw [hp1_app, hp1_sum] at hs8
      simpa [Lp, Rs, List.append_assoc] using execComp h1_7 hs8

theorem restoreLoop_exec {p : BinaryMachine.Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed restoreLoop p base exits) (n : Nat) :
    ∀ (rem done : Word),
      Executes (step p) (base, (rem.map some).reverse ++ none :: List.replicate n (some true),
        none, (done.map some) ++ [none]) (6 * rem.length + 2)
        (exits 0, List.replicate n (some true), none, none :: ((rem ++ done).map some) ++ [none]) := by
  have hbody := h.loop (by decide)
  have ha1 := hbody.sl
  obtain ⟨hb0, _, hc1⟩ := hbody.seq_right.s2
  obtain ⟨hbs, hc_f, hc_t⟩ := hc1.retarget.s2
  intro rem
  induction rem using List.reverseRecOn with
  | nil =>
    intro done
    let Rd := (done.map some) ++ [none]
    have hs1 := Block.atom_exec ha1 (t := (none :: List.replicate n (some true), none, Rd))
      (t' := (List.replicate n (some true), none, none :: Rd)) (by simp [action, left])
    have hs2 := Block.branch3_exec hb0 (t := (List.replicate n (some true), none, none :: Rd))
      (t' := (List.replicate n (some true), none, none :: Rd)) (by simp [action, write])
    simpa [Rd, entry, Nat.add_assoc] using execComp hs1 hs2
  | append_singleton ps b ih =>
    intro done
    let Lp := (ps.map some).reverse ++ none :: List.replicate n (some true)
    let Rd := (done.map some) ++ [none]
    have hs1 := Block.atom_exec ha1 (t := (some b :: Lp, none, Rd))
      (t' := (Lp, some b, none :: Rd)) (by simp [action, left])
    have hs2 : Executes (step p) (base + 1, Lp, some b, none :: Rd) 1 (base + 2, Lp, some b, none :: Rd) := by
      have hs := Block.branch3_exec hb0 (t := (Lp, some b, none :: Rd))
        (t' := (Lp, some b, none :: Rd)) (by cases b <;> simp [action, write])
      cases b <;> simpa [entry, Nat.add_assoc] using hs
    have hs3 : Executes (step p) (base + 2, Lp, some b, none :: Rd) 4 (base, Lp, none, some b :: Rd) := by
      have h1 := Block.branch3_exec hbs (t := (Lp, some b, none :: Rd)) (t' := (Lp, none, none :: Rd)) (by cases b <;> simp [action, write])
      cases b with
      | false =>
        exact execComp (by simpa [entry, Nat.add_assoc] using h1) (execComp
          (by simpa [entry, Nat.add_assoc] using Block.atom_exec hc_f.sl (t := (Lp, none, none :: Rd)) (t' := (none :: Lp, none, Rd)) (by simp [action, right]))
          (execComp (by simpa [entry, Nat.add_assoc] using Block.atom_exec hc_f.seq_right.sl (t := (none :: Lp, none, Rd)) (t' := (none :: Lp, some false, Rd)) (by simp [action, write]))
            (by simpa [entry, Nat.add_assoc] using Block.atom_exec hc_f.seq_right.seq_right (t := (none :: Lp, some false, Rd)) (t' := (Lp, none, some false :: Rd)) (by simp [action, left]))))
      | true =>
        exact execComp (by simpa [entry, Nat.add_assoc] using h1) (execComp
          (by simpa [entry, Nat.add_assoc] using Block.atom_exec hc_t.sl (t := (Lp, none, none :: Rd)) (t' := (none :: Lp, none, Rd)) (by simp [action, right]))
          (execComp (by simpa [entry, Nat.add_assoc] using Block.atom_exec hc_t.seq_right.sl (t := (none :: Lp, none, Rd)) (t' := (none :: Lp, some true, Rd)) (by simp [action, write]))
            (by simpa [entry, Nat.add_assoc] using Block.atom_exec hc_t.seq_right.seq_right (t := (none :: Lp, some true, Rd)) (t' := (Lp, none, some true :: Rd)) (by simp [action, left]))))
    have hs4 := ih (b :: done)
    have h1_3 : Executes (step p) (base, some b :: Lp, none, Rd) 6 (base, Lp, none, ((b :: done).map some) ++ [none]) :=
      execComp (by simpa [entry, Nat.add_assoc] using hs1) (execComp hs2 hs3)
    have h6 : 6 + (6 * ps.length + 2) = 6 * (ps ++ [b]).length + 2 := by simp; omega
    have happ : ps ++ (b :: done) = (ps ++ [b]) ++ done := by simp
    have hall := execComp h1_3 hs4
    rw [h6, happ] at hall
    simpa [Lp, Rd, List.map_append, List.reverse_append, List.append_assoc] using hall

private theorem initPreserveX_bound {n r tb : Nat} (htb : tb ≤ n * (4 * n + 12) + 2) :
    3 + (tb + (1 + ((6 * n + 2) + (1 + ((n + 1) + (r + ((r + 1) + ((n + 1) + 1)))))))) ≤
      4 * n ^ 2 + 20 * n + 2 * r + 14 := by
  rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm n 4, Nat.mul_assoc, Nat.mul_comm n 12] at htb
  rw [Nat.pow_two]; omega

theorem initPreserveX_exec {p : BinaryMachine.Program} {r base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (initPreserveX r) p base exits) (x : Word) :
    ∃ t, t ≤ 4 * x.length ^ 2 + 20 * x.length + 2 * r + 14 ∧
      Executes (step p) (base, (initial x).2) t
        (exits 0, arena ([0, x.length] ++ List.replicate r 0), some false, (x.map some) ++ [none]) := by
  have hsb := h.sl
  have hr1 := h.seq_right
  have hbl := hr1.sl
  have hr2 := hr1.seq_right
  have ha_mid := hr2.sl
  have hr3 := hr2.seq_right
  have hrl := hr3.sl
  have hpad := hr3.seq_right
  let xh := (x.map some).head?.getD none
  let xt := (x.map some).tail
  let nr₀ := if x.isEmpty then 1 else 0
  have hxh : xh :: xt = (x.map some) ++ blanks nr₀ := by cases x <;> simp [xh, xt, nr₀, blanks]
  have hsb1 := Block.atom_exec (hsb.sl) (t := ([], xh, xt))
    (t' := ([], none, xh :: xt)) (by simp [action, left])
  have hsb2 := Block.atom_exec (hsb.seq_right.sl) (t := ([], none, xh :: xt))
    (t' := ([], none, none :: xh :: xt)) (by simp [action, left])
  have hsb3 := Block.atom_exec hsb.seq_right.seq_right (t := ([], none, none :: xh :: xt))
    (t' := ([none], none, xh :: xt)) (by simp [action, right])
  have hs_setup : Executes (step p) (base, (initial x).2) 3 (base + 3, [none], none, (x.map some) ++ blanks nr₀) := by
    rw [← hxh]
    simpa [initial, xh, xt, entry, Nat.add_assoc] using execComp hsb1 (execComp hsb2 hsb3)
  obtain ⟨tb, htb, hs_bub⟩ := bubbleLoop_exec hbl nr₀ x []
  have hnr1 : nr₀ - 1 = 0 := by cases x <;> simp [nr₀]
  simp only [List.nil_append, List.length_nil, Nat.zero_add, List.map_nil, List.reverse_nil,
    List.replicate_zero, hnr1, blanks] at hs_bub htb
  have hs_mid := Block.atom_exec ha_mid
    (t := (none :: ((x.map some).reverse ++ none :: List.replicate x.length (some true)), none, []))
    (t' := ((x.map some).reverse ++ none :: List.replicate x.length (some true), none, [none]))
    (by simp [action, left])
  have hs_rest := restoreLoop_exec hrl x.length x []
  simp only [List.append_nil, List.map_nil, List.nil_append] at hs_rest
  have hp1 := hpad.sl
  have hpr1 := hpad.seq_right
  have hp2 := hpr1.sl
  have hpr2 := hpr1.seq_right
  have hp3 := hpr2.sl
  have hpr3 := hpr2.seq_right
  have hp4 := hpr3.sl
  have hpr4 := hpr3.seq_right
  have hp6 := hpr4.sl
  have hp7 := hpr4.seq_right
  let R2 := none :: ((x.map some) ++ [none])
  have hps1 := Block.atom_exec hp1 (t := (List.replicate x.length (some true), none, R2))
    (t' := leftView (List.replicate x.length (some true)) (none :: R2)) (by simp [action, left, leftView])
  have hps2 := skipOnesStay_exec hp2 x.length (none :: R2)
  let y1 := List.replicate x.length (some true) ++ none :: R2
  have hy1 : y1 = y1.head?.getD none :: y1.tail := by
    cases hy : y1 with | nil => simp [y1] at hy | cons _ _ => rfl
  have hps3 := rep_atom1_blanks r hp3 y1
  rw [entry_repSeq_eq _ _ _ _ (by simp [entry])] at hps3
  have hps4 := rep_atom2_blanks (r + 1) hp4 [] (y1.head?.getD none) y1.tail
  rw [entry_repSeq_eq _ _ _ _ (by simp [entry])] at hps4
  have hps6 := skipOnesRight_exec hp6 x.length (blanks (r + 1)) none ((x.map some) ++ [none])
  have hps7 := Block.atom_exec hp7
    (t := (none :: (List.replicate x.length (some true) ++ blanks (r + 1)), none, (x.map some) ++ [none]))
    (t' := (arena ([0, x.length] ++ List.replicate r 0), some false, (x.map some) ++ [none]))
    (by simp [action, write, arena_cons, arena_zeros, slot, blanks, List.replicate_succ, List.append_assoc])
  have hy1_bl : (([] : List Symbol), none, blanks r ++ y1) =
      ([], (blanks (r + 1) ++ y1.head?.getD none :: y1.tail).head?.getD none,
        (blanks (r + 1) ++ y1.head?.getD none :: y1.tail).tail) := by
    rw [← hy1]; simp [blanks, List.replicate_succ]
  have hy1_s6 : ((blanks (r + 1), y1.head?.getD none, y1.tail) : TapeData) =
      (blanks (r + 1), (List.replicate x.length (some true) ++ none :: none :: ((x.map some) ++ [none])).head?.getD none,
        (List.replicate x.length (some true) ++ none :: none :: ((x.map some) ++ [none])).tail) := rfl
  rw [hy1_bl] at hps3
  simp only [List.append_nil] at hps4
  rw [hy1_s6] at hps4
  refine ⟨3 + (tb + (1 + ((6 * x.length + 2) + (1 + ((x.length + 1) + (r + ((r + 1) + ((x.length + 1) + 1)))))))),
    initPreserveX_bound htb, ?_⟩
  exact execComp hs_setup
    (execComp (by simpa [entry, Nat.add_assoc] using hs_bub)
      (execComp (by simpa [entry, Nat.add_assoc] using hs_mid)
        (execComp (by simpa [entry, Nat.add_assoc] using hs_rest)
          (execComp (by simpa [R2, entry, Nat.add_assoc] using hps1)
            (execComp (by simpa [y1, R2, entry, Nat.add_assoc] using hps2)
              (execComp (by simpa [entry, Nat.add_assoc] using hps3)
                (execComp (by simpa [entry, Nat.add_assoc] using hps4)
                  (execComp (by simpa [entry, Nat.add_assoc] using hps6)
                    (by simpa [entry, Nat.add_assoc] using hps7)))))))))

def exits3 (e0 e1 e2 : Nat) : Fin 3 → Nat
  | ⟨0, _⟩ => e0
  | ⟨1, _⟩ => e1
  | ⟨_ + 2, _⟩ => e2

@[simp] theorem exits3_0 (e0 e1 e2 : Nat) : exits3 e0 e1 e2 0 = e0 := rfl
@[simp] theorem exits3_1 (e0 e1 e2 : Nat) : exits3 e0 e1 e2 1 = e1 := rfl
@[simp] theorem exits3_2 (e0 e1 e2 : Nat) : exits3 e0 e1 e2 2 = e2 := rfl

abbrev fuelStride (S : Nat) : Nat := 10 * S + 8

def rawFuelInstr (S r : Nat) (ins : RawRegInstr) : Block 3 :=
  if ins.1 = 0 ∨ r ≤ (ins.1 - 1) / 2 then (Block.atom 4).retarget (fun _ => 1)
  else
    let j := (ins.1 - 1) / 2
    (decSlot S 1).seq2 (Block.nop.retarget (fun _ => 0))
      (if ins.1 % 2 = 1 then (incSlot S (j + 2)).retarget (fun _ => 1)
       else (decSlot S (j + 2)).retarget (fun | ⟨0, _⟩ => 1 | ⟨_ + 1, _⟩ => 2))

private theorem fuel_pair_len_le {a b S : Nat} (ha : a ≤ 5 * S + 4) (hb : b ≤ 5 * S + 4) :
    a + 0 + b ≤ 10 * S + 8 := by omega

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

def paddedFuelInstr (r : Nat) (ins : RawRegInstr) : Block 3 :=
  padBlock (fuelStride (r + 2)) (rawFuelInstr (r + 2) r ins) (rawFuelInstr_len_le (r + 2) r rfl ins)

abbrev fuelIBase (r base : Nat) : Nat := base + (initPreserveX r).len
abbrev fuelWBase (r progLen base : Nat) : Nat :=
  fuelIBase r base + progLen * fuelStride (r + 2)
abbrev fuelHBase (r progLen base : Nat) : Nat :=
  fuelWBase r progLen base + ((wipeArena (r + 2)).len + 1)
abbrev fuelTgt (r progLen base q : Nat) : Nat :=
  if q < progLen then fuelIBase r base + q * fuelStride (r + 2)
  else fuelHBase r progLen base
abbrev fuelExits (r progLen base : Nat) (ins : RawRegInstr) : Fin 3 → Nat :=
  let wB := fuelWBase r progLen base
  let hB := fuelHBase r progLen base
  if ins.1 = 0 ∨ r ≤ (ins.1 - 1) / 2 then exits3 wB hB hB
  else exits3 wB (fuelTgt r progLen base ins.2.1) (fuelTgt r progLen base ins.2.2)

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
    · simp
    · intro idx _; exact (paddedFuelInstr r (prog.getD idx mkHalt)).rows_length _ _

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
  have hst_len := slotTable_length (fuelStride (r + 2)) prog.length mkSlot (fuelIBase r base) hmkW
  obtain ⟨hex, hble, hget⟩ := h
  simp only [compileFuelBounded] at hble
  have hwB_lt : fuelWBase r prog.length base < p.length := by
    dsimp only [fuelWBase, fuelIBase]; omega
  have hhB_lt : fuelHBase r prog.length base < p.length := by
    dsimp only [fuelHBase, fuelWBase, fuelIBase]; omega
  have htgt_lt : ∀ q, fuelTgt r prog.length base q < p.length := fun q => by
    dsimp only [fuelTgt]; split_ifs with hq
    · have : q * fuelStride (r + 2) < prog.length * fuelStride (r + 2) :=
        Nat.mul_lt_mul_of_pos_right hq (by unfold fuelStride; omega)
      dsimp only [fuelWBase, fuelIBase] at hwB_lt ⊢; omega
    · exact hhB_lt
  refine ⟨⟨fun _ => htgt_lt 0, by omega, fun j hj => ?_⟩,
    ⟨fun _ => hex 0, by simp only [Block.seq_len, Block.atom_len]; dsimp only [fuelWBase, fuelIBase]; omega, fun j hj => ?_⟩,
    ⟨fun _ => hex 1, by simp only [Block.atom_len]; dsimp only [fuelHBase, fuelWBase, fuelIBase]; omega, fun j hj => ?_⟩,
    fun pc hpc => ?_⟩
  · rw [hget j (by simp only [compileFuelBounded]; omega)]
    simp only [compileFuelBounded, List.append_assoc]
    exact List.getElem?_append_left (by rw [(initPreserveX r).rows_length]; exact hj)
  · simp only [Block.seq_len, Block.atom_len] at hj
    have hr := hget ((initPreserveX r).len + prog.length * fuelStride (r + 2) + j)
      (by simp only [compileFuelBounded]; omega)
    rw [show base + ((initPreserveX r).len + prog.length * fuelStride (r + 2) + j) =
      fuelWBase r prog.length base + j by dsimp only [fuelWBase, fuelIBase]; omega] at hr
    rw [hr]; simp only [compileFuelBounded]
    change (_ ++ _ ++ ((wipeArena (r + 2)).seq (Block.atom 2)).rows (fuelWBase r prog.length base) (exits1 (exits 0)) ++
      _)[(initPreserveX r).len + prog.length * fuelStride (r + 2) + j]? = _
    rw [List.getElem?_append_left (by
        rw [List.length_append, List.length_append, (initPreserveX r).rows_length, hst_len,
          ((wipeArena (r + 2)).seq (Block.atom 2)).rows_length, Block.seq_len, Block.atom_len]; omega),
      List.getElem?_append_right (by rw [List.length_append, (initPreserveX r).rows_length, hst_len]; omega)]
    rw [List.length_append, (initPreserveX r).rows_length, hst_len]
    rw [Nat.add_sub_cancel_left]
  · simp only [Block.atom_len] at hj
    have hr := hget ((initPreserveX r).len + prog.length * fuelStride (r + 2) + ((wipeArena (r + 2)).len + 1) + j)
      (by simp only [compileFuelBounded]; omega)
    rw [show base + ((initPreserveX r).len + prog.length * fuelStride (r + 2) + ((wipeArena (r + 2)).len + 1) + j) =
      fuelHBase r prog.length base + j by dsimp only [fuelHBase, fuelWBase, fuelIBase]; omega] at hr
    rw [hr]; simp only [compileFuelBounded]
    change (_ ++ (Block.atom 2).rows (fuelHBase r prog.length base) (exits1 (exits 1)))[
      (initPreserveX r).len + prog.length * fuelStride (r + 2) + ((wipeArena (r + 2)).len + 1) + j]? = _
    have hpre_len : ((initPreserveX r).rows base (exits1 (fuelTgt r prog.length base 0)) ++
        slotTable (fuelStride (r + 2)) prog.length mkSlot (fuelIBase r base) ++
        ((wipeArena (r + 2)).seq (Block.atom 2)).rows (fuelWBase r prog.length base) (exits1 (exits 0))).length =
        (initPreserveX r).len + prog.length * fuelStride (r + 2) + ((wipeArena (r + 2)).len + 1) := by
      rw [List.length_append, List.length_append, (initPreserveX r).rows_length, hst_len,
        ((wipeArena (r + 2)).seq (Block.atom 2)).rows_length]; simp
    rw [List.getElem?_append_right (by rw [hpre_len]; omega), hpre_len]
    rw [Nat.add_sub_cancel_left]
  · exact slotTable_slot_installed
      (post := ((wipeArena (r + 2)).seq (Block.atom 2)).rows (fuelWBase r prog.length base) (exits1 (exits 0)) ++
        (Block.atom 2).rows (fuelHBase r prog.length base) (exits1 (exits 1)))
      (fun j hj => by
        rw [List.length_append, ((wipeArena (r + 2)).seq (Block.atom 2)).rows_length, (Block.atom 2).rows_length,
          Block.seq_len, Block.atom_len] at hj
        rw [hget j (by dsimp only [compileFuelBounded]; omega)]
        simp only [compileFuelBounded, List.append_assoc]; rfl)
      ((initPreserveX r).rows_length _ _) hmkW rfl hpc
      (fun i => by dsimp only [fuelExits]; split_ifs <;> rcases i with ⟨_ | _ | _, _⟩ <;> simp only [exits3] <;> first | exact hwB_lt | exact hhB_lt | exact htgt_lt _)
      (by dsimp only [fuelWBase, fuelIBase] at hwB_lt; omega)

private theorem fuelSlots_ops (F : Nat) (regs : List Nat) (j v : Nat) :
    (0 :: F :: regs).getD 1 0 = F ∧
    (0 :: F :: regs).set 1 v = 0 :: v :: regs ∧
    (0 :: F :: regs).getD (j + 2) 0 = regs.getD j 0 ∧
    (0 :: F :: regs).set (j + 2) v = 0 :: F :: regs.set j v := by
  refine ⟨by simp, rfl, by simp, rfl⟩

private theorem sum_set_inc_dec {regs : List Nat} {j : Nat} (hj : j < regs.length) :
    (regs.set j (regs.getD j 0 + 1)).sum = regs.sum + 1 ∧
    (regs.set j (regs.getD j 0 - 1)).sum ≤ regs.sum := by
  obtain ⟨_, hinc, hdec, _, _, hsum⟩ := split_regs regs hj
  exact ⟨by rw [hinc]; simp; omega, by rw [hdec]; simp; omega⟩

private theorem right_R0_eq (L : List Symbol) (s : Symbol) (x : Word) :
    right (L, s, (x.map some) ++ [none]) =
      (s :: L, (initial x).2.2.1, (initial x).2.2.2 ++ blanks (if x.isEmpty then 0 else 1)) := by
  cases x <;> rfl

theorem toConfig_padded_initial (q nl nr : Nat) (x : Word) :
    toConfig (q, blanks nl, (initial x).2.2.1, (initial x).2.2.2 ++ blanks nr) =
      toConfig (q, (initial x).2) := by
  simpa [initial, blanks] using
    PNP.BinaryTapeCongruence.padding q [] (initial x).2.2.2 (initial x).2.2.1 nl nr

private theorem fuel_wipe_bound {t1 s n r : Nat} (hs : s ≤ n) (ht1 : t1 ≤ 3 * s + 2 * (r + 2) + 4) :
    t1 + 1 ≤ 3 * n + 2 * r + 9 := by omega
private theorem fuel_none_bound (F n r : Nat) :
    1 + 1 ≤ F * (4 * n + 10 * r + 32) + (5 * n + 7 * r + 25) := by omega
private theorem fuel_zero_bound {td tw s n r : Nat} (hs : s ≤ n)
    (htd : td ≤ 2 * s + 5 * (r + 2) + 6) (htw : tw ≤ 3 * n + 2 * r + 9) :
    td + tw ≤ 0 * (4 * n + 10 * r + 32) + (5 * n + 7 * r + 25) := by omega
private theorem fuel_op_bound {top F s n r : Nat} (hs : F + 1 + s ≤ n)
    (htop : top ≤ 2 * (F + s) + 5 * (r + 2) + 6) : top ≤ 2 * n + 5 * r + 16 := by omega
private theorem fuel_step_bound {F td1 top ts s n r : Nat} (hs : F + 1 + s ≤ n)
    (htd1 : td1 ≤ 2 * (F + 1 + s) + 5 * (r + 2) + 6) (htop : top ≤ 2 * n + 5 * r + 16)
    (hts : ts ≤ F * (4 * n + 10 * r + 32) + (5 * n + 7 * r + 25)) :
    (td1 + top) + ts ≤ (F + 1) * (4 * n + 10 * r + 32) + (5 * n + 7 * r + 25) := by rw [Nat.succ_mul]; omega
private theorem fuel_final_bound {plen r n ti ts : Nat}
    (hti : ti ≤ 4 * n ^ 2 + 20 * n + 2 * r + 14)
    (hts : ts ≤ n * (4 * n + 10 * r + 32) + (5 * n + 7 * r + 25)) :
    ti + ts ≤ 10 * (plen + r + 2) * (n + 2) ^ 2 := by
  have hts' : ts ≤ 4 * (n * n) + 10 * (n * r) + 37 * n + 7 * r + 25 := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_left_comm n 4 n, Nat.mul_left_comm n 10 r, Nat.mul_comm n 32] at hts; omega
  rw [Nat.pow_two] at hti
  have hpoly : 10 * (r + 2) * (n + 2) ^ 2 =
      10 * (r * (n * n)) + 40 * (n * r) + 40 * r + 20 * (n * n) + 80 * n + 80 := by
    have hsq : (n + 2) ^ 2 = n * n + 4 * n + 4 := by rw [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
    rw [hsq, Nat.mul_assoc 10, Nat.add_mul r 2, Nat.mul_add r, Nat.mul_add r, Nat.mul_add 2, Nat.mul_add 2,
      Nat.mul_left_comm r 4 n, Nat.mul_comm r n]; omega
  have hle_r : 10 * (r + 2) * (n + 2) ^ 2 ≤ 10 * (plen + r + 2) * (n + 2) ^ 2 := Nat.mul_le_mul_right _ (by omega)
  omega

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
  have hent : entry (compileFuelBounded r prog) base exits = base :=
    entry_of_pos (by simp [compileFuelBounded]) base exits
  rw [hent]
  obtain ⟨hinit, hwipe2, hhalt1, hinstr⟩ := Installed.compileFuelBounded_parts h
  let R₀ := (x.map some) ++ [none]
  let nr := if x.isEmpty then 0 else 1
  have hwipe := hwipe2.sl
  have hw_a2 := hwipe2.seq_right
  have hwipe_exit : ∀ (slots : List Nat), slots.length = r + 2 → slots.sum ≤ x.length → ∀ (B : Nat),
      ∃ tw nl, tw ≤ 3 * x.length + 2 * r + 9 ∧
        Executes (step p) (fuelWBase r prog.length base, arena slots ++ blanks B, some false, R₀) tw
          (exits 0, blanks nl, (initial x).2.2.1, (initial x).2.2.2 ++ blanks nr) := by
    intro slots hsl hss B
    obtain ⟨t1, nl0, _, ht1, hs1⟩ := wipeArena_exec hwipe slots hsl B R₀
    have hs2 := Block.atom_exec hw_a2 (t := (blanks nl0, none, R₀))
      (t' := (blanks (nl0 + 1), (initial x).2.2.1, (initial x).2.2.2 ++ blanks nr))
      (by simp [action, R₀, right_R0_eq, nr, blanks, List.replicate_succ])
    simp only [exits1_app, entry] at hs1; simp only [exits1_app] at hs2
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
      (by simp [action, R₀, right_R0_eq, nr])
    simp only [exits1_app] at hs_end
    by_cases hpc : c.1 < prog.length
    · have hi := hinstr c.1 hpc
      have hget_pc : prog.getD c.1 mkHalt = prog[c.1] := by simp [List.getD_eq_getElem?_getD, hpc]
      have hhalt_cond := regStepCfg_none_halt_cond hcf hpc
      rw [hget_pc] at hi
      simp only [fuelExits, hhalt_cond, ↓reduceIte, rawFuelInstr] at hi
      have hs0 := Block.atom_exec hi.retarget
        (t := (arena (0 :: F :: c.2) ++ blanks B, some false, R₀))
        (t' := (arena (0 :: F :: c.2) ++ blanks B, some false, R₀)) (by simp [action, write])
      have h_tgt : fuelTgt r prog.length base c.1 = fuelIBase r base + c.1 * fuelStride (r + 2) := by
        simp [fuelTgt, hpc]
      rw [← h_tgt] at hs0
      exact ⟨1 + 1, _, fuel_none_bound F x.length r, execComp hs0 hs_end⟩
    · have h_tgt : fuelTgt r prog.length base c.1 = fuelHBase r prog.length base := by simp [fuelTgt, hpc]
      rw [← h_tgt] at hs_end
      exact ⟨1, _, Nat.le_trans (Nat.le_succ 1) (fuel_none_bound F x.length r), hs_end⟩
  have hsim : ∀ (F : Nat) (c : RegConfig), c.2.length = r → F + c.2.sum ≤ x.length → ∀ (B : Nat),
      if haltingTest (regStepCfg r prog) c F = true then
        ∃ ts L', ts ≤ F * (4 * x.length + 10 * r + 32) + (5 * x.length + 7 * r + 25) ∧
          Executes (step p) (fuelTgt r prog.length base c.1,
            arena (0 :: F :: c.2) ++ blanks B, some false, R₀) ts
            (exits 1, L', (initial x).2.2.1, (initial x).2.2.2 ++ blanks nr)
      else
        ∃ ts nl, ts ≤ F * (4 * x.length + 10 * r + 32) + (5 * x.length + 7 * r + 25) ∧
          Executes (step p) (fuelTgt r prog.length base c.1,
            arena (0 :: F :: c.2) ++ blanks B, some false, R₀) ts
            (exits 0, blanks nl, (initial x).2.2.1, (initial x).2.2.2 ++ blanks nr) := by
    intro F
    induction F with
    | zero =>
      intro c hcl hsum B
      cases hs : regStepCfg r prog c with
      | none =>
        have hht : haltingTest (regStepCfg r prog) c 0 = true := by simp [haltingTest, ClockedSearch.run, hs]
        simp only [hht, ↓reduceIte]; exact h_none 0 c B hs
      | some c' =>
        have hht : haltingTest (regStepCfg r prog) c 0 = false := by simp [haltingTest, ClockedSearch.run, hs]
        simp only [hht, Bool.false_eq_true, ↓reduceIte]
        have hpc := pc_lt_of_regStepCfg_some hs
        have h_tgt : fuelTgt r prog.length base c.1 = fuelIBase r base + c.1 * fuelStride (r + 2) := by
          simp [fuelTgt, hpc]
        have hi := hinstr c.1 hpc
        have hget_pc : prog.getD c.1 mkHalt = prog[c.1] := by simp [List.getD_eq_getElem?_getD, hpc]
        rw [hget_pc] at hi
        unfold regStepCfg regStep at hs; rw [List.getElem?_eq_getElem hpc] at hs
        rcases hins : prog[c.1] with ⟨op, na, nb⟩
        rw [hins] at hs hi; dsimp only at hs
        by_cases hop0 : op = 0; · simp [hop0] at hs
        by_cases hjr : (op - 1) / 2 < r
        · have hcond := not_halt_of_lt hop0 hjr
          simp only [fuelExits, hcond, ↓reduceIte, rawFuelInstr] at hi
          obtain ⟨hd1, _, _⟩ := hi.s2
          have hsl_len : (0 :: 0 :: c.2).length = r + 2 := by simp [hcl]
          have hsl_sum : (0 :: 0 :: c.2).sum = c.2.sum := by simp
          obtain ⟨td, _, htd, hsd⟩ := decSlot_exec_zero hd1 (0 :: 0 :: c.2) hsl_len (Nat.lt_succ_of_le (Nat.le_add_left 1 r))
            (fuelSlots_ops 0 c.2 0 0).1 B R₀
          rw [hsl_sum] at htd
          have hent0 : entry (Block.nop.retarget (fun _ => (0 : Fin 3)))
              (fuelIBase r base + c.1 * fuelStride (r + 2) + (decSlot (r + 2) 1).len)
              (exits3 (fuelWBase r prog.length base) (fuelTgt r prog.length base na)
                (fuelTgt r prog.length base nb)) = fuelWBase r prog.length base := by simp [entry]
          simp only [exits2_zero, hent0] at hsd
          have hc_le : c.2.sum ≤ x.length := Nat.zero_add c.2.sum ▸ hsum
          obtain ⟨tw, nl, htw, hsw⟩ := hwipe_exit (0 :: 0 :: c.2) hsl_len (hsl_sum.symm ▸ hc_le) B
          exact ⟨td + tw, nl, fuel_zero_bound hc_le htd htw, h_tgt ▸ execComp hsd hsw⟩
        · simp [hop0, hjr] at hs
    | succ F ih =>
      intro c hcl hsum B
      cases hs : regStepCfg r prog c with
      | none =>
        have hht : haltingTest (regStepCfg r prog) c (F + 1) = true := by
          rw [haltingTest, run_of_halted _ _ _ hs]; simp [hs]
        simp only [hht, ↓reduceIte]; exact h_none (F + 1) c B hs
      | some c' =>
        have hht : haltingTest (regStepCfg r prog) c (F + 1) = haltingTest (regStepCfg r prog) c' F := by
          simp [haltingTest, ClockedSearch.run, hs]
        rw [hht]
        have hc'_len : c'.2.length = r := (regStep_length hs).trans hcl
        have hpc := pc_lt_of_regStepCfg_some hs
        have h_tgt : fuelTgt r prog.length base c.1 = fuelIBase r base + c.1 * fuelStride (r + 2) := by
          simp [fuelTgt, hpc]
        have hi := hinstr c.1 hpc
        have hget_pc : prog.getD c.1 mkHalt = prog[c.1] := by simp [List.getD_eq_getElem?_getD, hpc]
        rw [hget_pc] at hi
        unfold regStepCfg regStep at hs; rw [List.getElem?_eq_getElem hpc] at hs
        rcases hins : prog[c.1] with ⟨op, na, nb⟩
        rw [hins] at hs hi; dsimp only at hs
        by_cases hop0 : op = 0; · simp [hop0] at hs
        by_cases hjr : (op - 1) / 2 < r
        · have hcond := not_halt_of_lt hop0 hjr
          simp only [hop0, ↓reduceIte, hjr] at hs
          simp only [fuelExits, hcond, ↓reduceIte, rawFuelInstr] at hi
          obtain ⟨hd1, _, hc1⟩ := hi.s2
          have hsl_len : (0 :: (F + 1) :: c.2).length = r + 2 := by simp [hcl]
          have hsl_sum : (0 :: (F + 1) :: c.2).sum = F + 1 + c.2.sum := by simp [Nat.add_assoc]
          obtain ⟨hf_get, hf_set, hj_get, hj_set⟩ := fuelSlots_ops (F + 1) c.2 ((op - 1) / 2) F
          obtain ⟨td1, B1, _, htd1, hsd1⟩ := decSlot_exec_pos hd1 (0 :: (F + 1) :: c.2) hsl_len
            (Nat.lt_succ_of_le (Nat.le_add_left 1 r)) (hf_get.symm ▸ Nat.succ_pos F) B R₀
          rw [hsl_sum] at htd1
          have hset1 : (0 :: (F + 1) :: c.2).set 1 ((0 :: (F + 1) :: c.2).getD 1 0 - 1) = 0 :: F :: c.2 := by
            rw [hf_get]; simp [hf_set]
          rw [hset1] at hsd1
          have hc1_pos : 0 < (if op % 2 = 1 then (incSlot (r + 2) ((op - 1) / 2 + 2)).retarget (fun _ => (1 : Fin 3))
              else (decSlot (r + 2) ((op - 1) / 2 + 2)).retarget (fun | ⟨0, _⟩ => 1 | ⟨_ + 1, _⟩ => 2)).len := by
            split_ifs <;> simp
          rw [exits2_one, entry_of_pos hc1_pos] at hsd1
          simp only [Block.retarget_len, Block.nop_len, Nat.add_zero] at hc1
          have hsl1_len : (0 :: F :: c.2).length = r + 2 := by simp [hcl]
          have hsl1_sum : (0 :: F :: c.2).sum = F + c.2.sum := by simp
          obtain ⟨hsum_inc, hsum_dec⟩ := sum_set_inc_dec (regs := c.2) (j := (op - 1) / 2) (hcl ▸ hjr)
          have hj2 : (op - 1) / 2 + 2 < r + 2 := Nat.add_lt_add_right hjr 2
          have hFs_le : F + c.2.sum ≤ x.length := Nat.le_trans (Nat.add_le_add_right (Nat.le_succ F) _) hsum
          have hstep_done : ∃ top B2, top ≤ 2 * x.length + 5 * r + 16 ∧ F + c'.2.sum ≤ x.length ∧
              Executes (step p) (fuelIBase r base + c.1 * fuelStride (r + 2) + (decSlot (r + 2) 1).len,
                arena (0 :: F :: c.2) ++ blanks B1, some false, R₀) top
                (fuelTgt r prog.length base c'.1, arena (0 :: F :: c'.2) ++ blanks B2, some false, R₀) := by
            by_cases hmod : op % 2 = 1
            · simp only [hmod, ↓reduceIte, Option.some.injEq] at hs; subst hs
              simp only [hmod, ↓reduceIte] at hc1
              obtain ⟨_, _, hjg', hjs'⟩ := fuelSlots_ops F c.2 ((op - 1) / 2) (c.2.getD ((op - 1) / 2) 0 + 1)
              obtain ⟨top, _, htop, hsop⟩ := incSlot_exec hc1.retarget (0 :: F :: c.2) hsl1_len hj2 B1 R₀
              rw [hjg', hjs'] at hsop; rw [hsl1_sum] at htop
              exact ⟨top, B1 - 1, fuel_op_bound hsum (Nat.le_succ_of_le htop),
                by dsimp only; rw [hsum_inc, ← Nat.add_assoc, Nat.add_right_comm F c.2.sum 1]; exact hsum, hsop⟩
            · simp only [hmod, ↓reduceIte] at hs hc1
              by_cases hz : c.2.getD ((op - 1) / 2) 0 = 0
              · simp only [hz, ↓reduceIte, Option.some.injEq] at hs; subst hs
                obtain ⟨_, _, hjg', _⟩ := fuelSlots_ops F c.2 ((op - 1) / 2) 0
                obtain ⟨top, _, htop, hsop⟩ := decSlot_exec_zero hc1.retarget (0 :: F :: c.2) hsl1_len hj2 (hjg'.trans hz) B1 R₀
                exact ⟨top, B1, fuel_op_bound hsum (hsl1_sum ▸ htop), hFs_le, hsop⟩
              · simp only [hz, ↓reduceIte, Option.some.injEq] at hs; subst hs
                obtain ⟨_, _, hjg', hjs'⟩ := fuelSlots_ops F c.2 ((op - 1) / 2) (c.2.getD ((op - 1) / 2) 0 - 1)
                obtain ⟨top, B2, _, htop, hsop⟩ := decSlot_exec_pos hc1.retarget (0 :: F :: c.2) hsl1_len hj2
                  (hjg'.symm ▸ Nat.pos_of_ne_zero hz) B1 R₀
                rw [hjg', hjs'] at hsop
                exact ⟨top, B2, fuel_op_bound hsum (hsl1_sum ▸ htop), Nat.le_trans (Nat.add_le_add_left hsum_dec F) hFs_le, hsop⟩
          obtain ⟨top, B2, htop, hc'_sum, hsop⟩ := hstep_done
          have h12 : Executes (step p) (fuelTgt r prog.length base c.1,
              arena (0 :: (F + 1) :: c.2) ++ blanks B, some false, R₀) (td1 + top)
              (fuelTgt r prog.length base c'.1, arena (0 :: F :: c'.2) ++ blanks B2, some false, R₀) :=
            h_tgt ▸ execComp hsd1 hsop
          have hih := ih c' hc'_len hc'_sum B2
          by_cases htest' : haltingTest (regStepCfg r prog) c' F = true
          · simp only [htest', ↓reduceIte] at hih ⊢
            obtain ⟨ts, L', hts, hs_rem⟩ := hih
            exact ⟨(td1 + top) + ts, L', fuel_step_bound hsum htd1 htop hts, execComp h12 hs_rem⟩
          · simp only [htest'] at hih ⊢
            obtain ⟨ts, nl, hts, hs_rem⟩ := hih
            exact ⟨(td1 + top) + ts, nl, fuel_step_bound hsum htd1 htop hts, execComp h12 hs_rem⟩
        · simp [hop0, hjr] at hs
  obtain ⟨t_init, ht_init, hs_init⟩ := initPreserveX_exec hinit x
  simp only [exits1_app] at hs_init
  have hsim0 := hsim x.length (0, List.replicate r 0) (by simp) (by simp) 0
  simp only [blanks, List.replicate_zero, List.append_nil] at hsim0
  have hbnd_final := fun (ts : Nat) hts => fuel_final_bound (plen := prog.length) (ts := ts) ht_init hts
  dsimp only
  split_ifs with htest
  · simp only [htest, ↓reduceIte] at hsim0
    obtain ⟨ts, L', hts, hs_rem⟩ := hsim0
    exact ⟨t_init + ts, L', nr, hbnd_final ts hts, execComp hs_init hs_rem⟩
  · simp only [htest] at hsim0
    obtain ⟨ts, nl, hts, hs_rem⟩ := hsim0
    exact ⟨t_init + ts, nl, nr, hbnd_final ts hts, execComp hs_init hs_rem,
      toConfig_padded_initial (exits 0) nl nr x⟩

def perturbationProgram (r : Nat) (prog : RawRegProg) (tail : BinaryMachine.Program) :
    BinaryMachine.Program :=
  (compileFuelBounded r prog).branchProgram tail true

private theorem compileFuelBounded_entry_zero (r : Nat) (prog : RawRegProg) (e : Fin 2 → Nat) :
    entry (compileFuelBounded r prog) 0 e = 0 := entry_of_pos (by simp [compileFuelBounded]) 0 e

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

def unpackExits : (k : Nat) → Nat → Fin k → Nat
  | 0, _ => Fin.elim0
  | 1, e => exits1 e
  | 2, e => exits2 e.unpair.1 e.unpair.2
  | 3, e => exits3 e.unpair.1 e.unpair.2.unpair.1 e.unpair.2.unpair.2
  | _ + 4, _ => fun _ => 0

def packExits : {k : Nat} → (Fin k → Nat) → Nat
  | 0, _ => 0
  | 1, ex => ex 0
  | 2, ex => Nat.pair (ex 0) (ex 1)
  | 3, ex => Nat.pair (ex 0) (Nat.pair (ex 1) (ex 2))
  | _ + 4, _ => 0

private theorem unpack_pack {k : Nat} (hk : k ≤ 3) (ex : Fin k → Nat) :
    unpackExits k (packExits ex) = ex := by
  rcases k with _ | _ | _ | _ | k
  · funext i; exact i.elim0
  · funext ⟨i, hi⟩
    have hi0 : i = 0 := by omega
    subst hi0; rfl
  · funext ⟨i, hi⟩; rcases i with _ | i
    · simp [unpackExits, packExits]
    · have hi0 : i = 0 := by omega
      subst hi0; simp [unpackExits, packExits]
  · funext ⟨i, hi⟩; rcases i with _ | _ | i
    · simp [unpackExits, packExits]
    · simp [unpackExits, packExits]
    · have hi0 : i = 0 := by omega
      subst hi0; simp [unpackExits, packExits]
  · omega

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
  · omega

private theorem packExits_primrec {α : Type*} [Primcodable α] {k : Nat} (hk : k ≤ 3)
    {ex : α → Fin k → Nat} (hex : ∀ i : Fin k, Primrec (fun a => ex a i)) :
    Primrec (fun a => packExits (ex a)) := by
  rcases k with _ | _ | _ | _ | k
  · exact const 0
  · exact hex 0
  · exact nat_pair_primrec.comp (hex 0) (hex 1)
  · exact nat_pair_primrec.comp (hex 0) (nat_pair_primrec.comp (hex 1) (hex 2))
  · omega

def BlockPrim {k : Nat} (_hk : k ≤ 3) (B : Nat → Block k) : Prop :=
  Primrec (fun a => (B a).len) ∧
  Primrec₂ (fun a (be : Nat) => (B a).rows be.unpair.1 (unpackExits k be.unpair.2))

private theorem BlockPrim.rows_app {α : Type*} [Primcodable α] {k : Nat} {hk : k ≤ 3}
    {B : Nat → Block k} (hB : BlockPrim hk B) {f : α → Nat} (hf : Primrec f)
    {b : α → Nat} (hb : Primrec b) {ex : α → Fin k → Nat}
    (hex : ∀ i : Fin k, Primrec (fun a => ex a i)) :
    Primrec (fun a => (B (f a)).rows (b a) (ex a)) :=
  (hB.2.comp hf (nat_pair_primrec.comp hb (packExits_primrec hk hex))).of_eq fun a => by
    simp [unpack_pack hk]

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
    BlockPrim (by decide) (fun a => (B a).loop) :=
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
          B.rows (base + i * B.len) (exits1 (if i + 1 < m then base + (i + 1) * B.len else e0))
  | 0, _, _ => rfl
  | m + 1, base, e0 => by
    rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    simp only [repSeq, Block.seq, Nat.zero_mul, Nat.add_zero, Nat.zero_add]
    have hent : entry (repSeq m B) (base + B.len) (exits1 e0) =
        if 1 < m + 1 then base + B.len else e0 := by
      cases m with
      | zero => simp [repSeq, entry]
      | succ m' =>
        have hlen : 0 < (repSeq (m' + 1) B).len := by simp [repSeq_len]; exact hpos
        rw [entry_of_pos hlen]; simp
    rw [hent, repSeq_rows_eq B hpos m (base + B.len) e0]
    congr 1
    · congr 1; simp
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
  exact bp_pad (nat_add.comp (nat_mul.comp (const 10) hS) (const 8)) hraw (fun _ => rawFuelInstr_len_le _ _ rfl _)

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

theorem compileFuelBounded_rows_primrec :
    Primrec₂ (fun (rp : Nat × RawRegProg) (be : Nat × (Nat × Nat)) =>
      (compileFuelBounded rp.1 rp.2).rows be.1 (exits2 be.2.1 be.2.2)) :=
  (compileFuelBounded_rows_packed_primrec.comp fst
    (nat_pair_primrec.comp (fst.comp snd) (nat_pair_primrec.comp (fst.comp (snd.comp snd)) (snd.comp (snd.comp snd))))).of_eq
    fun ⟨_, _, _, _⟩ => by simp

theorem perturbationProgram_primrec :
    Primrec₂ (fun (rp : Nat × RawRegProg) (tail : BinaryMachine.Program) => perturbationProgram rp.1 rp.2 tail) :=
  branchProgram_primrec (fun rp : Nat × RawRegProg => compileFuelBounded rp.1 rp.2) true compileFuelBounded_len_primrec <|
    (compileFuelBounded_rows_packed_primrec.comp Primrec.id
      (nat_pair_primrec.comp (const 0) (nat_pair_primrec.comp (nat_add.comp compileFuelBounded_len_primrec (const 2))
        compileFuelBounded_len_primrec))).of_eq fun _ => by simp

end PrimrecComp

end PNP.RegisterMachineBlock
