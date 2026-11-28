import PNP.CodedTableMachine
import PNP.PrimitiveDiagonal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Explicit square-state pattern recognizer and numeric machine compiler.
All states and rows are enumerated by bounded natural-number loops. No choice
of finite-state equivalence is used. These are external theorems; no PA graph
representation or internal PA correctness theorem is asserted. -/
namespace PNP.SquareCompiler
open PNP.ClockedSearch

abbrev Word := List Bool

def sink (p : Nat) : Nat := p * (p + 2)
def count (p : Nat) : Nat := sink p + 1
def zeroState (p i j : Nat) : Nat := p + i * (p + 1) + j

theorem count_square (p : Nat) : count p = (p + 1)^2 := by
  simp only [count, sink]; ring

def advance (p q : Nat) (b : Bool) : Nat :=
  if q < p then
    if b then (if q + 1 < p then q + 1 else sink p) else zeroState p q 0
  else if q < sink p then
    if b then sink p else if (q - p) % (p + 1) < p then q + 1 else sink p
  else sink p

def bit (v : List Bool) (i : Nat) : Bool := v[i]?.getD false

def output (p : Nat) (v : List Bool) (q : Nat) : Bool :=
  if p ≤ q ∧ q < sink p ∧ (q - p) % (p + 1) = p then bit v ((q - p)/(p + 1))
  else false

def read (p : Nat) : Nat → Word → Nat
  | q, [] => q
  | q, b :: xs => read p (advance p q b) xs

private theorem p_le_sink (p : Nat) : p ≤ sink p := by unfold sink; nlinarith

theorem zeroState_lt (p i j : Nat) (hi : i < p) (hj : j ≤ p) :
    zeroState p i j < sink p := by
  have hmul := Nat.mul_le_mul_right (p + 1) (show i + 1 ≤ p by omega)
  unfold zeroState sink
  nlinarith

@[simp] theorem zeroState_div (p i j : Nat) (hj : j ≤ p) :
    (zeroState p i j - p) / (p + 1) = i := by
  have he : zeroState p i j - p = i * (p + 1) + j := by unfold zeroState; omega
  rw [he]
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.succ_pos p)]
  simp [Nat.div_eq_of_lt (show j < p+1 by omega)]

@[simp] theorem zeroState_mod (p i j : Nat) (hj : j ≤ p) :
    (zeroState p i j - p) % (p + 1) = j := by
  have he : zeroState p i j - p = i * (p + 1) + j := by unfold zeroState; omega
  rw [he]
  simp [Nat.add_mod, Nat.mod_eq_of_lt (show j < p+1 by omega)]

@[simp] theorem advance_sink (p : Nat) (b : Bool) : advance p (sink p) b = sink p := by
  simp [advance, Nat.not_lt.mpr (p_le_sink p)]

@[simp] theorem read_sink (p : Nat) (xs : Word) : read p (sink p) xs = sink p := by
  induction xs with
  | nil => rfl
  | cons b xs ih => simpa only [read, advance_sink] using ih

@[simp] theorem output_sink (p : Nat) (v : List Bool) : output p v (sink p) = false := by
  simp [output]

@[simp] theorem advance_prefix (p i : Nat) (hi : i < p) (b : Bool) :
    advance p i b = if b then (if i+1<p then i+1 else sink p) else zeroState p i 0 := by
  simp [advance, hi]

@[simp] theorem output_prefix (p i : Nat) (hi : i < p) (v : List Bool) : output p v i = false := by
  simp [output, Nat.not_le.mpr hi]

@[simp] theorem advance_zero (p i j : Nat) (hi : i < p) (hj : j ≤ p) (b : Bool) :
    advance p (zeroState p i j) b =
      if b then sink p else if j<p then zeroState p i (j+1) else sink p := by
  have hp : ¬ zeroState p i j < p := by unfold zeroState; omega
  simp only [advance, hp, ite_false, zeroState_lt p i j hi hj, ite_true, zeroState_mod p i j hj]
  simp [zeroState, Nat.add_assoc]

@[simp] theorem output_zero (p i j : Nat) (hi : i < p) (hj : j ≤ p) (v : List Bool) :
    output p v (zeroState p i j) = if j=p then bit v i else false := by
  have hp : p ≤ zeroState p i j := by unfold zeroState; omega
  simp [output, hp, zeroState_lt p i j hi hj, zeroState_mod p i j hj, zeroState_div p i j hj]

/-- From a zero-counting state, exactly the remaining zeros can accept. -/
theorem read_zero (p : Nat) (v : List Bool) (i j : Nat) (hi : i < p) (hj : j ≤ p)
    (xs : Word) :
    output p v (read p (zeroState p i j) xs) =
      if xs = List.replicate (p-j) false then bit v i else false := by
  induction xs generalizing j with
  | nil =>
      by_cases he : j=p
      · subst j
        simp [read, output_zero p i p hi (Nat.le_refl _)]
      · have hl : j<p := by omega
        simp [read, output_zero p i j hi hj, he, Nat.ne_of_gt (Nat.sub_pos_of_lt hl)]
  | cons b xs ih =>
      rw [read, advance_zero p i j hi hj]
      cases b with
      | true =>
          simp only [ite_true, read_sink, output_sink]
          have hn : (true :: xs) ≠ List.replicate (p-j) false := by
            cases p-j <;> simp [List.replicate_succ]
          simp [hn]
      | false =>
          simp only [Bool.false_eq_true, ite_false]
          by_cases hl : j < p
          · simp only [hl, ite_true]
            rw [ih (j+1) (by omega)]
            have he : p-j = (p-(j+1))+1 := by omega
            simp [he, List.replicate_succ]
          · have he : j=p := by omega
            subst j
            simp

/-- A residual-language invariant for prefix states. The parser returns the
number of leading ones and one less than the number of trailing zeros. -/
theorem read_prefix (p : Nat) (v : List Bool) (i : Nat) (hi : i < p) (xs : Word) :
    output p v (read p i xs) =
      match PNP.FiniteDiagonal.decode xs with
      | none => false
      | some q => if i+q.1 < p ∧ q.2 = p then bit v (i+q.1) else false := by
  induction xs generalizing i with
  | nil => simp [read, PNP.FiniteDiagonal.decode, output_prefix p i hi v]
  | cons b xs ih =>
      rw [read, advance_prefix p i hi]
      cases b with
      | false =>
          simp only [Bool.false_eq_true, ite_false]
          rw [read_zero p v i 0 hi (by omega)]
          simp only [Nat.sub_zero, PNP.FiniteDiagonal.decode]
          by_cases ha : xs.all (! ·) = true
          · have he := PNP.FiniteDiagonal.all_false_replicate xs ha
            simp only [ha, ite_true]
            have heq : xs = List.replicate p false ↔ xs.length = p := by
              constructor
              · intro h; simp [h]
              · intro h; simpa [h] using he
            simp [heq, hi]
          · have hn : xs ≠ List.replicate p false := by
              intro h; simp [h] at ha
            simp [ha, hn]
      | true =>
          simp only [ite_true, PNP.FiniteDiagonal.decode]
          by_cases hs : i+1 < p
          · simp only [hs, ite_true]
            rw [ih (i+1) hs]
            cases hd : PNP.FiniteDiagonal.decode xs <;> simp [Nat.add_comm, Nat.add_left_comm]
          · simp only [hs, ite_false, read_sink, output_sink]
            cases hd : PNP.FiniteDiagonal.decode xs with
            | none => rfl
            | some q =>
                simp only [Option.map_some]
                have hn : ¬ i+(q.1+1)<p := by omega
                simp [hn]

def language (p : Nat) (v : List Bool) (xs : Word) : Bool :=
  match PNP.FiniteDiagonal.decode xs with
  | none => false
  | some q => if q.1 < p ∧ q.2 = p then bit v q.1 else false

theorem read_correct (p : Nat) (v : List Bool) (xs : Word) :
    output p v (read p 0 xs) = language p v xs := by
  by_cases hp : 0 < p
  · simpa [language] using read_prefix p v 0 hp xs
  · have he : p=0 := by omega
    subst p
    change output 0 v (read 0 (sink 0) xs) = _
    rw [read_sink, output_sink]
    unfold language
    cases PNP.FiniteDiagonal.decode xs <;> simp

theorem language_spec (p : Nat) (v : List Bool) (xs : Word) :
    language p v xs = true ↔ ∃ i < p,
      bit v i = true ∧ xs = List.replicate i true ++ List.replicate (p+1) false := by
  unfold language
  cases hd : PNP.FiniteDiagonal.decode xs with
  | none =>
      constructor
      · simp
      · rintro ⟨i, _, _, he⟩
        have hx : xs = PNP.FiniteDiagonal.encode (i,p) := he
        simp [hx] at hd
  | some q =>
      simp only []
      constructor
      · intro h
        split at h
        next hq =>
          refine ⟨q.1, hq.1, h, ?_⟩
          have hh := PNP.FiniteDiagonal.encode_decode xs q.1 q.2 hd
          simpa [PNP.FiniteDiagonal.encode, hq.2] using hh.symm
        next => simp at h
      · rintro ⟨i, hi, hv, he⟩
        have hx : xs = PNP.FiniteDiagonal.encode (i,p) := he
        have hq : q = (i,p) := by simpa [hx] using hd.symm
        subst q
        simp [hi, hv]

theorem advance_lt (p q : Nat) (b : Bool) : advance p q b < count p := by
  have hp := p_le_sink p
  unfold advance count
  split
  next hq =>
    cases b
    · simp only [Bool.false_eq_true, ite_false]
      exact (zeroState_lt p q 0 hq (Nat.zero_le _)).trans (Nat.lt_succ_self _)
    · simp only [ite_true]
      split <;> omega
  next =>
    split
    next hq =>
      cases b
      · simp only [Bool.false_eq_true, ite_false]
        split <;> omega
      · simp
    next => omega

/-- Exactly (p+1)^2 numerically indexed automaton states, including p=0. -/
def automaton (p : Nat) (v : List Bool) : DFA Bool (Fin (count p)) where
  step q b := ⟨advance p q.val b, advance_lt p q.val b⟩
  start := ⟨0, Nat.succ_pos _⟩
  accept := {q | output p v q.val = true}

theorem automaton_states (p : Nat) : Fintype.card (Fin (count p)) = (p+1)^2 := by
  simp [count_square]

theorem evalFrom_val (p : Nat) (v : List Bool) (q : Fin (count p)) (xs : Word) :
    ((automaton p v).evalFrom q xs).val = read p q.val xs := by
  induction xs generalizing q with
  | nil => rfl
  | cons b xs ih => exact ih ((automaton p v).step q b)

theorem automaton_accepts (p : Nat) (v : List Bool) (xs : Word) :
    xs ∈ (automaton p v).accepts ↔ language p v xs = true := by
  change output p v ((automaton p v).evalFrom (automaton p v).start xs).val = true ↔ _
  rw [evalFrom_val]
  exact congrArg (· = true) (read_correct p v xs) |>.to_iff

def row (p : Nat) (v : List Bool) (q : Nat) : List BinaryMachine.Instruction :=
  [(count p, if output p v q then 5 else 4),
   (advance p q false, 2), (advance p q true, 2)]

/-- The square many DFA rows in label order, followed by one explicit halt row.
The initial binary-machine label zero is already the automaton initial state. -/
def program (p : Nat) (v : List Bool) : BinaryMachine.Program :=
  ((List.range (count p)).map (row p v)) ++ [CodedTableMachine.haltRow]

@[simp] theorem program_length (p : Nat) (v : List Bool) :
    (program p v).length = count p + 1 := by simp [program]

@[simp] theorem program_row (p : Nat) (v : List Bool) (q : Nat) (hq : q<count p) :
    (program p v)[q]? = some (row p v q) := by
  simp [program, List.getElem?_append, hq]

@[simp] theorem program_halt (p : Nat) (v : List Bool) :
    (program p v)[count p]? = some CodedTableMachine.haltRow := by simp [program]

def final (p : Nat) (b : Bool) (left : List BinaryMachine.Symbol) : BinaryMachine.Config :=
  (count p, left, some b, [])

theorem step_read (p : Nat) (v : List Bool) (q : Nat) (hq : q<count p)
    (left : List BinaryMachine.Symbol) (b : Bool) (xs : Word) :
    BinaryMachine.step (program p v) (CodedTableMachine.reading q left (b::xs)) =
      some (CodedTableMachine.reading (advance p q b) (some b :: left) xs) := by
  have hlt (a : Bool) : advance p q a < count p + 1 := (advance_lt p q a).trans (Nat.lt_succ_self _)
  cases b <;>
    simp [BinaryMachine.step, BinaryMachine.lookup, CodedTableMachine.reading,
      program_row p v q hq, row, BinaryMachine.action, BinaryMachine.right, hlt]

theorem step_finish (p : Nat) (v : List Bool) (q : Nat) (hq : q<count p)
    (left : List BinaryMachine.Symbol) :
    BinaryMachine.step (program p v) (CodedTableMachine.reading q left []) =
      some (final p (output p v q) left) := by
  cases hb : output p v q <;>
    simp [BinaryMachine.step, BinaryMachine.lookup, CodedTableMachine.reading,
      program_row p v q hq, row, hb, BinaryMachine.action, BinaryMachine.write, final]

theorem final_output (p : Nat) (v : List Bool) (b : Bool) (left : List BinaryMachine.Symbol) :
    BinaryMachine.haltOutput (program p v) (final p b left) = some b := by
  unfold BinaryMachine.haltOutput BinaryMachine.lookup final
  simp only [program_halt, Option.bind_some]
  cases b <;> simp [CodedTableMachine.haltRow]

/-- Tape-zipper execution invariant with the exact number of real transitions. -/
theorem execution (p : Nat) (v : List Bool) (q : Nat) (hq : q<count p)
    (left : List BinaryMachine.Symbol) (xs : Word) :
    Executes (BinaryMachine.step (program p v)) (CodedTableMachine.reading q left xs)
      (xs.length + 1) (final p (output p v (read p q xs)) ((xs.map some).reverse ++ left)) := by
  induction xs generalizing q left with
  | nil =>
      simpa [read] using Executes.next (step_finish p v q hq left)
        (Executes.refl (final p (output p v q) left))
  | cons b xs ih =>
      have h := Executes.next (step_read p v q hq left b xs)
        (ih (advance p q b) (advance_lt p q b) (some b::left))
      simpa [read, List.reverse_cons, List.append_assoc] using h

theorem evaluate_correct (p : Nat) (v : List Bool) (xs : Word) (fuel : Nat)
    (hf : xs.length + 1 ≤ fuel) :
    BinaryMachine.evaluate (program p v) xs fuel = some (language p v xs) := by
  apply (BinaryMachine.evaluate_spec _ _ _ _).mpr
  refine ⟨xs.length+1, hf, final p (language p v xs) ((xs.map some).reverse ++ []), ?_,
    final_output p v _ _⟩
  simpa only [read_correct, CodedTableMachine.reading, BinaryMachine.initial] using execution p v 0 (Nat.succ_pos _) [] xs

theorem exact_runtime (p : Nat) (v : List Bool) (xs : Word) :
    HaltsIn (BinaryMachine.step (program p v)) (BinaryMachine.initial xs) (xs.length + 1) := by
  refine ⟨_, execution p v 0 (Nat.succ_pos _) [] xs, ?_⟩
  exact BinaryMachine.haltOutput_halts _ _ (final_output p v _ _)

/-- The numerical compiler is an executable definition; it needs no choice. -/
def compile (p : Nat) (v : List Bool) : Nat := Encodable.encode (program p v)

theorem compile_correct (p : Nat) (v : List Bool) (xs : Word) (fuel : Nat)
    (hf : xs.length + 1 ≤ fuel) :
    BinaryMachine.evalCode (compile p v) xs fuel = some (language p v xs) := by
  simpa [compile] using evaluate_correct p v xs fuel hf

theorem sink_primrec : Primrec sink :=
  Primrec.nat_mul.comp Primrec.id (Primrec.nat_add.comp Primrec.id (Primrec.const 2))

theorem count_primrec : Primrec count := Primrec.succ.comp sink_primrec

theorem zeroState_primrec : Primrec (fun a : Nat × Nat × Nat => zeroState a.1 a.2.1 a.2.2) :=
  Primrec.nat_add.comp
    (Primrec.nat_add.comp Primrec.fst
      (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd) (Primrec.succ.comp Primrec.fst)))
    (Primrec.snd.comp Primrec.snd)

theorem bit_primrec : Primrec₂ bit :=
  Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.fst Primrec.snd) (Primrec.const false)

theorem advance_primrec : Primrec (fun a : Nat × Nat × Bool => advance a.1 a.2.1 a.2.2) := by
  have hp : Primrec (fun a : Nat × Nat × Bool => a.1) := Primrec.fst
  have hq : Primrec (fun a : Nat × Nat × Bool => a.2.1) := Primrec.fst.comp Primrec.snd
  have hb : Primrec (fun a : Nat × Nat × Bool => a.2.2) := Primrec.snd.comp Primrec.snd
  have hs := sink_primrec.comp hp
  have hqs := Primrec.succ.comp hq
  have hmod := Primrec.nat_mod.comp (Primrec.nat_sub.comp hq hp) (Primrec.succ.comp hp)
  have hz := zeroState_primrec.comp (hp.pair (hq.pair (Primrec.const 0)))
  exact (Primrec.ite (Primrec.nat_lt.comp hq hp)
    (Primrec.cond hb (Primrec.ite (Primrec.nat_lt.comp hqs hp) hqs hs) hz)
    (Primrec.ite (Primrec.nat_lt.comp hq hs)
      (Primrec.cond hb hs (Primrec.ite (Primrec.nat_lt.comp hmod hp) hqs hs)) hs)).of_eq
    (by intro a; simp [advance, Bool.cond_eq_ite])

theorem output_primrec :
    Primrec (fun a : Nat × List Bool × Nat => output a.1 a.2.1 a.2.2) := by
  have hp : Primrec (fun a : Nat × List Bool × Nat => a.1) := Primrec.fst
  have hv : Primrec (fun a : Nat × List Bool × Nat => a.2.1) := Primrec.fst.comp Primrec.snd
  have hq : Primrec (fun a : Nat × List Bool × Nat => a.2.2) := Primrec.snd.comp Primrec.snd
  have hd := Primrec.nat_sub.comp hq hp
  have hps := Primrec.succ.comp hp
  exact Primrec.ite
    ((Primrec.nat_le.comp hp hq).and
      ((Primrec.nat_lt.comp hq (sink_primrec.comp hp)).and
        (Primrec.eq.comp (Primrec.nat_mod.comp hd hps) hp)))
    (bit_primrec.comp hv (Primrec.nat_div.comp hd hps)) (Primrec.const false)

theorem row_primrec : Primrec (fun a : Nat × List Bool × Nat => row a.1 a.2.1 a.2.2) := by
  have hp : Primrec (fun a : Nat × List Bool × Nat => a.1) := Primrec.fst
  have hq : Primrec (fun a : Nat × List Bool × Nat => a.2.2) := Primrec.snd.comp Primrec.snd
  have hblank := (count_primrec.comp hp).pair
    (Primrec.cond output_primrec (Primrec.const 5) (Primrec.const 4))
  have hzero := (advance_primrec.comp (hp.pair (hq.pair (Primrec.const false)))).pair (Primrec.const 2)
  have hone := (advance_primrec.comp (hp.pair (hq.pair (Primrec.const true)))).pair (Primrec.const 2)
  exact (Primrec.list_cons.comp hblank
    (Primrec.list_cons.comp hzero (Primrec.list_cons.comp hone (Primrec.const [])))).of_eq
    (by intro a; simp [row, Bool.cond_eq_ite])

theorem program_primrec : Primrec₂ program := by
  have hrows : Primrec (fun a : Nat × List Bool => (List.range (count a.1)).map (row a.1 a.2)) :=
    Primrec.list_map (Primrec.list_range.comp (count_primrec.comp Primrec.fst))
      (row_primrec.comp ((Primrec.fst.comp Primrec.fst).pair
        ((Primrec.snd.comp Primrec.fst).pair Primrec.snd))).to₂
  exact Primrec.list_append.comp hrows (Primrec.const [CodedTableMachine.haltRow])

/-- Joint primitive recursiveness of the actual numerical compiler, with no
compiler-existence assumption and no finite-state choice. -/
theorem compile_primrec : Primrec₂ compile := Primrec.encode.comp program_primrec

/-- Fully natural-number interface: malformed vector codes denote []. -/
def compileVectorCode (p v : Nat) : Nat :=
  compile p ((Encodable.decode (α := List Bool) v).getD [])

theorem compileVectorCode_primrec : Primrec₂ compileVectorCode :=
  compile_primrec.comp Primrec.fst
    (Primrec.option_getD.comp (Primrec.decode.comp Primrec.snd) (Primrec.const []))

@[simp] theorem compileVectorCode_encode (p : Nat) (v : List Bool) :
    compileVectorCode p (Encodable.encode v) = compile p v := by simp [compileVectorCode]

theorem compileVectorCode_correct (p : Nat) (v : List Bool) (xs : Word) (fuel : Nat)
    (hf : xs.length+1 ≤ fuel) :
    BinaryMachine.evalCode (compileVectorCode p (Encodable.encode v)) xs fuel =
      some (language p v xs) := by
  simpa using compile_correct p v xs fuel hf

end PNP.SquareCompiler
