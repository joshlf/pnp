import PNP.BinaryMachine

/-! A width-preserving, framed, counted binary decrement and zero test.
Every counted transition is one ordinary TM0 move or write. The two exits are
control labels: their rows may be supplied by a caller. -/
namespace PNP.BinaryCounter
open PNP.BinaryMachine PNP.ClockedSearch
set_option maxHeartbeats 1000000

abbrev enter : Nat := 0
abbrev borrow : Nat := 1
abbrev advance : Nat := 2
abbrev returning : Nat := 3
abbrev restore : Nat := 4
abbrev back : Nat := 5
abbrev positive : Nat := 6
abbrev zero : Nat := 7

/-- Rows are ordered blank/zero/one; opcodes are halt/L/R/write blank/zero/one.
The last two rows belong to the caller and are never executed by a call. -/
def programWithExits (positiveRow zeroRow : List BinaryMachine.Instruction) :
    BinaryMachine.Program :=
  [[(borrow, 2), (enter, 0), (enter, 0)],
   [(restore, 1), (advance, 5), (returning, 4)],
   [(borrow, 2), (borrow, 2), (borrow, 2)],
   [(positive, 3), (returning, 1), (returning, 1)],
   [(zero, 3), (restore, 0), (back, 4)],
   [(restore, 1), (restore, 1), (restore, 1)],
   positiveRow, zeroRow]

def haltRow : List BinaryMachine.Instruction := [(0, 0), (0, 0), (0, 0)]
def program : BinaryMachine.Program := programWithExits haltRow haltRow

/-- `l` is the reversed arbitrary left frame; `r` the arbitrary right frame.
The head is on the left delimiter, at the same absolute position on return. -/
def field (q : Nat) (l : List Symbol) (bits : Word) (r : List Symbol) : Config :=
  (q, l, none, bits.map some ++ none :: r)

/-- A forward cursor whose bit suffix is followed by the right delimiter. -/
def cursor (q : Nat) (l : List Symbol) (bits : Word) (r : List Symbol) : Config :=
  match bits with
  | [] => (q, l, none, r)
  | b :: bs => (q, l, some b, bs.map some ++ none :: r)

variable (pr zr : List BinaryMachine.Instruction)

private theorem enters (l : List Symbol) (bits : Word) (r : List Symbol) :
    step (programWithExits pr zr) (field enter l bits r) =
      some (cursor borrow (none :: l) bits r) := by
  cases bits <;> rfl

private theorem borrow_false (l : List Symbol) (bits : Word) (r : List Symbol) :
    step (programWithExits pr zr) (cursor borrow l (false :: bits) r) =
      some (cursor advance l (true :: bits) r) := rfl

private theorem advances (l : List Symbol) (bits : Word) (r : List Symbol) :
    step (programWithExits pr zr) (cursor advance l (true :: bits) r) =
      some (cursor borrow (some true :: l) bits r) := by
  cases bits <;> rfl

private theorem borrow_true (l : List Symbol) (bits : Word) (r : List Symbol) :
    step (programWithExits pr zr) (cursor borrow l (true :: bits) r) =
      some (cursor returning l (false :: bits) r) := rfl

private theorem return_bit (l : List Symbol) (b x : Bool) (bits : Word)
    (r : List Symbol) :
    step (programWithExits pr zr) (cursor returning (some x :: l) (b :: bits) r) =
      some (cursor returning l (x :: b :: bits) r) := by
  cases b <;> rfl

/-- The outward borrowing scan has changed exactly the passed zeros to ones. -/
theorem borrow_zeros (j : Nat) (l : List Symbol) (bits : Word) (r : List Symbol) :
    Executes (step (programWithExits pr zr))
      (cursor borrow l (List.replicate j false ++ bits) r) (2 * j)
      (cursor borrow (List.replicate j (some true) ++ l) bits r) := by
  induction j generalizing l with
  | zero =>
      simpa using (Executes.refl (step := step (programWithExits pr zr))
        (cursor borrow l bits r))
  | succ j ih =>
      have h := Executes.next (borrow_false pr zr l (List.replicate j false ++ bits) r)
        (Executes.next (advances pr zr l (List.replicate j false ++ bits) r)
          (ih (some true :: l)))
      have he : List.replicate j (some true) ++ some true :: l =
          List.replicate (j + 1) (some true) ++ l := by
        simp [List.replicate_succ', List.append_assoc]
      rw [he] at h
      simpa [List.replicate_succ, Nat.mul_add, Nat.add_assoc] using h

/-- A leftward scan returns all the way to the left delimiter and transfers
control by one delimiter-preserving write. -/
theorem return_scan (xs : Word) (l : List Symbol) (b : Bool) (bits : Word)
    (r : List Symbol) :
    Executes (step (programWithExits pr zr))
      (cursor returning (xs.map some ++ none :: l) (b :: bits) r)
      (xs.length + 2) (field positive l (xs.reverse ++ b :: bits) r) := by
  induction xs generalizing b bits with
  | nil =>
      have hm : step (programWithExits pr zr)
          (cursor returning (none :: l) (b :: bits) r) =
          some (field returning l (b :: bits) r) := by cases b <;> rfl
      have hw : step (programWithExits pr zr) (field returning l (b :: bits) r) =
          some (field positive l (b :: bits) r) := rfl
      exact Executes.next hm (Executes.next hw (Executes.refl _))
  | cons x xs ih =>
      have h := Executes.next (return_bit pr zr (xs.map some ++ none :: l) b x bits r)
        (ih x (b :: bits))
      simpa [List.reverse_cons, List.append_assoc, Nat.add_assoc] using h

/-- Concatenation retains the exact sum of physical transition counts. -/
theorem executes_trans {C : Type} {f : C → Option C} {a b c : C} {m n : Nat}
    (h : Executes f a m b) (k : Executes f b n c) : Executes f a (m + n) c := by
  induction h with
  | refl => simpa using k
  | next hs _ ih =>
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using (Executes.next hs (ih k))

/-- Exact positive call: the first one becomes zero, all lower zeros become
ones, and the arbitrary tape frames and both delimiters are preserved. -/
theorem positive_executes (j : Nat) (u : Word) (l r : List Symbol) :
    Executes (step (programWithExits pr zr))
      (field enter l (List.replicate j false ++ true :: u) r) (3 * j + 4)
      (field positive l (List.replicate j true ++ false :: u) r) := by
  have hb := borrow_zeros pr zr j (none :: l) (true :: u) r
  have hw := borrow_true pr zr (List.replicate j (some true) ++ none :: l) u r
  have hr := return_scan pr zr (List.replicate j true) l false u r
  simp only [List.map_replicate, List.length_replicate, List.reverse_replicate] at hr
  have hh := Executes.next (enters pr zr l (List.replicate j false ++ true :: u) r)
    (executes_trans hb (Executes.next hw hr))
  convert hh using 1
  omega

/-- Restore the modified low-order prefix. Each one costs a write and a move;
the last write preserves the left delimiter and transfers control to `zero`. -/
theorem restore_scan (j : Nat) (l suffix : List Symbol) :
    Executes (step (programWithExits pr zr))
      (restore, List.replicate j (some true) ++ none :: l, some true, suffix)
      (2 * j + 3)
      (zero, l, none, List.replicate (j + 1) (some false) ++ suffix) := by
  induction j generalizing suffix with
  | zero =>
      exact Executes.next (show step (programWithExits pr zr)
          (restore, [none] ++ l, some true, suffix) =
          some (back, none :: l, some false, suffix) from rfl)
        (Executes.next (show step (programWithExits pr zr)
            (back, none :: l, some false, suffix) =
            some (restore, l, none, some false :: suffix) from rfl)
          (Executes.next (show step (programWithExits pr zr)
              (restore, l, none, some false :: suffix) =
              some (zero, l, none, some false :: suffix) from rfl)
            (Executes.refl _)))
  | succ j ih =>
      have hw : step (programWithExits pr zr)
          (restore, List.replicate (j + 1) (some true) ++ none :: l, some true, suffix) =
          some (back, List.replicate (j + 1) (some true) ++ none :: l,
            some false, suffix) := rfl
      have hm : step (programWithExits pr zr)
          (back, List.replicate (j + 1) (some true) ++ none :: l, some false, suffix) =
          some (restore, List.replicate j (some true) ++ none :: l,
            some true, some false :: suffix) := rfl
      have h := Executes.next hw (Executes.next hm (ih (some false :: suffix)))
      have he : List.replicate (j + 1) (some false) ++ some false :: suffix =
          List.replicate (j + 1 + 1) (some false) ++ suffix := by
        simp [List.replicate_succ', List.append_assoc]
      rw [he] at h
      simpa [Nat.mul_add, Nat.add_assoc] using h

/-- Exact zero call, including restoration of every changed bit. This also
holds for the empty field, although ordinary counters use positive width. -/
theorem zero_executes (n : Nat) (l r : List Symbol) :
    Executes (step (programWithExits pr zr))
      (field enter l (List.replicate n false) r) (4 * n + 3)
      (field zero l (List.replicate n false) r) := by
  have hb := borrow_zeros pr zr n (none :: l) [] r
  simp only [List.append_nil] at hb
  cases n with
  | zero =>
      have hm : step (programWithExits pr zr) (cursor borrow (none :: l) [] r) =
          some (field restore l [] r) := rfl
      have hw : step (programWithExits pr zr) (field restore l [] r) =
          some (field zero l [] r) := rfl
      exact Executes.next (enters pr zr l [] r)
        (Executes.next hm (Executes.next hw (Executes.refl _)))
  | succ n =>
      have hm : step (programWithExits pr zr)
          (cursor borrow (List.replicate (n + 1) (some true) ++ none :: l) [] r) =
          some (restore, List.replicate n (some true) ++ none :: l, some true,
            none :: r) := rfl
      have hr := restore_scan pr zr n l (none :: r)
      have h := Executes.next (enters pr zr l (List.replicate (n + 1) false) r)
        (executes_trans hb (Executes.next hm hr))
      simp only [field, List.map_replicate] at h ⊢
      convert h using 1
      omega

/-- Little-endian interpretation, allowing arbitrarily many high-order zeros. -/
def value : Word → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * value bs

@[simp] theorem value_replicate_false (n : Nat) : value (List.replicate n false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, value, ih]

theorem value_eq_zero_iff (bits : Word) :
    value bits = 0 ↔ bits = List.replicate bits.length false := by
  induction bits with
  | nil => simp [value]
  | cons b bits ih =>
      cases b <;> simp [value, List.replicate_succ, ih]

/-- A positive field has a first one, after a uniquely determined low zero run. -/
theorem positive_shape (bits : Word) (h : 0 < value bits) :
    ∃ j u, bits = List.replicate j false ++ true :: u := by
  induction bits with
  | nil => simp [value] at h
  | cons b bits ih =>
      cases b with
      | false =>
          obtain ⟨j, u, hu⟩ := ih (by simpa [value] using h)
          exact ⟨j + 1, u, by simp [List.replicate_succ, hu]⟩
      | true => exact ⟨0, bits, rfl⟩

/-- The syntactic borrowing transformation decreases the interpreted value
by exactly one, including noncanonical representations with leading zeros. -/
theorem positive_value (j : Nat) (u : Word) :
    value (List.replicate j true ++ false :: u) + 1 =
      value (List.replicate j false ++ true :: u) := by
  induction j with
  | zero => simp [value, Nat.add_comm]
  | succ j ih =>
      simp only [List.replicate_succ, List.cons_append, value, Bool.false_eq_true,
        ↓reduceIte] at *
      omega

@[simp] theorem positive_width (j : Nat) (u : Word) :
    (List.replicate j true ++ false :: u).length =
      (List.replicate j false ++ true :: u).length := by simp

theorem positive_count_le (j : Nat) (u : Word) :
    3 * j + 4 ≤ 4 * (List.replicate j false ++ true :: u).length + 3 := by
  simp only [List.length_append, List.length_replicate, List.length_cons]
  omega

/-- Number of one bits, used only as a potential for actual transition costs. -/
def ones : Word → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + ones bs

theorem ones_positive_input (j : Nat) (u : Word) :
    ones (List.replicate j false ++ true :: u) = 1 + ones u := by
  induction j <;> simp_all [List.replicate_succ, ones]

theorem ones_positive_output (j : Nat) (u : Word) :
    ones (List.replicate j true ++ false :: u) = j + ones u := by
  induction j with
  | zero => simp [ones]
  | succ j ih =>
      simp only [List.replicate_succ, List.cons_append, ones, ↓reduceIte, ih]
      omega

/-- The exact cost/potential identity behind the amortized countdown bound. -/
theorem positive_potential_identity (j : Nat) (u : Word) :
    (3 * j + 4) + 3 * ones (List.replicate j false ++ true :: u) =
      7 + 3 * ones (List.replicate j true ++ false :: u) := by
  rw [ones_positive_input, ones_positive_output]
  omega

/-- Tape symbol at a signed offset from the current head. -/
def cell (t : TapeData) : Int → Symbol
  | .ofNat 0 => t.2.1
  | .ofNat (n + 1) => t.2.2[n]?.getD none
  | .negSucc n => t.1[n]?.getD none

/-- Every tape cell outside the counter-bit offsets `1,...,bits.length` is
unchanged. In particular both delimiters and both arbitrary frames agree. -/
theorem field_frame (q q' : Nat) (l r : List Symbol) (bits out : Word)
    (hw : out.length = bits.length) (i : Int)
    (hi : i ≤ 0 ∨ (bits.length : Int) < i) :
    cell (field q l bits r).2 i = cell (field q' l out r).2 i := by
  cases i with
  | negSucc n => rfl
  | ofNat n =>
      cases n with
      | zero => rfl
      | succ n =>
          change (↑(n + 1) : Int) ≤ 0 ∨ (bits.length : Int) < ↑(n + 1) at hi
          have hn : bits.length ≤ n := by omega
          have ho : out.length ≤ n := by omega
          change (bits.map some ++ none :: r)[n]?.getD none =
            (out.map some ++ none :: r)[n]?.getD none
          rw [List.getElem?_append_right (by simpa using hn),
            List.getElem?_append_right (by simpa using ho)]
          simp only [List.length_map, hw]

/-- Complete call specification with a uniform width bound and unchanged
surroundings. The two exit rows can contain arbitrary caller instructions. -/
theorem call_spec (bits : Word) (l r : List Symbol) :
    ∃ q out t, Executes (step (programWithExits pr zr)) (field enter l bits r) t
      (field q l out r) ∧ t ≤ 4 * bits.length + 3 ∧ out.length = bits.length ∧
      ((q = positive ∧ 0 < value bits ∧ value out + 1 = value bits) ∨
        (q = zero ∧ value bits = 0 ∧ out = bits)) := by
  by_cases hz : value bits = 0
  · have he := (value_eq_zero_iff bits).mp hz
    refine ⟨zero, bits, 4 * bits.length + 3, ?_, le_rfl, rfl, Or.inr ⟨rfl, hz, rfl⟩⟩
    convert zero_executes pr zr bits.length l r using 1 <;> rw [← he]
  · have hp : 0 < value bits := by omega
    obtain ⟨j, u, rfl⟩ := positive_shape bits hp
    exact ⟨positive, List.replicate j true ++ false :: u, 3 * j + 4,
      positive_executes pr zr j u l r, positive_count_le j u, positive_width j u,
      Or.inl ⟨rfl, hp, positive_value j u⟩⟩

/-- Exact transition count in Mathlib's TM0 semantics, with composable exits. -/
theorem positive_actual_moves (j : Nat) (u : Word) (l r : List Symbol) :
    Executes (Turing.TM0.step (machine (programWithExits pr zr)))
      (toConfig (field enter l (List.replicate j false ++ true :: u) r)) (3 * j + 4)
      (toConfig (field positive l (List.replicate j true ++ false :: u) r)) :=
  executes_toTM0 _ (positive_executes pr zr j u l r)

/-- The zero branch includes all restoring writes in the physical TM0 count. -/
theorem zero_actual_moves (n : Nat) (l r : List Symbol) :
    Executes (Turing.TM0.step (machine (programWithExits pr zr)))
      (toConfig (field enter l (List.replicate n false) r)) (4 * n + 3)
      (toConfig (field zero l (List.replicate n false) r)) :=
  executes_toTM0 _ (zero_executes pr zr n l r)

/-- The complete arithmetic and frame contract is witnessed by actual ordinary
TM0 transitions, for any two caller-owned exit rows. -/
theorem actual_call_spec (bits : Word) (l r : List Symbol) :
    ∃ q out t,
      Executes (Turing.TM0.step (machine (programWithExits pr zr)))
        (toConfig (field enter l bits r)) t (toConfig (field q l out r)) ∧
      t ≤ 4 * bits.length + 3 ∧ out.length = bits.length ∧
      (∀ i : Int, i ≤ 0 ∨ (bits.length : Int) < i →
        cell (field enter l bits r).2 i = cell (field q l out r).2 i) ∧
      ((q = positive ∧ 0 < value bits ∧ value out + 1 = value bits) ∨
        (q = zero ∧ value bits = 0 ∧ out = bits)) := by
  obtain ⟨q, out, t, he, ht, hw, hs⟩ := call_spec pr zr bits l r
  exact ⟨q, out, t, executes_toTM0 _ he, ht, hw,
    fun i hi => field_frame enter q l r bits out hw i hi, hs⟩

@[simp] theorem positive_halts (l r : List Symbol) (bits : Word) :
    step program (field positive l bits r) = none := rfl

@[simp] theorem zero_halts (l r : List Symbol) (bits : Word) :
    step program (field zero l bits r) = none := rfl

/-- For the standalone version only, the exits halt. The bounded runner then
reports exactly the counted call, for every sufficient fuel budget. -/
theorem positive_runtime (j : Nat) (u : Word) (l r : List Symbol) (fuel : Nat)
    (hf : 3 * j + 4 ≤ fuel) :
    boundedRun program fuel (field enter l (List.replicate j false ++ true :: u) r) =
      (field positive l (List.replicate j true ++ false :: u) r, 3 * j + 4) := by
  rw [boundedRun_eq]
  exact run_of_executes_to_halt _ (positive_executes haltRow haltRow j u l r)
    (positive_halts l r _) fuel hf

theorem zero_runtime (n : Nat) (l r : List Symbol) (fuel : Nat)
    (hf : 4 * n + 3 ≤ fuel) :
    boundedRun program fuel (field enter l (List.replicate n false) r) =
      (field zero l (List.replicate n false) r, 4 * n + 3) := by
  rw [boundedRun_eq]
  exact run_of_executes_to_halt _ (zero_executes haltRow haltRow n l r)
    (zero_halts l r _) fuel hf

/-- Returning at a blank delimiter is a control exit, not a Boolean answer. -/
@[simp] theorem exit_has_no_boolean_output (q : Nat) (l r : List Symbol) (bits : Word) :
    haltOutput program (field q l bits r) = none := by
  unfold haltOutput field
  cases lookup program q none with
  | none => rfl
  | some ins =>
      simp only [Option.bind_some]
      split <;> rfl

end PNP.BinaryCounter
