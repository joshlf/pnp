import PNP.BinaryMachine
import PNP.SquareShell
import Mathlib.Logic.Equiv.List

/-!
Direct numerical selected-list decoding for the unchanged `Encodable` code.
Only the requested list spine is traversed. Zero means absence; a present
payload `h`, including zero, is returned as `h + 1`. The work counters below
count list tests and projections, not physical Turing-machine transitions.
-/
namespace PNP.SelectedListDecoder

open Encodable PNP.BinaryMachine

/-- Select a list entry without decoding other entries or computing length. -/
def select : Nat → Nat → Nat
  | 0, _ => 0
  | code + 1, 0 => (SquareShell.walk code).1 + 1
  | code + 1, index + 1 => select (SquareShell.walk code).2 index

/-- Number of visited list cells, including the final empty-cell test if any. -/
def visits : Nat → Nat → Nat
  | 0, _ => 1
  | _ + 1, 0 => 1
  | code + 1, index + 1 => visits (SquareShell.walk code).2 index + 1

@[simp] theorem encode_cons {α : Type*} [Encodable α] (h : α) (t : List α) :
    encode (h :: t) = Nat.pair (encode h) (encode t) + 1 := rfl

/-- The optional selector uses exactly the source library's list numbering. -/
theorem select_encode {α : Type*} [Encodable α] (xs : List α) (i : Nat) :
    select (encode xs) i = encode (xs[i]?) := by
  induction i generalizing xs with
  | zero => cases xs <;> simp [select, SquareShell.walk_pair]
  | succ i ih => cases xs <;> simp [select, SquareShell.walk_pair, ih]

/-- Every followed tail strictly decreases its numerical code. -/
theorem tail_lt (code : Nat) : (SquareShell.walk code).2 < code + 1 :=
  Nat.lt_succ_of_le (SquareShell.second_le code)

/-- A returned present code, including its presence offset, never exceeds
its containing nonempty list code. -/
theorem select_le (code i : Nat) : select code i ≤ code := by
  induction i generalizing code with
  | zero => cases code with
    | zero => simp [select]
    | succ code => simpa [select] using SquareShell.first_le code
  | succ i ih => cases code with
    | zero => simp [select]
    | succ code =>
        exact (ih (SquareShell.walk code).2).trans (Nat.le_of_lt (tail_lt code))

/-- Even an arbitrarily large requested index visits at most `code + 1`
cells. Thus out-of-range labels cannot cause an index-sized traversal. -/
theorem visits_le_code (code i : Nat) : visits code i ≤ code + 1 := by
  induction i generalizing code with
  | zero => cases code <;> simp [visits]
  | succ i ih => cases code with
    | zero => simp [visits]
    | succ code =>
        have h := ih (SquareShell.walk code).2
        have ht := SquareShell.second_le code
        simp only [visits]
        omega

/-- The selector also stops after at most the requested index plus one tests. -/
theorem visits_le_index (code i : Nat) : visits code i ≤ i + 1 := by
  induction i generalizing code with
  | zero => cases code <;> simp [visits]
  | succ i ih => cases code with
    | zero => simp [visits]
    | succ code => simpa [visits] using Nat.add_le_add_right (ih (SquareShell.walk code).2) 1

/-- Iterated tails are the original list with a prefix removed. -/
def tailCode (code : Nat) : Nat := if code = 0 then 0 else (SquareShell.walk (code - 1)).2

@[simp] theorem tailCode_encode {α : Type*} [Encodable α] (xs : List α) :
    tailCode (encode xs) = encode xs.tail := by
  cases xs <;> simp [tailCode, SquareShell.walk_pair]

/-- The exact code component of the selected-spine loop invariant. -/
theorem tailCode_iterate_encode {α : Type*} [Encodable α] (xs : List α) (j : Nat) :
    tailCode^[j] (encode xs) = encode (xs.drop j) := by
  induction j generalizing xs with
  | zero => rfl
  | succ j ih =>
      rw [Function.iterate_succ_apply, tailCode_encode, ih]
      cases xs <;> simp

/-- At a loop boundary after `j ≤ i` advances, dropping `j` cells and
subtracting `j` from the index preserves the selected result. -/
theorem select_loop_invariant {α : Type*} [Encodable α] (xs : List α) (i j : Nat)
    (h : j ≤ i) :
    select (tailCode^[j] (encode xs)) (i - j) = encode (xs[i]?) := by
  rw [tailCode_iterate_encode, select_encode, List.getElem?_drop, Nat.add_sub_of_le h]

/-- One loop advance preserves the requested selected entry. -/
theorem select_advance (code index : Nat) :
    select (code + 1) (index + 1) = select (tailCode (code + 1)) index := by
  simp [select, tailCode]

/-- A selector expressed through the standard list type is primitive recursive;
this is an extensional proof about the concrete spine-traversal function. -/
theorem select_primrec : Primrec₂ select := by
  have h : Primrec (fun p : Nat × Nat =>
      encode ((Denumerable.ofNat (List Nat) p.1)[p.2]?)) :=
    Primrec.encode.comp (Primrec.list_getElem?.comp
      ((Primrec.ofNat (List Nat)).comp Primrec.fst) Primrec.snd)
  apply h.to₂.of_eq
  intro code index
  simpa using (select_encode (Denumerable.ofNat (List Nat) code) index).symm

/-- Two optional list selections. A present instruction remains encoded with
its presence offset; its payload is unpaired only after removing that offset. -/
def instructionCode (e q a : Nat) : Nat :=
  match select e q with
  | 0 => 0
  | row + 1 => select row a

/-- The third operation splits an instruction payload, without another
list-cell predecessor adjustment. -/
def lookupCode (e q a : Nat) : Option Instruction :=
  match instructionCode e q a with
  | 0 => none
  | ins + 1 => some (SquareShell.walk ins)

/-- Two selectors agree exactly with row/cell optional lookup. -/
theorem instructionCode_encode (p : Program) (q : Nat) (a : Symbol) :
    instructionCode (encode p) q (encode a) = encode (lookup p q a) := by
  rw [instructionCode, select_encode]
  cases hq : p[q]? with
  | none => simp [lookup, hq]
  | some row => simp [lookup, hq, select_encode]

/-- Decoding preserves `(nextLabel, opcode)` order and explicit zero halts. -/
theorem lookupCode_encode (p : Program) (q : Nat) (a : Symbol) :
    lookupCode (encode p) q (encode a) = lookup p q a := by
  unfold lookupCode
  rw [instructionCode_encode]
  cases hi : lookup p q a with
  | none => rfl
  | some ins =>
      rcases ins with ⟨next, op⟩
      simp [Encodable.encode_prod_val, SquareShell.walk_pair]

/-- Every natural is a program code under the unchanged enumeration. -/
theorem encode_decodeProgram (e : Nat) : encode (decodeProgram e) = e := by
  simp [decodeProgram, Denumerable.decode_eq_ofNat]

/-- Agreement for all program numbers, not only explicitly encoded tables. -/
theorem lookupCode_eq (e q : Nat) (a : Symbol) :
    lookupCode e q (encode a) = lookup (decodeProgram e) q a := by
  simpa only [encode_decodeProgram] using lookupCode_encode (decodeProgram e) q a

/-- Active successor validity needs only outer-row presence. The payload may
be zero, meaning a present empty row, and no successor cells are inspected. -/
def rowPresent (e q : Nat) : Bool := select e q != 0

theorem rowPresent_encode (p : Program) (q : Nat) :
    rowPresent (encode p) q = true ↔ q < p.length := by
  simp only [rowPresent, bne_iff_ne, select_encode]
  cases hq : p[q]? with
  | none => simpa using (List.getElem?_eq_none_iff.mp hq).not_gt
  | some row =>
      have hb := (List.getElem?_eq_some_iff.mp hq).1
      simp [hb]

theorem rowPresent_eq (e q : Nat) :
    rowPresent e q = true ↔ q < (decodeProgram e).length := by
  simpa only [encode_decodeProgram] using rowPresent_encode (decodeProgram e) q

/-- Both nested selected codes stay below the original program number. -/
theorem instructionCode_le (e q a : Nat) : instructionCode e q a ≤ e := by
  have hs := select_le e q
  unfold instructionCode
  cases h : select e q with
  | zero => simp
  | succ row =>
      simp only
      have hr := select_le row a
      omega

/-- List tests for selected row, selected cell, and successor-row presence.
This is a numerical work count; it excludes physical projection and travel. -/
def decoderVisits (e q a next : Nat) : Nat :=
  visits e q + (match select e q with | 0 => 0 | row + 1 => visits row a) +
    visits e next

theorem decoderVisits_le (e q a next : Nat) : decoderVisits e q a next ≤ 3 * (e + 1) := by
  have hq := visits_le_code e q
  have hn := visits_le_code e next
  have hs := select_le e q
  unfold decoderVisits
  cases h : select e q with
  | zero => simp only; omega
  | succ row =>
      simp only
      have ha := visits_le_code row a
      omega

/-- Active transitions validate destinations with outer-row presence alone. -/
def selectedStep (e : Nat) (c : Config) : Option Config :=
  (lookupCode e c.1 (encode c.2.2.1)).bind fun ins =>
    if rowPresent e ins.1 then (action ins.2 c.2).map (ins.1, ·) else none

/-- Observing opcode zero deliberately does not inspect its successor. -/
def selectedObserve (e : Nat) (c : Config) : Option Bool :=
  (lookupCode e c.1 (encode c.2.2.1)).bind fun ins =>
    if ins.2 = 0 then c.2.2.1 else none

theorem selectedStep_eq (e : Nat) (c : Config) :
    selectedStep e c = step (decodeProgram e) c := by
  simp only [selectedStep, lookupCode_eq, rowPresent_eq, step]

theorem selectedObserve_eq (e : Nat) (c : Config) :
    selectedObserve e c = haltOutput (decodeProgram e) c := by
  simp only [selectedObserve, lookupCode_eq, haltOutput]

/-- Number of square-shell successor operations invoked during selected
list traversal. Arithmetic tests and head travel are not charged here. -/
def shellWork : Nat → Nat → Nat
  | 0, _ => 0
  | code + 1, 0 => code
  | code + 1, index + 1 => code + shellWork (SquareShell.walk code).2 index

theorem shellWork_le (code i : Nat) : shellWork code i ≤ code * visits code i := by
  induction i generalizing code with
  | zero => cases code <;> simp [shellWork, visits]
  | succ i ih => cases code with
    | zero => simp [shellWork]
    | succ code =>
      have hi := ih (SquareShell.walk code).2
      have hm := Nat.mul_le_mul_right (visits (SquareShell.walk code).2 i)
        (Nat.le_of_lt (tail_lt code))
      simp only [shellWork, visits]
      simp only [Nat.mul_add, Nat.mul_one]
      omega

/-- A coarse bound independent of the requested index. -/
theorem shellWork_le_square (code i : Nat) : shellWork code i ≤ code * (code + 1) :=
  (shellWork_le code i).trans (Nat.mul_le_mul_left code (visits_le_code code i))

/-- Shell iterations for the row selection, cell selection, instruction
split, and destination-row selection in one numerical active dispatch. -/
def decoderShellWork (e q a next : Nat) : Nat :=
  shellWork e q +
    (match select e q with | 0 => 0 | row + 1 => shellWork row a) +
    (match instructionCode e q a with | 0 => 0 | ins + 1 => ins) +
    shellWork e next

/-- Numerical decoder arithmetic requires at most a quadratic number of
shell iterations in the unary program-code size; no physical cost is inferred. -/
theorem decoderShellWork_le (e q a next : Nat) :
    decoderShellWork e q a next ≤ 3 * e * (e + 1) + e := by
  have hq := shellWork_le_square e q
  have hn := shellWork_le_square e next
  have hs := select_le e q
  have hj := instructionCode_le e q a
  have hr : (match select e q with | 0 => 0 | row + 1 => shellWork row a) ≤ e * (e + 1) := by
    cases h : select e q with
    | zero => simp
    | succ row =>
      simp only
      have ha := shellWork_le_square row a
      have he : row ≤ e := by omega
      exact ha.trans (Nat.mul_le_mul he (Nat.add_le_add_right he 1))
  have hi : (match instructionCode e q a with | 0 => 0 | ins + 1 => ins) ≤ e := by
    cases h : instructionCode e q a <;> simp only <;> omega
  unfold decoderShellWork
  simp only [Nat.mul_assoc]
  omega

/-- Empty selected rows remain present as destinations. -/
example : rowPresent (encode ([[]] : Program)) 0 = true := by decide
example : lookupCode (encode ([[]] : Program)) 0 0 = none := by decide
/-- A present `(0,0)` instruction is distinct from a missing instruction. -/
example : instructionCode (encode ([[(0,0)]] : Program)) 0 0 = 1 := by
  simpa [lookup, Nat.pair] using instructionCode_encode ([[(0,0)]] : Program) 0 none
example : lookupCode (encode ([[(0,0)]] : Program)) 0 0 = some (0,0) := by
  simpa [lookup] using lookupCode_encode ([[(0,0)]] : Program) 0 none

end PNP.SelectedListDecoder
