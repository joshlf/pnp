import PNP.BinaryMachine
import PNP.SquareShell
import Mathlib.Logic.Equiv.List

/-!
# Direct Numerical Selected-List Decoding

Implements direct numerical indexing (`select`) into Mathlib's unchanged
`Encodable (List α)` numbering using `PNP.SquareShell.walk`, traversing only
the requested spine prefix. Zero encodes absence (`none`), and any present
payload `h` (including `0`) is returned as `h + 1`. Builds on `select` to
express `BinaryMachine` instruction lookup (`lookupCode`), outer-row presence
(`rowPresent`), and operational stepping/observation (`selectedStep`,
`selectedObserve`) directly over natural-number program codes.

## Scope and modeling boundaries
- The `visits`, `decoderVisits`, `shellWork`, and `decoderShellWork` functions
  count numerical list-cell tests and square-shell iterations, not physical
  Turing-machine transitions (physical costs are proved in
  `PNP.BinaryOptionalSelector` and `PNP.BinarySelectedDispatch`).
-/
namespace PNP.SelectedListDecoder

open Encodable PNP.BinaryMachine

/-- Directly selects the `index`-th entry of an `Encodable`-encoded list
without decoding unrelated entries or computing list length: returns `0` on
absence and `payload + 1` on presence. -/
def select : Nat → Nat → Nat
  | 0, _ => 0
  | code + 1, 0 => (SquareShell.walk code).1 + 1
  | code + 1, index + 1 => select (SquareShell.walk code).2 index

/-- Number of list-cell inspections performed by `select`, including the final
empty-cell check when absent. -/
def visits : Nat → Nat → Nat
  | 0, _ => 1
  | _ + 1, 0 => 1
  | code + 1, index + 1 => visits (SquareShell.walk code).2 index + 1

/-- Unfolding rule for Mathlib's `Encodable` list encoding on `h :: t`. -/
@[simp] theorem encode_cons {α : Type*} [Encodable α] (h : α) (t : List α) :
    encode (h :: t) = Nat.pair (encode h) (encode t) + 1 := rfl

/-- Exact agreement between `select (encode xs) i` and `encode (xs[i]?)` for
every `Encodable` element type `α`. -/
theorem select_encode {α : Type*} [Encodable α] (xs : List α) (i : Nat) :
    select (encode xs) i = encode (xs[i]?) := by
  induction i generalizing xs with
  | zero => cases xs <;> simp [select, SquareShell.walk_pair]
  | succ i ih => cases xs <;> simp [select, SquareShell.walk_pair, ih]

/-- Advancing along a nonempty list tail strictly decreases the encoded value. -/
theorem tail_lt (code : Nat) : (SquareShell.walk code).2 < code + 1 :=
  Nat.lt_succ_of_le (SquareShell.second_le code)

/-- Any selected code (including its `+ 1` presence offset) is bounded by the
containing list code. -/
theorem select_le (code i : Nat) : select code i ≤ code := by
  induction i generalizing code with
  | zero => cases code with
    | zero => simp [select]
    | succ code => simpa [select] using SquareShell.first_le code
  | succ i ih => cases code with
    | zero => simp [select]
    | succ code =>
        exact (ih (SquareShell.walk code).2).trans (Nat.le_of_lt (tail_lt code))

/-- Even for an arbitrarily large requested index `i`, `select` inspects at
most `code + 1` cells, preventing out-of-range indices from causing unbounded
traversal. -/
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

/-- `select` also halts after at most `i + 1` cell inspections. -/
theorem visits_le_index (code i : Nat) : visits code i ≤ i + 1 := by
  induction i generalizing code with
  | zero => cases code <;> simp [visits]
  | succ i ih => cases code with
    | zero => simp [visits]
    | succ code => simpa [visits] using Nat.add_le_add_right (ih (SquareShell.walk code).2) 1

/-- Single-step numerical tail extractor on `Encodable`-encoded lists (`0` maps
to `0`). -/
def tailCode (code : Nat) : Nat := if code = 0 then 0 else (SquareShell.walk (code - 1)).2

/-- `tailCode` on `encode xs` equals `encode xs.tail`. -/
@[simp] theorem tailCode_encode {α : Type*} [Encodable α] (xs : List α) :
    tailCode (encode xs) = encode xs.tail := by
  cases xs <;> simp [tailCode, SquareShell.walk_pair]

/-- Iterating `tailCode` `j` times on `encode xs` yields `encode (xs.drop j)`. -/
theorem tailCode_iterate_encode {α : Type*} [Encodable α] (xs : List α) (j : Nat) :
    tailCode^[j] (encode xs) = encode (xs.drop j) := by
  induction j generalizing xs with
  | zero => rfl
  | succ j ih =>
      rw [Function.iterate_succ_apply, tailCode_encode, ih]
      cases xs <;> simp

/-- Spine-traversal loop invariant: after `j ≤ i` tail steps, selecting index
`i - j` from the remaining code returns `encode (xs[i]?)`. -/
theorem select_loop_invariant {α : Type*} [Encodable α] (xs : List α) (i j : Nat)
    (h : j ≤ i) :
    select (tailCode^[j] (encode xs)) (i - j) = encode (xs[i]?) := by
  rw [tailCode_iterate_encode, select_encode, List.getElem?_drop, Nat.add_sub_of_le h]

/-- One step of spine advancement reduces `select (code + 1) (index + 1)` to
`select (tailCode (code + 1)) index`. -/
theorem select_advance (code index : Nat) :
    select (code + 1) (index + 1) = select (tailCode (code + 1)) index := by
  simp [select, tailCode]

/-- `select` is a primitive recursive binary function on `Nat`, proved
extensionally via `Denumerable.ofNat (List Nat)`. -/
theorem select_primrec : Primrec₂ select := by
  have h : Primrec (fun p : Nat × Nat =>
      encode ((Denumerable.ofNat (List Nat) p.1)[p.2]?)) :=
    Primrec.encode.comp (Primrec.list_getElem?.comp
      ((Primrec.ofNat (List Nat)).comp Primrec.fst) Primrec.snd)
  apply h.to₂.of_eq
  intro code index
  simpa using (select_encode (Denumerable.ofNat (List Nat) code) index).symm

/-- Nested two-level optional selection extracting the encoded instruction
(retaining its `+ 1` presence offset) at row `q`, cell `a` of program code `e`. -/
def instructionCode (e q a : Nat) : Nat :=
  match select e q with
  | 0 => 0
  | row + 1 => select row a

/-- Removes the presence offset of `instructionCode e q a` and unpairs the
resulting instruction `(nextState, opcode)` via `SquareShell.walk`. -/
def lookupCode (e q a : Nat) : Option Instruction :=
  match instructionCode e q a with
  | 0 => none
  | ins + 1 => some (SquareShell.walk ins)

/-- `instructionCode` on an encoded program agrees with `encode (lookup p q a)`. -/
theorem instructionCode_encode (p : Program) (q : Nat) (a : Symbol) :
    instructionCode (encode p) q (encode a) = encode (lookup p q a) := by
  rw [instructionCode, select_encode]
  cases hq : p[q]? with
  | none => simp [lookup, hq]
  | some row => simp [lookup, hq, select_encode]

/-- `lookupCode` on an encoded program recovers `lookup p q a` identically,
preserving `(nextLabel, opcode)` order and explicit zero halts. -/
theorem lookupCode_encode (p : Program) (q : Nat) (a : Symbol) :
    lookupCode (encode p) q (encode a) = lookup p q a := by
  unfold lookupCode
  rw [instructionCode_encode]
  cases hi : lookup p q a with
  | none => rfl
  | some ins =>
      rcases ins with ⟨next, op⟩
      simp [Encodable.encode_prod_val, SquareShell.walk_pair]

/-- Every natural number `e` round-trips through `decodeProgram` and `encode`. -/
theorem encode_decodeProgram (e : Nat) : encode (decodeProgram e) = e := by
  simp [decodeProgram, Denumerable.decode_eq_ofNat]

/-- `lookupCode e q (encode a)` equals `lookup (decodeProgram e) q a` for every
natural number `e`. -/
theorem lookupCode_eq (e q : Nat) (a : Symbol) :
    lookupCode e q (encode a) = lookup (decodeProgram e) q a := by
  simpa only [encode_decodeProgram] using lookupCode_encode (decodeProgram e) q a

/-- Boolean test for outer-row presence (`select e q != 0`), checking successor
range validity without inspecting any row contents. -/
def rowPresent (e q : Nat) : Bool := select e q != 0

/-- `rowPresent (encode p) q = true` holds iff `q < p.length`. -/
theorem rowPresent_encode (p : Program) (q : Nat) :
    rowPresent (encode p) q = true ↔ q < p.length := by
  simp only [rowPresent, bne_iff_ne, select_encode]
  cases hq : p[q]? with
  | none => simpa using (List.getElem?_eq_none_iff.mp hq).not_gt
  | some row =>
      have hb := (List.getElem?_eq_some_iff.mp hq).1
      simp [hb]

/-- `rowPresent e q = true` holds iff `q < (decodeProgram e).length`. -/
theorem rowPresent_eq (e q : Nat) :
    rowPresent e q = true ↔ q < (decodeProgram e).length := by
  simpa only [encode_decodeProgram] using rowPresent_encode (decodeProgram e) q

/-- The nested selected instruction code never exceeds the program code `e`. -/
theorem instructionCode_le (e q a : Nat) : instructionCode e q a ≤ e := by
  have hs := select_le e q
  unfold instructionCode
  cases h : select e q with
  | zero => simp
  | succ row =>
      simp only
      have hr := select_le row a
      omega

/-- Total numerical list-cell tests performed for row selection, cell
selection, and successor-row presence check in one dispatch. -/
def decoderVisits (e q a next : Nat) : Nat :=
  visits e q + (match select e q with | 0 => 0 | row + 1 => visits row a) +
    visits e next

/-- Linear upper bound `decoderVisits e q a next ≤ 3 * (e + 1)` independent of
the requested state indices `q` and `next`. -/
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

/-- Single-step machine transition defined directly over program code `e` using
`lookupCode` and `rowPresent`. -/
def selectedStep (e : Nat) (c : Config) : Option Config :=
  (lookupCode e c.1 (encode c.2.2.1)).bind fun ins =>
    if rowPresent e ins.1 then (action ins.2 c.2).map (ins.1, ·) else none

/-- Terminal halt-output observation defined directly over program code `e`,
deliberately ignoring successor validity when `op = 0`. -/
def selectedObserve (e : Nat) (c : Config) : Option Bool :=
  (lookupCode e c.1 (encode c.2.2.1)).bind fun ins =>
    if ins.2 = 0 then c.2.2.1 else none

/-- `selectedStep e c` agrees identically with `BinaryMachine.step (decodeProgram e) c`. -/
theorem selectedStep_eq (e : Nat) (c : Config) :
    selectedStep e c = step (decodeProgram e) c := by
  simp only [selectedStep, lookupCode_eq, rowPresent_eq, step]

/-- `selectedObserve e c` agrees identically with `haltOutput (decodeProgram e) c`. -/
theorem selectedObserve_eq (e : Nat) (c : Config) :
    selectedObserve e c = haltOutput (decodeProgram e) c := by
  simp only [selectedObserve, lookupCode_eq, haltOutput]

/-- Total square-shell walk steps invoked during `select code index` (numerical
work measure excluding physical head travel). -/
def shellWork : Nat → Nat → Nat
  | 0, _ => 0
  | code + 1, 0 => code
  | code + 1, index + 1 => code + shellWork (SquareShell.walk code).2 index

/-- Bounds `shellWork code i` by `code * visits code i`. -/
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

/-- Index-independent quadratic bound `shellWork code i ≤ code * (code + 1)`. -/
theorem shellWork_le_square (code i : Nat) : shellWork code i ≤ code * (code + 1) :=
  (shellWork_le code i).trans (Nat.mul_le_mul_left code (visits_le_code code i))

/-- Total square-shell iterations across row selection, cell selection,
instruction unpairing, and destination-row validation for one active dispatch. -/
def decoderShellWork (e q a next : Nat) : Nat :=
  shellWork e q +
    (match select e q with | 0 => 0 | row + 1 => shellWork row a) +
    (match instructionCode e q a with | 0 => 0 | ins + 1 => ins) +
    shellWork e next

/-- Quadratic upper bound `3 * e * (e + 1) + e` on numerical shell iterations
for one active dispatch (no physical machine cost is inferred here). -/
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

-- Empty selected rows remain present as destinations.
example : rowPresent (encode ([[]] : Program)) 0 = true := by decide
example : lookupCode (encode ([[]] : Program)) 0 0 = none := by decide
-- A present `(0,0)` instruction is distinct from a missing instruction.
example : instructionCode (encode ([[(0,0)]] : Program)) 0 0 = 1 := by
  simpa [lookup, Nat.pair] using instructionCode_encode ([[(0,0)]] : Program) 0 none
example : lookupCode (encode ([[(0,0)]] : Program)) 0 0 = some (0,0) := by
  simpa [lookup] using lookupCode_encode ([[(0,0)]] : Program) 0 none

end PNP.SelectedListDecoder
