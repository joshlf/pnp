import PNP.ArithmeticRectangularArithmetic

/-!
# Arithmetized Rectangular Program Table Construction (`PNP.ArithmeticRectangularRows`)

This module builds the cons-coded `BinaryMachine.Program` table `compile p v`
for the rectangular DFA of `ArithmeticRectangularArithmetic` inside any `IΣ₁`
model `V`:

- Each active row `q < count p` (`activeRow p v q`) contains three instructions
  indexed by tape symbol tag `{0, 1, 2}`:
  - on blank `0`: write `true` (opcode `5`) if `output p v q = 1` else `false`
    (opcode `4`), and transition to halt state `count p`;
  - on `false` (`1`): move right (opcode `2`) to `advance p q 0`;
  - on `true` (`2`): move right (opcode `2`) to `advance p q 1`.
- Row `count p` is `haltRow = ?[0, 0, 0]`, encoding explicit halt (`op = 0`) on
  all three tape symbols.
- `scan p v r` prepends rows backward from `count p` down to `0` by `IΣ₁`
  primitive recursion, so `compile p v = scan p v (count p + 1)` has length
  `count p + 1` and exact instruction lookup formulas (`instruction_blank`,
  `instruction_false`, `instruction_true`, `instruction_halt`).
-/
namespace PNP.ArithmeticRectangularRows
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PNP.ArithmeticCoding PNP.ArithmeticMachine
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- Terminal program row `?[0, 0, 0]`: three present instructions (one per
tape symbol `0, 1, 2`), each having packed `(nextLabel = 0, opcode = 0)`
(explicit halt). -/
noncomputable def haltRow : V := ?[0,0,0]

/-- Active state row for control label `q < count p`: blank writes the output
bit (`5` for `true`, `4` for `false`) and enters halt state `count p`, while
`false` (`1`) and `true` (`2`) move right (`2`) to `advance p q 0` and
`advance p q 1`. -/
noncomputable def activeRow (p v q : V) : V :=
  ?[⟪count p, if output p v q=1 then 5 else 4⟫,
    ⟪advance p q 0, 2⟫, ⟪advance p q 1, 2⟫]

/-- Row `q` of the compiled rectangular table: `activeRow p v q` for
`q < count p`, and `haltRow` otherwise. -/
noncomputable def row (p v q : V) : V := if q<count p then activeRow p v q else haltRow

/-- `𝚺ᴬ₁` graph formula defining the constant `haltRow`. -/
def haltRowDef : 𝚺ᴬ₁.Semisentence 1 := .mkSigma
  “z. ∃ s, !adjoinDef s 0 0 ∧ ∃ t, !adjoinDef t 0 s ∧ !adjoinDef z 0 t”
instance haltRow_defined : 𝚺ᴬ₁.DefinedFunction (fun _ : Fin 0 → V => (haltRow : V)) haltRowDef :=
  .mk fun _ => by simp [haltRowDef, haltRow]

/-- `𝚺ᴬ₁` graph formula defining `z = activeRow p v q`. -/
def activeRowDef : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “z p v q. ∃ n, !countDef n p ∧ ∃ b, !outputDef b p v q ∧
    ∃ f, !advanceDef f p q 0 ∧ ∃ t, !advanceDef t p q 1 ∧
    ∃ op, ((b=1 ∧ op=5) ∨ (b≠1 ∧ op=4)) ∧
    ∃ a, !pairDef a n op ∧ ∃ c, !pairDef c f 2 ∧ ∃ d, !pairDef d t 2 ∧
    ∃ ds, !adjoinDef ds d 0 ∧ ∃ cs, !adjoinDef cs c ds ∧ !adjoinDef z a cs”
instance activeRow_defined : 𝚺ᴬ₁-Function₃[V] activeRow via activeRowDef := .mk fun _ => by
  simp [activeRowDef, activeRow, numeral_eq_natCast]
  split_ifs <;> simp_all
instance activeRow_definable : 𝚺ᴬ₁-Function₃[V] activeRow := activeRow_defined.to_definable

/-- `𝚺ᴬ₁` graph formula defining `z = row p v q`. -/
def rowDef : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “z p v q. ∃ n, !countDef n p ∧
    ((q<n ∧ !activeRowDef z p v q) ∨ (¬q<n ∧ !haltRowDef z))”
instance row_defined : 𝚺ᴬ₁-Function₃[V] row via rowDef := .mk fun _ => by
  simp [rowDef, row]
  split_ifs <;> simp_all only [← not_lt] <;> tauto
instance row_definable : 𝚺ᴬ₁-Function₃[V] row := row_defined.to_definable

/-- `haltRow` has 3 symbol entries. -/
@[simp] theorem haltRow_length : len (haltRow : V)=3 := by simp [haltRow, one_add_one_eq_two, two_add_one_eq_three]

/-- Every `activeRow p v q` has 3 symbol entries. -/
@[simp] theorem activeRow_length (p v q : V) : len (activeRow p v q)=3 := by simp [activeRow, one_add_one_eq_two, two_add_one_eq_three]

/-- Every `row p v q` has 3 symbol entries. -/
@[simp] theorem row_length (p v q : V) : len (row p v q)=3 := by unfold row; split_ifs <;> simp

/-- Primitive-recursive blueprint accumulating program rows backward from
`count p` down to `0` so that after `count p + 1` steps all active rows and the
final `haltRow` are present in index order. -/
def scanBlueprint : PR.Blueprint 2 where
  zero := .mkSigma “z p v. z=0”
  succ := .mkSigma “u z i p v. ∃ n, !countDef n p ∧
    ((i<n+1 ∧ ∃ q, !subDef q (n+1) (i+1) ∧ ∃ r, !rowDef r p v q ∧ !adjoinDef u r z) ∨
     (¬i<n+1 ∧ u=z))”

/-- Model-level primitive-recursive realization of `scanBlueprint` in `V`. -/
noncomputable def scanConstruction : PR.Construction V scanBlueprint where
  zero := fun _ => 0
  succ := fun w i z => if i<count (w 0)+1 then row (w 0) (w 1) (count (w 0)+1-(i+1)) ∷ z else z
  zero_defined := .mk fun _ => by simp [scanBlueprint]
  succ_defined := .mk fun _ => by
    simp [scanBlueprint]
    split_ifs <;> simp_all only [← not_lt] <;> tauto

/-- Partial program table built by prepending the last `r` rows
(`count p + 1 - r` through `count p`). -/
noncomputable def scan (p v r : V) : V := scanConstruction.result ![p,v] r

/-- Scanning `0` rows yields the empty table `0`. -/
@[simp] theorem scan_zero (p v : V) : scan p v 0=0 := by simp [scan, scanConstruction]

/-- Step recurrence for `scan`: prepends `row p v (count p + 1 - (r + 1))`
while `r < count p + 1`, and saturates afterward. -/
@[simp] theorem scan_succ (p v r : V) :
    scan p v (r+1) = if r<count p+1 then row p v (count p+1-(r+1)) ∷ scan p v r else scan p v r := by
  simp [scan, scanConstruction]

/-- `𝚺ᴬ₁` graph formula for `(r, p, v) ↦ scan p v r`. -/
def scanDef : 𝚺ᴬ₁.Semisentence 4 := scanBlueprint.resultDef
instance scan_defined : 𝚺ᴬ₁-Function₃[V] (fun r p v => scan p v r) via scanDef :=
  .mk fun _ => by simp [scanDef, scanConstruction.result_defined_iff]; rfl
instance scan_definable : 𝚺ᴬ₁-Function₃[V] (fun r p v => scan p v r) := scan_defined.to_definable

/-- `𝚺ᴬ₁` graph formula for `scan` in argument order `(p, v, r)`. -/
def scanOrderedDef : 𝚺ᴬ₁.Semisentence 4 := scanDef.rew (Rew.subst ![#0,#3,#1,#2])
instance scan_ordered_defined : 𝚺ᴬ₁-Function₃[V] scan via scanOrderedDef := .mk fun _ => by simp [scanOrderedDef]
instance scan_ordered_definable : 𝚺ᴬ₁-Function₃[V] scan := scan_ordered_defined.to_definable

/-- For `r ≤ count p + 1`, `scan p v r` has cons-vector length `r`. -/
theorem scan_length (p v r : V) : r≤count p+1 → len (scan p v r)=r := by
  induction r using ISigma1.pi1_succ_induction
  · definability
  case zero => simp
  case succ r ih =>
    intro hr
    have h : r<count p+1 := succ_le_iff_lt.mp hr
    have hle : r≤count p+1 := le_of_lt h
    simp [h, ih hle]

/-- Entrywise invariant of `scan`: for `r ≤ count p + 1` and `j < r`, entry `j`
of `scan p v r` is `row p v (count p + 1 - r + j)`. -/
theorem scan_nth (p v r : V) : r≤count p+1 → ∀ j<r,
    (scan p v r).[j] = row p v (count p+1-r+j) := by
  induction r using ISigma1.pi1_succ_induction
  · definability
  case zero => simp
  case succ r ih =>
    intro hr j hj
    have h : r<count p+1 := succ_le_iff_lt.mp hr
    rw [scan_succ]
    simp only [h, ite_true]
    rcases zero_or_succ j with rfl | ⟨j,rfl⟩
    · simp
    · rw [nth_adjoin_succ, sub_succ_add_succ h j]
      exact ih (le_of_lt h) j (by simpa using hj)

/-- Complete compiled rectangular `BinaryMachine` program code for dimension
pair `p` and payload pair `v`. -/
noncomputable def compile (p v : V) : V := scan p v (count p+1)

/-- `𝚺ᴬ₁` graph formula defining `z = compile p v`. -/
def compileDef : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “z p v. ∃ n, !countDef n p ∧ !scanDef z (n+1) p v”
instance compile_defined : 𝚺ᴬ₁-Function₂[V] compile via compileDef := .mk fun _ => by simp [compileDef, compile]
instance compile_definable : 𝚺ᴬ₁-Function₂[V] compile := compile_defined.to_definable

/-- `compile p v` has exactly `count p + 1` rows (`count p` active rows plus
the final halt row). -/
@[simp] theorem compile_length (p v : V) : len (compile p v)=count p+1 := scan_length p v _ (by rfl)

/-- For every `q < count p + 1`, row `q` of `compile p v` is `row p v q`. -/
theorem compile_nth (p v q : V) (hq : q<count p+1) : (compile p v).[q]=row p v q := by
  simpa [compile] using scan_nth p v (count p+1) (by rfl) q hq

/-- Instruction lookup on blank (`0`) at active state `q < count p`: writes
`true` (`5`) if `output p v q = 1` else `false` (`4`) and transitions to
`count p`. -/
theorem instruction_blank (p v q : V) (hq : q<count p) :
    instruction (compile p v) q 0 = ⟪count p, if output p v q=1 then 5 else 4⟫+1 := by
  have hq' : q<count p+1 := lt_trans hq (by simp)
  simp [instruction, hq', compile_nth p v q hq', row, hq, activeRow]

/-- Instruction lookup on `false` (`1`) at active state `q < count p`: moves
right (`2`) into `advance p q 0`. -/
theorem instruction_false (p v q : V) (hq : q<count p) :
    instruction (compile p v) q 1 = ⟪advance p q 0, 2⟫+1 := by
  have hq' : q<count p+1 := lt_trans hq (by simp)
  simp [instruction, hq', compile_nth p v q hq', row, hq, activeRow]

/-- Instruction lookup on `true` (`2`) at active state `q < count p`: moves
right (`2`) into `advance p q 1`. -/
theorem instruction_true (p v q : V) (hq : q<count p) :
    instruction (compile p v) q 2 = ⟪advance p q 1, 2⟫+1 := by
  have hq' : q<count p+1 := lt_trans hq (by simp)
  simp [instruction, hq', compile_nth p v q hq', row, hq, activeRow, ← one_add_one_eq_two, ← two_add_one_eq_three]

/-- Instruction lookup at the halt row `count p` for any valid tape symbol
`a < 3` returns `1` (`0 + 1`, i.e., present halt opcode `0`). -/
theorem instruction_halt (p v a : V) (ha : a<3) :
    instruction (compile p v) (count p) a=1 := by
  have hr : (compile p v).[count p] = haltRow := by rw [compile_nth _ _ _ (by simp)]; simp [row]
  have hn : (haltRow : V).[a]=0 := by
    rcases zero_or_succ a with rfl | ⟨a,rfl⟩
    · simp [haltRow]
    · rcases zero_or_succ a with rfl | ⟨a,rfl⟩
      · simp [haltRow]
      · have he : a=0 := by simpa [show (3:V)=1+1+1 by rw [one_add_one_eq_two, two_add_one_eq_three]] using ha
        subst a
        simp [haltRow]
  simp [instruction, hr, ha, hn]

end PNP.ArithmeticRectangularRows
