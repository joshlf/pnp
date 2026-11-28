import PNP.BinaryUnaryRecord
import Mathlib.Tactic.IntervalCases

/-! A concrete 22-state classifier of one prepared unary opcode field. It
advances over at most six ones, restores the original anchor and entire tape, and
returns one of seven caller-owned labels: 0 through 5, or at least 6. This is
an opcode-classification subroutine, not a complete instruction dispatcher. -/
namespace PNP.BinaryOpcodeClassifier
open PNP.BinaryMachine PNP.ClockedSearch PNP.BinaryUnaryRecord
open PNP.BinaryCounter (executes_trans)

abbrev enter : Nat := 0
def scan (j : Nat) : Nat := j+1
def returning (j : Nat) : Nat := j+8
def exit (j : Nat) : Nat := j+15

def programWithExits (exits : Fin 7 → List Instruction) : Program :=
  [[(1,2),(0,0),(0,0)],
   [(8,1),(0,0),(2,2)],
   [(9,1),(0,0),(3,2)],
   [(10,1),(0,0),(4,2)],
   [(11,1),(0,0),(5,2)],
   [(12,1),(0,0),(6,2)],
   [(13,1),(0,0),(7,2)],
   [(14,1),(0,0),(14,1)],
   [(15,3),(0,0),(8,1)],
   [(16,3),(0,0),(9,1)],
   [(17,3),(0,0),(10,1)],
   [(18,3),(0,0),(11,1)],
   [(19,3),(0,0),(12,1)],
   [(20,3),(0,0),(13,1)],
   [(21,3),(0,0),(14,1)],
   exits 0,exits 1,exits 2,exits 3,exits 4,exits 5,exits 6]

def haltRow : List Instruction := [(0,0),(0,0),(0,0)]
def program : Program := programWithExits (fun _ => haltRow)

@[simp] theorem program_length (exits : Fin 7 → List Instruction) :
    (programWithExits exits).length=22 := rfl

def field (q n : Nat) (l r : List Symbol) : Config :=
  (q,l,none,List.replicate n (some true)++none::r)

def classification (n : Nat) : Nat := min n 6
def cost (n : Nat) : Nat := 2*classification n+3

variable (exits : Fin 7 → List Instruction)

private theorem scan_true (j : Nat) (hj : j<6) :
    lookup (programWithExits exits) (scan j) (some true)=some (scan (j+1),2) := by
  interval_cases j <;> rfl

private theorem scan_blank (j : Nat) (hj : j≤6) :
    lookup (programWithExits exits) (scan j) none=some (returning j,1) := by
  interval_cases j <;> rfl

private theorem return_true (j : Nat) (hj : j≤6) :
    lookup (programWithExits exits) (returning j) (some true)=some (returning j,1) := by
  interval_cases j <;> rfl

private theorem return_blank (j : Nat) (hj : j≤6) :
    lookup (programWithExits exits) (returning j) none=some (exit j,3) := by
  interval_cases j <;> rfl

private theorem scan_step (j : Nat) (l r : List Symbol) (hj : j<6) :
    step (programWithExits exits) (cursor (scan j) l (some true::r))=
      some (cursor (scan (j+1)) (some true::l) r) := by
  have hn : scan (j+1)<22 := by dsimp [scan]; omega
  cases r <;> simp [step,cursor,scan_true exits j hj,hn,action,right]

/-- Counted outward scan, stopping as soon as six ones have been consumed. -/
private theorem scan_prefix (j : Nat) (l suffix : List Symbol) (hj : j≤6) :
    Executes (step (programWithExits exits))
      (cursor (scan 0) l (List.replicate j (some true)++suffix)) j
      (cursor (scan j) (List.replicate j (some true)++l) suffix) := by
  induction j generalizing suffix with
  | zero => exact Executes.refl _
  | succ j ih =>
    have h := executes_trans (ih (some true::suffix) (by omega))
      (Executes.next (scan_step exits j (List.replicate j (some true)++l) suffix (by omega))
        (Executes.refl _))
    have he : List.replicate j (some true)++some true::suffix=
        List.replicate (j+1) (some true)++suffix := by
      simp [List.replicate_succ',List.append_assoc]
    rw [he] at h
    simpa only [List.replicate_succ,List.cons_append,Nat.add_zero] using h

/-- Exact physical classification. Every tape cell and both exterior frames
are restored literally; the result appears only in the control label. -/
theorem classifies (n : Nat) (l r : List Symbol) :
    Executes (step (programWithExits exits)) (field enter n l r) (cost n)
      (field (exit (classification n)) n l r) := by
  let k := classification n
  let suffix := List.replicate (n-k) (some true)++none::r
  have hk : k≤6 := Nat.min_le_right n 6
  have hkn : k≤n := Nat.min_le_left n 6
  have hconcat : List.replicate k (some true)++suffix=List.replicate n (some true)++none::r := by
    dsimp [suffix]
    rw [←List.append_assoc,←List.replicate_add]
    congr 2
    omega
  have hs := scan_prefix exits k (none::l) suffix hk
  rw [hconcat] at hs
  have henter : step (programWithExits exits) (field enter n l r)=
      some (cursor (scan 0) (none::l) (List.replicate n (some true)++none::r)) := by
    cases n <;> rfl
  have hturn : step (programWithExits exits)
      (cursor (scan k) (List.replicate k (some true)++none::l) suffix)=
      some (leftAt (returning k) l (List.replicate k true) suffix) := by
    have hrange : returning k<(programWithExits exits).length := by simp [returning]; omega
    by_cases hn : n≤6
    · have heq : k=n := Nat.min_eq_left hn
      have hzero : n-k=0 := by omega
      simp only [suffix,hzero,List.replicate_zero,List.nil_append,cursor,List.head?_cons,
        Option.getD_some,List.tail_cons]
      simp only [step,scan_blank exits k hk,Option.bind_some,hrange,↓reduceIte]
      cases k <;> simp [action,left,leftAt,List.replicate_succ]
    · have heq : k=6 := Nat.min_eq_right (by omega)
      have hp : 0<n-k := by omega
      obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
      rw [heq]
      simp only [suffix,hj,List.replicate_succ,List.cons_append,cursor,List.head?_cons,
        Option.getD_some,List.tail_cons]
      rfl
  have hreturn := left_scan (programWithExits exits) (returning k) (List.replicate k true) l suffix
    (by simp [returning]; omega) (by
      intro b hb
      have he := (List.mem_replicate.mp hb).2
      subst b
      exact return_true exits k hk)
  simp only [List.length_replicate,List.reverse_replicate,List.map_replicate] at hreturn
  rw [hconcat] at hreturn
  have hexit : step (programWithExits exits)
      (returning k,l,none,List.replicate n (some true)++none::r)=
      some (field (exit k) n l r) := by
    have he : exit k<22 := by dsimp [exit]; omega
    simp [step,return_blank exits k hk,he,action,write,field]
  have h := Executes.next henter (executes_trans hs
    (Executes.next hturn (executes_trans hreturn (Executes.next hexit (Executes.refl _)))))
  convert h using 1
  dsimp [cost,k]
  omega

/-- Tape restoration is literal raw finite-tape equality. -/
@[simp] theorem final_tape (n : Nat) (l r : List Symbol) :
    (field (exit (classification n)) n l r).2=(field enter n l r).2 := rfl

/-- The six valid operation numbers retain their separate exits. -/
theorem classification_of_le_five (n : Nat) (hn : n≤5) : classification n=n :=
  Nat.min_eq_left (by omega)

/-- All larger opcode numbers are rejected through the seventh exit. -/
theorem classification_of_ge_six (n : Nat) (hn : 6≤n) : classification n=6 :=
  Nat.min_eq_right hn

/-- This finite classifier never takes more than fifteen actual transitions. -/
theorem cost_bound (n : Nat) : cost n≤15 := by
  have h := Nat.min_le_right n 6
  dsimp [cost,classification]
  omega

@[simp] theorem final_halts (n : Nat) (l r : List Symbol) :
    step program (field (exit (classification n)) n l r)=none := by
  have h : classification n≤6 := Nat.min_le_right n 6
  generalize classification n = j at *
  interval_cases j <;> rfl

@[simp] theorem final_output (n : Nat) (l r : List Symbol) :
    haltOutput program (field (exit (classification n)) n l r)=none := by
  have h : classification n≤6 := Nat.min_le_right n 6
  generalize classification n = j at *
  interval_cases j <;> rfl

theorem exact_runtime (n fuel : Nat) (l r : List Symbol) (hf : cost n≤fuel) :
    boundedRun program fuel (field enter n l r)=(field (exit (classification n)) n l r,cost n) := by
  rw [boundedRun_eq]
  exact run_of_executes_to_halt _ (classifies (fun _ => haltRow) n l r) (final_halts n l r) fuel hf

/-- Fifteen physical transitions suffice for every prepared unary opcode. -/
theorem bounded_runtime (n : Nat) (l r : List Symbol) :
    boundedRun program 15 (field enter n l r)=
      (field (exit (classification n)) n l r,cost n) :=
  exact_runtime n 15 l r (cost_bound n)

theorem actual_moves_with_exits (n : Nat) (l r : List Symbol) :
    Executes (Turing.TM0.step (machine (programWithExits exits))) (toConfig (field enter n l r))
      (cost n) (toConfig (field (exit (classification n)) n l r)) :=
  executes_toTM0 _ (classifies exits n l r)

def code : Nat := Encodable.encode program
@[simp] theorem decode_code : decodeProgram code=program := by simp [code]

theorem code_actual_moves (n : Nat) (l r : List Symbol) :
    Executes (Turing.TM0.step (machine (decodeProgram code))) (toConfig (field enter n l r))
      (cost n) (toConfig (field (exit (classification n)) n l r)) := by
  simpa [program] using actual_moves_with_exits (fun _ => haltRow) n l r

end PNP.BinaryOpcodeClassifier
