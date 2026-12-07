import PNP.RegisterMachineBlock
import Mathlib.Computability.PartrecCode

/-!
# Primitive-Recursive Minsky Register-Machine Compiler for `Nat.Partrec.Code` (`PNP.MinskyPartrec`)

This module compiles every 8-constructor Mathlib `Nat.Partrec.Code` program
into a pure-`Nat` Minsky register machine `(r, prog)` (`RawRegProg`) with a
clean-scratch invariant and exact halting/divergence equivalence:

1. **Relocatable and register-shifted combinators**: Defines jump retargeting
   (`mapTgt`, `retargetInstr`, `retargetProg`), register shifting (`shiftRegProg`),
   structured control blocks (`seqProg`, `branchZero`, `whilePos`), and basic
   register arithmetic (`incProg`, `predProg`, `clearProg`, `moveAdd`,
   `subToZero`, `copyAdd`), together with well-formedness (`WFProg`) and
   sub-block installation (`InstalledAt`).
2. **Terminating block semantics and Cantor pairing gadgets**: Uses `RunsFrom`
   to verify the register-machine implementations of `Nat.unpair` (`unpairProg`)
   and `Nat.pair` (`pairProg`).
3. **8-constructor compiler (`compilePartrecToReg`)**: Compiles `.zero`, `.succ`,
   `.left`, `.right`, `.pair`, `.comp`, `.prec`, and `.rfind'` while maintaining
   zeroed scratch registers (`Computes c.eval r P`,
   `compilePartrecToReg_computes`).
4. **Input-parameterized wrapper, halting equivalence, and `Primrec`**:
   Prepends `addConstProg a` to run `c` on arbitrary fixed input `a`
   (`compilePartrecCallToReg`), proves exact halting equivalence with
   `ClockedSearch.haltingTest` (`compilePartrecToReg_dom_iff`,
   `compilePartrecToReg_not_dom_iff`, `compilePartrecCallToReg_dom_iff`), and
   proves that both compilers are primitive recursive (`compilePartrecToReg_primrec`,
   `compilePartrecCallToReg_primrec`).
-/

namespace PNP.MinskyPartrec

open PNP.ClockedSearch PNP.RegisterMachineBlock
open Nat.Partrec (Code)

/-! ## Deterministic Execution, Divergence, and List Helpers -/

private theorem dt {P : Prop} [Decidable P] (h : decide P = true) : P := of_decide_eq_true h
private abbrev rep0 (n : Nat) : List Nat := List.replicate n 0

private theorem execComp {C : Type} {step : Step C} {a b c : C} {m n : Nat}
    (h1 : Executes step a m b) (h2 : Executes step b n c) : Executes step a (m + n) c := by
  induction h1 with
  | refl => rw [Nat.zero_add]; exact h2
  | next hs _ ih => rw [Nat.succ_add]; exact Executes.next hs (ih h2)

private theorem executes_haltsIn_sub {C : Type} {step : Step C} {a b : C} {t T : Nat}
    (hex : Executes step a t b) (hh : HaltsIn step a T) : t ≤ T ∧ HaltsIn step b (T - t) := by
  induction hex generalizing T with
  | refl => exact ⟨Nat.zero_le _, Nat.sub_zero T ▸ hh⟩
  | next hs _ ih =>
    obtain ⟨cf, hexT, hnone⟩ := hh
    cases hexT with
    | refl => rw [hs] at hnone; cases hnone
    | @next _ _ _ _ hs' hexT' =>
      cases hs.symm.trans hs'
      obtain ⟨hle, hh'⟩ := ih ⟨cf, hexT', hnone⟩
      exact ⟨Nat.succ_le_succ hle, by rw [Nat.succ_sub_succ]; exact hh'⟩

private theorem executes_diverge {C : Type} {step : Step C} {a b : C} {t : Nat}
    (hex : Executes step a t b) (hdiv : ¬ ∃ u, HaltsIn step b u) : ¬ ∃ T, HaltsIn step a T :=
  fun hx => hx.elim fun T hh => hdiv ⟨T - t, (executes_haltsIn_sub hex hh).2⟩

private theorem diverge_of_chain {C : Type} {step : Step C} (st : Nat → C)
    (hstep : ∀ k, ∃ t, 1 ≤ t ∧ Executes step (st k) t (st (k + 1))) :
    ∀ T k, ¬ HaltsIn step (st k) T := fun T =>
  Nat.strongRecOn T fun T ih k hh => by
    obtain ⟨t, ht1, hex⟩ := hstep k
    obtain ⟨htT, hh'⟩ := executes_haltsIn_sub hex hh
    exact ih (T - t) (Nat.sub_lt (Nat.lt_of_lt_of_le ht1 htT) ht1) (k + 1) hh'

private theorem getD_set : ∀ {regs : List Nat} {j : Nat}, j < regs.length → ∀ (v i : Nat),
    (regs.set j v).getD i 0 = if i = j then v else regs.getD i 0
  | [], _, hj, _, _ => absurd hj (Nat.not_lt_zero _)
  | _ :: _, 0, _, _, 0 => rfl
  | _ :: _, 0, _, _, _ + 1 => rfl
  | _ :: _, _ + 1, _, _, 0 => rfl
  | _ :: _, _ + 1, hj, v, i + 1 => by
    rw [List.set_cons_succ, List.getD_cons_succ, List.getD_cons_succ, getD_set (Nat.lt_of_succ_lt_succ hj) v i]
    simp only [Nat.succ_inj]

private theorem set_getD_self : ∀ (regs : List Nat) (j : Nat), regs.set j (regs.getD j 0) = regs
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | r :: rs, j + 1 => congrArg (r :: ·) (set_getD_self rs j)

private theorem list_set_comm {l : List Nat} {i j : Nat} (hne : i ≠ j) (u v : Nat) :
    (l.set i u).set j v = (l.set j v).set i u := List.set_comm u v hne

private theorem getD_set_self {l : List Nat} {j : Nat} (hj : j < l.length) (v : Nat) :
    (l.set j v).getD j 0 = v := by rw [getD_set hj]; simp only [↓reduceIte]

private theorem getD_set_ne {l : List Nat} {i j : Nat} (hj : j < l.length) (hne : i ≠ j) (v : Nat) :
    (l.set j v).getD i 0 = l.getD i 0 := by rw [getD_set hj]; simp only [hne, ↓reduceIte]

private theorem div2_shift (op d : Nat) (hop : op ≠ 0) : (op + 2 * d - 1) / 2 = d + (op - 1) / 2 := by
  rw [Nat.sub_add_comm (Nat.one_le_iff_ne_zero.mpr hop), Nat.mul_comm 2 d,
    Nat.add_mul_div_right _ _ Nat.two_pos, Nat.add_comm]

private theorem mod2_shift (op d : Nat) : (op + 2 * d) % 2 = op % 2 := by
  rw [Nat.mul_comm 2 d, Nat.add_mul_mod_self_right]

private theorem getD_append_right : ∀ (pre sub : List Nat) (j : Nat),
    (pre ++ sub).getD (pre.length + j) 0 = sub.getD j 0
  | [], sub, j => by rw [List.nil_append, List.length_nil, Nat.zero_add]
  | _ :: ps, sub, j => by rw [List.cons_append, List.length_cons, Nat.succ_add, List.getD_cons_succ, getD_append_right ps sub j]

private theorem set_append_right : ∀ (pre sub : List Nat) (j v : Nat),
    (pre ++ sub).set (pre.length + j) v = pre ++ sub.set j v
  | [], sub, j, v => by rw [List.nil_append, List.nil_append, List.length_nil, Nat.zero_add]
  | p :: ps, sub, j, v => by rw [List.cons_append, List.length_cons, Nat.succ_add, List.set_cons_succ, set_append_right ps sub j v]; rfl

private theorem getD_append_left : ∀ (pre sub : List Nat) {i : Nat}, i < pre.length →
    (pre ++ sub).getD i 0 = pre.getD i 0
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | _ :: _, _, 0, _ => rfl
  | _ :: ps, sub, _ + 1, hi => getD_append_left ps sub (Nat.lt_of_succ_lt_succ hi)

private theorem set_append_left : ∀ (pre sub : List Nat) {i : Nat}, i < pre.length → ∀ (v : Nat),
    (pre ++ sub).set i v = pre.set i v ++ sub
  | [], _, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | _ :: _, _, 0, _, _ => rfl
  | p :: ps, sub, _ + 1, hi, v => congrArg (p :: ·) (set_append_left ps sub (Nat.lt_of_succ_lt_succ hi) v)

/-! ## Relocatable & Register-Shifted Minsky Combinators -/

/-- Remaps local instruction target `q` inside a block of length `len`: targets `< len` shift by `off`, while exits `≥ len` jump to `exitTgt`. -/
def mapTgt (len off exitTgt q : Nat) : Nat := if q < len then off + q else exitTgt

/-- Relocates both jump targets of a single Minsky register instruction `ins`. -/
def retargetInstr (len off exitTgt : Nat) (ins : RawRegInstr) : RawRegInstr :=
  (ins.1, (mapTgt len off exitTgt ins.2.1, mapTgt len off exitTgt ins.2.2))

/-- Relocates all jump targets in register block `B` to base offset `off` with common exit `exitTgt`. -/
def retargetProg (off exitTgt : Nat) (B : RawRegProg) : RawRegProg :=
  B.map (retargetInstr B.length off exitTgt)

/-- Shifts the register index referenced by instruction `ins` upward by `d` (leaving halt opcode `0` unchanged). -/
def shiftRegInstr (d : Nat) (ins : RawRegInstr) : RawRegInstr :=
  (if ins.1 = 0 then 0 else ins.1 + 2 * d, ins.2)

/-- Shifts all register indices referenced by block `B` upward by `d`. -/
def shiftRegProg (d : Nat) (B : RawRegProg) : RawRegProg := B.map (shiftRegInstr d)

/-- Single-instruction block incrementing register `j` and exiting. -/
def incProg (j : Nat) : RawRegProg := [mkInc j 1]
/-- Single-instruction block decrementing register `j` (clamped at `0`) and exiting. -/
def predProg (j : Nat) : RawRegProg := [mkDec j 1 1]

/-- Sequential composition of register blocks `B₁` followed by `B₂`. -/
def seqProg (B₁ B₂ : RawRegProg) : RawRegProg :=
  B₁ ++ retargetProg B₁.length (B₁.length + B₂.length) B₂

/-- Conditional branch on register `j`: executes `zProg` if `reg[j] = 0`, otherwise decrements `reg[j]` and executes `posProg`. -/
def branchZero (j : Nat) (zProg posProg : RawRegProg) : RawRegProg :=
  let Lz := zProg.length; let Lp := posProg.length; let tot := 1 + Lz + Lp
  mkDec j (if Lz = 0 then tot else 1) (if Lp = 0 then tot else 1 + Lz) ::
    (retargetProg 1 tot zProg ++ retargetProg (1 + Lz) tot posProg)

/-- Loop executing `body` repeatedly while register `j > 0`, decrementing `reg[j]` on each iteration. -/
def whilePos (j : Nat) (body : RawRegProg) : RawRegProg :=
  mkDec j (body.length + 1) (if body.length = 0 then 0 else 1) :: retargetProg 1 0 body

/-- Zeroes register `j` by decrementing it in an empty loop. -/
def clearProg (j : Nat) : RawRegProg := whilePos j []
/-- Destructively adds the value of register `s` into register `d`, leaving `s = 0`. -/
def moveAdd (s d : Nat) : RawRegProg := whilePos s (incProg d)
/-- Subtracts register `s` from register `d` (clamped at `0`), leaving `s = 0`. -/
def subToZero (s d : Nat) : RawRegProg := whilePos s (predProg d)
/-- Non-destructively adds register `s` into register `d` using scratch register `t` (restoring `s` and clearing `t`). -/
def copyAdd (s d t : Nat) : RawRegProg :=
  seqProg (clearProg t) (seqProg (whilePos s (seqProg (incProg d) (incProg t))) (moveAdd t s))

/-- Relocating a block preserves its instruction count. -/
@[simp] theorem retargetProg_length (off exitTgt : Nat) (B : RawRegProg) :
    (retargetProg off exitTgt B).length = B.length := List.length_map _
/-- Shifting register indices preserves a block's instruction count. -/
@[simp] theorem shiftRegProg_length (d : Nat) (B : RawRegProg) :
    (shiftRegProg d B).length = B.length := List.length_map _
/-- The length of `seqProg B₁ B₂` is `B₁.length + B₂.length`. -/
@[simp] theorem seqProg_length (B₁ B₂ : RawRegProg) :
    (seqProg B₁ B₂).length = B₁.length + B₂.length := by simp only [seqProg, List.length_append, retargetProg_length]
/-- The length of `whilePos j B` is `B.length + 1`. -/
@[simp] theorem whilePos_length (j : Nat) (B : RawRegProg) :
    (whilePos j B).length = B.length + 1 := by simp only [whilePos, List.length_cons, retargetProg_length]

private theorem branchZero_length (j : Nat) (Bz Bp : RawRegProg) :
    (branchZero j Bz Bp).length = 1 + Bz.length + Bp.length := by
  simp only [branchZero, List.length_cons, List.length_append, retargetProg_length]; simp +arith only

/-- Well-formedness predicate for an `r`-register program `B`: no halt opcodes (`ins.1 ≠ 0`), all register indices `< r`, and all jump targets `≤ B.length`. -/
def WFProg (r : Nat) (B : RawRegProg) : Prop :=
  ∀ ins ∈ B, ins.1 ≠ 0 ∧ (ins.1 - 1) / 2 < r ∧ ins.2.1 ≤ B.length ∧ ins.2.2 ≤ B.length

/-- Predicate stating that block `B` is installed verbatim (retargeted to `(off, exitTgt)`) inside enclosing program `P`. -/
def InstalledAt (P : RawRegProg) (off exitTgt : Nat) (B : RawRegProg) : Prop :=
  exitTgt ≤ P.length ∧ off + B.length ≤ P.length ∧
  ∀ k < B.length, P[off + k]? = (B[k]?).map (retargetInstr B.length off exitTgt)

/-- Entry PC of a block `B` installed at `(off, exitTgt)`: jumps straight to `exitTgt` if `B` is empty, otherwise `off`. -/
def entryAt (off exitTgt : Nat) (B : RawRegProg) : Nat := if B.length = 0 then exitTgt else off

private theorem entryAt_zero (B : RawRegProg) : entryAt 0 B.length B = 0 := by
  unfold entryAt; split_ifs with h; exact h; rfl

private theorem entryAt_self (off : Nat) (B : RawRegProg) : entryAt off (off + B.length) B = off := by
  unfold entryAt; split_ifs with h; · rw [h, Nat.add_zero]
  · rfl

private theorem wf_mono {r r' : Nat} (hle : r ≤ r') {B : RawRegProg} (h : WFProg r B) : WFProg r' B :=
  fun ins hins => let h0 := h ins hins; ⟨h0.1, Nat.lt_of_lt_of_le h0.2.1 hle, h0.2.2⟩

private theorem mapTgt_le {len off exitTgt L q : Nat} (hoff : off + len ≤ L) (hex : exitTgt ≤ L) :
    mapTgt len off exitTgt q ≤ L := by
  unfold mapTgt; split_ifs with hq
  · exact Nat.le_trans (Nat.add_le_add_left (Nat.le_of_lt hq) off) hoff
  · exact hex

private theorem wf_retarget {r : Nat} {B : RawRegProg} (h : WFProg r B)
    {off exitTgt L : Nat} (hoff : off + B.length ≤ L) (hex : exitTgt ≤ L) :
    ∀ ins ∈ retargetProg off exitTgt B, ins.1 ≠ 0 ∧ (ins.1 - 1) / 2 < r ∧ ins.2.1 ≤ L ∧ ins.2.2 ≤ L := by
  intro ins hins; obtain ⟨ins0, hm, rfl⟩ := List.mem_map.mp hins
  obtain ⟨h1, h2, _, _⟩ := h ins0 hm
  exact ⟨h1, h2, mapTgt_le hoff hex, mapTgt_le hoff hex⟩

private theorem wf_seq {r : Nat} {B₁ B₂ : RawRegProg} (h1 : WFProg r B₁) (h2 : WFProg r B₂) :
    WFProg r (seqProg B₁ B₂) := by
  intro ins hins; rw [seqProg_length]
  rcases List.mem_append.mp hins with hm1 | hm2
  · obtain ⟨a, b, c, d⟩ := h1 ins hm1
    exact ⟨a, b, Nat.le_trans c (Nat.le_add_right _ _), Nat.le_trans d (Nat.le_add_right _ _)⟩
  · exact wf_retarget h2 (Nat.le_refl _) (Nat.le_refl _) ins hm2

private theorem wf_branchZero {r j : Nat} {Bz Bp : RawRegProg}
    (hj : j < r) (hz : WFProg r Bz) (hp : WFProg r Bp) : WFProg r (branchZero j Bz Bp) := by
  intro ins hins; rw [branchZero_length]
  rcases List.mem_cons.mp hins with rfl | hrest
  · refine ⟨Nat.succ_ne_zero _, ?_, ?_, ?_⟩
    · change (2 * j + 1) / 2 < r; rw [Nat.mul_add_div Nat.two_pos j 1]; exact hj
    · dsimp only [mkDec]; split_ifs
      · exact Nat.le_refl _
      · exact Nat.le_trans (Nat.le_add_right 1 Bz.length) (Nat.le_add_right _ _)
    · dsimp only [mkDec]; split_ifs
      · exact Nat.le_refl _
      · exact Nat.le_add_right _ _
  · rcases List.mem_append.mp hrest with hmz | hmp
    · exact wf_retarget hz (Nat.le_add_right _ _) (Nat.le_refl _) ins hmz
    · exact wf_retarget hp (Nat.le_refl _) (Nat.le_refl _) ins hmp

private theorem wf_whilePos {r j : Nat} {B : RawRegProg} (hj : j < r) (hB : WFProg r B) :
    WFProg r (whilePos j B) := by
  intro ins hins; rw [whilePos_length]
  rcases List.mem_cons.mp hins with rfl | hm
  · refine ⟨Nat.succ_ne_zero _, ?_, Nat.le_refl _, ?_⟩
    · change (2 * j + 1) / 2 < r; rw [Nat.mul_add_div Nat.two_pos j 1]; exact hj
    · dsimp only [mkDec]; split_ifs
      · exact Nat.zero_le _
      · exact Nat.le_add_left 1 _
  · exact wf_retarget hB (Nat.add_comm 1 B.length ▸ Nat.le_refl _) (Nat.zero_le _) ins hm

private theorem wf_shiftReg (d : Nat) {r : Nat} {B : RawRegProg} (h : WFProg r B) :
    WFProg (d + r) (shiftRegProg d B) := by
  intro ins hins; obtain ⟨ins0, hm, rfl⟩ := List.mem_map.mp hins
  obtain ⟨h1, h2, h3, h4⟩ := h ins0 hm
  simp only [shiftRegInstr, h1, ↓reduceIte, shiftRegProg_length]
  exact ⟨Nat.ne_of_gt (Nat.add_pos_left (Nat.pos_of_ne_zero h1) _), div2_shift _ _ h1 ▸ Nat.add_lt_add_left h2 d, h3, h4⟩

private theorem wf_step_some {r R : Nat} {B : RawRegProg} (hwf : WFProg r B) (hr : r ≤ R)
    {pc : Nat} (hpc : pc < B.length) (regs : List Nat) :
    ∃ pc' regs', regStep R B pc regs = some (pc', regs') ∧ pc' ≤ B.length := by
  obtain ⟨h1, h2, h3, h4⟩ := hwf B[pc] (List.getElem_mem hpc)
  have hjR : (B[pc].1 - 1) / 2 < R := Nat.lt_of_lt_of_le h2 hr
  unfold regStep; rw [List.getElem?_eq_getElem hpc]
  rcases hins : B[pc] with ⟨op, na, nb⟩; rw [hins] at h1 hjR h3 h4
  simp only [h1, ↓reduceIte, hjR]
  split_ifs <;> exact ⟨_, _, rfl, by assumption⟩

private theorem wf_step_exit (R : Nat) (B : RawRegProg) (regs : List Nat) :
    regStep R B B.length regs = none := by simp [regStep]

private theorem installed_step {P B : RawRegProg} {off exitTgt R pc pc' : Nat} {regs regs' : List Nat}
    (hinst : InstalledAt P off exitTgt B) (hpc : pc < B.length)
    (hs : regStep R B pc regs = some (pc', regs')) :
    regStep R P (off + pc) regs = some (mapTgt B.length off exitTgt pc', regs') := by
  have hget := hinst.2.2 pc hpc; rw [List.getElem?_eq_getElem hpc] at hget
  unfold regStep at hs ⊢; rw [List.getElem?_eq_getElem hpc] at hs
  rcases hins : B[pc] with ⟨op, na, nb⟩; rw [hins] at hs hget; rw [hget]
  dsimp only [Option.map_some, retargetInstr] at hs ⊢
  by_cases h1 : op = 0
  · simp only [h1, ↓reduceIte] at hs; cases hs
  · simp only [h1, ↓reduceIte] at hs ⊢
    by_cases h2 : (op - 1) / 2 < R
    · simp only [h2, ↓reduceIte] at hs ⊢
      by_cases h3 : op % 2 = 1
      · simp only [h3, ↓reduceIte] at hs ⊢; cases hs; rfl
      · simp only [h3, ↓reduceIte] at hs ⊢
        by_cases h4 : regs.getD ((op - 1) / 2) 0 = 0 <;> (simp only [h4, ↓reduceIte] at hs ⊢; cases hs; rfl)
    · simp only [h2, ↓reduceIte] at hs; cases hs

private theorem installed_exec_aux {P B : RawRegProg} {off exitTgt R : Nat}
    (hinst : InstalledAt P off exitTgt B) {c cf : RegConfig} {t : Nat}
    (hex : Executes (regStepCfg R B) c t cf) (hcf : cf.1 = B.length) :
    Executes (regStepCfg R P) (mapTgt B.length off exitTgt c.1, c.2) t (exitTgt, cf.2) := by
  induction hex with
  | refl => rw [hcf, show mapTgt B.length off exitTgt B.length = exitTgt by simp only [mapTgt, Nat.lt_irrefl, ↓reduceIte]]; exact Executes.refl _
  | @next c _ _ _ hs _ ih =>
    have hpc : c.1 < B.length := by
      unfold regStepCfg regStep at hs
      by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hs; cases hs
    rw [show mapTgt B.length off exitTgt c.1 = off + c.1 by simp only [mapTgt, hpc, ↓reduceIte]]
    exact Executes.next (installed_step hinst hpc hs) (ih hcf)

private theorem installed_exec {P B : RawRegProg} {off exitTgt R t : Nat} {regs regs' : List Nat}
    (hinst : InstalledAt P off exitTgt B) (hex : Executes (regStepCfg R B) (0, regs) t (B.length, regs')) :
    Executes (regStepCfg R P) (entryAt off exitTgt B, regs) t (exitTgt, regs') := by
  have he : entryAt off exitTgt B = mapTgt B.length off exitTgt 0 := by
    unfold entryAt mapTgt; cases h : B.length <;> simp only [Nat.lt_irrefl, Nat.succ_ne_zero, Nat.zero_lt_succ, ↓reduceIte, Nat.add_zero]
  rw [he]; exact installed_exec_aux hinst hex rfl

private theorem installed_diverge_aux {r R : Nat} {P B : RawRegProg} {off exitTgt : Nat}
    (hwf : WFProg r B) (hr : r ≤ R) (hinst : InstalledAt P off exitTgt B) :
    ∀ (t : Nat) {pc : Nat} {regs : List Nat} {cf : RegConfig},
      pc ≤ B.length → (¬ ∃ u, HaltsIn (regStepCfg R B) (pc, regs) u) →
      Executes (regStepCfg R P) (off + pc, regs) t cf → regStepCfg R P cf ≠ none := by
  have hlt_of_div {p : Nat} {rg : List Nat} (hp : p ≤ B.length)
      (hd : ¬ ∃ u, HaltsIn (regStepCfg R B) (p, rg) u) : p < B.length :=
    Nat.lt_of_le_of_ne hp fun heq => hd ⟨0, (B.length, rg), heq ▸ Executes.refl _, wf_step_exit R B rg⟩
  intro t; induction t with
  | zero =>
    intro pc regs cf hle hdiv hex hnone; cases hex
    obtain ⟨_, _, hs, _⟩ := wf_step_some hwf hr (hlt_of_div hle hdiv) regs
    have hsP := installed_step hinst (hlt_of_div hle hdiv) hs
    unfold regStepCfg at hnone; dsimp only at hnone; rw [hsP] at hnone; cases hnone
  | succ t ih =>
    intro pc regs cf hle hdiv hex hnone
    have hlt := hlt_of_div hle hdiv
    obtain ⟨pc', regs', hs, hle'⟩ := wf_step_some hwf hr hlt regs
    have hsP := installed_step hinst hlt hs
    cases hex with
    | next hsP' hex' =>
      unfold regStepCfg at hsP'; dsimp only at hsP'; rw [hsP] at hsP'; injection hsP' with hc'; subst hc'
      have hdiv' : ¬ ∃ u, HaltsIn (regStepCfg R B) (pc', regs') u :=
        fun hx => hx.elim fun u hc => hc.elim fun cfB hb => hdiv ⟨u + 1, cfB, Executes.next hs hb.1, hb.2⟩
      rw [show mapTgt B.length off exitTgt pc' = off + pc' by simp only [mapTgt, hlt_of_div hle' hdiv', ↓reduceIte]] at hex'
      exact ih hle' hdiv' hex' hnone

private theorem installed_diverge {r R : Nat} {P B : RawRegProg} {off exitTgt : Nat} {regs : List Nat}
    (hwf : WFProg r B) (hr : r ≤ R) (hinst : InstalledAt P off exitTgt B)
    (hdiv : ¬ ∃ u, HaltsIn (regStepCfg R B) (0, regs) u) :
    ¬ ∃ T, HaltsIn (regStepCfg R P) (entryAt off exitTgt B, regs) T := by
  have hne : B.length ≠ 0 := fun h0 => hdiv ⟨0, (0, regs), Executes.refl _, h0 ▸ wf_step_exit R B regs⟩
  rw [show entryAt off exitTgt B = off + 0 by unfold entryAt; simp only [hne, ↓reduceIte, Nat.add_zero]]
  rintro ⟨T, cf, hex, hnone⟩; exact installed_diverge_aux hwf hr hinst T (Nat.zero_le _) hdiv hex hnone

private theorem mapTgt_id {L q : Nat} (hq : q ≤ L) : mapTgt L 0 L q = q := by
  unfold mapTgt; split_ifs with hlt
  · exact Nat.zero_add q
  · exact (Nat.le_antisymm hq (Nat.le_of_not_lt hlt)).symm

private theorem inst_seq_left {r : Nat} {B₁ : RawRegProg} (hwf : WFProg r B₁) (B₂ : RawRegProg) :
    InstalledAt (seqProg B₁ B₂) 0 B₁.length B₁ := by
  refine ⟨by rw [seqProg_length]; exact Nat.le_add_right _ _, by rw [Nat.zero_add, seqProg_length]; exact Nat.le_add_right _ _, fun k hk => ?_⟩
  simp only [Nat.zero_add, seqProg, List.getElem?_append_left hk, List.getElem?_eq_getElem hk, Option.map_some]
  congr 1; obtain ⟨_, _, h3, h4⟩ := hwf B₁[k] (List.getElem_mem hk)
  rcases hins : B₁[k] with ⟨op, na, nb⟩; rw [hins] at h3 h4
  dsimp only [retargetInstr] at h3 h4 ⊢; rw [mapTgt_id h3, mapTgt_id h4]

private theorem inst_seq_right (B₁ B₂ : RawRegProg) :
    InstalledAt (seqProg B₁ B₂) B₁.length (B₁.length + B₂.length) B₂ := by
  refine ⟨by rw [seqProg_length], by rw [seqProg_length], fun k hk => ?_⟩
  rw [seqProg, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left, retargetProg, List.getElem?_map]

private theorem inst_whilePos (j : Nat) (B : RawRegProg) : InstalledAt (whilePos j B) 1 0 B := by
  refine ⟨Nat.zero_le _, by rw [whilePos_length, Nat.add_comm], fun k hk => ?_⟩
  rw [Nat.add_comm 1 k, whilePos, List.getElem?_cons_succ, retargetProg, List.getElem?_map]

private theorem inst_branch_left (j : Nat) (Bz Bp : RawRegProg) :
    InstalledAt (branchZero j Bz Bp) 1 (1 + Bz.length + Bp.length) Bz := by
  rw [InstalledAt, branchZero_length]
  refine ⟨Nat.le_refl _, Nat.le_add_right _ _, fun k hk => ?_⟩
  rw [Nat.add_comm 1 k, branchZero]
  rw [List.getElem?_cons_succ, List.getElem?_append_left (by rw [retargetProg_length]; exact hk), retargetProg, List.getElem?_map]

private theorem inst_branch_right (j : Nat) (Bz Bp : RawRegProg) :
    InstalledAt (branchZero j Bz Bp) (1 + Bz.length) (1 + Bz.length + Bp.length) Bp := by
  rw [InstalledAt, branchZero_length]
  refine ⟨Nat.le_refl _, Nat.le_refl _, fun k hk => ?_⟩
  rw [show 1 + Bz.length + k = (Bz.length + k) + 1 by simp +arith only, branchZero]
  rw [List.getElem?_cons_succ, List.getElem?_append_right (by rw [retargetProg_length]; exact Nat.le_add_right _ _),
    retargetProg_length, Nat.add_sub_cancel_left, retargetProg, List.getElem?_map]

private theorem seqProg_exec {r R t₁ t₂ : Nat} {B₁ B₂ : RawRegProg} {regs regs₁ regs₂ : List Nat}
    (hwf1 : WFProg r B₁) (h1 : Executes (regStepCfg R B₁) (0, regs) t₁ (B₁.length, regs₁))
    (h2 : Executes (regStepCfg R B₂) (0, regs₁) t₂ (B₂.length, regs₂)) :
    Executes (regStepCfg R (seqProg B₁ B₂)) (0, regs) (t₁ + t₂) ((seqProg B₁ B₂).length, regs₂) := by
  have he1 := installed_exec (inst_seq_left hwf1 B₂) h1
  have he2 := installed_exec (inst_seq_right B₁ B₂) h2
  rw [entryAt_zero] at he1; rw [entryAt_self] at he2; rw [seqProg_length]; exact execComp he1 he2

private theorem seqProg_diverge_left {r R : Nat} {B₁ B₂ : RawRegProg} {regs : List Nat}
    (hwf1 : WFProg r B₁) (hr : r ≤ R) (hdiv : ¬ ∃ u, HaltsIn (regStepCfg R B₁) (0, regs) u) :
    ¬ ∃ T, HaltsIn (regStepCfg R (seqProg B₁ B₂)) (0, regs) T := by
  have hd := installed_diverge hwf1 hr (inst_seq_left hwf1 B₂) hdiv; rwa [entryAt_zero] at hd

private theorem seqProg_diverge_right {r R t₁ : Nat} {B₁ B₂ : RawRegProg} {regs regs₁ : List Nat}
    (hwf1 : WFProg r B₁) (hwf2 : WFProg r B₂) (hr : r ≤ R)
    (h1 : Executes (regStepCfg R B₁) (0, regs) t₁ (B₁.length, regs₁))
    (hdiv : ¬ ∃ u, HaltsIn (regStepCfg R B₂) (0, regs₁) u) :
    ¬ ∃ T, HaltsIn (regStepCfg R (seqProg B₁ B₂)) (0, regs) T := by
  have he1 := installed_exec (inst_seq_left hwf1 B₂) h1; rw [entryAt_zero] at he1
  have hd2 := installed_diverge hwf2 hr (inst_seq_right B₁ B₂) hdiv; rw [entryAt_self] at hd2
  exact executes_diverge he1 hd2

private theorem regStep_padRight {r R : Nat} {B : RawRegProg} (hwf : WFProg r B) (hr : r ≤ R)
    (pc : Nat) (regs pad : List Nat) (hregs : regs.length = r) :
    regStep R B pc (regs ++ pad) = (regStep r B pc regs).map (fun c => (c.1, c.2 ++ pad)) := by
  unfold regStep; rcases hget : B[pc]? with _ | ⟨op, na, nb⟩
  · rfl
  · obtain ⟨hop, hj, _, _⟩ := hwf (op, (na, nb)) (List.mem_of_getElem? hget)
    dsimp only [Option.map_some] at hop hj ⊢
    have hjR : (op - 1) / 2 < R := Nat.lt_of_lt_of_le hj hr
    have hjL : (op - 1) / 2 < regs.length := hregs ▸ hj
    simp only [hop, ↓reduceIte, hj, hjR, getD_append_left regs pad hjL, set_append_left regs pad hjL]
    split_ifs <;> rfl

private theorem padRight_exec {r R t : Nat} {B : RawRegProg} (hwf : WFProg r B) (hr : r ≤ R)
    (pad : List Nat) {c cf : RegConfig} (hc : c.2.length = r) (hex : Executes (regStepCfg r B) c t cf) :
    Executes (regStepCfg R B) (c.1, c.2 ++ pad) t (cf.1, cf.2 ++ pad) := by
  induction hex with
  | refl => exact Executes.refl _
  | @next c c' _ _ hs _ ih =>
    refine Executes.next ?_ (ih ((regStep_length hs).trans hc))
    unfold regStepCfg at hs ⊢; rw [regStep_padRight hwf hr c.1 c.2 pad hc, hs]; rfl

private theorem padRight_haltsIn {r R : Nat} {B : RawRegProg} (hwf : WFProg r B) (hr : r ≤ R) (pad : List Nat) :
    ∀ (t : Nat) {pc : Nat} {regs : List Nat} {cf : RegConfig},
      regs.length = r → Executes (regStepCfg R B) (pc, regs ++ pad) t cf →
      regStepCfg R B cf = none → HaltsIn (regStepCfg r B) (pc, regs) t := by
  intro t; induction t with
  | zero =>
    intro pc regs cf hlen hex hnone; cases hex
    refine ⟨(pc, regs), Executes.refl _, ?_⟩
    unfold regStepCfg at hnone ⊢; rw [regStep_padRight hwf hr pc regs pad hlen] at hnone
    exact Option.map_eq_none_iff.mp hnone
  | succ t ih =>
    intro pc regs cf hlen hex hnone; cases hex with
    | @next _ _ _ _ hs hex' =>
      unfold regStepCfg at hs; rw [regStep_padRight hwf hr pc regs pad hlen] at hs
      rcases hsB : regStep r B pc regs with _ | ⟨pc', regs'⟩
      · rw [hsB] at hs; cases hs
      · rw [hsB] at hs; injection hs with hc'; subst hc'
        obtain ⟨cfB, hexB, hnB⟩ := ih ((regStep_length hsB).trans hlen) hex' hnone
        exact ⟨cfB, Executes.next hsB hexB, hnB⟩

private theorem regStep_shiftRegProg (d R_sub : Nat) (B : RawRegProg) (pc : Nat)
    (pre sub : List Nat) (hpre : pre.length = d) :
    regStep (d + R_sub) (shiftRegProg d B) pc (pre ++ sub) =
      (regStep R_sub B pc sub).map (fun c => (c.1, pre ++ c.2)) := by
  unfold regStep shiftRegProg; rw [List.getElem?_map]
  rcases B[pc]? with _ | ⟨op, na, nb⟩
  · rfl
  · dsimp only [Option.map_some, shiftRegInstr]
    by_cases hop : op = 0
    · simp only [hop, ↓reduceIte]; rfl
    · have hop' : op + 2 * d ≠ 0 := Nat.ne_of_gt (Nat.add_pos_left (Nat.pos_of_ne_zero hop) _)
      simp only [hop, ↓reduceIte, hop', div2_shift op d hop, Nat.add_lt_add_iff_left, mod2_shift op d]
      by_cases hj : (op - 1) / 2 < R_sub
      · subst hpre; simp only [hj, ↓reduceIte, getD_append_right, set_append_right]; split_ifs <;> rfl
      · simp only [hj, ↓reduceIte]; rfl

private theorem shiftRegProg_exec {d R_sub t : Nat} {B : RawRegProg} {pre : List Nat}
    (hpre : pre.length = d) {c cf : RegConfig} (hex : Executes (regStepCfg R_sub B) c t cf) :
    Executes (regStepCfg (d + R_sub) (shiftRegProg d B)) (c.1, pre ++ c.2) t (cf.1, pre ++ cf.2) := by
  induction hex with
  | refl => exact Executes.refl _
  | @next c _ _ _ hs _ ih =>
    refine Executes.next ?_ ih; unfold regStepCfg at hs ⊢
    rw [regStep_shiftRegProg d R_sub B c.1 pre c.2 hpre, hs]; rfl

private theorem shiftRegProg_haltsIn {d R_sub : Nat} {B : RawRegProg} {pre : List Nat} (hpre : pre.length = d) :
    ∀ (t : Nat) {pc : Nat} {sub : List Nat} {cf : RegConfig},
      Executes (regStepCfg (d + R_sub) (shiftRegProg d B)) (pc, pre ++ sub) t cf →
      regStepCfg (d + R_sub) (shiftRegProg d B) cf = none → HaltsIn (regStepCfg R_sub B) (pc, sub) t := by
  intro t; induction t with
  | zero =>
    intro pc sub cf hex hnone; cases hex
    refine ⟨(pc, sub), Executes.refl _, ?_⟩
    unfold regStepCfg at hnone ⊢; rw [regStep_shiftRegProg d R_sub B pc pre sub hpre] at hnone
    exact Option.map_eq_none_iff.mp hnone
  | succ t ih =>
    intro pc sub cf hex hnone; cases hex with
    | @next _ _ _ _ hs hex' =>
      unfold regStepCfg at hs; rw [regStep_shiftRegProg d R_sub B pc pre sub hpre] at hs
      rcases hsB : regStep R_sub B pc sub with _ | ⟨pc', sub'⟩
      · rw [hsB] at hs; cases hs
      · rw [hsB] at hs; injection hs with hc'; subst hc'
        obtain ⟨cfB, hexB, hnB⟩ := ih hex' hnone
        exact ⟨cfB, Executes.next hsB hexB, hnB⟩

private theorem step_mkDec {R j z p : Nat} {P : RawRegProg} {regs : List Nat}
    (hp0 : P[0]? = some (mkDec j z p)) (hj : j < R) :
    regStep R P 0 regs = if regs.getD j 0 = 0 then some (z, regs) else some (p, regs.set j (regs.getD j 0 - 1)) := by
  unfold regStep; rw [hp0]; unfold mkDec; dsimp only
  have h2 : (2 * j + 2 - 1) / 2 = j := by change (2 * j + 1) / 2 = j; exact Nat.mul_add_div Nat.two_pos j 1
  have h3 : (2 * j + 2) % 2 = 0 := by rw [Nat.mul_add_mod]
  simp only [Nat.succ_ne_zero _, ↓reduceIte, h2, hj, h3, Nat.zero_ne_one]

private theorem step_mkDec_zero {R j z p : Nat} {P : RawRegProg} {regs : List Nat}
    (hp0 : P[0]? = some (mkDec j z p)) (hj : j < R) (hz : regs.getD j 0 = 0) :
    regStep R P 0 regs = some (z, regs) := by rw [step_mkDec hp0 hj]; simp only [hz, ↓reduceIte]

private theorem step_mkDec_pos {R j z p : Nat} {P : RawRegProg} {regs : List Nat}
    (hp0 : P[0]? = some (mkDec j z p)) (hj : j < R) (hpos : regs.getD j 0 ≠ 0) :
    regStep R P 0 regs = some (p, regs.set j (regs.getD j 0 - 1)) := by rw [step_mkDec hp0 hj]; simp only [hpos, ↓reduceIte]

private theorem whilePos_step_pos {R j t : Nat} {B : RawRegProg} {regs regs' : List Nat}
    (hj : j < R) (hpos : regs.getD j 0 ≠ 0)
    (hex : Executes (regStepCfg R B) (0, regs.set j (regs.getD j 0 - 1)) t (B.length, regs')) :
    Executes (regStepCfg R (whilePos j B)) (0, regs) (1 + t) (0, regs') :=
  execComp (Executes.next (step_mkDec_pos (P := whilePos j B) rfl hj hpos) (Executes.refl _)) (installed_exec (inst_whilePos j B) hex)

private theorem whilePos_step_zero {R j : Nat} {B : RawRegProg} {regs : List Nat}
    (hj : j < R) (hz : regs.getD j 0 = 0) :
    Executes (regStepCfg R (whilePos j B)) (0, regs) 1 ((whilePos j B).length, regs) := by
  rw [whilePos_length]; exact Executes.next (step_mkDec_zero (P := whilePos j B) rfl hj hz) (Executes.refl _)

private theorem whilePos_diverge_body {r R j : Nat} {B : RawRegProg} {regs : List Nat}
    (hwf : WFProg r B) (hr : r ≤ R) (hj : j < R) (hpos : regs.getD j 0 ≠ 0)
    (hdiv : ¬ ∃ u, HaltsIn (regStepCfg R B) (0, regs.set j (regs.getD j 0 - 1)) u) :
    ¬ ∃ T, HaltsIn (regStepCfg R (whilePos j B)) (0, regs) T :=
  executes_diverge (Executes.next (step_mkDec_pos (P := whilePos j B) rfl hj hpos) (Executes.refl _))
    (installed_diverge hwf hr (inst_whilePos j B) hdiv)

private theorem whilePos_chain {R j : Nat} {B : RawRegProg} (hj : j < R) (st : Nat → List Nat) :
    ∀ (N : Nat), (∀ i < N, (st i).getD j 0 ≠ 0 ∧
        ∃ t, Executes (regStepCfg R B) (0, (st i).set j ((st i).getD j 0 - 1)) t (B.length, st (i + 1))) →
      ∃ t, Executes (regStepCfg R (whilePos j B)) (0, st 0) t (0, st N)
  | 0, _ => ⟨0, Executes.refl _⟩
  | N + 1, h => by
    obtain ⟨t₁, hex1⟩ := whilePos_chain hj st N fun i hi => h i (Nat.lt_succ_of_lt hi)
    obtain ⟨hpos, t₂, hex2⟩ := h N (Nat.lt_succ_self N)
    exact ⟨t₁ + (1 + t₂), execComp hex1 (whilePos_step_pos hj hpos hex2)⟩

private theorem branchZero_exec_zero {R j t : Nat} {Bz Bp : RawRegProg} {regs regs' : List Nat}
    (hj : j < R) (hz : regs.getD j 0 = 0) (hex : Executes (regStepCfg R Bz) (0, regs) t (Bz.length, regs')) :
    Executes (regStepCfg R (branchZero j Bz Bp)) (0, regs) (1 + t) ((branchZero j Bz Bp).length, regs') := by
  rw [branchZero_length]
  exact execComp (Executes.next (step_mkDec_zero (P := branchZero j Bz Bp) rfl hj hz) (Executes.refl _))
    (installed_exec (inst_branch_left j Bz Bp) hex)

private theorem branchZero_exec_pos {R j t : Nat} {Bz Bp : RawRegProg} {regs regs' : List Nat}
    (hj : j < R) (hpos : regs.getD j 0 ≠ 0)
    (hex : Executes (regStepCfg R Bp) (0, regs.set j (regs.getD j 0 - 1)) t (Bp.length, regs')) :
    Executes (regStepCfg R (branchZero j Bz Bp)) (0, regs) (1 + t) ((branchZero j Bz Bp).length, regs') := by
  rw [branchZero_length]
  exact execComp (Executes.next (step_mkDec_pos (P := branchZero j Bz Bp) rfl hj hpos) (Executes.refl _))
    (installed_exec (inst_branch_right j Bz Bp) hex)

/-! ## Terminating Register Blocks (`RunsFrom`) and `Nat.pair` / `Nat.unpair` Gadgets -/

/-- Big-step termination relation: starting at PC `0` with register state `a`, `B` reaches exit PC `B.length` with register state `b`. -/
abbrev RunsFrom (r : Nat) (B : RawRegProg) (a b : List Nat) : Prop :=
  ∃ t, Executes (regStepCfg r B) (0, a) t (B.length, b)

private theorem RunsFrom.nop (r : Nat) (a : List Nat) : RunsFrom r [] a a := ⟨0, Executes.refl _⟩

private theorem RunsFrom.seq {r : Nat} {B₁ B₂ : RawRegProg} {a b c : List Nat}
    (hwf1 : WFProg r B₁) (h1 : RunsFrom r B₁ a b) (h2 : RunsFrom r B₂ b c) : RunsFrom r (seqProg B₁ B₂) a c :=
  h1.elim fun t₁ hex1 => h2.elim fun t₂ hex2 => ⟨t₁ + t₂, seqProg_exec hwf1 hex1 hex2⟩

private theorem RunsFrom.inc {r j : Nat} (hj : j < r) (a : List Nat) :
    RunsFrom r (incProg j) a (a.set j (a.getD j 0 + 1)) := by
  refine ⟨1, Executes.next ?_ (Executes.refl _)⟩
  unfold regStepCfg regStep incProg mkInc; dsimp only
  have h2 : (2 * j + 1 - 1) / 2 = j := by change (2 * j) / 2 = j; exact Nat.mul_div_right j Nat.two_pos
  simp only [List.getElem?_cons_zero, Nat.succ_ne_zero _, ↓reduceIte, h2, hj, Nat.mul_add_mod 2 j 1, List.length_singleton]

private theorem RunsFrom.pred {r j : Nat} (hj : j < r) (a : List Nat) :
    RunsFrom r (predProg j) a (a.set j (a.getD j 0 - 1)) := by
  have hlen : (predProg j).length = 1 := rfl
  by_cases hz : a.getD j 0 = 0
  · rw [show a.set j (a.getD j 0 - 1) = a by rw [hz, Nat.zero_sub, ← hz]; exact set_getD_self a j]
    exact ⟨1, hlen ▸ Executes.next (step_mkDec_zero (P := predProg j) rfl hj hz) (Executes.refl _)⟩
  · exact ⟨1, hlen ▸ Executes.next (step_mkDec_pos (P := predProg j) rfl hj hz) (Executes.refl _)⟩

private theorem RunsFrom.whileLoop {r j : Nat} {B : RawRegProg} (hj : j < r) (st : Nat → List Nat) (N : Nat)
    (hstep : ∀ i < N, (st i).getD j 0 ≠ 0 ∧ RunsFrom r B ((st i).set j ((st i).getD j 0 - 1)) (st (i + 1)))
    (hend : (st N).getD j 0 = 0) : RunsFrom r (whilePos j B) (st 0) (st N) :=
  (whilePos_chain hj st N hstep).elim fun t hex => ⟨t + 1, execComp hex (whilePos_step_zero hj hend)⟩

private theorem RunsFrom.clear {r j : Nat} (hj : j < r) (a : List Nat) (ha : a.length = r) :
    RunsFrom r (clearProg j) a (a.set j 0) := by
  have hja : j < a.length := ha ▸ hj; let v := a.getD j 0; let st := fun i => a.set j (v - i)
  have h0 : st 0 = a := by dsimp only [st, v]; rw [Nat.sub_zero, set_getD_self]
  have hN : st v = a.set j 0 := by dsimp only [st]; rw [Nat.sub_self]
  suffices RunsFrom r (clearProg j) (st 0) (st v) by rwa [h0, hN] at this
  refine RunsFrom.whileLoop hj st v (fun i hi => ?_) (by dsimp only [st]; rw [getD_set_self hja, Nat.sub_self])
  have hgi : (st i).getD j 0 = v - i := getD_set_self hja _
  refine ⟨hgi ▸ Nat.sub_ne_zero_of_lt hi, ?_⟩
  rw [show (st i).set j ((st i).getD j 0 - 1) = st (i + 1) by rw [hgi]; dsimp only [st]; rw [List.set_set, Nat.sub_sub]]
  exact RunsFrom.nop r _

private theorem RunsFrom.moveAdd {r s d : Nat} (hs : s < r) (hd : d < r) (hne : s ≠ d) (a : List Nat) (ha : a.length = r) :
    RunsFrom r (PNP.MinskyPartrec.moveAdd s d) a ((a.set d (a.getD d 0 + a.getD s 0)).set s 0) := by
  have hsa : s < a.length := ha ▸ hs; have hda : d < a.length := ha ▸ hd
  let v := a.getD s 0; let w := a.getD d 0; let st := fun i => (a.set d (w + i)).set s (v - i)
  have h0 : st 0 = a := by dsimp only [st, v, w]; rw [Nat.add_zero, Nat.sub_zero, set_getD_self, set_getD_self]
  have hN : st v = (a.set d (w + v)).set s 0 := by dsimp only [st]; rw [Nat.sub_self]
  suffices RunsFrom r (PNP.MinskyPartrec.moveAdd s d) (st 0) (st v) by rwa [h0, hN] at this
  refine RunsFrom.whileLoop hs st v (fun i hi => ?_) (by dsimp only [st]; rw [getD_set_self (by rw [List.length_set]; exact hsa), Nat.sub_self])
  have hgs : (st i).getD s 0 = v - i := getD_set_self (by rw [List.length_set]; exact hsa) _
  refine ⟨hgs ▸ Nat.sub_ne_zero_of_lt hi, ?_⟩
  have h1 := RunsFrom.inc hd ((st i).set s ((st i).getD s 0 - 1))
  have heq : (((st i).set s ((st i).getD s 0 - 1)).set d (((st i).set s ((st i).getD s 0 - 1)).getD d 0 + 1)) = st (i + 1) := by
    rw [hgs]; dsimp only [st]
    rw [List.set_set, getD_set_ne (by rw [List.length_set]; exact hsa) hne.symm, getD_set_self hda,
      list_set_comm hne, List.set_set, Nat.sub_sub, Nat.add_assoc]
  rwa [heq] at h1

private theorem RunsFrom.subToZero {r s d : Nat} (hs : s < r) (hd : d < r) (hne : s ≠ d) (a : List Nat) (ha : a.length = r) :
    RunsFrom r (PNP.MinskyPartrec.subToZero s d) a ((a.set d (a.getD d 0 - a.getD s 0)).set s 0) := by
  have hsa : s < a.length := ha ▸ hs; have hda : d < a.length := ha ▸ hd
  let v := a.getD s 0; let w := a.getD d 0; let st := fun i => (a.set d (w - i)).set s (v - i)
  have h0 : st 0 = a := by dsimp only [st, v, w]; rw [Nat.sub_zero, Nat.sub_zero, set_getD_self, set_getD_self]
  have hN : st v = (a.set d (w - v)).set s 0 := by dsimp only [st]; rw [Nat.sub_self]
  suffices RunsFrom r (PNP.MinskyPartrec.subToZero s d) (st 0) (st v) by rwa [h0, hN] at this
  refine RunsFrom.whileLoop hs st v (fun i hi => ?_) (by dsimp only [st]; rw [getD_set_self (by rw [List.length_set]; exact hsa), Nat.sub_self])
  have hgs : (st i).getD s 0 = v - i := getD_set_self (by rw [List.length_set]; exact hsa) _
  refine ⟨hgs ▸ Nat.sub_ne_zero_of_lt hi, ?_⟩
  have h1 := RunsFrom.pred hd ((st i).set s ((st i).getD s 0 - 1))
  have heq : (((st i).set s ((st i).getD s 0 - 1)).set d (((st i).set s ((st i).getD s 0 - 1)).getD d 0 - 1)) = st (i + 1) := by
    rw [hgs]; dsimp only [st]
    rw [List.set_set, getD_set_ne (by rw [List.length_set]; exact hsa) hne.symm, getD_set_self hda,
      list_set_comm hne, List.set_set, Nat.sub_sub, Nat.sub_sub]
  rwa [heq] at h1

private theorem wf_inc {r j : Nat} (hj : j < r) : WFProg r (incProg j) := fun _ hm => by
  rcases List.mem_singleton.mp hm with rfl
  exact ⟨Nat.succ_ne_zero _, by change (2 * j) / 2 < r; rw [Nat.mul_div_right j Nat.two_pos]; exact hj, Nat.le_refl 1, Nat.zero_le 1⟩
private theorem wf_pred {r j : Nat} (hj : j < r) : WFProg r (predProg j) := fun _ hm => by
  rcases List.mem_singleton.mp hm with rfl
  exact ⟨Nat.succ_ne_zero _, by change (2 * j + 1) / 2 < r; rw [Nat.mul_add_div Nat.two_pos j 1]; exact hj, Nat.le_refl 1, Nat.le_refl 1⟩
private theorem wf_clear {r j : Nat} (hj : j < r) : WFProg r (clearProg j) := wf_whilePos hj (fun _ hm => nomatch hm)
private theorem wf_moveAdd {r s d : Nat} (hs : s < r) (hd : d < r) : WFProg r (moveAdd s d) := wf_whilePos hs (wf_inc hd)
private theorem wf_subToZero {r s d : Nat} (hs : s < r) (hd : d < r) : WFProg r (subToZero s d) := wf_whilePos hs (wf_pred hd)
private theorem wf_copyAdd {r s d t : Nat} (hs : s < r) (hd : d < r) (ht : t < r) : WFProg r (copyAdd s d t) :=
  wf_seq (wf_clear ht) (wf_seq (wf_whilePos hs (wf_seq (wf_inc hd) (wf_inc ht))) (wf_moveAdd ht hs))
private theorem wi {r j : Nat} (h : decide (j < r) = true) : WFProg r (incProg j) := wf_inc (dt h)
private theorem wc {r j : Nat} (h : decide (j < r) = true) : WFProg r (clearProg j) := wf_clear (dt h)
private theorem wma {r s d : Nat} (h : decide (s < r ∧ d < r) = true) : WFProg r (moveAdd s d) :=
  let ⟨hs, hd⟩ := dt h; wf_moveAdd hs hd
private theorem wst {r s d : Nat} (h : decide (s < r ∧ d < r) = true) : WFProg r (subToZero s d) :=
  let ⟨hs, hd⟩ := dt h; wf_subToZero hs hd
private theorem wca {r s d t : Nat} (h : decide (s < r ∧ d < r ∧ t < r) = true) : WFProg r (copyAdd s d t) :=
  let ⟨hs, hd, ht⟩ := dt h; wf_copyAdd hs hd ht
private theorem wwp {r j : Nat} {B : RawRegProg} (h : decide (j < r) = true) (hB : WFProg r B) : WFProg r (whilePos j B) :=
  wf_whilePos (dt h) hB
private theorem wbz {r j : Nat} {Bz Bp : RawRegProg} (h : decide (j < r) = true) (hz : WFProg r Bz) (hp : WFProg r Bp) :
    WFProg r (branchZero j Bz Bp) := wf_branchZero (dt h) hz hp

private theorem RunsFrom.copyAdd {r s d t : Nat} (hs : s < r) (hd : d < r) (ht : t < r)
    (hsd : s ≠ d) (hst : s ≠ t) (hdt : d ≠ t) (a : List Nat) (ha : a.length = r) :
    RunsFrom r (PNP.MinskyPartrec.copyAdd s d t) a ((a.set d (a.getD d 0 + a.getD s 0)).set t 0) := by
  have hsa : s < a.length := ha ▸ hs; have hda : d < a.length := ha ▸ hd; have hta : t < a.length := ha ▸ ht
  have hc := RunsFrom.clear ht a ha; let a1 := a.set t 0; have ha1 : a1.length = r := by rw [List.length_set, ha]
  let v := a.getD s 0; let w := a.getD d 0; let st := fun i => ((a1.set d (w + i)).set t i).set s (v - i)
  have hst0 : st 0 = a1 := by
    dsimp only [st, a1, v, w]
    rw [Nat.add_zero, Nat.sub_zero, list_set_comm hdt, List.set_set, list_set_comm hdt.symm, set_getD_self, list_set_comm hst.symm, set_getD_self]
  have hw : RunsFrom r (whilePos s (seqProg (incProg d) (incProg t))) a1 (st v) := by
    suffices RunsFrom r (whilePos s (seqProg (incProg d) (incProg t))) (st 0) (st v) by rwa [hst0] at this
    refine RunsFrom.whileLoop hs st v (fun i hi => ?_) (by dsimp only [st]; rw [getD_set_self (by simp only [List.length_set, a1, hsa]), Nat.sub_self])
    have hgs : (st i).getD s 0 = v - i := getD_set_self (by simp only [List.length_set, a1, hsa]) _
    refine ⟨hgs ▸ Nat.sub_ne_zero_of_lt hi, ?_⟩; let b0 := (st i).set s ((st i).getD s 0 - 1)
    have hs1 := RunsFrom.seq (wf_inc hd) (RunsFrom.inc hd b0) (RunsFrom.inc ht (b0.set d (b0.getD d 0 + 1)))
    have heq : (b0.set d (b0.getD d 0 + 1)).set t ((b0.set d (b0.getD d 0 + 1)).getD t 0 + 1) = st (i + 1) := by
      dsimp only [b0, st]; rw [hgs, List.set_set,
        getD_set_ne (by simp only [List.length_set, a1, hsa]) hsd.symm, getD_set_ne (by simp only [List.length_set, a1, hta]) hdt,
        getD_set_self (by simp only [List.length_set, a1, hda]), getD_set_ne (by simp only [List.length_set, a1, hda]) hdt.symm,
        getD_set_ne (by simp only [List.length_set, a1, hsa]) hst.symm, getD_set_self (by simp only [List.length_set, a1, hta]),
        list_set_comm hsd, list_set_comm hdt.symm, List.set_set, list_set_comm hst, List.set_set, Nat.sub_sub, Nat.add_assoc]
    rwa [heq] at hs1
  have hm := RunsFrom.moveAdd ht hs hst.symm (st v) (by simp only [List.length_set, st, ha1])
  have hfin : ((st v).set s ((st v).getD s 0 + (st v).getD t 0)).set t 0 = (a.set d (w + v)).set t 0 := by
    dsimp only [st, a1, v, w]; rw [getD_set_self (by simp only [List.length_set, hsa]), Nat.sub_self, Nat.zero_add,
      getD_set_ne (by simp only [List.length_set, hsa]) hst.symm, getD_set_self (by simp only [List.length_set, hta]),
      List.set_set, list_set_comm hst, List.set_set, list_set_comm hdt, List.set_set,
      list_set_comm hdt.symm, list_set_comm hst.symm, list_set_comm hsd.symm, set_getD_self]
  rw [hfin] at hm; exact RunsFrom.seq (wf_clear ht) hc (RunsFrom.seq (wf_whilePos hs (wf_seq (wf_inc hd) (wf_inc ht))) hw hm)

private theorem rf_bz0 {r j : Nat} {Bz Bp : RawRegProg} {a b : List Nat}
    (hj : decide (j < r) = true) (hz : a.getD j 0 = 0) (h : RunsFrom r Bz a b) : RunsFrom r (branchZero j Bz Bp) a b :=
  h.elim fun t hex => ⟨1 + t, branchZero_exec_zero (dt hj) hz hex⟩
private theorem rf_bzp {r j : Nat} {Bz Bp : RawRegProg} {a b : List Nat}
    (hj : decide (j < r) = true) (hp : a.getD j 0 ≠ 0) (h : RunsFrom r Bp (a.set j (a.getD j 0 - 1)) b) :
    RunsFrom r (branchZero j Bz Bp) a b :=
  h.elim fun t hex => ⟨1 + t, branchZero_exec_pos (dt hj) hp hex⟩
private theorem runInc {r j : Nat} {a b : List Nat} (hj : decide (j < r) = true) (hb : a.set j (a.getD j 0 + 1) = b) :
    RunsFrom r (incProg j) a b := hb ▸ RunsFrom.inc (dt hj) a
private theorem runMoveZ {r s d : Nat} {a b : List Nat} (h : decide (s < r ∧ d < r ∧ s ≠ d) = true)
    (ha : a.length = r) (hz : a.getD d 0 = 0) (hb : (a.set d (a.getD s 0)).set s 0 = b) : RunsFrom r (moveAdd s d) a b := by
  obtain ⟨hs, hd, hne⟩ := dt h; have h1 := RunsFrom.moveAdd hs hd hne a ha; rwa [hz, Nat.zero_add, hb] at h1
private theorem runCopy {r s d t : Nat} {a b : List Nat} (h : decide (s < r ∧ d < r ∧ t < r ∧ s ≠ d ∧ s ≠ t ∧ d ≠ t) = true)
    (ha : a.length = r) (hb : (a.set d (a.getD d 0 + a.getD s 0)).set t 0 = b) : RunsFrom r (copyAdd s d t) a b :=
  let ⟨hs, hd, ht, hsd, hst, hdt⟩ := dt h; hb ▸ RunsFrom.copyAdd hs hd ht hsd hst hdt a ha
private theorem seqInc {r j : Nat} {B₂ : RawRegProg} {a m b : List Nat}
    (hj : decide (j < r) = true) (hm : a.set j (a.getD j 0 + 1) = m) (h2 : RunsFrom r B₂ m b) :
    RunsFrom r (seqProg (incProg j) B₂) a b := RunsFrom.seq (wf_inc (dt hj)) (runInc hj hm) h2
private theorem seqClear {r j : Nat} {B₂ : RawRegProg} {a m b : List Nat}
    (hj : decide (j < r) = true) (ha : a.length = r) (hm : a.set j 0 = m) (h2 : RunsFrom r B₂ m b) :
    RunsFrom r (seqProg (clearProg j) B₂) a b := RunsFrom.seq (wf_clear (dt hj)) (hm ▸ RunsFrom.clear (dt hj) a ha) h2
private theorem runClear {r j : Nat} {a b : List Nat} (hj : decide (j < r) = true) (ha : a.length = r) (hb : a.set j 0 = b) :
    RunsFrom r (clearProg j) a b := hb ▸ RunsFrom.clear (dt hj) a ha
private theorem seqMoveZ {r s d : Nat} {B₂ : RawRegProg} {a m b : List Nat}
    (h : decide (s < r ∧ d < r ∧ s ≠ d) = true) (ha : a.length = r) (hz : a.getD d 0 = 0)
    (hm : (a.set d (a.getD s 0)).set s 0 = m) (h2 : RunsFrom r B₂ m b) : RunsFrom r (seqProg (moveAdd s d) B₂) a b :=
  let ⟨hs, hd, _⟩ := dt h; RunsFrom.seq (wf_moveAdd hs hd) (runMoveZ h ha hz hm) h2
private theorem seqSub {r s d : Nat} {B₂ : RawRegProg} {a m b : List Nat}
    (h : decide (s < r ∧ d < r ∧ s ≠ d) = true) (ha : a.length = r)
    (hm : (a.set d (a.getD d 0 - a.getD s 0)).set s 0 = m) (h2 : RunsFrom r B₂ m b) : RunsFrom r (seqProg (subToZero s d) B₂) a b :=
  let ⟨hs, hd, hne⟩ := dt h; RunsFrom.seq (wf_subToZero hs hd) (hm ▸ RunsFrom.subToZero hs hd hne a ha) h2
private theorem seqCopy {r s d t : Nat} {B₂ : RawRegProg} {a m b : List Nat}
    (h : decide (s < r ∧ d < r ∧ t < r ∧ s ≠ d ∧ s ≠ t ∧ d ≠ t) = true) (ha : a.length = r)
    (hm : (a.set d (a.getD d 0 + a.getD s 0)).set t 0 = m) (h2 : RunsFrom r B₂ m b) : RunsFrom r (seqProg (copyAdd s d t) B₂) a b :=
  let ⟨hs, hd, ht, _⟩ := dt h; RunsFrom.seq (wf_copyAdd hs hd ht) (runCopy h ha hm) h2
private theorem seqCopyZ {r s d t : Nat} {B₂ : RawRegProg} {a m b : List Nat}
    (h : decide (s < r ∧ d < r ∧ t < r ∧ s ≠ d ∧ s ≠ t ∧ d ≠ t) = true) (ha : a.length = r) (hz : a.getD d 0 = 0)
    (hm : (a.set d (a.getD s 0)).set t 0 = m) (h2 : RunsFrom r B₂ m b) : RunsFrom r (seqProg (copyAdd s d t) B₂) a b :=
  let ⟨hs, hd, ht, hsd, hst, hdt⟩ := dt h
  RunsFrom.seq (wf_copyAdd hs hd ht) (by have h1 := RunsFrom.copyAdd hs hd ht hsd hst hdt a ha; rwa [hz, Nat.zero_add, hm] at h1) h2
private theorem runCopyZ {r s d t : Nat} {a b : List Nat}
    (h : decide (s < r ∧ d < r ∧ t < r ∧ s ≠ d ∧ s ≠ t ∧ d ≠ t) = true) (ha : a.length = r) (hz : a.getD d 0 = 0)
    (hb : (a.set d (a.getD s 0)).set t 0 = b) : RunsFrom r (copyAdd s d t) a b := by
  obtain ⟨hs, hd, ht, hsd, hst, hdt⟩ := dt h
  have h1 := RunsFrom.copyAdd hs hd ht hsd hst hdt a ha; rwa [hz, Nat.zero_add, hb] at h1

private theorem RunsFrom.pad {r R : Nat} {B : RawRegProg} {a b : List Nat}
    (hwf : WFProg r B) (hr : r ≤ R) (ha : a.length = r) (h : RunsFrom r B a b) (pad : List Nat) :
    RunsFrom R B (a ++ pad) (b ++ pad) := h.elim fun t hex => ⟨t, padRight_exec hwf hr pad ha hex⟩

private theorem RunsFrom.shift (d : Nat) {r : Nat} {B : RawRegProg} {a b : List Nat}
    (pre : List Nat) (hpre : pre.length = d) (h : RunsFrom r B a b) :
    RunsFrom (d + r) (shiftRegProg d B) (pre ++ a) (pre ++ b) :=
  h.elim fun t hex => ⟨t, (shiftRegProg_length d B).symm ▸ shiftRegProg_exec hpre hex⟩

private theorem sub_add_sub {R a b : Nat} (hb : b ≤ R) (hab : a ≤ b) : (b - a) + (R - b) = R - a := by
  rw [Nat.add_comm, ← Nat.add_sub_assoc hab, Nat.sub_add_cancel hb]

private theorem rep0_pad (pre : List Nat) {R b : Nat} (hb : b ≤ R) (hab : decide (pre.length ≤ b) = true) :
    (pre ++ rep0 (b - pre.length)) ++ rep0 (R - b) = pre ++ rep0 (R - pre.length) := by
  rw [List.append_assoc, ← List.replicate_add, sub_add_sub hb (dt hab)]

private theorem pad_runs {r R : Nat} {B : RawRegProg} {a b a' b' : List Nat}
    (hwf : WFProg r B) (hr : r ≤ R) (ha : a.length = r)
    (hl : a ++ rep0 (R - r) = a') (hr' : b ++ rep0 (R - r) = b')
    (h : RunsFrom r B a b) : RunsFrom R B a' b' := by
  rw [← hl, ← hr']; exact RunsFrom.pad hwf hr ha h (rep0 (R - r))

private theorem seq_div_left {R : Nat} {B₁ B₂ : RawRegProg} {regs : List Nat}
    (hwf1 : WFProg R B₁) (hdiv : ¬ ∃ u, HaltsIn (regStepCfg R B₁) (0, regs) u) :
    ¬ ∃ T, HaltsIn (regStepCfg R (seqProg B₁ B₂)) (0, regs) T := seqProg_diverge_left hwf1 (Nat.le_refl R) hdiv

private theorem seq_div_right {R : Nat} {B₁ B₂ : RawRegProg} {regs regs₁ : List Nat}
    (hwf1 : WFProg R B₁) (hwf2 : WFProg R B₂) (h1 : RunsFrom R B₁ regs regs₁)
    (hdiv : ¬ ∃ u, HaltsIn (regStepCfg R B₂) (0, regs₁) u) :
    ¬ ∃ T, HaltsIn (regStepCfg R (seqProg B₁ B₂)) (0, regs) T :=
  h1.elim fun _ hex1 => seqProg_diverge_right hwf1 hwf2 (Nat.le_refl R) hex1 hdiv

/-- One step of the inverse-Cantor-pairing state transition used by `unpairProg` to compute `Nat.unpair`. -/
def unpairStep (p : Nat × Nat) : Nat × Nat :=
  if p.1 + 1 < p.2 then (p.1 + 1, p.2)
  else if p.1 < p.2 then (p.2, 0)
  else if p.2 < p.1 then (p.1, p.2 + 1)
  else (0, p.1 + 1)

private theorem pair_unpairStep (p : Nat × Nat) :
    Nat.pair (unpairStep p).1 (unpairStep p).2 = Nat.pair p.1 p.2 + 1 := by
  rcases p with ⟨a, b⟩; unfold unpairStep; dsimp only
  split_ifs with h1 h2 h3
  · simp only [Nat.pair, h1, Nat.lt_of_succ_lt h1, ↓reduceIte]; simp +arith only
  · have hb : b = a + 1 := Nat.le_antisymm (Nat.le_of_not_lt h1) h2; subst hb
    simp only [Nat.pair, Nat.not_lt_zero, Nat.lt_succ_self, ↓reduceIte]; simp +arith only
  · simp only [Nat.pair, Nat.not_lt_of_ge h3, h2, ↓reduceIte]; simp +arith only
  · rw [Nat.le_antisymm (Nat.le_of_not_lt h2) (Nat.le_of_not_lt h3)]
    simp only [Nat.pair, Nat.zero_lt_succ, Nat.lt_irrefl, ↓reduceIte, Nat.add_zero]
    rw [Nat.add_mul, Nat.mul_add]; simp +arith only

private theorem unpairStep_iter_eq (n : Nat) : unpairStep^[n] (0, 0) = n.unpair := by
  have hp : Nat.pair (unpairStep^[n] (0, 0)).1 (unpairStep^[n] (0, 0)).2 = n := by
    induction n with | zero => rfl | succ n ih => rw [Function.iterate_succ_apply', pair_unpairStep, ih]
  conv_rhs => rw [← hp, Nat.unpair_pair]

/-- Register-machine loop body implementing one `unpairStep` transition on registers `1, 2` using scratch registers `3, 4, 5`. -/
def unpairStepBody : RawRegProg :=
  seqProg (copyAdd 1 3 5) <| seqProg (copyAdd 2 4 5) <| seqProg (subToZero 3 4) <|
  branchZero 4
    (seqProg (copyAdd 1 3 5) <| seqProg (copyAdd 2 4 5) <| seqProg (subToZero 4 3) <|
     branchZero 3 (seqProg (clearProg 1) (incProg 2)) (seqProg (clearProg 3) (incProg 2)))
    (branchZero 4 (seqProg (clearProg 1) (moveAdd 2 1)) (seqProg (clearProg 4) (incProg 1)))

/-- Register block unpacking register `0` into `(reg[1], reg[2]) = Nat.unpair reg[0]` (leaving `reg[0] = 0`). -/
def unpairProg : RawRegProg := whilePos 0 unpairStepBody

/-- Register block computing `reg[0] := Nat.pair reg[1] reg[2]` and clearing `reg[1], reg[2]` using scratch registers `3, 4, 5`. -/
def pairProg : RawRegProg :=
  seqProg (copyAdd 1 3 5) <| seqProg (copyAdd 2 4 5) <| seqProg (subToZero 3 4) <|
  branchZero 4
    (seqProg (moveAdd 2 0) <| seqProg (copyAdd 1 0 5) <| seqProg (copyAdd 1 2 5) <|
     seqProg (whilePos 1 (copyAdd 2 0 5)) (clearProg 2))
    (seqProg (clearProg 4) <| seqProg (moveAdd 1 0) <| seqProg (copyAdd 2 1 5) <|
     seqProg (whilePos 1 (copyAdd 2 0 5)) (clearProg 2))

private theorem wf_unpairProg : WFProg 6 unpairProg :=
  wwp rfl <| wf_seq (wca rfl) <| wf_seq (wca rfl) <| wf_seq (wst rfl) <|
    wbz rfl (wf_seq (wca rfl) <| wf_seq (wca rfl) <| wf_seq (wst rfl) <| wbz rfl (wf_seq (wc rfl) (wi rfl)) (wf_seq (wc rfl) (wi rfl)))
      (wbz rfl (wf_seq (wc rfl) (wma rfl)) (wf_seq (wc rfl) (wi rfl)))

private theorem wf_pairProg : WFProg 6 pairProg :=
  wf_seq (wca rfl) <| wf_seq (wca rfl) <| wf_seq (wst rfl) <| wbz rfl
    (wf_seq (wma rfl) <| wf_seq (wca rfl) <| wf_seq (wca rfl) <| wf_seq (wwp rfl (wca rfl)) (wc rfl))
    (wf_seq (wc rfl) <| wf_seq (wma rfl) <| wf_seq (wca rfl) <| wf_seq (wwp rfl (wca rfl)) (wc rfl))

private theorem unpairStepBody_runs (m a b : Nat) :
    RunsFrom 6 unpairStepBody [m, a, b, 0, 0, 0]
      [m, (unpairStep (a, b)).1, (unpairStep (a, b)).2, 0, 0, 0] := by
  refine seqCopyZ (m := [m, a, b, a, 0, 0]) rfl rfl rfl rfl <|
    seqCopyZ (m := [m, a, b, a, b, 0]) rfl rfl rfl rfl <| seqSub (m := [m, a, b, 0, b - a, 0]) rfl rfl rfl ?_
  by_cases hba : b - a = 0
  · have hle : b ≤ a := Nat.sub_eq_zero_iff_le.mp hba
    have hn1 : ¬ a + 1 < b := Nat.not_lt_of_ge (Nat.le_succ_of_le hle)
    have hn2 : ¬ a < b := Nat.not_lt_of_ge hle
    rw [hba]; refine rf_bz0 rfl rfl <| seqCopyZ (m := [m, a, b, a, 0, 0]) rfl rfl rfl rfl <|
      seqCopyZ (m := [m, a, b, a, b, 0]) rfl rfl rfl rfl <| seqSub (m := [m, a, b, a - b, 0, 0]) rfl rfl rfl ?_
    by_cases hab : a - b = 0
    · rw [Nat.le_antisymm hle (Nat.sub_eq_zero_iff_le.mp hab)]
      simp only [Nat.sub_self, unpairStep, Nat.lt_irrefl, Nat.not_lt_of_ge (Nat.le_succ a), ↓reduceIte]
      refine rf_bz0 rfl rfl (seqClear rfl rfl rfl ?_); exact runInc rfl rfl
    · simp only [unpairStep, hn1, hn2, Nat.lt_of_sub_ne_zero hab, ↓reduceIte]
      refine rf_bzp rfl hab (seqClear rfl rfl rfl ?_); exact runInc rfl rfl
  · have hlt : a < b := Nat.lt_of_sub_ne_zero hba
    refine rf_bzp rfl hba ?_
    by_cases hba1 : b - a - 1 = 0
    · have hn1 : ¬ a + 1 < b := Nat.not_lt_of_ge (Nat.sub_eq_zero_iff_le.mp (Nat.sub_sub b a 1 ▸ hba1))
      simp only [unpairStep, hn1, hlt, ↓reduceIte]
      refine rf_bz0 rfl hba1 ?_
      rw [show ([m, a, b, 0, b - a, 0].set 4 ([m, a, b, 0, b - a, 0].getD 4 0 - 1)) = [m, a, b, 0, 0, 0] by
        simp only [List.set, List.getD, Option.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, hba1]]
      refine seqClear rfl rfl rfl ?_; exact runMoveZ rfl rfl rfl rfl
    · simp only [unpairStep, Nat.lt_of_sub_ne_zero (Nat.sub_sub b a 1 ▸ hba1), ↓reduceIte]
      refine rf_bzp rfl hba1 (seqClear rfl rfl rfl ?_); exact runInc rfl rfl

private theorem unpairProg_runs (x : Nat) :
    RunsFrom 6 unpairProg [x, 0, 0, 0, 0, 0] [0, x.unpair.1, x.unpair.2, 0, 0, 0] := by
  let st := fun i => [x - i, (unpairStep^[i] (0, 0)).1, (unpairStep^[i] (0, 0)).2, 0, 0, 0]
  have hN : st x = [0, x.unpair.1, x.unpair.2, 0, 0, 0] := by dsimp only [st]; rw [Nat.sub_self, unpairStep_iter_eq]
  suffices RunsFrom 6 unpairProg (st 0) (st x) by rwa [hN] at this
  refine RunsFrom.whileLoop (dt rfl) st x (fun i hi => ⟨Nat.sub_ne_zero_of_lt hi, ?_⟩) (Nat.sub_self x)
  simp only [st, List.getD, List.set, Option.getD, List.getElem?_cons_zero, Nat.sub_sub, Function.iterate_succ_apply']
  exact unpairStepBody_runs (x - (i + 1)) (unpairStep^[i] (0, 0)).1 (unpairStep^[i] (0, 0)).2

private theorem mulAdd_runs (d u v : Nat) :
    RunsFrom 6 (whilePos 1 (copyAdd 2 0 5)) [d, u, v, 0, 0, 0] [d + u * v, 0, v, 0, 0, 0] := by
  let st := fun i => [d + i * v, u - i, v, 0, 0, 0]
  have h0 : st 0 = [d, u, v, 0, 0, 0] := by dsimp only [st]; rw [Nat.zero_mul, Nat.add_zero, Nat.sub_zero]
  have hN : st u = [d + u * v, 0, v, 0, 0, 0] := by dsimp only [st]; rw [Nat.sub_self]
  suffices RunsFrom 6 (whilePos 1 (copyAdd 2 0 5)) (st 0) (st u) by rwa [h0, hN] at this
  refine RunsFrom.whileLoop (dt rfl) st u (fun i hi => ⟨Nat.sub_ne_zero_of_lt hi, ?_⟩) (Nat.sub_self u)
  exact runCopy rfl rfl (by simp only [st, List.getD, List.set, Option.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Nat.succ_mul, ← Nat.add_assoc, Nat.sub_sub])

private theorem pairProg_runs (a b : Nat) :
    RunsFrom 6 pairProg [0, a, b, 0, 0, 0] [Nat.pair a b, 0, 0, 0, 0, 0] := by
  refine seqCopyZ (m := [0, a, b, a, 0, 0]) rfl rfl rfl rfl <|
    seqCopyZ (m := [0, a, b, a, b, 0]) rfl rfl rfl rfl <| seqSub (m := [0, a, b, 0, b - a, 0]) rfl rfl rfl ?_
  by_cases hba : b - a = 0
  · have hnlt : ¬ a < b := Nat.not_lt_of_ge (Nat.sub_eq_zero_iff_le.mp hba)
    have hp : b + a + a * a = Nat.pair a b := by simp only [Nat.pair, hnlt, ↓reduceIte]; simp +arith only
    rw [hba]; refine rf_bz0 rfl rfl <| seqMoveZ rfl rfl rfl rfl <| seqCopy rfl rfl rfl <| seqCopyZ (m := [b + a, a, a, 0, 0, 0]) rfl rfl rfl rfl <|
      RunsFrom.seq (wwp rfl (wca rfl)) (mulAdd_runs (b + a) a a) ?_
    exact runClear rfl rfl (by dsimp only [List.set]; rw [hp])
  · have hlt : a < b := Nat.lt_of_sub_ne_zero hba
    have hp : a + b * b = Nat.pair a b := by simp only [Nat.pair, hlt, ↓reduceIte, Nat.add_comm]
    refine rf_bzp rfl hba <| seqClear rfl rfl rfl <| seqMoveZ rfl rfl rfl rfl <| seqCopyZ (m := [a, b, b, 0, 0, 0]) rfl rfl rfl rfl <|
      RunsFrom.seq (wwp rfl (wca rfl)) (mulAdd_runs a b b) ?_
    exact runClear rfl rfl (by dsimp only [List.set]; rw [hp])

/-! ## 8-Constructor `Nat.Partrec.Code` Compiler and Clean-Scratch Specification -/

/-- Compiled 1-register machine for `Code.zero`. -/
def baseZero : Nat × RawRegProg := (1, clearProg 0)
/-- Compiled 1-register machine for `Code.succ`. -/
def baseSucc : Nat × RawRegProg := (1, incProg 0)
/-- Compiled 6-register machine for `Code.left` (`Nat.unpair.1`). -/
def baseLeft : Nat × RawRegProg := (6, seqProg unpairProg (seqProg (clearProg 2) (moveAdd 1 0)))
/-- Compiled 6-register machine for `Code.right` (`Nat.unpair.2`). -/
def baseRight : Nat × RawRegProg := (6, seqProg unpairProg (seqProg (clearProg 1) (moveAdd 2 0)))

/-- Prologue for `stepPair`: duplicates input `reg[0]` into `reg[1]` and moves original into `reg[2]` before running `f` shifted by `2`. -/
def pairGlue1 : RawRegProg := seqProg (copyAdd 0 1 3) (moveAdd 0 2)
/-- Mid-stage glue for `stepPair`: saves `f(x)` from `reg[2]` to `reg[0]` and moves saved `x` from `reg[1]` to `reg[2]` before running `g`. -/
def pairGlue2 : RawRegProg := seqProg (moveAdd 2 0) (moveAdd 1 2)
/-- Epilogue for `stepPair`: moves `f(x)` into `reg[1]` and packs `(reg[1], reg[2])` via `pairProg`. -/
def pairGlue3 : RawRegProg := seqProg (moveAdd 0 1) pairProg

/-- Compiler combinator for `Code.pair f g`, isolating sub-machines in shifted register frames. -/
def stepPair (hf hg : Nat × RawRegProg) : Nat × RawRegProg :=
  (max 6 (2 + max hf.1 hg.1),
   seqProg pairGlue1 (seqProg (shiftRegProg 2 hf.2) (seqProg pairGlue2 (seqProg (shiftRegProg 2 hg.2) pairGlue3))))

/-- Compiler combinator for `Code.comp f g`, running `g` followed by `f` in place. -/
def stepComp (hf hg : Nat × RawRegProg) : Nat × RawRegProg := (max hf.1 hg.1, seqProg hg.2 hf.2)

/-- Prologue for `stepPrec`: unpacks input `Nat.pair a n` into `reg[0] = a`, `reg[1] = n`, and copies `a` into `reg[4]` for the base call `f`. -/
def precInit : RawRegProg := seqProg unpairProg (seqProg (moveAdd 1 0) (seqProg (moveAdd 2 1) (copyAdd 0 4 5)))
/-- Moves the base-case result `f(a)` from `reg[4]` into accumulator `reg[3]`. -/
def precBasePost : RawRegProg := moveAdd 4 3
/-- Loop prologue for `stepPrec`: packs `(a, (y, ih))` into `reg[4]` for the shifted step call `g`. -/
def precBodyPre : RawRegProg :=
  seqProg (copyAdd 2 5 6) <| seqProg (moveAdd 3 6) <| seqProg (shiftRegProg 4 pairProg) <|
  seqProg (moveAdd 4 6) <| seqProg (copyAdd 0 5 7) (shiftRegProg 4 pairProg)
/-- Loop epilogue for `stepPrec`: moves `g`'s output into accumulator `reg[3]` and increments loop index `reg[2]`. -/
def precBodyPost : RawRegProg := seqProg (moveAdd 4 3) (incProg 2)
/-- Epilogue for `stepPrec`: clears `reg[0], reg[2]` and moves the final accumulator `reg[3]` into `reg[0]`. -/
def precDone : RawRegProg := seqProg (clearProg 0) (seqProg (clearProg 2) (moveAdd 3 0))

/-- Compiler combinator for primitive recursion `Code.prec f g`. -/
def stepPrec (hf hg : Nat × RawRegProg) : Nat × RawRegProg :=
  (max 10 (4 + max hf.1 hg.1),
   seqProg precInit <| seqProg (shiftRegProg 4 hf.2) <| seqProg precBasePost <|
   seqProg (whilePos 1 (seqProg precBodyPre (seqProg (shiftRegProg 4 hg.2) precBodyPost))) precDone)

/-- Prologue for `stepRfind`: unpacks `Nat.pair a k` into `reg[0] = a`, `reg[1] = k`, and sets loop flag `reg[2] = 1`. -/
def rfindInit : RawRegProg := seqProg unpairProg (seqProg (moveAdd 1 0) (seqProg (moveAdd 2 1) (incProg 2)))
/-- Loop prologue for `stepRfind`: packs `(a, cur)` into `reg[3]` for the shifted predicate call `f`. -/
def rfindBodyPre : RawRegProg := seqProg (copyAdd 0 4 6) (seqProg (copyAdd 1 5 6) (shiftRegProg 3 pairProg))
/-- Loop epilogue for `stepRfind`: exits when `reg[3] = 0`, otherwise clears `reg[3]`, increments `cur` (`reg[1]`), and re-arms loop flag `reg[2]`. -/
def rfindBodyPost : RawRegProg := branchZero 3 [] (seqProg (clearProg 3) (seqProg (incProg 1) (incProg 2)))
/-- Epilogue for `stepRfind`: clears `reg[0]` and moves the found witness `reg[1]` into `reg[0]`. -/
def rfindDone : RawRegProg := seqProg (clearProg 0) (moveAdd 1 0)

/-- Compiler combinator for unbounded search `Code.rfind' f`. -/
def stepRfind (hf : Nat × RawRegProg) : Nat × RawRegProg :=
  (max 9 (3 + hf.1), seqProg rfindInit <| seqProg (whilePos 2 (seqProg rfindBodyPre (seqProg (shiftRegProg 3 hf.2) rfindBodyPost))) rfindDone)

/-- Pure-`Nat` Minsky register-machine compiler from `Nat.Partrec.Code` to `(r, prog)`. -/
def compilePartrecToReg : Code → Nat × RawRegProg
  | .zero => baseZero
  | .succ => baseSucc
  | .left => baseLeft
  | .right => baseRight
  | .pair cf cg => stepPair (compilePartrecToReg cf) (compilePartrecToReg cg)
  | .comp cf cg => stepComp (compilePartrecToReg cf) (compilePartrecToReg cg)
  | .prec cf cg => stepPrec (compilePartrecToReg cf) (compilePartrecToReg cg)
  | .rfind' cf => stepRfind (compilePartrecToReg cf)

/-- Clean-scratch functional correctness specification: `P` uses `r ≥ 1` registers, is well-formed, terminates with `y :: 0...` whenever `y ∈ f x`, and never halts when `¬(f x).Dom`. -/
def Computes (f : Nat →. Nat) (r : Nat) (P : RawRegProg) : Prop :=
  1 ≤ r ∧ WFProg r P ∧
  (∀ x y, y ∈ f x → RunsFrom r P (x :: rep0 (r - 1)) (y :: rep0 (r - 1))) ∧
  (∀ x, ¬ (f x).Dom → ¬ ∃ T, HaltsIn (regStepCfg r P) (0, x :: rep0 (r - 1)) T)

private theorem Computes.mono {f : Nat →. Nat} {r R : Nat} {P : RawRegProg}
    (h : Computes f r P) (hr : r ≤ R) : Computes f R P := by
  obtain ⟨hr1, hwf, hhalt, hdiv⟩ := h
  have hlen : ∀ v, (v :: rep0 (r - 1)).length = r := fun v => by rw [List.length_cons, List.length_replicate, Nat.sub_add_cancel hr1]
  have hrep : ∀ v, (v :: rep0 (r - 1)) ++ rep0 (R - r) = v :: rep0 (R - 1) :=
    fun v => by rw [List.cons_append, ← List.replicate_add, sub_add_sub hr hr1]
  refine ⟨Nat.le_trans hr1 hr, wf_mono hr hwf, fun x y hy => ?_, fun x hx hh => hh.elim fun T hc => hc.elim fun _ hb => ?_⟩
  · rw [← hrep x, ← hrep y]; exact RunsFrom.pad hwf hr (hlen x) (hhalt x y hy) _
  · have hex := hb.1; rw [← hrep x] at hex; exact hdiv x hx ⟨T, padRight_haltsIn hwf hr _ T (hlen x) hex hb.2⟩

private theorem Computes.runShifted {f : Nat →. Nat} {rf R d : Nat} {Pf : RawRegProg}
    (hf : Computes f rf Pf) (hdR : d + rf ≤ R) (pre : List Nat) (hpre : pre.length = d) :
    WFProg R (shiftRegProg d Pf) ∧
    (∀ x y, y ∈ f x → RunsFrom R (shiftRegProg d Pf) (pre ++ x :: rep0 (R - d - 1)) (pre ++ y :: rep0 (R - d - 1))) ∧
    (∀ x, ¬ (f x).Dom → ¬ ∃ T, HaltsIn (regStepCfg R (shiftRegProg d Pf)) (0, pre ++ x :: rep0 (R - d - 1)) T) := by
  have hf' := hf.mono (R := R - d) (Nat.le_sub_of_add_le' hdR)
  have hstep : regStepCfg R (shiftRegProg d Pf) = regStepCfg (d + (R - d)) (shiftRegProg d Pf) :=
    congrArg (regStepCfg · _) (Nat.add_sub_of_le (Nat.le_trans (Nat.le_add_right d rf) hdR)).symm
  refine ⟨wf_mono (Nat.le_of_eq (Nat.add_sub_of_le (Nat.le_trans (Nat.le_add_right d rf) hdR))) (wf_shiftReg d hf'.2.1),
    fun x y hy => (RunsFrom.shift d pre hpre (hf'.2.2.1 x y hy)).elim fun t hex => ⟨t, hstep ▸ hex⟩,
    fun x hx hh => hh.elim fun T hc => hc.elim fun _ hb => ?_⟩
  have hex := hb.1; have hn := hb.2; rw [hstep] at hex hn; exact hf'.2.2.2 x hx ⟨T, shiftRegProg_haltsIn hpre T hex hn⟩

private theorem computes_zero : Computes Code.zero.eval baseZero.1 baseZero.2 :=
  ⟨Nat.le_refl 1, wc rfl, fun x _ hy => Part.mem_some_iff.mp hy ▸ RunsFrom.clear (dt rfl) [x] rfl, fun _ hx => False.elim (hx trivial)⟩

private theorem computes_succ : Computes Code.succ.eval baseSucc.1 baseSucc.2 :=
  ⟨Nat.le_refl 1, wi rfl, fun x _ hy => Part.mem_some_iff.mp hy ▸ RunsFrom.inc (dt rfl) [x], fun _ hx => False.elim (hx trivial)⟩

private theorem computes_left : Computes Code.left.eval baseLeft.1 baseLeft.2 :=
  ⟨dt rfl, wf_seq wf_unpairProg (wf_seq (wc rfl) (wma rfl)),
   fun x _ hy => Part.mem_some_iff.mp hy ▸
     RunsFrom.seq wf_unpairProg (unpairProg_runs x) (seqClear rfl rfl rfl (by exact runMoveZ rfl rfl rfl rfl)),
   fun _ hx => False.elim (hx trivial)⟩

private theorem computes_right : Computes Code.right.eval baseRight.1 baseRight.2 :=
  ⟨dt rfl, wf_seq wf_unpairProg (wf_seq (wc rfl) (wma rfl)),
   fun x _ hy => Part.mem_some_iff.mp hy ▸
     RunsFrom.seq wf_unpairProg (unpairProg_runs x) (seqClear rfl rfl rfl (by exact runMoveZ rfl rfl rfl rfl)),
   fun _ hx => False.elim (hx trivial)⟩

private theorem computes_comp {cf cg : Code} {rf rg : Nat} {Pf Pg : RawRegProg}
    (hf : Computes cf.eval rf Pf) (hg : Computes cg.eval rg Pg) :
    Computes (Code.comp cf cg).eval (stepComp (rf, Pf) (rg, Pg)).1 (stepComp (rf, Pf) (rg, Pg)).2 := by
  have hfR := hf.mono (Nat.le_max_left rf rg); have hgR := hg.mono (Nat.le_max_right rf rg)
  refine ⟨Nat.le_trans hf.1 (Nat.le_max_left _ _), wf_seq hgR.2.1 hfR.2.1, fun x y hy => ?_, fun x hx => ?_⟩
  · change y ∈ (cg.eval x).bind cf.eval at hy; obtain ⟨z, hz, hyz⟩ := Part.mem_bind_iff.mp hy
    exact RunsFrom.seq hgR.2.1 (hgR.2.2.1 x z hz) (hfR.2.2.1 z y hyz)
  · by_cases hdom : (cg.eval x).Dom
    · obtain ⟨z, hz⟩ := Part.dom_iff_mem.mp hdom
      exact seq_div_right hgR.2.1 hfR.2.1 (hgR.2.2.1 x z hz) (hfR.2.2.2 z fun hdf => by
        obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp hdf; exact hx (Part.dom_iff_mem.mpr ⟨y, Part.mem_bind_iff.mpr ⟨z, hz, hy⟩⟩))
    · exact seq_div_left hgR.2.1 (hgR.2.2.2 x hdom)

private theorem computes_pair {cf cg : Code} {rf rg : Nat} {Pf Pg : RawRegProg}
    (hf : Computes cf.eval rf Pf) (hg : Computes cg.eval rg Pg) :
    Computes (Code.pair cf cg).eval (stepPair (rf, Pf) (rg, Pg)).1 (stepPair (rf, Pf) (rg, Pg)).2 := by
  let R := max 6 (2 + max rf rg); have hR6 : 6 ≤ R := Nat.le_max_left _ _
  have hR4 : 4 ≤ R := Nat.le_trans (dt rfl) hR6; have hR3 : 3 ≤ R := Nat.le_trans (dt rfl) hR6
  have hRf : 2 + rf ≤ R := Nat.le_trans (Nat.add_le_add_left (Nat.le_max_left rf rg) 2) (Nat.le_max_right _ _)
  have hRg : 2 + rg ≤ R := Nat.le_trans (Nat.add_le_add_left (Nat.le_max_right rf rg) 2) (Nat.le_max_right _ _)
  have hwf1_4 : WFProg 4 pairGlue1 := wf_seq (wca rfl) (wma rfl)
  have hwf2_3 : WFProg 3 pairGlue2 := wf_seq (wma rfl) (wma rfl)
  have hwf3_6 : WFProg 6 pairGlue3 := wf_seq (wma rfl) wf_pairProg
  have hwf1 : WFProg R pairGlue1 := wf_mono hR4 hwf1_4
  have hwf2 : WFProg R pairGlue2 := wf_mono hR3 hwf2_3
  have hwf3 : WFProg R pairGlue3 := wf_mono hR6 hwf3_6
  have hsf := fun a b => hf.runShifted hRf [a, b] rfl; have hsg := fun a b => hg.runShifted hRg [a, b] rfl
  have hwfTail1 := wf_seq (hsf 0 0).1 (wf_seq hwf2 (wf_seq (hsg 0 0).1 hwf3))
  have hg1_run : ∀ x, RunsFrom R pairGlue1 (x :: rep0 (R - 1)) ([0, x] ++ x :: rep0 (R - 3)) := fun x =>
    pad_runs hwf1_4 hR4 rfl (rep0_pad [x] hR4 rfl) (rep0_pad [0, x, x] hR4 rfl)
      (seqCopyZ rfl rfl rfl rfl (by exact runMoveZ rfl rfl rfl rfl))
  have hg2_run : ∀ x yf, RunsFrom R pairGlue2 ([0, x] ++ yf :: rep0 (R - 3))
      ([yf, 0] ++ x :: rep0 (R - 3)) := fun x yf =>
    pad_runs (a := [0, x, yf]) (b := [yf, 0, x]) hwf2_3 hR3 rfl rfl rfl (seqMoveZ rfl rfl rfl rfl (by exact runMoveZ rfl rfl rfl rfl))
  have hg3_run : ∀ yf yg, RunsFrom R pairGlue3 ([yf, 0] ++ yg :: rep0 (R - 3))
      (Nat.pair yf yg :: rep0 (R - 1)) := fun yf yg =>
    pad_runs hwf3_6 hR6 rfl (rep0_pad [yf, 0, yg] hR6 rfl) (rep0_pad [Nat.pair yf yg] hR6 rfl)
      (seqMoveZ rfl rfl rfl rfl (pairProg_runs yf yg))
  refine ⟨Nat.le_trans (dt rfl) hR6, wf_seq hwf1 hwfTail1, fun x y hy => ?_, fun x hx => ?_⟩
  · simp only [Code.eval, Seq.seq, Part.map_eq_map, Part.bind_map, Part.mem_bind_iff, Part.mem_map_iff] at hy
    obtain ⟨yf, hyf, yg, hyg, rfl⟩ := hy
    exact RunsFrom.seq hwf1 (hg1_run x) (RunsFrom.seq (hsf 0 x).1 ((hsf 0 x).2.1 x yf hyf)
      (RunsFrom.seq hwf2 (hg2_run x yf) (RunsFrom.seq (hsg yf 0).1 ((hsg yf 0).2.1 x yg hyg) (hg3_run yf yg))))
  · by_cases hdf : (cf.eval x).Dom
    · obtain ⟨yf, hyf⟩ := Part.dom_iff_mem.mp hdf
      have hndg : ¬ (cg.eval x).Dom := fun hdg => by
        obtain ⟨yg, hyg⟩ := Part.dom_iff_mem.mp hdg
        exact hx (Part.dom_iff_mem.mpr ⟨Nat.pair yf yg, by
          simp only [Code.eval, Seq.seq, Part.map_eq_map, Part.bind_map, Part.mem_bind_iff, Part.mem_map_iff]
          exact ⟨yf, hyf, yg, hyg, rfl⟩⟩)
      exact seq_div_right hwf1 hwfTail1 (hg1_run x) (seq_div_right (hsf 0 x).1 (wf_seq hwf2 (wf_seq (hsg 0 0).1 hwf3))
        ((hsf 0 x).2.1 x yf hyf) (seq_div_right hwf2 (wf_seq (hsg 0 0).1 hwf3) (hg2_run x yf) (seq_div_left (hsg yf 0).1 ((hsg yf 0).2.2 x hndg))))
    · exact seq_div_right hwf1 hwfTail1 (hg1_run x) (seq_div_left (hsf 0 x).1 ((hsf 0 x).2.2 x hdf))

private theorem prec_mem_chain {cf cg : Code} (a : Nat) :
    ∀ {n v : Nat}, v ∈ (Code.prec cf cg).eval (Nat.pair a n) →
      ∃ vals : Nat → Nat, vals 0 ∈ cf.eval a ∧ vals n = v ∧
        ∀ y < n, vals (y + 1) ∈ cg.eval (Nat.pair a (Nat.pair y (vals y)))
  | 0, v, hv => by rw [Code.eval_prec_zero] at hv; exact ⟨fun _ => v, hv, rfl, fun _ hy => nomatch hy⟩
  | k + 1, v, hv => by
    rw [Code.eval_prec_succ, Part.bind_eq_bind, Part.mem_bind_iff] at hv
    obtain ⟨ik, hik, hvk⟩ := hv; obtain ⟨vals, h0, hvals_k, hstep⟩ := prec_mem_chain a hik
    refine ⟨fun j => if j = k + 1 then v else vals j, by simp only [Nat.zero_ne_add_one, ↓reduceIte]; exact h0,
      by simp only [↓reduceIte], fun y hy => ?_⟩; dsimp only
    by_cases hyk : y < k
    · simp only [Nat.ne_of_lt (Nat.succ_lt_succ hyk), Nat.ne_of_lt hy, ↓reduceIte]; exact hstep y hyk
    · simp only [Nat.le_antisymm (Nat.le_of_lt_succ hy) (Nat.le_of_not_lt hyk), Nat.ne_of_lt (Nat.lt_succ_self k), ↓reduceIte, hvals_k]
      exact hvk

private theorem prec_not_dom_split {cf cg : Code} (a : Nat) :
    ∀ {n : Nat}, ¬ ((Code.prec cf cg).eval (Nat.pair a n)).Dom → ¬ (cf.eval a).Dom ∨
      ∃ y₀ < n, ∃ vals : Nat → Nat, vals 0 ∈ cf.eval a ∧
        (∀ y < y₀, vals (y + 1) ∈ cg.eval (Nat.pair a (Nat.pair y (vals y)))) ∧ ¬ (cg.eval (Nat.pair a (Nat.pair y₀ (vals y₀)))).Dom
  | 0, hnd => Or.inl (by rwa [Code.eval_prec_zero] at hnd)
  | k + 1, hnd => by
    by_cases hdk : ((Code.prec cf cg).eval (Nat.pair a k)).Dom
    · obtain ⟨ik, hik⟩ := Part.dom_iff_mem.mp hdk; obtain ⟨vals, h0, hvk, hstep⟩ := prec_mem_chain a hik
      refine Or.inr ⟨k, Nat.lt_succ_self k, vals, h0, hstep, fun hdg => ?_⟩
      obtain ⟨vk1, hvk1⟩ := Part.dom_iff_mem.mp hdg; apply hnd (Part.dom_iff_mem.mpr ⟨vk1, ?_⟩)
      rw [Code.eval_prec_succ, Part.bind_eq_bind, Part.mem_bind_iff]; exact ⟨ik, hik, hvk ▸ hvk1⟩
    · rcases prec_not_dom_split a hdk with hcf | ⟨y₀, hy₀, vals, h0, hstep, hndg⟩
      · exact Or.inl hcf
      · exact Or.inr ⟨y₀, Nat.lt_succ_of_lt hy₀, vals, h0, hstep, hndg⟩

private theorem computes_prec {cf cg : Code} {rf rg : Nat} {Pf Pg : RawRegProg}
    (hf : Computes cf.eval rf Pf) (hg : Computes cg.eval rg Pg) :
    Computes (Code.prec cf cg).eval (stepPrec (rf, Pf) (rg, Pg)).1 (stepPrec (rf, Pf) (rg, Pg)).2 := by
  let R := max 10 (4 + max rf rg); have hR10 : 10 ≤ R := Nat.le_max_left _ _
  have hR6 : 6 ≤ R := Nat.le_trans (dt rfl) hR10; have hR5 : 5 ≤ R := Nat.le_trans (dt rfl) hR10
  have hR4 : 4 ≤ R := Nat.le_trans (dt rfl) hR10; have h1R : 1 < R := Nat.lt_of_lt_of_le (dt rfl) hR10
  have hRf : 4 + rf ≤ R := Nat.le_trans (Nat.add_le_add_left (Nat.le_max_left rf rg) 4) (Nat.le_max_right _ _)
  have hRg : 4 + rg ≤ R := Nat.le_trans (Nat.add_le_add_left (Nat.le_max_right rf rg) 4) (Nat.le_max_right _ _)
  have hwfInit_6 : WFProg 6 precInit := wf_seq wf_unpairProg (wf_seq (wma rfl) (wf_seq (wma rfl) (wca rfl)))
  have hwfBasePost_5 : WFProg 5 precBasePost := wma rfl
  have hwfSP4 : WFProg 10 (shiftRegProg 4 pairProg) := wf_shiftReg 4 wf_pairProg
  have hwfBodyPre_10 : WFProg 10 precBodyPre := wf_seq (wca rfl) (wf_seq (wma rfl) (wf_seq hwfSP4 (wf_seq (wma rfl) (wf_seq (wca rfl) hwfSP4))))
  have hwfBodyPost_5 : WFProg 5 precBodyPost := wf_seq (wma rfl) (wi rfl)
  have hwfDone_4 : WFProg 4 precDone := wf_seq (wc rfl) (wf_seq (wc rfl) (wma rfl))
  have hwfInit : WFProg R precInit := wf_mono hR6 hwfInit_6
  have hwfBasePost : WFProg R precBasePost := wf_mono hR5 hwfBasePost_5
  have hwfBodyPre : WFProg R precBodyPre := wf_mono hR10 hwfBodyPre_10
  have hwfBodyPost : WFProg R precBodyPost := wf_mono hR5 hwfBodyPost_5
  have hwfDone : WFProg R precDone := wf_mono hR4 hwfDone_4
  have hsf := fun a b c d => hf.runShifted hRf [a, b, c, d] rfl; have hsg := fun a b c d => hg.runShifted hRg [a, b, c, d] rfl
  let body := seqProg precBodyPre (seqProg (shiftRegProg 4 Pg) precBodyPost)
  have hwfBody : WFProg R body := wf_seq hwfBodyPre (wf_seq (hsg 0 0 0 0).1 hwfBodyPost)
  have hwfLoop : WFProg R (whilePos 1 body) := wf_whilePos h1R hwfBody
  have hwfTail := wf_seq (hsf 0 0 0 0).1 (wf_seq hwfBasePost (wf_seq hwfLoop hwfDone))
  have hInit_run : ∀ x, RunsFrom R precInit (x :: rep0 (R - 1))
      ([x.unpair.1, x.unpair.2, 0, 0] ++ x.unpair.1 :: rep0 (R - 5)) := fun x =>
    let a := x.unpair.1; let n := x.unpair.2
    pad_runs hwfInit_6 hR6 rfl (rep0_pad [x] hR6 rfl) (rep0_pad [a, n, 0, 0, a] hR6 rfl)
      (RunsFrom.seq wf_unpairProg (unpairProg_runs x) (seqMoveZ rfl rfl rfl rfl (seqMoveZ rfl rfl rfl rfl (by exact runCopyZ rfl rfl rfl rfl))))
  have hBasePost_run : ∀ a n i0, RunsFrom R precBasePost ([a, n, 0, 0] ++ i0 :: rep0 (R - 5))
      ([a, n, 0, i0] ++ rep0 (R - 4)) := fun a n i0 =>
    pad_runs (a := [a, n, 0, 0, i0]) hwfBasePost_5 hR5 rfl rfl (rep0_pad [a, n, 0, i0] hR5 rfl) (by exact runMoveZ rfl rfl rfl rfl)
  have hBodyPre_run : ∀ a rem y iy, RunsFrom R precBodyPre ([a, rem, y, iy] ++ rep0 (R - 4))
      ([a, rem, y, 0] ++ Nat.pair a (Nat.pair y iy) :: rep0 (R - 5)) := fun a rem y iy =>
    let py := Nat.pair y iy
    pad_runs hwfBodyPre_10 hR10 rfl (rep0_pad [a, rem, y, iy] hR10 rfl) (rep0_pad [a, rem, y, 0, Nat.pair a py] hR10 rfl)
      (seqCopyZ rfl rfl rfl rfl <| seqMoveZ (m := [a, rem, y, 0, 0, y, iy, 0, 0, 0]) rfl rfl rfl rfl <|
        RunsFrom.seq hwfSP4 (RunsFrom.shift 4 [a, rem, y, 0] rfl (pairProg_runs y iy))
          (seqMoveZ (m := [a, rem, y, 0, 0, 0, py, 0, 0, 0]) rfl rfl rfl rfl <|
            seqCopyZ (m := [a, rem, y, 0, 0, a, py, 0, 0, 0]) rfl rfl rfl rfl <|
              RunsFrom.shift 4 [a, rem, y, 0] rfl (pairProg_runs a py)))
  have hBodyPost_run : ∀ a rem y iv, RunsFrom R precBodyPost ([a, rem, y, 0] ++ iv :: rep0 (R - 5))
      ([a, rem, y + 1, iv] ++ rep0 (R - 4)) := fun a rem y iv =>
    pad_runs (a := [a, rem, y, 0, iv]) hwfBodyPost_5 hR5 rfl rfl (rep0_pad [a, rem, y + 1, iv] hR5 rfl) (seqMoveZ rfl rfl rfl rfl (by exact runInc rfl rfl))
  have hDone_run : ∀ a n iv, RunsFrom R precDone ([a, 0, n, iv] ++ rep0 (R - 4))
      (iv :: rep0 (R - 1)) := fun a n iv =>
    pad_runs hwfDone_4 hR4 rfl rfl (rep0_pad [iv] hR4 rfl) (seqClear rfl rfl rfl (seqClear rfl rfl rfl (by exact runMoveZ rfl rfl rfl rfl)))
  have hIter : ∀ a n (vals : Nat → Nat) m, m ≤ n →
      (∀ y < m, vals (y + 1) ∈ cg.eval (Nat.pair a (Nat.pair y (vals y)))) →
      ∃ t, Executes (regStepCfg R (whilePos 1 body)) (0, [a, n, 0, vals 0] ++ rep0 (R - 4)) t
        (0, [a, n - m, m, vals m] ++ rep0 (R - 4)) := fun a n vals m hmn hstep => by
    let st := fun y => [a, n - y, y, vals y] ++ rep0 (R - 4)
    refine whilePos_chain h1R st m fun y hy => ⟨Nat.sub_ne_zero_of_lt (Nat.lt_of_lt_of_le hy hmn), ?_⟩
    have hset : (st y).set 1 ((st y).getD 1 0 - 1) = [a, n - (y + 1), y, vals y] ++ rep0 (R - 4) := by
      change [a, n - y - 1, y, vals y] ++ rep0 (R - 4) = _; rw [Nat.sub_sub]
    rw [hset]
    exact RunsFrom.seq hwfBodyPre (hBodyPre_run a (n - (y + 1)) y (vals y))
      (RunsFrom.seq (hsg a (n - (y + 1)) y 0).1 ((hsg a (n - (y + 1)) y 0).2.1 _ _ (hstep y hy)) (hBodyPost_run a (n - (y + 1)) y (vals (y + 1))))
  refine ⟨Nat.le_trans (dt rfl) hR10, wf_seq hwfInit hwfTail, fun x v hv => ?_, fun x hx => ?_⟩
  · let a := x.unpair.1; let n := x.unpair.2; rw [← Nat.pair_unpair x] at hv
    obtain ⟨vals, h0, hvn, hstep⟩ := prec_mem_chain a hv
    obtain ⟨tL, hexL⟩ := hIter a n vals n (Nat.le_refl n) hstep; rw [Nat.sub_self, hvn] at hexL
    exact RunsFrom.seq hwfInit (hInit_run x) (RunsFrom.seq (hsf a n 0 0).1 ((hsf a n 0 0).2.1 a (vals 0) h0)
      (RunsFrom.seq hwfBasePost (hBasePost_run a n (vals 0))
        (RunsFrom.seq hwfLoop ⟨tL + 1, execComp hexL (whilePos_step_zero h1R rfl)⟩ (hDone_run a n v))))
  · let a := x.unpair.1; let n := x.unpair.2; rw [← Nat.pair_unpair x] at hx
    rcases prec_not_dom_split a hx with hcf | ⟨y₀, hy₀, vals, h0, hstep, hndg⟩
    · exact seq_div_right hwfInit hwfTail (hInit_run x) (seq_div_left (hsf a n 0 0).1 ((hsf a n 0 0).2.2 a hcf))
    · obtain ⟨tL, hexL⟩ := hIter a n vals y₀ (Nat.le_of_lt hy₀) hstep
      have hdiv_body : ¬ ∃ u, HaltsIn (regStepCfg R body)
          (0, ([a, n - y₀, y₀, vals y₀] ++ rep0 (R - 4)).set 1
            (([a, n - y₀, y₀, vals y₀] ++ rep0 (R - 4)).getD 1 0 - 1)) u := by
        have hset : ([a, n - y₀, y₀, vals y₀] ++ rep0 (R - 4)).set 1
            (([a, n - y₀, y₀, vals y₀] ++ rep0 (R - 4)).getD 1 0 - 1) =
            [a, n - (y₀ + 1), y₀, vals y₀] ++ rep0 (R - 4) := by
          change [a, n - y₀ - 1, y₀, vals y₀] ++ rep0 (R - 4) = _; rw [Nat.sub_sub]
        rw [hset]
        exact seq_div_right hwfBodyPre (wf_seq (hsg 0 0 0 0).1 hwfBodyPost) (hBodyPre_run a (n - (y₀ + 1)) y₀ (vals y₀))
          (seq_div_left (hsg a (n - (y₀ + 1)) y₀ 0).1 ((hsg a (n - (y₀ + 1)) y₀ 0).2.2 _ hndg))
      exact seq_div_right hwfInit hwfTail (hInit_run x)
        (seq_div_right (hsf a n 0 0).1 (wf_seq hwfBasePost (wf_seq hwfLoop hwfDone)) ((hsf a n 0 0).2.1 a (vals 0) h0)
          (seq_div_right hwfBasePost (wf_seq hwfLoop hwfDone) (hBasePost_run a n (vals 0))
            (seq_div_left hwfLoop (executes_diverge hexL (whilePos_diverge_body hwfBody (Nat.le_refl _) h1R (Nat.sub_ne_zero_of_lt hy₀) hdiv_body)))))

private theorem computes_rfind {cf : Code} {rf : Nat} {Pf : RawRegProg}
    (hf : Computes cf.eval rf Pf) :
    Computes (Code.rfind' cf).eval (stepRfind (rf, Pf)).1 (stepRfind (rf, Pf)).2 := by
  classical
  let R := max 9 (3 + rf); have hR9 : 9 ≤ R := Nat.le_max_left _ _
  have hR6 : 6 ≤ R := Nat.le_trans (dt rfl) hR9; have hR4 : 4 ≤ R := Nat.le_trans (dt rfl) hR9
  have hR3 : 3 ≤ R := Nat.le_trans (dt rfl) hR9; have h2R : 2 < R := Nat.lt_of_lt_of_le (dt rfl) hR9
  have hRf : 3 + rf ≤ R := Nat.le_max_right _ _
  have hwfInit_6 : WFProg 6 rfindInit := wf_seq wf_unpairProg (wf_seq (wma rfl) (wf_seq (wma rfl) (wi rfl)))
  have hwfPre_9 : WFProg 9 rfindBodyPre := wf_seq (wca rfl) (wf_seq (wca rfl) (wf_shiftReg 3 wf_pairProg))
  have hwfPost_4 : WFProg 4 rfindBodyPost := wbz rfl (fun _ hm => nomatch hm) (wf_seq (wc rfl) (wf_seq (wi rfl) (wi rfl)))
  have hwfDone_3 : WFProg 3 rfindDone := wf_seq (wc rfl) (wma rfl)
  have hwfInit : WFProg R rfindInit := wf_mono hR6 hwfInit_6
  have hwfPre : WFProg R rfindBodyPre := wf_mono hR9 hwfPre_9
  have hwfPost : WFProg R rfindBodyPost := wf_mono hR4 hwfPost_4
  have hwfDone : WFProg R rfindDone := wf_mono hR3 hwfDone_3
  have hsf := fun a b c => hf.runShifted hRf [a, b, c] rfl
  let body := seqProg rfindBodyPre (seqProg (shiftRegProg 3 Pf) rfindBodyPost)
  have hwfBody : WFProg R body := wf_seq hwfPre (wf_seq (hsf 0 0 0).1 hwfPost)
  have hwfLoop : WFProg R (whilePos 2 body) := wf_whilePos h2R hwfBody
  have hwfP : WFProg R (stepRfind (rf, Pf)).2 := wf_seq hwfInit (wf_seq hwfLoop hwfDone)
  have hInit_run : ∀ x, RunsFrom R rfindInit (x :: rep0 (R - 1))
      ([x.unpair.1, x.unpair.2, 1] ++ rep0 (R - 3)) := fun x =>
    let a := x.unpair.1; let m := x.unpair.2
    pad_runs hwfInit_6 hR6 rfl (rep0_pad [x] hR6 rfl) (rep0_pad [a, m, 1] hR6 rfl)
      (RunsFrom.seq wf_unpairProg (unpairProg_runs x)
        (seqMoveZ rfl rfl rfl rfl (seqMoveZ rfl rfl rfl rfl (by exact runInc rfl rfl))))
  have hPre_run : ∀ a cur, RunsFrom R rfindBodyPre ([a, cur, 0] ++ rep0 (R - 3))
      ([a, cur, 0] ++ Nat.pair a cur :: rep0 (R - 4)) := fun a cur =>
    pad_runs hwfPre_9 hR9 rfl (rep0_pad [a, cur, 0] hR9 rfl) (rep0_pad [a, cur, 0, Nat.pair a cur] hR9 rfl)
      (seqCopyZ rfl rfl rfl rfl <| seqCopyZ (m := [a, cur, 0, 0, a, cur, 0, 0, 0]) rfl rfl rfl rfl <|
        RunsFrom.shift 3 [a, cur, 0] rfl (pairProg_runs a cur))
  have hPost_zero : ∀ a cur, RunsFrom R rfindBodyPost ([a, cur, 0] ++ 0 :: rep0 (R - 4))
      ([a, cur, 0] ++ rep0 (R - 3)) := fun a cur =>
    pad_runs hwfPost_4 hR4 rfl rfl (rep0_pad [a, cur, 0] hR4 rfl) (rf_bz0 rfl rfl (RunsFrom.nop 4 [a, cur, 0, 0]))
  have hPost_pos : ∀ a cur v, v ≠ 0 → RunsFrom R rfindBodyPost ([a, cur, 0] ++ v :: rep0 (R - 4))
      ([a, cur + 1, 1] ++ rep0 (R - 3)) := fun a cur v hv =>
    pad_runs hwfPost_4 hR4 rfl rfl (rep0_pad [a, cur + 1, 1] hR4 rfl)
      (rf_bzp (a := [a, cur, 0, v]) rfl hv (seqClear rfl rfl rfl (seqInc rfl rfl (by exact runInc rfl rfl))))
  have hDone_run : ∀ a cur, RunsFrom R rfindDone ([a, cur, 0] ++ rep0 (R - 3)) (cur :: rep0 (R - 1)) := fun a cur =>
    pad_runs hwfDone_3 hR3 rfl rfl (rep0_pad [cur] hR3 rfl) (seqClear rfl rfl rfl (by exact runMoveZ rfl rfl rfl rfl))
  have hBody_pos : ∀ a cur v, v ∈ cf.eval (Nat.pair a cur) → v ≠ 0 →
      RunsFrom R body ([a, cur, 0] ++ rep0 (R - 3)) ([a, cur + 1, 1] ++ rep0 (R - 3)) := fun a cur v hmem hv =>
    RunsFrom.seq hwfPre (hPre_run a cur) (RunsFrom.seq (hsf a cur 0).1 ((hsf a cur 0).2.1 _ v hmem) (hPost_pos a cur v hv))
  have hChain_pos : ∀ a m k, (∀ j < k, ∃ v ∈ cf.eval (Nat.pair a (j + m)), v ≠ 0) →
      ∃ t, Executes (regStepCfg R (whilePos 2 body)) (0, [a, m, 1] ++ rep0 (R - 3)) t
        (0, [a, k + m, 1] ++ rep0 (R - 3)) := fun a m k hk => by
    let st := fun j => [a, j + m, 1] ++ rep0 (R - 3)
    have h := whilePos_chain h2R st k fun j hj => by
      obtain ⟨v, hmem, hv⟩ := hk j hj
      exact ⟨Nat.one_ne_zero, by dsimp only [st, List.cons_append, List.getD, List.set, Option.getD]; rw [Nat.add_right_comm j 1 m]; exact hBody_pos a (j + m) v hmem hv⟩
    simpa only [st, Nat.zero_add] using h
  refine ⟨Nat.le_trans (dt rfl) hR9, hwfP, fun x y hy => ?_, fun x hx => ?_⟩
  · let a := x.unpair.1; let m := x.unpair.2
    change y ∈ Part.map (· + m) (Nat.rfind fun n => (fun v => decide (v = 0)) <$> cf.eval (Nat.pair a (n + m))) at hy
    rw [Part.mem_map_iff] at hy; obtain ⟨k, hk_rf, rfl⟩ := hy; obtain ⟨hk0, hk_min⟩ := Nat.mem_rfind.mp hk_rf
    have h0 : 0 ∈ cf.eval (Nat.pair a (k + m)) := by
      simp only [Functor.map, Part.mem_map_iff, decide_eq_true_eq] at hk0; obtain ⟨v, hv, rfl⟩ := hk0; exact hv
    have hprev : ∀ j < k, ∃ v ∈ cf.eval (Nat.pair a (j + m)), v ≠ 0 := fun j hj => by
      have hf := hk_min hj; simp only [Functor.map, Part.mem_map_iff, decide_eq_false_iff_not] at hf; exact hf
    obtain ⟨tC, hexC⟩ := hChain_pos a m k hprev
    obtain ⟨tZ, hexZ⟩ := RunsFrom.seq hwfPre (hPre_run a (k + m)) (RunsFrom.seq (hsf a (k + m) 0).1 ((hsf a (k + m) 0).2.1 _ 0 h0) (hPost_zero a (k + m)))
    have hstepZ := whilePos_step_pos (regs := [a, k + m, 1] ++ rep0 (R - 3)) h2R
      (by simp only [List.cons_append, List.getD, Option.getD, List.getElem?_cons_succ, List.getElem?_cons_zero]; exact Nat.one_ne_zero) hexZ
    exact RunsFrom.seq hwfInit (hInit_run x) (RunsFrom.seq hwfLoop ⟨tC + (1 + tZ) + 1, execComp (execComp hexC hstepZ) (whilePos_step_zero h2R rfl)⟩ (hDone_run a (k + m)))
  · let a := x.unpair.1; let m := x.unpair.2
    by_cases hall : ∀ k, ∃ v ∈ cf.eval (Nat.pair a (k + m)), v ≠ 0
    · let st : Nat → RegConfig := fun k => (0, [a, k + m, 1] ++ rep0 (R - 3))
      have hdiv_inf : ¬ ∃ u, HaltsIn (regStepCfg R (whilePos 2 body)) (0, [a, m, 1] ++ rep0 (R - 3)) u := by
        rintro ⟨u, hu⟩
        refine diverge_of_chain st (fun k => ?_) u 0 (by simpa only [st, Nat.zero_add] using hu)
        obtain ⟨v, hmem, hv⟩ := hall k; obtain ⟨tb, hexb⟩ := hBody_pos a (k + m) v hmem hv
        have hsp := whilePos_step_pos (regs := [a, k + m, 1] ++ rep0 (R - 3)) h2R
          (by simp only [List.cons_append, List.getD, Option.getD, List.getElem?_cons_succ, List.getElem?_cons_zero]; exact Nat.one_ne_zero) hexb
        exact ⟨1 + tb, Nat.le_add_right 1 tb, by simpa only [st, Nat.add_right_comm k 1 m] using hsp⟩
      exact seq_div_right hwfInit (wf_seq hwfLoop hwfDone) (hInit_run x) (seq_div_left hwfLoop hdiv_inf)
    · have hex_bad : ∃ k, ¬ ∃ v ∈ cf.eval (Nat.pair a (k + m)), v ≠ 0 := by simpa only [not_forall] using hall
      let k₀ := Nat.find hex_bad
      have hprev : ∀ j < k₀, ∃ v ∈ cf.eval (Nat.pair a (j + m)), v ≠ 0 := fun j hj => Classical.not_not.mp (Nat.find_min hex_bad hj)
      have hspec : ¬ ∃ v ∈ cf.eval (Nat.pair a (k₀ + m)), v ≠ 0 := Nat.find_spec hex_bad
      have hndf : ¬ (cf.eval (Nat.pair a (k₀ + m))).Dom := fun hdf => by
        obtain ⟨v₀, hv₀⟩ := Part.dom_iff_mem.mp hdf
        have hv0_eq : v₀ = 0 := Classical.byContradiction fun hne => hspec ⟨v₀, hv₀, hne⟩; subst hv0_eq
        apply hx (Part.dom_iff_mem.mpr ⟨k₀ + m, ?_⟩)
        change k₀ + m ∈ Part.map (· + m) (Nat.rfind fun n => (fun v => decide (v = 0)) <$> cf.eval (Nat.pair a (n + m)))
        rw [Part.mem_map_iff]; refine ⟨k₀, Nat.mem_rfind.mpr ⟨?_, fun {j} hj => ?_⟩, rfl⟩
        · simp only [Functor.map, Part.mem_map_iff, decide_eq_true_eq]; exact ⟨0, hv₀, rfl⟩
        · obtain ⟨v, hv, hne⟩ := hprev j hj; simp only [Functor.map, Part.mem_map_iff, decide_eq_false_iff_not]; exact ⟨v, hv, hne⟩
      obtain ⟨tC, hexC⟩ := hChain_pos a m k₀ hprev
      have hdiv_body : ¬ ∃ u, HaltsIn (regStepCfg R body)
          (0, ([a, k₀ + m, 1] ++ rep0 (R - 3)).set 2 (([a, k₀ + m, 1] ++ rep0 (R - 3)).getD 2 0 - 1)) u :=
        seq_div_right hwfPre (wf_seq (hsf 0 0 0).1 hwfPost) (hPre_run a (k₀ + m))
          (seq_div_left (hsf a (k₀ + m) 0).1 ((hsf a (k₀ + m) 0).2.2 _ hndf))
      exact seq_div_right hwfInit (wf_seq hwfLoop hwfDone) (hInit_run x)
        (seq_div_left hwfLoop (executes_diverge hexC (whilePos_diverge_body hwfBody (Nat.le_refl _) h2R Nat.one_ne_zero hdiv_body)))

/-- Full soundness of the 8-constructor compiler: `compilePartrecToReg c` computes `c.eval` with clean scratch registers. -/
theorem compilePartrecToReg_computes :
    ∀ c : Code, Computes c.eval (compilePartrecToReg c).1 (compilePartrecToReg c).2
  | .zero => computes_zero
  | .succ => computes_succ
  | .left => computes_left
  | .right => computes_right
  | .pair cf cg => computes_pair (compilePartrecToReg_computes cf) (compilePartrecToReg_computes cg)
  | .comp cf cg => computes_comp (compilePartrecToReg_computes cf) (compilePartrecToReg_computes cg)
  | .prec cf cg => computes_prec (compilePartrecToReg_computes cf) (compilePartrecToReg_computes cg)
  | .rfind' cf => computes_rfind (compilePartrecToReg_computes cf)

/-! ## Input-Parameterized Wrapper, Halting Equivalence, Monotonicity, and `Primrec` -/

/-- Register block adding constant `a` to register `0` via `a` consecutive increments. -/
def addConstProg (a : Nat) : RawRegProg := (List.range a).map fun i => mkInc 0 (i + 1)

/-- Compiles `c` applied to a fixed input constant `a : Nat` by prepending `addConstProg a` to `compilePartrecToReg c`. -/
def compilePartrecCallToReg (c : Code) (a : Nat) : Nat × RawRegProg :=
  let rp := compilePartrecToReg c; (rp.1, seqProg (addConstProg a) rp.2)

private theorem wf_addConstProg (a : Nat) {r : Nat} (hr : 1 ≤ r) : WFProg r (addConstProg a) := by
  intro ins hins; simp only [addConstProg, List.mem_map, List.mem_range] at hins
  obtain ⟨i, hi, rfl⟩ := hins; rw [addConstProg, List.length_map, List.length_range]
  dsimp only [mkInc]; exact ⟨Nat.one_ne_zero, hr, hi, Nat.zero_le a⟩

private theorem addConstProg_runs (a : Nat) {r : Nat} (hr : 1 ≤ r) :
    RunsFrom r (addConstProg a) (rep0 r) (a :: rep0 (r - 1)) := by
  have hrep : rep0 r = 0 :: rep0 (r - 1) := by dsimp only [rep0]; conv_lhs => rw [← Nat.sub_add_cancel hr, List.replicate_succ]
  rw [hrep]
  suffices ∀ (k : Nat), k ≤ a → ∃ t, Executes (regStepCfg r (addConstProg a)) (0, 0 :: rep0 (r - 1)) t (k, k :: rep0 (r - 1)) by
    obtain ⟨t, hex⟩ := this a (Nat.le_refl a); exact ⟨t, by simpa only [addConstProg, List.length_map, List.length_range] using hex⟩
  intro k; induction k with
  | zero => intro _; exact ⟨0, Executes.refl _⟩
  | succ k ih =>
    intro hk; obtain ⟨t, hex⟩ := ih (Nat.le_of_succ_le hk)
    have hs : regStep r (addConstProg a) k (k :: rep0 (r - 1)) = some (k + 1, (k + 1) :: rep0 (r - 1)) := by
      unfold regStep addConstProg; rw [List.getElem?_map, List.getElem?_range hk]; dsimp only [Option.map_some, mkInc]
      simp only [Nat.lt_of_lt_of_le Nat.zero_lt_one hr, ↓reduceIte]; rfl
    exact ⟨t + 1, execComp hex (Executes.next hs (Executes.refl _))⟩

/-- Monotonicity of `ClockedSearch.haltingTest` for register programs. -/
theorem haltingTest_regStepCfg_mono (r : Nat) (prog : RawRegProg) {F₀ F : Nat} (hle : F₀ ≤ F)
    (h : ClockedSearch.haltingTest (regStepCfg r prog) (0, rep0 r) F₀ = true) :
    ClockedSearch.haltingTest (regStepCfg r prog) (0, rep0 r) F = true :=
  ClockedSearch.haltingTest_mono (regStepCfg r prog) (0, rep0 r) hle h

/-- Exact halting equivalence at input `0` matching `CounterexampleSearch.HasPerturbationCompilers`. -/
theorem compilePartrecToReg_dom_iff (c : Code) :
    (c.eval 0).Dom ↔ ∃ F : Nat, ClockedSearch.haltingTest
        (regStepCfg (compilePartrecToReg c).1 (compilePartrecToReg c).2) (0, List.replicate (compilePartrecToReg c).1 0) F = true := by
  obtain ⟨hr1, _, hhalt, hdiv⟩ := compilePartrecToReg_computes c
  set r := (compilePartrecToReg c).1; set P := (compilePartrecToReg c).2
  have hrep : List.replicate r 0 = 0 :: rep0 (r - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hr1, List.replicate_succ]
  constructor
  · intro hdom; obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp hdom; obtain ⟨t, hex⟩ := hhalt 0 y hy; rw [← hrep] at hex
    exact ⟨t, (ClockedSearch.haltingTest_iff _ _ t).mpr ⟨t, Nat.le_refl t, _, hex, wf_step_exit r P _⟩⟩
  · rintro ⟨F, hF⟩; obtain ⟨t, _, ht⟩ := (ClockedSearch.haltingTest_iff _ _ F).mp hF; rw [hrep] at ht
    exact Classical.byContradiction fun hnd => hdiv 0 hnd ⟨t, ht⟩

/-- Exact divergence equivalence at input `0`: `¬(c.eval 0).Dom` iff `haltingTest` returns `false` at every step budget `F`. -/
theorem compilePartrecToReg_not_dom_iff (c : Code) :
    ¬ (c.eval 0).Dom ↔ ∀ F : Nat, ClockedSearch.haltingTest
        (regStepCfg (compilePartrecToReg c).1 (compilePartrecToReg c).2) (0, List.replicate (compilePartrecToReg c).1 0) F = false := by
  rw [compilePartrecToReg_dom_iff]; constructor
  · intro h F; cases hb : haltingTest _ _ F <;> [rfl; exact False.elim (h ⟨F, hb⟩)]
  · rintro h ⟨F, hF⟩; rw [h F] at hF; cases hF

/-- Exact halting equivalence at arbitrary fixed input `a : Nat`. -/
theorem compilePartrecCallToReg_dom_iff (c : Code) (a : Nat) :
    (c.eval a).Dom ↔ ∃ F : Nat, ClockedSearch.haltingTest
        (regStepCfg (compilePartrecCallToReg c a).1 (compilePartrecCallToReg c a).2)
        (0, List.replicate (compilePartrecCallToReg c a).1 0) F = true := by
  obtain ⟨hr1, hwf, hhalt, hdiv⟩ := compilePartrecToReg_computes c
  set r := (compilePartrecToReg c).1; set P := (compilePartrecToReg c).2
  have hwfA := wf_addConstProg a hr1; obtain ⟨tA, hexA⟩ := addConstProg_runs a hr1
  constructor
  · intro hdom; obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp hdom; obtain ⟨tP, hexP⟩ := hhalt a y hy
    exact ⟨tA + tP, (ClockedSearch.haltingTest_iff _ _ _).mpr ⟨tA + tP, Nat.le_refl _, _, seqProg_exec hwfA hexA hexP, wf_step_exit r _ _⟩⟩
  · rintro ⟨F, hF⟩; obtain ⟨t, _, ht⟩ := (ClockedSearch.haltingTest_iff _ _ F).mp hF
    exact Classical.byContradiction fun hnd => seqProg_diverge_right hwfA hwf (Nat.le_refl r) hexA (hdiv a hnd) ⟨t, ht⟩

section PrimrecSection
open Primrec

private theorem nat_max_primrec : Primrec₂ Nat.max :=
  (Primrec.ite (nat_le.comp fst snd) snd fst).of_eq fun ⟨a, b⟩ => by simp [Nat.max_def]

private theorem retargetProg_primrec : Primrec₂ (fun (oe : Nat × Nat) (B : RawRegProg) => retargetProg oe.1 oe.2 B) := by
  let Q := ((Nat × Nat) × RawRegProg) × RawRegInstr
  have hoff : Primrec (fun q : Q => q.1.1.1) := fst.comp (fst.comp fst)
  have hex : Primrec (fun q : Q => q.1.1.2) := snd.comp (fst.comp fst)
  have hlen : Primrec (fun q : Q => q.1.2.length) := list_length.comp (snd.comp fst)
  have hop : Primrec (fun q : Q => q.2.1) := fst.comp snd
  have hna : Primrec (fun q : Q => q.2.2.1) := fst.comp (snd.comp snd)
  have hnb : Primrec (fun q : Q => q.2.2.2) := snd.comp (snd.comp snd)
  have mA := Primrec.ite (nat_lt.comp hna hlen) (nat_add.comp hoff hna) hex
  have mB := Primrec.ite (nat_lt.comp hnb hlen) (nat_add.comp hoff hnb) hex
  exact list_map snd (hop.pair (mA.pair mB)).to₂

private theorem shiftRegProg_primrec (d : Nat) : Primrec (shiftRegProg d) := by
  let Q := RawRegProg × RawRegInstr
  have hop : Primrec (fun q : Q => q.2.1) := fst.comp snd
  have hop' := Primrec.ite (Primrec.eq.comp hop (const 0)) (const 0) (nat_add.comp hop (const (2 * d)))
  exact list_map Primrec.id (hop'.pair (snd.comp snd)).to₂

private theorem seqProg_primrec : Primrec₂ seqProg := by
  have l1 := list_length.comp (fst (α := RawRegProg) (β := RawRegProg))
  have l2 := list_length.comp (snd (α := RawRegProg) (β := RawRegProg))
  exact list_append.comp fst (retargetProg_primrec.comp (l1.pair (Primrec.nat_add.comp l1 l2)) snd)

private theorem whilePos_primrec (j : Nat) : Primrec (whilePos j) := by
  have hlen : Primrec (fun B : RawRegProg => B.length) := list_length
  have hz : Primrec (fun B : RawRegProg => B.length + 1) := Primrec.nat_add.comp hlen (const 1)
  have hp : Primrec (fun B : RawRegProg => if B.length = 0 then 0 else 1) :=
    Primrec.ite (Primrec.eq.comp hlen (const 0)) (const 0) (const 1)
  have hd : Primrec (fun B : RawRegProg => mkDec j (B.length + 1) (if B.length = 0 then 0 else 1)) :=
    (const (2 * j + 2)).pair (hz.pair hp)
  exact list_cons.comp hd (retargetProg_primrec.comp (const (1, 0)) Primrec.id)

private theorem stepPair_primrec : Primrec₂ stepPair := by
  let S := (Nat × RawRegProg) × (Nat × RawRegProg)
  have rf : Primrec (fun p : S => p.1.1) := fst.comp fst
  have Pf : Primrec (fun p : S => p.1.2) := snd.comp fst
  have rg : Primrec (fun p : S => p.2.1) := fst.comp snd
  have Pg : Primrec (fun p : S => p.2.2) := snd.comp snd
  have hr := nat_max_primrec.comp (const 6) (nat_add.comp (const 2) (nat_max_primrec.comp rf rg))
  have hp := seqProg_primrec.comp (const pairGlue1) (seqProg_primrec.comp ((shiftRegProg_primrec 2).comp Pf)
    (seqProg_primrec.comp (const pairGlue2) (seqProg_primrec.comp ((shiftRegProg_primrec 2).comp Pg) (const pairGlue3))))
  exact hr.pair hp

private theorem stepComp_primrec : Primrec₂ stepComp :=
  (nat_max_primrec.comp (fst.comp fst) (fst.comp snd)).pair (seqProg_primrec.comp (snd.comp snd) (snd.comp fst))

private theorem stepPrec_primrec : Primrec₂ stepPrec := by
  let S := (Nat × RawRegProg) × (Nat × RawRegProg)
  have rf : Primrec (fun p : S => p.1.1) := fst.comp fst
  have Pf : Primrec (fun p : S => p.1.2) := snd.comp fst
  have rg : Primrec (fun p : S => p.2.1) := fst.comp snd
  have Pg : Primrec (fun p : S => p.2.2) := snd.comp snd
  have hr := nat_max_primrec.comp (const 10) (nat_add.comp (const 4) (nat_max_primrec.comp rf rg))
  have hbody := seqProg_primrec.comp (const precBodyPre)
    (seqProg_primrec.comp ((shiftRegProg_primrec 4).comp Pg) (const precBodyPost))
  have hp := seqProg_primrec.comp (const precInit) (seqProg_primrec.comp ((shiftRegProg_primrec 4).comp Pf)
    (seqProg_primrec.comp (const precBasePost) (seqProg_primrec.comp ((whilePos_primrec 1).comp hbody) (const precDone))))
  exact hr.pair hp

private theorem stepRfind_primrec : Primrec stepRfind := by
  have rf : Primrec (fun p : Nat × RawRegProg => p.1) := fst
  have Pf : Primrec (fun p : Nat × RawRegProg => p.2) := snd
  have hr := nat_max_primrec.comp (const 9) (nat_add.comp (const 3) rf)
  have hbody := seqProg_primrec.comp (const rfindBodyPre) (seqProg_primrec.comp ((shiftRegProg_primrec 3).comp Pf) (const rfindBodyPost))
  have hp := seqProg_primrec.comp (const rfindInit) (seqProg_primrec.comp ((whilePos_primrec 2).comp hbody) (const rfindDone))
  exact hr.pair hp

/-- `compilePartrecToReg` is primitive recursive as a function `Nat.Partrec.Code → Nat × RawRegProg`. -/
theorem compilePartrecToReg_primrec : Primrec compilePartrecToReg := by
  let σ := Nat × RawRegProg
  have hbin : ∀ {f : σ → σ → σ}, Primrec₂ f → Primrec₂ (fun (_ : Code) (q : Code × Code × σ × σ) => f q.2.2.1 q.2.2.2) := fun hf =>
    (hf.comp (fst.comp (snd.comp (snd.comp snd))) (snd.comp (snd.comp (snd.comp snd)))).to₂
  have hun : Primrec₂ (fun (_ : Code) (q : Code × σ) => stepRfind q.2) := (stepRfind_primrec.comp (snd.comp snd)).to₂
  have hrec := Code.primrec_recOn' Primrec.id (const baseZero) (const baseSucc) (const baseLeft)
    (const baseRight) (hbin stepPair_primrec) (hbin stepComp_primrec) (hbin stepPrec_primrec) hun
  exact hrec.of_eq fun c => by induction c <;> simp_all [compilePartrecToReg]

/-- `addConstProg` is primitive recursive. -/
theorem addConstProg_primrec : Primrec addConstProg :=
  list_map list_range ((const 1).pair ((nat_add.comp snd (const 1)).pair (const 0))).to₂

/-- `compilePartrecCallToReg` is primitive recursive in `(c, a)`. -/
theorem compilePartrecCallToReg_primrec : Primrec₂ compilePartrecCallToReg :=
  (fst.comp (compilePartrecToReg_primrec.comp fst)).pair
    (seqProg_primrec.comp (addConstProg_primrec.comp snd) (snd.comp (compilePartrecToReg_primrec.comp fst)))

end PrimrecSection

end PNP.MinskyPartrec
