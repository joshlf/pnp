import PNP.CodedTableMachine

/-!
# Choice-Free Primitive-Recursive Finite-Table Compiler (`PNP.ComputableTableCompiler`)

This module gives an executable, choice-free, primitive-recursive realization
of `PNP.CodedTableMachine` for finite sets of binary words `ws : List (List Bool)`:

1. **Mixed-radix state bijection (`stateCount`, `wordStateEquiv`, `prodFinEquiv`,
   `listStateEquiv`)**: Numbers the product DFA state space `ListState ws`
   explicitly as `Fin (stateCount ws)`, where each word `w` contributes
   `w.length + 2` states (`0` for the sink `none`, and `k + 1` for the suffix
   `w.drop k`).
2. **Executable table compiler and encoder (`computableTableProgram`,
   `encodeRowNat`, `encodeProgramNat`, `computableTableCode`)**: Builds the
   `BinaryMachine.Program` directly by arithmetic indexing (`startIdx`,
   `acceptIdx`, `stepIdx`) and encodes it without `Classical.choice`.
3. **Correctness and primitive recursiveness (`computableTableProgram_eq_program`,
   `computableTableCode_correct`, `computableTableProgram_primrec`,
   `computableTableCode_primrec`, `computableTableProgram_nonvacuity`)**:
   Proves exact agreement with `CodedTableMachine.program` / `code`, linear-time
   decidability (`fuel ≥ input.length + 1`) of `input ∈ ws`, primitive
   recursiveness of both compiler and code generator, and kernel-checked
   evaluation witnesses on concrete inputs.
-/

namespace PNP.ComputableTableCompiler
open FiniteAutomata CodedTableMachine BinaryMachine
open Nat (pair succ_pos add_comm add_one_ne_zero succ_lt_succ mul_div_right)
open List (length_cons length_nil foldl_cons)

/-- Total number of states in the product DFA for `ws`: `∏_{w ∈ ws} (w.length + 2)`. -/
def stateCount : List (List Bool) → Nat | [] => 1 | w :: ws => (w.length + 2) * stateCount ws

/-- `stateCount ws` is always strictly positive. -/
theorem stateCount_pos : ∀ ws : List (List Bool), 0 < stateCount ws
  | [] => Nat.zero_lt_one | _ :: ws => Nat.mul_pos (succ_pos _) (stateCount_pos ws)
/-- Dropping any prefix of `w` produces a suffix of `w`. -/
theorem drop_isSuffix (w : List Bool) (k : Nat) : (w.drop k).IsSuffix w := ⟨w.take k, List.take_append_drop k w⟩
/-- Any suffix `s` of `w` has length at most `w.length` and equals `w.drop (w.length - s.length)`. -/
theorem eq_drop_of_isSuffix {s w : List Bool} (h : s.IsSuffix w) :
    s = w.drop (w.length - s.length) ∧ s.length ≤ w.length := by obtain ⟨p, rfl⟩ := h; exact ⟨by simp, by simp⟩

/-- Explicit bijection between `WordState w` (`Option {s // s.IsSuffix w}`) and
`Fin (w.length + 2)`: `none` maps to `0`, and suffix `s` maps to
`(w.length - s.length) + 1`. -/
def wordStateEquiv (w : List Bool) : WordState w ≃ Fin (w.length + 2) where
  toFun | none => ⟨0, succ_pos _⟩ | some ⟨s, _⟩ => ⟨(w.length - s.length) + 1, succ_lt_succ (Nat.lt_succ_of_le (Nat.sub_le _ _))⟩
  invFun i := if i.val = 0 then none else some ⟨w.drop (i.val - 1), drop_isSuffix w (i.val - 1)⟩
  left_inv
    | none => rfl
    | some ⟨_, hs⟩ => by simp only [add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]; exact congrArg some (Subtype.ext (eq_drop_of_isSuffix hs).1.symm)
  right_inv
    | ⟨0, _⟩ => rfl
    | ⟨k + 1, hk⟩ => Fin.ext (by simp only [add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, List.length_drop]; exact congrArg (· + 1) (Nat.sub_sub_self (Nat.le_of_lt_succ (Nat.lt_of_succ_lt_succ hk))))

/-- Row-major bijection `Fin m × Fin n ≃ Fin (m * n)` (`(i, j) ↦ i * n + j`)
for any `0 < n`. -/
def prodFinEquiv (m n : Nat) (hn : 0 < n) : Fin m × Fin n ≃ Fin (m * n) where
  toFun p := ⟨p.1.val * n + p.2.val, Nat.lt_of_lt_of_le
    (Nat.succ_mul p.1.val n ▸ Nat.add_lt_add_left p.2.isLt _) (Nat.mul_le_mul_right n p.1.isLt)⟩
  invFun k := (⟨k.val / n, (Nat.div_lt_iff_lt_mul hn).mpr k.isLt⟩, ⟨k.val % n, Nat.mod_lt _ hn⟩)
  left_inv := fun ⟨i, j⟩ => by
    ext <;> dsimp
    · rw [add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt j.isLt, Nat.zero_add]
    · rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
  right_inv k := Fin.ext (by dsimp; rw [Nat.mul_comm]; exact Nat.div_add_mod k.val n)

/-- Mixed-radix bijection between the product DFA state type `ListState ws` and
`Fin (stateCount ws)`. -/
def listStateEquiv : (ws : List (List Bool)) → ListState ws ≃ Fin (stateCount ws)
  | [] => ⟨fun _ => ⟨0, Nat.zero_lt_one⟩, fun _ => (), fun () => rfl, fun ⟨0, _⟩ => rfl⟩
  | w :: ws => (Equiv.prodCongr (wordStateEquiv w) (listStateEquiv ws)).trans
      (prodFinEquiv (w.length + 2) (stateCount ws) (stateCount_pos ws))

private def wordStepIdx (w : List Bool) (i : Nat) (a : Bool) : Nat :=
  match i with | 0 => 0 | k + 1 => match w.drop k with | b :: _ => if a == b then k + 2 else 0 | [] => 0
private def startIdx : List (List Bool) → Nat | [] => 0 | _ :: ws => stateCount ws + startIdx ws
private def acceptIdx : List (List Bool) → Nat → Bool
  | [], _ => false | w :: ws, k => (k / stateCount ws == w.length + 1) || acceptIdx ws (k % stateCount ws)
private def stepIdx (a : Bool) : List (List Bool) → Nat → Nat
  | [], _ => 0 | w :: ws, k => wordStepIdx w (k / stateCount ws) a * stateCount ws + stepIdx a ws (k % stateCount ws)
private def mkRow (ws : List (List Bool)) (k : Nat) : List Instruction :=
  [(stateCount ws + 1, if acceptIdx ws k then 5 else 4), (stepIdx false ws k + 1, 2), (stepIdx true ws k + 1, 2)]

/-- Choice-free `BinaryMachine.Program` deciding membership in the finite word
list `ws`: row `0` dispatches from `startIdx ws`, rows `1 .. stateCount ws`
encode the product DFA transitions, and the final row is `haltRow`. -/
def computableTableProgram (ws : List (List Bool)) : Program := mkRow ws (startIdx ws) :: ((List.range (stateCount ws)).map (mkRow ws) ++ [haltRow])
/-- Direct recursive `Nat` encoder for a `BinaryMachine` instruction row matching `Encodable.encode`. -/
def encodeRowNat (r : List Instruction) : Nat := r.foldr (fun ins acc => pair (pair ins.1 ins.2) acc + 1) 0
/-- Direct recursive `Nat` encoder for a `BinaryMachine.Program` matching `Encodable.encode`. -/
def encodeProgramNat (p : Program) : Nat := p.foldr (fun row acc => pair (encodeRowNat row) acc + 1) 0

/-- `encodeRowNat` agrees identically with `Encodable.encode` on instruction rows. -/
theorem encodeRowNat_eq : ∀ r : List Instruction, encodeRowNat r = Encodable.encode r
  | [] => rfl | x :: r => congrArg (pair (pair x.1 x.2) · + 1) (encodeRowNat_eq r)
/-- `encodeProgramNat` agrees identically with `Encodable.encode` on programs. -/
theorem encodeProgramNat_eq : ∀ p : Program, encodeProgramNat p = Encodable.encode p
  | [] => rfl | r :: p => congrArg₂ (pair · · + 1) (encodeRowNat_eq r) (encodeProgramNat_eq p)

/-- Choice-free Gödel code of `computableTableProgram ws`. -/
def computableTableCode (ws : List (List Bool)) : Nat := encodeProgramNat (computableTableProgram ws)

@[simp] private theorem listStateEquiv_cons (w : List Bool) (ws : List (List Bool)) (s : WordState w) (ss : ListState ws) :
    ((listStateEquiv (w :: ws)) (s, ss)).val = ((wordStateEquiv w) s).val * stateCount ws + ((listStateEquiv ws) ss).val := rfl

private theorem sub_succ_ne {a b : Nat} (h : b + 1 ≤ a) : (a - (b + 1) + 1 == a + 1) = false :=
  beq_eq_false_iff_ne.mpr (Nat.ne_of_lt (succ_lt_succ (Nat.sub_lt (Nat.lt_of_lt_of_le (succ_pos _) h) (succ_pos _))))

private theorem wordStepIdx_eq (w : List Bool) (q : WordState w) (a : Bool) :
    ((wordStateEquiv w) (wordStep w q a)).val = wordStepIdx w ((wordStateEquiv w) q).val a := by
  rcases q with _ | ⟨_ | ⟨b, bs⟩, hs⟩
  · rfl
  · simp only [wordStep, wordStateEquiv, wordStepIdx, Equiv.coe_fn_mk, length_nil, Nat.sub_zero, List.drop_length]
  · obtain ⟨hs_eq, hs_le⟩ := eq_drop_of_isSuffix hs; rw [length_cons] at hs_eq hs_le
    dsimp only [wordStep, wordStateEquiv, wordStepIdx, Equiv.coe_fn_mk]; rw [length_cons, ← hs_eq]
    cases a <;> cases b <;> dsimp only <;> try rfl
    all_goals rw [← Nat.sub_sub]; exact congrArg (· + 1) (Nat.sub_add_cancel (Nat.sub_pos_of_lt (Nat.lt_of_succ_le hs_le))).symm

/-- `computableTableProgram ws` is syntactically equal to the abstract
`CodedTableMachine.program` built via `listStateEquiv ws`. -/
theorem computableTableProgram_eq_program (ws : List (List Bool)) :
    computableTableProgram ws = program (compile ws) (acceptState ws) (listStateEquiv ws) := by
  -- Verify simultaneously that `startIdx`, `acceptIdx`, and `stepIdx` track the DFA operations under `listStateEquiv`.
  have hidx : ((listStateEquiv ws) (compile ws).start).val = startIdx ws ∧
      (∀ q, acceptState ws q = acceptIdx ws ((listStateEquiv ws) q).val) ∧
      (∀ a q, ((listStateEquiv ws) ((compile ws).step q a)).val = stepIdx a ws ((listStateEquiv ws) q).val) := by
    induction ws with
    | nil => exact ⟨rfl, fun _ => rfl, fun _ _ => rfl⟩
    | cons w ws ih =>
      have hdiv (i : Fin (w.length + 2)) (j : Fin (stateCount ws)) :
          (i.val * stateCount ws + j.val) / stateCount ws = i.val ∧ (i.val * stateCount ws + j.val) % stateCount ws = j.val :=
        let h := (prodFinEquiv _ _ (stateCount_pos ws)).left_inv (i, j); ⟨congrArg (·.1.val) h, congrArg (·.2.val) h⟩
      refine ⟨?_, fun ⟨s, ss⟩ => ?_, fun a ⟨s, ss⟩ => ?_⟩
      · rw [compile, DFA.union_start, listStateEquiv_cons, ih.1]
        simp only [wordDFA, wordStateEquiv, Equiv.coe_fn_mk, Nat.sub_self, Nat.zero_add, Nat.one_mul]; rfl
      · obtain ⟨hd, hm⟩ := hdiv (wordStateEquiv w s) (listStateEquiv ws ss)
        simp only [listStateEquiv_cons, acceptIdx, hd, hm, ← ih.2.1 ss, acceptState]; congr 1
        dsimp only [wordStateEquiv, Equiv.coe_fn_mk, erase]; rcases s with _ | ⟨_ | ⟨b, bs⟩, hs⟩ <;> dsimp only
        · exact (beq_eq_false_iff_ne.mpr (Nat.zero_ne_add_one _)).symm
        · rw [length_nil, Nat.sub_zero]; exact (beq_self_eq_true _).symm
        · exact (sub_succ_ne (by simpa only [length_cons] using (eq_drop_of_isSuffix hs).2)).symm
      · obtain ⟨hd, hm⟩ := hdiv (wordStateEquiv w s) (listStateEquiv ws ss)
        rw [compile, DFA.union_step, wordDFA, listStateEquiv_cons, wordStepIdx_eq, ih.2.2, stepIdx, listStateEquiv_cons, hd, hm]
  simp only [computableTableProgram, program, readingRow, mkRow, stateLabel, hidx.1, hidx.2.1, hidx.2.2, List.ofFn_eq_map]; congr 2
  rw [← List.map_coe_finRange_eq_range, List.map_map]; simp only [Function.comp_def, mkRow, Equiv.apply_symm_apply]

/-- `computableTableCode ws` equals `CodedTableMachine.code` under `listStateEquiv ws`. -/
theorem computableTableCode_eq_code (ws : List (List Bool)) :
    computableTableCode ws = code (compile ws) (acceptState ws) (listStateEquiv ws) :=
  (encodeProgramNat_eq _).trans (congrArg Encodable.encode (computableTableProgram_eq_program ws))
/-- Functional correctness and linear runtime: `evalCode (computableTableCode ws) input fuel`
returns `some (decide (input ∈ ws))` whenever `input.length + 1 ≤ fuel`. -/
theorem computableTableCode_correct (ws : List (List Bool)) (input : List Bool) (fuel : Nat) (hf : input.length + 1 ≤ fuel) :
    evalCode (computableTableCode ws) input fuel = some (decide (input ∈ ws)) := by
  rw [computableTableCode_eq_code, evalCode_correct _ _ _ input fuel hf]
  exact congrArg some (Bool.eq_iff_iff.mpr (by simpa only [decideWord, decide_eq_true_eq] using decideWord_iff ws input))

-- Helper showing left-to-right mixed-radix digit extraction over `ws` via `List.foldl` is primitive recursive.
open Primrec in
private theorem fold_radix_primrec {α : Type} [Primcodable α] (hcnt : Primrec stateCount) (z : α)
    (op : (α × List Bool) → (Nat × Nat) → α) (hop : Primrec₂ op) :
    Primrec₂ (fun (ws : List (List Bool)) (k : Nat) =>
      (ws.foldl (fun (s : α × (Nat × Nat)) w =>
        let n := s.2.2 / (w.length + 2); (op (s.1, w) (s.2.1 / n, n), (s.2.1 % n, n))) (z, (k, stateCount ws))).1) := by
  let P := (α × (Nat × Nat)) × List Bool
  have hn : Primrec (fun p : P => p.1.2.2 / (p.2.length + 2)) :=
    nat_div.comp (snd.comp (snd.comp fst)) (nat_add.comp (list_length.comp snd) (const 2))
  have hk : Primrec (fun p : P => p.1.2.1) := fst.comp (snd.comp fst)
  exact fst.comp (list_foldl fst ((const z).pair (snd.pair (hcnt.comp fst)))
    (((hop.comp ((fst.comp fst).pair snd) ((nat_div.comp hk hn).pair hn)).pair ((nat_mod.comp hk hn).pair hn)).comp snd).to₂)

open Primrec in
/-- `computableTableProgram` is primitive recursive as a function `List (List Bool) → Program`. -/
theorem computableTableProgram_primrec : Primrec computableTableProgram := by
  have hcs : Primrec (fun ws : List (List Bool) => (stateCount ws, startIdx ws)) := by
    have hf := ((nat_mul.comp (nat_add.comp ((list_length (α := Bool)).comp fst) (const 2))
      (fst.comp snd)).pair (nat_add.comp (fst.comp snd) (snd.comp snd))).to₂
    refine (list_foldr Primrec.id (const (1, 0)) (hf.comp (fst.comp snd) (snd.comp snd)).to₂).of_eq fun ws => ?_
    induction ws with | nil => rfl | cons w ws ih => simp only [id_eq] at ih ⊢; simp only [List.foldr_cons, stateCount, startIdx, ih]
  have hcnt := fst.comp hcs
  have hwstep (a : Bool) : Primrec₂ (fun w i => wordStepIdx w i a) := by
    refine (Primrec.ite (((Primrec.eq.comp snd (const 0)).not).and
      (Primrec.eq.comp (list_getElem?.comp fst (nat_sub.comp snd (const 1)))
        (const (some a)))) (nat_add.comp snd (const 1)) (const 0)).of_eq ?_
    rintro ⟨w, _ | k⟩; · rfl
    dsimp only [wordStepIdx]; rw [Nat.add_sub_cancel, ← List.head?_drop]; cases w.drop k with
    | nil => rfl | cons b _ => cases a <;> cases b <;> rfl
  have hacc : Primrec₂ acceptIdx := (fold_radix_primrec hcnt false (fun (b, w) (i, _) => b || (i == w.length + 1))
    (Primrec.or.comp (fst.comp fst) (Primrec.beq.comp (fst.comp snd)
      (nat_add.comp (list_length.comp (snd.comp fst)) (const 1)))).to₂).of_eq fun ws k => by
    rw [← Bool.false_or (acceptIdx ws k)]; generalize false = b
    induction ws generalizing k b with | nil => exact (Bool.or_false b).symm | cons w ws ih =>
      simp only [foldl_cons, stateCount, mul_div_right _ (succ_pos (w.length + 1)), ih, acceptIdx, Bool.or_assoc]
  have hstep (a : Bool) : Primrec₂ (stepIdx a) := (fold_radix_primrec hcnt 0 (fun (acc, w) (i, n) => acc + wordStepIdx w i a * n)
    (nat_add.comp (fst.comp fst) (nat_mul.comp ((hwstep a).comp (snd.comp fst)
      (fst.comp snd)) (snd.comp snd))).to₂).of_eq fun ws k => by
    rw [← Nat.zero_add (stepIdx a ws k)]; generalize 0 = acc
    induction ws generalizing k acc with | nil => rfl | cons w ws ih =>
      simp only [foldl_cons, stateCount, mul_div_right _ (succ_pos (w.length + 1)), ih, stepIdx, Nat.add_assoc]
  have hrow : Primrec₂ mkRow := list_cons.comp ((nat_add.comp (hcnt.comp fst) (const 1)).pair
    (Primrec.ite (Primrec.eq.comp hacc (const true)) (const 5) (const 4)))
    (list_cons.comp ((nat_add.comp (hstep false) (const 1)).pair (const 2))
      (list_cons.comp ((nat_add.comp (hstep true) (const 1)).pair (const 2)) (const [])))
  exact list_cons.comp (hrow.comp Primrec.id (snd.comp hcs))
    (list_append.comp (list_map (list_range.comp hcnt) hrow) (const [haltRow]))

/-- `computableTableCode` is primitive recursive as a function `List (List Bool) → Nat`. -/
theorem computableTableCode_primrec : Primrec computableTableCode :=
  (Primrec.encode.comp computableTableProgram_primrec).of_eq fun _ => (encodeProgramNat_eq _).symm

/-- Kernel-checked concrete evaluation tests confirming that
`computableTableProgram` executes directly and agrees with finite-table
membership on empty, singleton-empty, matching, and non-matching inputs. -/
theorem computableTableProgram_nonvacuity :
    evaluate (computableTableProgram []) [] 1 = some false ∧
    evaluate (computableTableProgram [[]]) [] 1 = some true ∧
    evaluate (computableTableProgram [[true], [false, true]]) [false, true] 3 = some true ∧
    evaluate (computableTableProgram [[true], [false, true]]) [false] 2 = some false := by decide +kernel

end PNP.ComputableTableCompiler
