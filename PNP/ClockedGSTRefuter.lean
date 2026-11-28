import PNP.ClockedGSTListRefuter
import PNP.GrandBarrierSynthesis
import PNP.BinaryUnaryUnpair
import PNP.BinaryCounter

/-!
# Clocked `BinaryMachine` Single-Formula GST Refuter & Upgraded `¬ InP satWord` Equivalence

This module completes the Gutfreund–Shaltiel–Ta-Shma (`CCC 2005` / `SICOMP 2007`)
polynomial-time uniform SAT refutation development on top of
`PNP.ClockedGSTListRefuter` (which builds on `PNP.ClockedGSTRefuterCore` and
`PNP.ClockedGSTTableauEmitter`):

1. **Bounded-Correctness Defect Absence & Disjunctive Formula Combiner
   (`bounded_correct_implies_no_local_defect`,
   `bounded_correct_on_clDefect_implies_no_defect`, `disjFormulas`,
   `satWord_disjFormulas_iff`):** Proves direct defect elimination under
   length-bounded correctness and disjoint-variable formula disjunction.
2. **Polynomial-Time Single-Formula `BinaryMachine` GST Refuter (`unpairBlock`,
   `binDecBlock`, `binIncBlock`, `unaryToFixedBinBlock`, `selectByBinCounterBlock`,
   `singleGSTRefuterProg`, `singleGSTRefuterProg_eval`, `poly_lt_two_pow`,
   `singleGSTRefuterProg_infinitely_often`):** Combines unary `Nat.unpair`, fixed-width
   little-endian binary counting, `gstListFromWordBlock w`, and bounded candidate-list
   extraction into a single polynomial-time clocked `BinaryMachine` mapping unary `1^n`
   to a single polynomial-length formula that refutes `w` infinitely often whenever `w`
   admits defects at unbounded lengths.
3. **Upgraded Multi-Way `¬ InP satWord` Equivalence (`ClockedSingleGSTRefuter`,
   `HasClockedSingleGSTRefuter`, `HasClockedListGSTRefuter`,
   `clocked_single_gst_refuter_implies_not_inP`,
   `not_inP_satWord_iff_clocked_single_gst_refuter`,
   `not_inP_satWord_iff_clocked_list_gst_refuter`,
   `upgraded_not_inP_satWord_equivalence`):** Connects both polynomial-time clocked
   `BinaryMachine` GST refuter characterizations with
   `GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence`.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.ClockedGSTRefuter

open PNP.BinaryMachine PNP.BinarySubroutineComposition PNP.BinaryBlock
open PNP.ClockedSearch PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.SATUniversalSearch
open PNP.OptimalProofSystems
open PNP.UniformSATRefuter hiding Word
open PNP.WindowCollapseAndMetaComplexity hiding Word
open PNP.GrandBarrierSynthesis
open PNP.FramedCallLayout (blanks)
open PNP.ClockedGSTTableauEmitter

/-! ## Section 5: Three-Candidate Defects, Disjunctive Combiner, and Single-Formula GST Refuter

Establishes direct local-defect bounds and disjoint-variable formula disjunction, then builds
an explicit polynomial-time clocked `BinaryMachine` (`singleGSTRefuterProg w`) outputting a single
polynomial-length formula from unary `1^n` that refutes candidate `w` infinitely often whenever `w`
admits defects at unbounded lengths. -/

/-! ### Section 5A: Bounded-Correctness Defect Absence & Disjunctive Formula Combiner -/

/-- If candidate `w` agrees with `satWord` on every word of length at most `M`, then `w` has no
local defect on any word of length at most `M`. -/
theorem bounded_correct_implies_no_local_defect {w M : Nat}
    (hok : ∀ y : Word, y.length ≤ M → CodedClockedFamily.run w y = some (satWord y)) :
    ∀ xs : Word, xs.length ≤ M → hasLocalDefect w xs = false := by
  intro xs hxs
  cases hdef : hasLocalDefect w xs with
  | false => rfl
  | true =>
      rcases defect_yields_explicit_member_of_three hdef with h0 | ⟨_, f, rfl, h1 | h2⟩
      · exact absurd (hok xs hxs) h0
      · have hle : (SATCertificate.encodeFormula (f.restrict false)).length ≤ M :=
          Nat.le_trans (Nat.le_of_lt (encodeFormula_restrict_length_lt f false)) hxs
        exact absurd (hok _ hle) h1
      · have hle : (SATCertificate.encodeFormula (f.restrict true)).length ≤ M :=
          Nat.le_trans (Nat.le_of_lt (encodeFormula_restrict_length_lt f true)) hxs
        exact absurd (hok _ hle) h2

/-- If candidate `w` agrees with `satWord` on every word of length at most
`(clDefectFormulaWord w m).length`, then `w` has no local defect at input length `m`. -/
theorem bounded_correct_on_clDefect_implies_no_defect {w m : Nat}
    (hok : ∀ y : Word, y.length ≤ (clDefectFormulaWord w m).length →
      CodedClockedFamily.run w y = some (satWord y)) :
    ∀ xs : Word, xs.length = m → hasLocalDefect w xs = false := by
  intro xs hxs
  have h4m := four_mul_le_clDefectVarCount w m
  have hlt := clDefectVarCount_add_two_lt_length w m
  exact bounded_correct_implies_no_local_defect hok xs (by omega)

/-- Embed an `a`-variable formula into the first `a` coordinates of `Fin (a + b)`. -/
def liftLeftFormula {a b : Nat} : Formula a → Formula (a + b)
  | .falsum => .falsum
  | .neg g => .neg (liftLeftFormula g)
  | .conj g₁ g₂ => .conj (liftLeftFormula g₁) (liftLeftFormula g₂)
  | .var i => .var ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right a b)⟩

/-- Embed a `b`-variable formula into the upper `b` coordinates `a, …, a + b - 1` of `Fin (a + b)`. -/
def liftRightFormula {a b : Nat} : Formula b → Formula (a + b)
  | .falsum => .falsum
  | .neg g => .neg (liftRightFormula g)
  | .conj g₁ g₂ => .conj (liftRightFormula g₁) (liftRightFormula g₂)
  | .var i => .var ⟨a + i.1, Nat.add_lt_add_left i.2 a⟩

/-- Evaluation of `liftLeftFormula f` depends only on the first `a` assignment bits. -/
theorem eval_liftLeftFormula {a b : Nat} (f : Formula a) (v : Fin (a + b) → Bool) :
    (liftLeftFormula f).eval v =
      f.eval (fun i => v ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right a b)⟩) := by
  induction f with
  | falsum => rfl
  | neg g ih => simp only [liftLeftFormula, Formula.eval, ih]
  | conj g₁ g₂ ih₁ ih₂ => simp only [liftLeftFormula, Formula.eval, ih₁, ih₂]
  | var _ => rfl

/-- Evaluation of `liftRightFormula g` depends only on the shifted upper `b` assignment bits. -/
theorem eval_liftRightFormula {a b : Nat} (g : Formula b) (v : Fin (a + b) → Bool) :
    (liftRightFormula (a := a) g).eval v =
      g.eval (fun i => v ⟨a + i.1, Nat.add_lt_add_left i.2 a⟩) := by
  induction g with
  | falsum => rfl
  | neg g ih => simp only [liftRightFormula, Formula.eval, ih]
  | conj g₁ g₂ ih₁ ih₂ => simp only [liftRightFormula, Formula.eval, ih₁, ih₂]
  | var _ => rfl

/-- Disjoint-variable disjunction of `f : Formula a` and `g : Formula b` over `a + b` variables. -/
def disjFormulaPair {a b : Nat} (f : Formula a) (g : Formula b) : Formula (a + b) :=
  .neg (.conj (.neg (liftLeftFormula f)) (.neg (liftRightFormula g)))

/-- `disjFormulaPair f g` is satisfiable iff `f` is satisfiable or `g` is satisfiable. -/
theorem satisfiable_disjFormulaPair_iff {a b : Nat} (f : Formula a) (g : Formula b) :
    FiniteSearch.Satisfiable (disjFormulaPair f g) ↔
      FiniteSearch.Satisfiable f ∨ FiniteSearch.Satisfiable g := by
  constructor
  · rintro ⟨v, hv⟩
    simp only [disjFormulaPair, Formula.eval, eval_liftLeftFormula, eval_liftRightFormula] at hv
    cases hf : f.eval (fun i => v ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right a b)⟩) with
    | true => exact Or.inl ⟨_, hf⟩
    | false =>
        cases hg : g.eval (fun i => v ⟨a + i.1, Nat.add_lt_add_left i.2 a⟩) with
        | true => exact Or.inr ⟨_, hg⟩
        | false => simp [hf, hg] at hv
  · rintro (⟨u, hu⟩ | ⟨u, hu⟩)
    · refine ⟨fun k => if h : k.1 < a then u ⟨k.1, h⟩ else false, ?_⟩
      simp only [disjFormulaPair, Formula.eval, eval_liftLeftFormula]
      have heq : (fun i : Fin a => if h : i.1 < a then u ⟨i.1, h⟩ else false) = u :=
        funext fun i => by simp [i.2]
      simp [heq, hu]
    · refine ⟨fun k => if h : a ≤ k.1 then
          u ⟨k.1 - a, Nat.sub_lt_left_of_lt_add h k.2⟩
        else false, ?_⟩
      simp only [disjFormulaPair, Formula.eval, eval_liftRightFormula]
      have heq : (fun i : Fin b =>
          if h : a ≤ a + i.1 then
            u ⟨a + i.1 - a, Nat.sub_lt_left_of_lt_add h (Nat.add_lt_add_left i.2 a)⟩
          else false) = u :=
        funext fun i => by
          simp only [Nat.le_add_right, ↓reduceDIte]
          congr 1; apply Fin.ext; exact Nat.add_sub_cancel_left a i.1
      simp [heq, hu]

/-- Boolean SAT value of `disjFormulaPair f g` equals `sat f || sat g`. -/
theorem sat_disjFormulaPair {a b : Nat} (f : Formula a) (g : Formula b) :
    sat (disjFormulaPair f g) = (sat f || sat g) := by
  cases h : sat (disjFormulaPair f g) with
  | true =>
      rcases (satisfiable_disjFormulaPair_iff f g).mp ((sat_iff_satisfiable _).mp h) with hf | hg
      · rw [(sat_iff_satisfiable f).mpr hf]; rfl
      · rw [(sat_iff_satisfiable g).mpr hg]; simp
  | false =>
      cases hf : sat f with
      | true =>
          have := (sat_iff_satisfiable (disjFormulaPair f g)).mpr
            ((satisfiable_disjFormulaPair_iff f g).mpr (Or.inl ((sat_iff_satisfiable f).mp hf)))
          rw [this] at h; cases h
      | false =>
          cases hg : sat g with
          | true =>
              have := (sat_iff_satisfiable (disjFormulaPair f g)).mpr
                ((satisfiable_disjFormulaPair_iff f g).mpr (Or.inr ((sat_iff_satisfiable g).mp hg)))
              rw [this] at h; cases h
          | false => rfl

/-- Fold a list of decoded formulas into a single disjoint-variable disjunction formula. -/
def disjFormulasAux : List (Σ n, Formula n) → Σ n, Formula n
  | [] => ⟨0, .falsum⟩
  | ⟨_, f⟩ :: rest =>
      let ⟨_, g⟩ := disjFormulasAux rest
      ⟨_, disjFormulaPair f g⟩

/-- Disjunctive word combiner: takes a list of candidate words, discards malformed words, forms
the disjoint-variable disjunction of all valid decoded formulas, and re-encodes it as a single word. -/
def disjFormulas (ws : List Word) : Word :=
  SATCertificate.encodeFormula (disjFormulasAux (ws.filterMap decodeFormula)).2

/-- `satWord (disjFormulas ws) = true` iff at least one candidate word `y ∈ ws` satisfies
`satWord y = true`. -/
theorem satWord_disjFormulas_iff (ws : List Word) :
    satWord (disjFormulas ws) = true ↔ ∃ y ∈ ws, satWord y = true := by
  have haux : ∀ fs : List (Σ n, Formula n),
      sat (disjFormulasAux fs).2 = true ↔ ∃ s ∈ fs, sat s.2 = true := by
    intro fs; induction fs with
    | nil => simp [disjFormulasAux, sat, Formula.eval]
    | cons s rest ih =>
        rcases s with ⟨n, f⟩
        simp only [disjFormulasAux, sat_disjFormulaPair, Bool.or_eq_true, ih,
          List.mem_cons, exists_eq_or_imp]
  simp only [disjFormulas, satWord_encodeFormula, haux, List.mem_filterMap]
  constructor
  · rintro ⟨⟨n, f⟩, ⟨y, hy, hd⟩, hsat⟩
    exact ⟨y, hy, by simp [satWord, hd, hsat]⟩
  · rintro ⟨y, hy, hsat⟩
    rcases hd : decodeFormula y with _ | ⟨n, f⟩
    · simp [satWord, hd] at hsat
    · exact ⟨⟨n, f⟩, ⟨y, hy, hd⟩, by simpa [satWord, hd] using hsat⟩

/-! ### Section 5B: Polynomial-Time Single-Formula `BinaryMachine` GST Refuter -/

private theorem step_relocated_patch {sub p : Program} {base : Nat}
    (hlen : base + sub.length ≤ p.length)
    (hpatch : ∀ j < sub.length, ∀ t d, step sub (j, t) = some d →
      p[base + j]? = GetElem?.getElem? (relocate base sub) j)
    {c d : Config} (h : step sub c = some d) :
    step p (shiftConfig base c) = some (shiftConfig base d) := by
  unfold step at h
  obtain ⟨ins, hl, hs⟩ := Option.bind_eq_some_iff.mp h
  have hq : c.1 < sub.length := lookup_label_lt hl
  have hi : ins.1 < sub.length := by
    cases hdec : decide (ins.1 < sub.length) with
    | true => exact of_decide_eq_true hdec
    | false =>
        have hn : ¬ins.1 < sub.length := of_decide_eq_false hdec
        simp [hn] at hs
  simp only [hi, ↓reduceIte] at hs
  obtain ⟨t', ht', he⟩ := Option.map_eq_some_iff.mp hs
  cases he
  have hrow := hpatch c.1 hq c.2 (ins.1, t') (by
    simp only [step, hl, Option.bind_some, hi, ↓reduceIte, ht', Option.map_some])
  have hlook : lookup p (base + c.1) c.2.2.1 = some (base + ins.1, ins.2) := by
    unfold lookup at hl ⊢
    rw [hrow]
    simp only [relocate, List.getElem?_map, Option.bind_map, Option.map_bind,
      Function.comp_def] at hl ⊢
    obtain ⟨row, hr, hi_row⟩ := Option.bind_eq_some_iff.mp hl
    simp [hr, hi_row, relocateInstruction]
  have hbn : base + ins.1 < p.length := by omega
  simp only [step, shiftConfig, hlook, Option.bind_some, hbn, ↓reduceIte, ht', Option.map_some]

private theorem executes_relocated_patch {sub p : Program} {base : Nat}
    (hlen : base + sub.length ≤ p.length)
    (hpatch : ∀ j < sub.length, ∀ t d, step sub (j, t) = some d →
      p[base + j]? = GetElem?.getElem? (relocate base sub) j)
    {c d : Config} {t : Nat} (h : Executes (step sub) c t d) :
    Executes (step p) (shiftConfig base c) t (shiftConfig base d) := by
  induction h with
  | refl _ => exact Executes.refl _
  | next hs _ ih => exact Executes.next (step_relocated_patch hlen hpatch hs) ih

private theorem step_of_constRow_exit {p : Program} {q ex : Nat} {L R : List Symbol}
    (hrow : p[q]? = some (constRow ex 3)) (hex : ex < p.length) :
    step p (q, L, none, R) = some (ex, L, none, R) := by
  simp only [step, lookup, hrow, Option.bind_some, constRow_get, hex, ↓reduceIte, action, write]
  rfl

/-- Relocatable 101-state `Block 1` wrapping `BinaryUnaryUnpair.program`: transforms
`encodeFields [1^n] ++ blanks (n + 3)` into
`encodeFields [1^n, 1^(Nat.unpair n).1, 1^(Nat.unpair n).2] ++ blanks M'` in cubic time. -/
def unpairBlock : Block 1 :=
  ⟨101,
    fun base exits =>
      (relocate base BinaryUnaryUnpair.program).set 8 (constRow (exits 0) 3),
    fun _ _ => by simp [BinaryUnaryUnpair.program]⟩

/-- `unpairBlock` has strictly positive state count. -/
@[simp] theorem unpairBlock_len_pos : 0 < unpairBlock.len := by decide

/-- Execution specification of `unpairBlock` on unary `1^n` with `n + 3` entry blanks. -/
theorem unpairBlock_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed unpairBlock p base exits) (n : Nat) :
    ∃ t M', t ≤ 24 * (n + 3) ^ 3 + 1 ∧
      Executes (step p) (base, [], none, encodeFields [List.replicate n true] ++ blanks (n + 3)) t
        (exits 0, [], none, encodeFields [List.replicate n true,
          List.replicate (Nat.unpair n).1 true, List.replicate (Nat.unpair n).2 true] ++
          blanks M') := by
  have hsub_len : BinaryUnaryUnpair.program.length = 101 :=
    BinaryUnaryUnpair.program_length BinaryUnaryUnpair.haltRow
  have h8_halt : ∀ t : TapeData, step BinaryUnaryUnpair.program (8, t) = none := by
    intro ⟨l, a, r⟩; cases a with
    | none => rfl
    | some b => cases b <;> rfl
  have hex_sub := executes_relocated_patch (sub := BinaryUnaryUnpair.program) (p := p) (base := base)
    (by rw [hsub_len]; exact h.2.1)
    (fun j hj t d hstep => by
      have hjne : j ≠ 8 := by intro heq; subst heq; rw [h8_halt t] at hstep; cases hstep
      rw [h.2.2 j (by simpa only [unpairBlock, hsub_len] using hj)]
      exact List.getElem?_set_ne hjne.symm)
    (BinaryUnaryUnpair.unpairs BinaryUnaryUnpair.haltRow n [] [])
  have hinit : shiftConfig base (BinaryUnaryUnpair.initial n [] []) =
      (base, [], none, encodeFields [List.replicate n true] ++ blanks (n + 3)) := by
    rw [BinaryUnaryUnpair.initial_layout]
    simp only [shiftConfig, BinaryUnaryUnpair.enter, Nat.add_zero, encodeFields, blanks,
      List.map_replicate, List.append_nil, List.append_assoc, List.singleton_append,
      List.replicate_succ]
  have hfin : shiftConfig base (BinaryUnaryUnpair.final n [] []) =
      (base + 8, [], none, encodeFields [List.replicate n true,
        List.replicate (Nat.unpair n).1 true, List.replicate (Nat.unpair n).2 true] ++
        blanks (n + 1 - (Nat.unpair n).1 - (Nat.unpair n).2)) := by
    rw [BinaryUnaryUnpair.final_layout]
    simp only [shiftConfig, BinaryUnaryUnpair.done, BinaryUnpairDriver.done, encodeFields, blanks,
      List.map_replicate, List.append_nil, List.nil_append, List.append_assoc,
      List.singleton_append, List.cons_append]
  rw [hinit, hfin] at hex_sub
  have hrow8 : p[base + 8]? = some (constRow (exits 0) 3) := by
    rw [h.2.2 8 (by decide)]
    simp [unpairBlock, hsub_len]
  have hex_step : Executes (step p)
      (base + 8, [], none, encodeFields [List.replicate n true,
        List.replicate (Nat.unpair n).1 true, List.replicate (Nat.unpair n).2 true] ++
        blanks (n + 1 - (Nat.unpair n).1 - (Nat.unpair n).2)) 1
      (exits 0, [], none, encodeFields [List.replicate n true,
        List.replicate (Nat.unpair n).1 true, List.replicate (Nat.unpair n).2 true] ++
        blanks (n + 1 - (Nat.unpair n).1 - (Nat.unpair n).2)) :=
    Executes.next (step_of_constRow_exit hrow8 (h.1 0)) (Executes.refl _)
  have hcub := BinaryUnaryUnpair.cubic_bound n
  exact ⟨BinaryUnaryUnpair.cost n + 1, _, by omega, execComp hex_sub hex_step⟩

attribute [irreducible] unpairBlock

/-- Relocatable 8-state `Block 2` wrapping `PNP.BinaryCounter.program`: exit `0` when
`BinaryCounter.value bits = 0` (leaving `bits` intact), exit `1` after decrementing `bits`
in-place with preserved bit width. -/
def binDecBlock : Block 2 :=
  ⟨8,
    fun base exits =>
      ((relocate base BinaryCounter.program).set 6 (constRow (exits 1) 3)).set 7
        (constRow (exits 0) 3),
    fun _ _ => by simp [BinaryCounter.program, BinaryCounter.programWithExits]⟩

/-- `binDecBlock` has strictly positive state count. -/
@[simp] theorem binDecBlock_len_pos : 0 < binDecBlock.len := by decide

/-- Execution specification of `binDecBlock` on a framed little-endian binary word `bits`. -/
theorem binDecBlock_exec {p : Program} {base : Nat} {exits : Fin 2 → Nat}
    (h : Installed binDecBlock p base exits) (bits : Word) (L R : List Symbol) :
    (BinaryCounter.value bits = 0 → ∃ t ≤ 4 * bits.length + 4,
      Executes (step p) (base, L, none, encodeFields [bits] ++ R) t
        (exits 0, L, none, encodeFields [bits] ++ R)) ∧
    (0 < BinaryCounter.value bits → ∃ out : Word, ∃ t ≤ 4 * bits.length + 4,
      out.length = bits.length ∧ BinaryCounter.value out + 1 = BinaryCounter.value bits ∧
      Executes (step p) (base, L, none, encodeFields [bits] ++ R) t
        (exits 1, L, none, encodeFields [out] ++ R)) := by
  have hsub_len : BinaryCounter.program.length = 8 := rfl
  have h6_halt : ∀ t : TapeData, step BinaryCounter.program (6, t) = none := by
    intro ⟨l, a, r⟩; cases a with | none => rfl | some b => cases b <;> rfl
  have h7_halt : ∀ t : TapeData, step BinaryCounter.program (7, t) = none := by
    intro ⟨l, a, r⟩; cases a with | none => rfl | some b => cases b <;> rfl
  have hpatch : ∀ j < BinaryCounter.program.length, ∀ t d,
      step BinaryCounter.program (j, t) = some d →
      p[base + j]? = GetElem?.getElem? (relocate base BinaryCounter.program) j := by
    intro j hj t d hstep
    have h6 : j ≠ 6 := by intro he; subst he; rw [h6_halt t] at hstep; cases hstep
    have h7 : j ≠ 7 := by intro he; subst he; rw [h7_halt t] at hstep; cases hstep
    rw [h.2.2 j (by simpa only [binDecBlock, hsub_len] using hj)]
    simp only [binDecBlock, List.getElem?_set_ne h7.symm, List.getElem?_set_ne h6.symm]
  obtain ⟨q, out, t, hex, ht, hw, hcase⟩ :=
    BinaryCounter.call_spec BinaryCounter.haltRow BinaryCounter.haltRow bits L R
  have hex' := executes_relocated_patch (by rw [hsub_len]; exact h.2.1) hpatch hex
  simp only [shiftConfig, BinaryCounter.field, BinaryCounter.enter, Nat.add_zero] at hex'
  have hrow6 : p[base + 6]? = some (constRow (exits 1) 3) := by
    rw [h.2.2 6 (by decide)]; simp [binDecBlock, hsub_len]
  have hrow7 : p[base + 7]? = some (constRow (exits 0) 3) := by
    rw [h.2.2 7 (by decide)]; simp [binDecBlock, hsub_len]
  have hef : ∀ w : Word, w.map some ++ none :: R = encodeFields [w] ++ R := fun w => by
    simp [encodeFields]
  rw [hef bits, hef out] at hex'
  constructor
  · intro hz
    rcases hcase with ⟨rfl, hpos, _⟩ | ⟨rfl, _, rfl⟩
    · omega
    · exact ⟨t + 1, by omega,
        execComp hex' (Executes.next (step_of_constRow_exit hrow7 (h.1 0)) (Executes.refl _))⟩
  · intro hpos
    rcases hcase with ⟨rfl, _, hdec⟩ | ⟨rfl, hz, _⟩
    · exact ⟨out, t + 1, by omega, hw, hdec,
        execComp hex' (Executes.next (step_of_constRow_exit hrow6 (h.1 1)) (Executes.refl _))⟩
    · omega

attribute [irreducible] binDecBlock

/-- Pure little-endian fixed-width increment modulo `2 ^ bits.length`. -/
def fixedBinInc : Word → Word
  | [] => []
  | false :: bs => true :: bs
  | true :: bs => false :: fixedBinInc bs

/-- `fixedBinInc` preserves bit width. -/
@[simp] theorem fixedBinInc_length (bits : Word) : (fixedBinInc bits).length = bits.length := by
  induction bits with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [fixedBinInc, ih]

private theorem binaryCounter_value_lt_two_pow (bits : Word) :
    BinaryCounter.value bits < 2 ^ bits.length := by
  induction bits with
  | nil => decide
  | cons b bs ih =>
      simp only [BinaryCounter.value, List.length_cons, Nat.pow_succ]
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

/-- Arithmetic correctness of `fixedBinInc`: increments `BinaryCounter.value` modulo `2 ^ bits.length`. -/
theorem value_fixedBinInc (bits : Word) :
    BinaryCounter.value (fixedBinInc bits) = (BinaryCounter.value bits + 1) % 2 ^ bits.length := by
  induction bits with
  | nil => decide
  | cons b bs ih =>
      have hlt := binaryCounter_value_lt_two_pow bs
      cases b with
      | false =>
          simp only [fixedBinInc, BinaryCounter.value, List.length_cons, Nat.pow_succ,
            Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
          rw [Nat.mod_eq_of_lt (by omega)]; omega
      | true =>
          simp only [fixedBinInc, BinaryCounter.value, List.length_cons, Nat.pow_succ,
            Bool.false_eq_true, ↓reduceIte, Nat.zero_add, ih]
          rw [Nat.mul_comm (2 ^ bs.length) 2,
            show 1 + 2 * BinaryCounter.value bs + 1 = 2 * (BinaryCounter.value bs + 1) by omega,
            Nat.mul_mod_mul_left]

/-- Fixed-width `m`-bit little-endian binary encoding of `i % 2 ^ m`. -/
def fixedBin (m i : Nat) : Word :=
  fixedBinInc^[i] (List.replicate m false)

/-- `fixedBin m i` has exact bit-length `m`. -/
@[simp] theorem fixedBin_length (m i : Nat) : (fixedBin m i).length = m := by
  induction i with
  | zero => simp [fixedBin]
  | succ i ih => rw [fixedBin, Function.iterate_succ_apply', fixedBinInc_length]; exact ih

/-- Arithmetic value of `fixedBin m i` is `i % 2 ^ m`. -/
theorem value_fixedBin (m i : Nat) : BinaryCounter.value (fixedBin m i) = i % 2 ^ m := by
  induction i with
  | zero => simp [fixedBin]
  | succ i ih =>
      have hsucc : fixedBin m (i + 1) = fixedBinInc (fixedBin m i) := by
        rw [fixedBin, fixedBin, Function.iterate_succ_apply']
      rw [hsucc, value_fixedBinInc, fixedBin_length, ih, Nat.mod_add_mod]

/-- Relocatable 4-state in-place little-endian mod-`2^m` binary increment block. -/
def binIncBlock : Block 1 :=
  ⟨4,
    fun base exits =>
      [constRow (base + 1) 2,
       branchRow (base + 3, 1) (base + 3, 5) (base + 2, 4),
       constRow (base + 1) 2,
       branchRow (exits 0, 3) (base + 3, 1) (base + 3, 1)],
    fun _ _ => rfl⟩

/-- `binIncBlock` has strictly positive state count. -/
@[simp] theorem binIncBlock_len_pos : 0 < binIncBlock.len := by decide

/-- Execution specification of `binIncBlock`: updates `bits` in place to `fixedBinInc bits`
in at most `3 * bits.length + 4` steps. -/
theorem binIncBlock_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed binIncBlock p base exits) (bits : Word) (L R : List Symbol) :
    ∃ t ≤ 3 * bits.length + 4,
      Executes (step p) (base, L, none, encodeFields [bits] ++ R) t
        (exits 0, L, none, encodeFields [fixedBinInc bits] ++ R) := by
  have hb1 : base + 1 < p.length := by have := h.2.1; simp [binIncBlock] at this; omega
  have hb2 : base + 2 < p.length := by have := h.2.1; simp [binIncBlock] at this; omega
  have hb3 : base + 3 < p.length := by have := h.2.1; simp [binIncBlock] at this; omega
  have hr0 := Nat.add_zero base ▸ h.2.2 0 (by decide)
  have hr1 := h.2.2 1 (by decide)
  have hr2 := h.2.2 2 (by decide)
  have hr3 := h.2.2 3 (by decide)
  have hret : ∀ (xs : Word) (b : Bool) (suf : List Symbol),
      Executes (step p) (base + 3, xs.map some ++ none :: L, some b, suf) (xs.length + 2)
        (exits 0, L, none, xs.reverse.map some ++ some b :: suf) := by
    intro xs; induction xs with
    | nil =>
        intro b suf
        have s1 : step p (base + 3, none :: L, some b, suf) =
            some (base + 3, L, none, some b :: suf) := by
          cases b <;> (rw [step, lookup, hr3]; simp [binIncBlock, branchRow, hb3, action, left])
        have s2 : step p (base + 3, L, none, some b :: suf) =
            some (exits 0, L, none, some b :: suf) := by
          rw [step, lookup, hr3]; simp [binIncBlock, branchRow, h.1 0, action, write]
        exact Executes.next s1 (Executes.next s2 (Executes.refl _))
    | cons x xs ih =>
        intro b suf
        have s1 : step p (base + 3, some x :: (xs.map some ++ none :: L), some b, suf) =
            some (base + 3, xs.map some ++ none :: L, some x, some b :: suf) := by
          cases b <;> (rw [step, lookup, hr3]; simp [binIncBlock, branchRow, hb3, action, left])
        simpa only [List.map_cons, List.map_nil, List.nil_append, List.cons_append,
          List.reverse_cons, List.map_append, List.append_assoc, List.singleton_append,
          List.length_cons, Nat.succ_add] using Executes.next s1 (ih x (some b :: suf))
  have hcarry : ∀ (bs pref : Word), ∃ t ≤ 3 * bs.length + pref.length + 3,
      Executes (step p)
        (base + 1, pref.map some ++ none :: L,
          (bs.map some ++ none :: R).head?.getD none, (bs.map some ++ none :: R).tail) t
        (exits 0, L, none, pref.reverse.map some ++ (fixedBinInc bs).map some ++ none :: R) := by
    intro bs; induction bs with
    | nil =>
        intro pref; cases pref with
        | nil =>
            have s1 : step p (base + 1, none :: L, none, R) = some (base + 3, L, none, none :: R) := by
              rw [step, lookup, hr1]; simp [binIncBlock, branchRow, hb3, action, left]
            have s2 : step p (base + 3, L, none, none :: R) = some (exits 0, L, none, none :: R) := by
              rw [step, lookup, hr3]; simp [binIncBlock, branchRow, h.1 0, action, write]
            exact ⟨2, by omega, Executes.next s1 (Executes.next s2 (Executes.refl _))⟩
        | cons x xs =>
            have s1 : step p (base + 1, some x :: (xs.map some ++ none :: L), none, R) =
                some (base + 3, xs.map some ++ none :: L, some x, none :: R) := by
              rw [step, lookup, hr1]; simp [binIncBlock, branchRow, hb3, action, left]
            refine ⟨xs.length + 3, by simp, ?_⟩
            simpa only [List.map_cons, List.cons_append, List.reverse_cons, List.map_append,
              List.append_assoc, List.singleton_append, fixedBinInc, List.map_nil,
              List.nil_append, List.append_nil, List.head?_cons, Option.getD_some,
              List.tail_cons] using Executes.next s1 (hret xs x (none :: R))
    | cons b bs ih =>
        intro pref; cases b with
        | false =>
            have s1 : step p (base + 1, pref.map some ++ none :: L, some false,
                bs.map some ++ none :: R) =
                some (base + 3, pref.map some ++ none :: L, some true, bs.map some ++ none :: R) := by
              rw [step, lookup, hr1]; simp [binIncBlock, branchRow, hb3, action, write]
            refine ⟨pref.length + 3, by simp, ?_⟩
            simpa only [List.map_cons, List.cons_append, List.head?_cons, Option.getD_some,
              List.tail_cons, fixedBinInc, List.append_assoc] using
              Executes.next s1 (hret pref true (bs.map some ++ none :: R))
        | true =>
            have s1 : step p (base + 1, pref.map some ++ none :: L, some true,
                bs.map some ++ none :: R) =
                some (base + 2, pref.map some ++ none :: L, some false, bs.map some ++ none :: R) := by
              rw [step, lookup, hr1]; simp [binIncBlock, branchRow, hb2, action, write]
            have s2 : step p (base + 2, pref.map some ++ none :: L, some false,
                bs.map some ++ none :: R) =
                some (base + 1, some false :: (pref.map some ++ none :: L),
                  (bs.map some ++ none :: R).head?.getD none, (bs.map some ++ none :: R).tail) := by
              rw [step, lookup, hr2]; simp [binIncBlock, constRow, hb1, action, right]
            obtain ⟨t, ht, hex⟩ := ih (false :: pref)
            refine ⟨t + 2, by simp at ht ⊢; omega, ?_⟩
            have hstep2 : Executes (step p)
                (base + 1, pref.map some ++ none :: L, some true, bs.map some ++ none :: R)
                (t + 2)
                (exits 0, L, none, (false :: pref).reverse.map some ++ (fixedBinInc bs).map some ++
                  none :: R) :=
              Executes.next s1 (Executes.next s2 hex)
            simpa only [List.map_cons, List.map_nil, List.nil_append, List.cons_append,
              List.head?_cons, Option.getD_some, List.tail_cons, List.reverse_cons,
              List.map_append, List.append_assoc, List.singleton_append, fixedBinInc] using hstep2
  have s0 : step p (base, L, none, encodeFields [bits] ++ R) =
      some (base + 1, none :: L,
        (bits.map some ++ none :: R).head?.getD none, (bits.map some ++ none :: R).tail) := by
    rw [step, lookup, hr0]; simp [binIncBlock, constRow, hb1, action, right, encodeFields]
  obtain ⟨t, ht, hex⟩ := hcarry bits []
  refine ⟨t + 1, by simp at ht; omega, ?_⟩
  simpa only [List.map_nil, List.nil_append, List.reverse_nil, encodeFields,
    List.append_assoc, List.singleton_append] using Executes.next s0 hex

attribute [irreducible] binIncBlock

/-- Converts `[1^n, 1^m, 1^i]` into `[fixedBin m i]` by allocating `0^m`, incrementing it `i` times
via `binIncBlock`, and dropping the three unary registers. -/
def unaryToFixedBinBlock : Block 1 :=
  (pushFieldIrred 3).seq <|
    (mapScanIrred 1 1 (fun _ => [false])).seq <|
      (forResetBlock 2 (SATUniversalSearch.acrossFields1 3 binIncBlock)).seq <|
        dropMiddleFields 0 3

/-- `unaryToFixedBinBlock` has strictly positive state count. -/
@[simp] theorem unaryToFixedBinBlock_len_pos : 0 < unaryToFixedBinBlock.len := by
  unfold unaryToFixedBinBlock; exact Nat.add_pos_left (pushFieldIrred_len_pos 3) _

private theorem unaryToFixedBinBlock_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed unaryToFixedBinBlock p base exits) (n m i : Nat) (hm : m ≤ n) (hi_n : i ≤ n)
    (M : Nat) :
    ∃ t M', t ≤ 80000 * (n + 1) ^ 2 ∧
      Executes (step p)
        (base, [], none,
          encodeFields [List.replicate n true, List.replicate m true, List.replicate i true] ++
            blanks M) t
        (exits 0, [], none, encodeFields [fixedBin m i] ++ blanks M') := by
  set uN := List.replicate n true
  set uM := List.replicate m true
  set uI := List.replicate i true
  let S := 4 * n + 20
  have hS12 : 12 ≤ S := by dsimp [S]; omega
  have hS_le : S ≤ 20 * (n + 1) := by dsimp [S]; omega
  have hF_regs : ∀ c : Word, c.length = i → fieldsCost [uN, uM, c] ≤ S := fun c hc => by
    simp only [fc_cons, fc_nil, uN, uM, List.length_replicate, S]; omega
  have hflat : uM.flatMap (fun _ => [false]) = List.replicate m false := by
    dsimp only [uM]; clear * -
    induction m with | zero => rfl | succ m ih => simp [List.replicate_succ, ih]
  have hinc_pos : 0 < (SATUniversalSearch.acrossFields1 3 binIncBlock).len := by
    rw [SATUniversalSearch.acrossFields1_len]
    exact Nat.add_pos_right _ (Nat.add_pos_left binIncBlock_len_pos _)
  unfold unaryToFixedBinBlock at h
  obtain ⟨t1, M1, ht1, e1⟩ := gs_push_exec [uN, uM, uI] rfl (hF_regs uI (by simp [uI])) (sl h) M
  have i2 := h.seq_right
  rw [exits1_app, entry_of_pos (Nat.add_pos_left (mapScanIrred_len_pos 1 1 _) _)] at e1
  obtain ⟨t2, M2, ht2, e2⟩ := gs_scan_exec [uN] [uI] (fun _ => [false]) uM []
    (List.replicate m false) rfl rfl (by decide) hS12
    (by simp only [List.cons_append, List.nil_append, fc_cons, fc_nil, uN, uM, uI,
          List.length_replicate, List.length_nil, S]; omega)
    (by rw [List.nil_append]; exact hflat) (sl i2) M1
  have i3 := i2.seq_right
  rw [exits1_app, entry_of_pos (Nat.add_pos_left (forResetBlock_len_pos 2 _) _)] at e2
  let P (regs : List Word) (out : Word) : Prop :=
    ∃ (ctr : Word) (k : Nat), k ≤ i ∧ regs = [uN, uM, ctr] ∧ ctr.length = i ∧
      ctr.countP id = i - k ∧ out = fixedBin m k
  have hP0 : P [uN, uM, uI] (List.replicate m false) := by
    refine ⟨uI, 0, Nat.zero_le i, rfl, by simp [uI], ?_, rfl⟩
    simp only [Nat.sub_zero, uI]; clear * -
    induction i with | zero => rfl | succ i ih => simp [List.replicate_succ, ih]
  obtain ⟨t3, M3, r_mid, r_end, out3, ht3, _, hr_z, hP_end, hr_eq, _, _, e3⟩ :=
    forResetBlock_exec 2 hinc_pos (sl i3) P S m (3 * S + 5)
      (fun regs out M_s _ _ _ hP hF_s _ hpos hiB => by
        obtain ⟨ctr, k, hki, rfl, hcl, hcc, rfl⟩ := hP
        have hklt : k < i := by
          simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hpos; omega
        obtain ⟨ts, R', hts, ⟨rfl⟩, exs⟩ := SATUniversalSearch.acrossFields1_exists [uN, uM, ctr] hiB
          (L := []) (R := encodeFields [fixedBin m k] ++ blanks M_s)
          (P := fun R' => R' = encodeFields [fixedBinInc (fixedBin m k)] ++ blanks M_s)
          (Bnd := 3 * m + 4)
          (fun hiInc => by
            obtain ⟨ti, hti, exi⟩ := binIncBlock_exec hiInc (fixedBin m k)
              (SATUniversalSearch.leftStack [uN, uM, ctr] []) (blanks M_s)
            rw [fixedBin_length] at hti
            exact ⟨ti, _, hti, rfl, by rw [entry_of_pos binIncBlock_len_pos]; exact exi⟩)
        dsimp only [List.length_cons, List.length_nil] at exs
        rw [entry_of_pos hinc_pos, ef_app, ef_app] at exs
        refine ⟨ts, M_s, [uN, uM, ctr], fixedBin m (k + 1), rfl,
          by dsimp only [S] at hF_s ⊢; omega, rfl, hF_s, by rw [fixedBin_length],
          fun ctr' hcl' hcc' => ?_, ?_⟩
        · simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hcl' hcc'
          exact ⟨ctr', k + 1, by omega, rfl, hcl'.trans hcl, by omega, rfl⟩
        · have hsucc : fixedBinInc (fixedBin m k) = fixedBin m (k + 1) := by
            rw [fixedBin, fixedBin, Function.iterate_succ_apply']
          rwa [hsucc] at exs)
      i [uN, uM, uI] (List.replicate m false) M2 (by simp) hP0 (hF_regs uI (by simp [uI]))
      (by simp) (by simp only [List.getElem_cons_succ, List.getElem_cons_zero, uI]; clear * -
                    induction i with | zero => rfl | succ i ih => simp [List.replicate_succ, ih])
  obtain ⟨ctr_e, ke, hke, hrm_eq, hcel, hcec, hout3⟩ := hP_end
  have hke_eq : ke = i := by
    have hz := hr_z (by rw [hrm_eq]; simp)
    simp only [hrm_eq, List.getElem_cons_succ, List.getElem_cons_zero] at hz; omega
  subst ke
  have hr_end_eq : r_end = [uN, uM, uI] := by
    rw [hr_eq, hrm_eq]; simp [List.set, hcel, uI]
  rw [hr_end_eq, hout3, exits1_app, entry_of_pos (dropMiddleFields_len_pos 0 3)] at e3
  obtain ⟨t4, M4, ht4, e4⟩ := gs_drop_exec [] [uN, uM, uI] (fixedBin m i) rfl rfl hS12
    (by simp only [List.nil_append, List.cons_append, fc_cons, fc_nil, uN, uM, uI,
          List.length_replicate, fixedBin_length, S]; omega) i3.seq_right M3
  simp only [List.length_cons, List.length_nil] at ht4
  have hlin : 3 * S + 2 ≤ S ^ 2 := by
    have hss : 12 * S ≤ S * S := Nat.mul_le_mul_right S hS12
    rw [Nat.pow_two]; clear * - hss hS12; omega
  have ht3_sq : t3 ≤ 20 * S ^ 2 := by
    have hm1 := Nat.mul_le_mul (by dsimp [S]; omega : i + 1 ≤ S)
      (by omega : 4 * S + (3 * S + 5) + 24 ≤ 10 * S)
    have h10 : S * (10 * S) = 10 * S ^ 2 := by rw [Nat.pow_two, Nat.mul_left_comm]
    have hss : 12 * S ≤ S * S := Nat.mul_le_mul_right S hS12
    have h5 : 5 * S + 6 ≤ 10 * S ^ 2 := by
      rw [Nat.pow_two]; clear * - hss hS12; omega
    rw [h10] at hm1
    rw [Nat.add_assoc] at ht3
    have hsum := Nat.add_le_add hm1 h5
    exact Nat.le_trans ht3 (by clear * - hsum; omega)
  have hS2 : S ^ 2 ≤ 400 * (n + 1) ^ 2 := by
    have h1 := Nat.pow_le_pow_left hS_le 2; rw [Nat.mul_pow] at h1; exact h1
  refine ⟨t1 + t2 + t3 + t4, M4, ?_,
    execComp (execComp (execComp e1 e2) e3) (by simpa only [List.nil_append, List.cons_append] using e4)⟩
  clear * - ht1 ht2 ht3_sq ht4 hlin hS2; omega

attribute [irreducible] unaryToFixedBinBlock

/-- 4-state DFA popping the head word from `packWords (w :: ws)` to emit `packWords ws`. -/
def popHeadPackedStep : Fin 4 → Bool → Fin 4 × Word
  | ⟨0, _⟩, true => (⟨1, by decide⟩, [])
  | ⟨0, _⟩, false => (⟨3, by decide⟩, [])
  | ⟨1, _⟩, true => (⟨2, by decide⟩, [])
  | ⟨1, _⟩, false => (⟨3, by decide⟩, [])
  | ⟨2, _⟩, _ => (⟨1, by decide⟩, [])
  | ⟨_ + 3, _⟩, b => (⟨3, by decide⟩, [b])

/-- `popHeadPackedStep` maps `packWords (w :: ws)` to `acc ++ packWords ws`. -/
theorem foldl_popHeadPackedStep (w : Word) (ws : List Word) (acc : Word) :
    ((packWords (w :: ws)).foldl (streamFoldStep popHeadPackedStep) (⟨0, by decide⟩, acc)).2 =
      acc ++ packWords ws := by
  have hcopy : ∀ (xs acc : Word),
      (xs.foldl (streamFoldStep popHeadPackedStep) (⟨3, by decide⟩, acc)).2 = acc ++ xs := by
    intro xs; induction xs with
    | nil => intro acc; simp
    | cons b bs ih =>
        intro acc; simp only [List.foldl_cons, streamFoldStep, popHeadPackedStep]
        simpa only [List.append_assoc, List.singleton_append] using ih (acc ++ [b])
  have hskip : ∀ (u rest acc : Word),
      ((encodeWordBits u ++ rest).foldl (streamFoldStep popHeadPackedStep) (⟨1, by decide⟩, acc)).2 =
        acc ++ rest := by
    intro u; induction u with
    | nil =>
        intro rest acc
        simp only [encodeWordBits, List.flatMap_nil, List.nil_append, List.cons_append,
          List.foldl_cons, streamFoldStep, popHeadPackedStep, List.append_nil, hcopy]
    | cons b bs ih =>
        intro rest acc
        simp only [encodeWordBits, List.flatMap_cons, List.cons_append, List.nil_append,
          List.append_assoc, List.foldl_cons, streamFoldStep, popHeadPackedStep, List.append_nil]
        simpa only [encodeWordBits, List.append_assoc, List.singleton_append] using ih rest acc
  rw [packWords_cons]
  simp only [List.cons_append, List.foldl_cons, streamFoldStep, popHeadPackedStep, List.append_nil]
  exact hskip w (packWords ws) acc

/-- 4-state DFA extracting the head word `w` from `packWords (w :: ws)`, or the default
unsatisfiable 3-bit word `[false, false, false]` from `packWords [] = [false]`. -/
def headOrDefaultStep : Fin 4 → Bool → Fin 4 × Word
  | ⟨0, _⟩, true => (⟨1, by decide⟩, [])
  | ⟨0, _⟩, false => (⟨3, by decide⟩, [false, false, false])
  | ⟨1, _⟩, true => (⟨2, by decide⟩, [])
  | ⟨1, _⟩, false => (⟨3, by decide⟩, [])
  | ⟨2, _⟩, b => (⟨1, by decide⟩, [b])
  | ⟨_ + 3, _⟩, _ => (⟨3, by decide⟩, [])

/-- `headOrDefaultStep` maps `packWords ws` to `acc ++ ws.getD 0 [false, false, false]`. -/
theorem foldl_headOrDefaultStep (ws : List Word) (acc : Word) :
    ((packWords ws).foldl (streamFoldStep headOrDefaultStep) (⟨0, by decide⟩, acc)).2 =
      acc ++ ws.getD 0 [false, false, false] := by
  have hdead : ∀ (xs acc : Word),
      (xs.foldl (streamFoldStep headOrDefaultStep) (⟨3, by decide⟩, acc)).2 = acc := by
    intro xs; induction xs with
    | nil => intro acc; rfl
    | cons b bs ih => intro acc; simpa [streamFoldStep, headOrDefaultStep] using ih acc
  have hread : ∀ (u rest acc : Word),
      ((encodeWordBits u ++ rest).foldl (streamFoldStep headOrDefaultStep) (⟨1, by decide⟩, acc)).2 =
        acc ++ u := by
    intro u; induction u with
    | nil =>
        intro rest acc
        simp only [encodeWordBits, List.flatMap_nil, List.nil_append, List.cons_append,
          List.foldl_cons, streamFoldStep, headOrDefaultStep, List.append_nil, hdead]
    | cons b bs ih =>
        intro rest acc
        simp only [encodeWordBits, List.flatMap_cons, List.cons_append, List.nil_append,
          List.append_assoc, List.foldl_cons, streamFoldStep, headOrDefaultStep, List.append_nil]
        simpa only [encodeWordBits, List.append_assoc, List.singleton_append] using
          ih rest (acc ++ [b])
  cases ws with
  | nil => simp [packWords, packWordsBody, streamFoldStep, headOrDefaultStep]
  | cons w ws =>
      rw [packWords_cons]
      simp only [List.cons_append, List.foldl_cons, streamFoldStep, headOrDefaultStep,
        List.append_nil, List.getD_cons_zero]
      exact hread w (packWords ws) acc

/-- Pops the leading encoded word from field `1` of `[ctr, packWords (w :: ws)]`, leaving
`[ctr, packWords ws]`. -/
def popPackedHeadBlock : Block 1 :=
  (pushFieldIrred 2).seq <|
    (streamTransduceAt 1 0 popHeadPackedStep).seq <|
      dropMiddleFields 1 1

/-- `popPackedHeadBlock` has strictly positive state count. -/
@[simp] theorem popPackedHeadBlock_len_pos : 0 < popPackedHeadBlock.len := by
  unfold popPackedHeadBlock; exact Nat.add_pos_left (pushFieldIrred_len_pos 2) _

private theorem popPackedHeadBlock_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed popPackedHeadBlock p base exits) (ctr w : Word) (ws : List Word)
    (S : Nat) (hS12 : 12 ≤ S)
    (hF : fieldsCost [ctr, packWords (w :: ws)] + (packWords ws).length + 6 ≤ S) (M : Nat) :
    ∃ t M', t ≤ 90 * S ^ 2 ∧
      Executes (step p) (base, [], none, encodeFields [ctr, packWords (w :: ws)] ++ blanks M) t
        (exits 0, [], none, encodeFields [ctr, packWords ws] ++ blanks M') := by
  have hlin : 3 * S + 2 ≤ S ^ 2 := by
    have hss : 12 * S ≤ S * S := Nat.mul_le_mul_right S hS12; rw [Nat.pow_two]; omega
  have hmB : ∀ (s : Fin 4) (b : Bool), (popHeadPackedStep s b).2.length ≤ 1 := by
    intro s b; fin_cases s <;> cases b <;> decide
  unfold popPackedHeadBlock at h
  refine step_fs_mono (by clear * - hlin; omega)
    (step_fs_seq (Nat.add_pos_left (streamTransduceAt_len_pos 1 0 _) _) h
      [ctr, packWords (w :: ws)] [ctr, packWords (w :: ws), []] [ctr, packWords ws] M
      (3 * S + 2) (25 * S ^ 2 + 60 * S ^ 2)
      (fun hi => gs_push_exec [ctr, packWords (w :: ws)] rfl (by omega) hi M)
      fun M1 h1 => step_fs_seq (dropMiddleFields_len_pos 1 1) h1
        [ctr, packWords (w :: ws), []] [ctr, packWords (w :: ws), packWords ws] [ctr, packWords ws]
        M1 (25 * S ^ 2) (60 * S ^ 2)
        (fun hi => by
          simpa only [List.cons_append, List.nil_append] using
            gs_stream_exec (by decide) popHeadPackedStep hmB (by decide) [ctr] []
              (packWords (w :: ws)) [] (packWords ws) rfl rfl hS12
              (by simp only [List.cons_append, List.nil_append, fc_cons, fc_nil,
                    List.length_nil] at hF ⊢; omega)
              (by simpa only [List.nil_append] using foldl_popHeadPackedStep w ws []) hi M1)
        fun M2 hi => by
          simpa only [List.cons_append, List.nil_append, List.length_cons, List.length_nil] using
            gs_drop_exec [ctr] [packWords (w :: ws)] (packWords ws) rfl rfl hS12
              (by simp only [List.cons_append, List.nil_append, fc_cons, fc_nil] at hF ⊢; omega)
              hi M2)

attribute [irreducible] popPackedHeadBlock

/-- Loop body for `selectByBinCounterBlock`: breaks (exit `0`) when `packWords ws` is empty or
when binary counter `ctr` is zero; otherwise decrements `ctr`, pops one word from `packWords ws`,
and repeats (exit `1`). -/
def selectLoopBody : Block 2 :=
  (SATUniversalSearch.acrossFields2 1 headIsTrueBlock).seq2
    (Block.nop.retarget (fun _ => (0 : Fin 2)))
    (binDecBlock.seq2
      (Block.nop.retarget (fun _ => (0 : Fin 2)))
      (popPackedHeadBlock.retarget (fun _ => (1 : Fin 2))))

/-- `selectLoopBody` has strictly positive state count. -/
@[simp] theorem selectLoopBody_len_pos : 0 < selectLoopBody.len := by
  unfold selectLoopBody
  simp only [Block.seq2_len, SATUniversalSearch.acrossFields2_len]
  exact Nat.add_pos_left (Nat.add_pos_left (Nat.add_pos_right _
    (Nat.add_pos_left (Nat.add_pos_left headIsTrueBlock_len_pos _) _)) _) _

private theorem drop_getD_zero (ws : List Word) (k : Nat) (d : Word) :
    (ws.drop k).getD 0 d = ws.getD k d := by
  induction k generalizing ws with
  | zero => rfl
  | succ k ih =>
      cases ws with
      | nil => rfl
      | cons _ ws => simp [List.drop_succ_cons, List.getD_cons_succ, ih]

private theorem selectLoop_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (Block.loop selectLoopBody) p base exits) (S : Nat) (hS12 : 12 ≤ S) :
    ∀ (ws : List Word) (ctr : Word) (M : Nat),
      fieldsCost [ctr, packWords ws] + (packWords ws).length + 10 ≤ S →
      ∃ ctrEnd : Word, ∃ t M',
        t ≤ (ws.length + 1) * 100 * S ^ 2 ∧
        ctrEnd.length = ctr.length ∧
        Executes (step p) (base, [], none, encodeFields [ctr, packWords ws] ++ blanks M) t
          (exits 0, [], none,
            encodeFields [ctrEnd, packWords (ws.drop (BinaryCounter.value ctr))] ++ blanks M') := by
  have hBody := h.loop selectLoopBody_len_pos
  unfold selectLoopBody at hBody
  obtain ⟨iHead, _, iDecSeq⟩ := hBody.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
  obtain ⟨iDec, _, iPop⟩ := iDecSeq.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
  have hlin : 7 * S + 10 ≤ 10 * S ^ 2 := by
    have hss : 12 * S ≤ S * S := Nat.mul_le_mul_right S hS12; rw [Nat.pow_two]; omega
  have hHeadPos : 0 < (SATUniversalSearch.acrossFields2 1 headIsTrueBlock).len := by
    rw [SATUniversalSearch.acrossFields2_len]
    exact Nat.add_pos_right _ (Nat.add_pos_left (Nat.add_pos_left headIsTrueBlock_len_pos _) _)
  have hDecSeqPos : 0 < (binDecBlock.seq2 (Block.nop.retarget (fun _ => (0 : Fin 2)))
      (popPackedHeadBlock.retarget (fun _ => (1 : Fin 2)))).len :=
    Nat.add_pos_left (Nat.add_pos_left binDecBlock_len_pos _) _
  intro ws; induction ws with
  | nil =>
      intro ctr M hF
      have hhd_nil : ((packWords []).head? == some true) = false := rfl
      obtain ⟨th, _, hth, rfl, eh⟩ := SATUniversalSearch.acrossFields2_exists [ctr] iHead
        (L := []) (R := encodeFields [packWords []] ++ blanks M)
        (P := fun R' => R' = encodeFields [packWords []] ++ blanks M) (Bnd := 2) (ei := 0)
        (fun hi => ⟨2, _, le_rfl, rfl, by
          have hex := headIsTrueBlock_exec hi (packWords [])
            (SATUniversalSearch.leftStack [ctr] []) (blanks M)
          dsimp only at hex; rwa [hhd_nil] at hex⟩)
      dsimp only [List.length_cons, List.length_nil] at eh
      rw [entry_of_pos hHeadPos, ef_app, exits2_zero] at eh
      have hnop : entry (Block.nop.retarget (fun _ => (0 : Fin 2)))
          (base + (SATUniversalSearch.acrossFields2 1 headIsTrueBlock).len)
          (exits2 (exits 0) base) = exits 0 := rfl
      rw [hnop] at eh
      have hfc0 : fieldsCost [ctr] ≤ S := by simp only [fc_cons, fc_nil] at hF ⊢; omega
      exact ⟨ctr, th, M, by
          simp only [List.length_nil, Nat.zero_add, Nat.one_mul]
          clear * - hth hfc0 hlin; omega,
        rfl, by rw [List.drop_nil]; exact eh⟩
  | cons w ws ih =>
      intro ctr M hF
      have hfc0 : fieldsCost [ctr] ≤ S := by simp only [fc_cons, fc_nil] at hF ⊢; omega
      have hcl : ctr.length ≤ S := by simp only [fc_cons, fc_nil] at hF ⊢; omega
      have hhd_cons : ((packWords (w :: ws)).head? == some true) = true := by
        rw [packWords_cons]; rfl
      obtain ⟨th, _, hth, rfl, eh⟩ := SATUniversalSearch.acrossFields2_exists [ctr] iHead
        (L := []) (R := encodeFields [packWords (w :: ws)] ++ blanks M)
        (P := fun R' => R' = encodeFields [packWords (w :: ws)] ++ blanks M) (Bnd := 2) (ei := 1)
        (fun hi => ⟨2, _, le_rfl, rfl, by
          have hex := headIsTrueBlock_exec hi (packWords (w :: ws))
            (SATUniversalSearch.leftStack [ctr] []) (blanks M)
          dsimp only at hex; rwa [hhd_cons] at hex⟩)
      dsimp only [List.length_cons, List.length_nil] at eh
      rw [entry_of_pos hHeadPos, ef_app, exits2_one, entry_of_pos hDecSeqPos] at eh
      simp only [Block.retarget_len, Block.nop_len, Nat.add_zero, List.cons_append,
        List.nil_append] at eh
      by_cases hz : BinaryCounter.value ctr = 0
      · obtain ⟨td, htd, ed⟩ := (binDecBlock_exec iDec ctr []
          (encodeFields [packWords (w :: ws)] ++ blanks M)).1 hz
        rw [exits2_zero] at ed
        have hnop2 : ∀ b, entry (Block.nop.retarget (fun _ => (0 : Fin 2))) b
            (exits2 (exits 0) base) = exits 0 := fun _ => rfl
        rw [hnop2] at ed
        have hed : Executes (step p)
            (base + (SATUniversalSearch.acrossFields2 1 headIsTrueBlock).len, [], none,
              encodeFields [ctr, packWords (w :: ws)] ++ blanks M) td
            (exits 0, [], none, encodeFields [ctr, packWords (w :: ws)] ++ blanks M) := by
          simpa only [Block.retarget_len, Block.nop_len, Nat.add_zero, encodeFields,
            List.append_assoc, List.cons_append, List.nil_append] using ed
        have h100 : th + td ≤ ((w :: ws).length + 1) * 100 * S ^ 2 := by
          have h1 : 100 * S ^ 2 ≤ ((w :: ws).length + 1) * 100 * S ^ 2 := by
            rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (by simp)
          clear * - hth htd hfc0 hcl hlin h1; omega
        exact ⟨ctr, th + td, M, h100, rfl, by rw [hz]; exact execComp eh hed⟩
      · have hpos : 0 < BinaryCounter.value ctr := by omega
        obtain ⟨ctr', td, htd, hcl', hdec, ed⟩ := (binDecBlock_exec iDec ctr []
          (encodeFields [packWords (w :: ws)] ++ blanks M)).2 hpos
        rw [exits2_one, entry_of_pos (by simp [popPackedHeadBlock_len_pos])] at ed
        have hed : Executes (step p)
            (base + (SATUniversalSearch.acrossFields2 1 headIsTrueBlock).len, [], none,
              encodeFields [ctr, packWords (w :: ws)] ++ blanks M) td
            (base + (SATUniversalSearch.acrossFields2 1 headIsTrueBlock).len + binDecBlock.len + 0,
              [], none, encodeFields [ctr', packWords (w :: ws)] ++ blanks M) := by
          simpa only [Block.retarget_len, Block.nop_len, Nat.add_zero, encodeFields,
            List.append_assoc, List.cons_append, List.nil_append] using ed
        have hlen_lt : (packWords ws).length ≤ (packWords (w :: ws)).length := by
          rw [packWords_cons]; simp only [List.length_cons, List.length_append]; omega
        have hF_pop : fieldsCost [ctr', packWords (w :: ws)] + (packWords ws).length + 6 ≤ S := by
          simp only [fc_cons, fc_nil, hcl'] at hF ⊢; clear * - hF hlen_lt; omega
        obtain ⟨tp, Mp, htp, ep⟩ := popPackedHeadBlock_exec iPop.retarget ctr' w ws S hS12 hF_pop M
        simp only [exits2_one, Block.retarget_len, Block.nop_len, Nat.add_zero] at ep hed
        have hF_next : fieldsCost [ctr', packWords ws] + (packWords ws).length + 10 ≤ S := by
          simp only [fc_cons, fc_nil, hcl'] at hF ⊢; clear * - hF hlen_lt; omega
        obtain ⟨ctrEnd, tr, Mr, htr, hcl_end, er⟩ := ih ctr' Mp hF_next
        have hdrop : (w :: ws).drop (BinaryCounter.value ctr) =
            ws.drop (BinaryCounter.value ctr') := by
          rw [← hdec, List.drop_succ_cons]
        rw [← hdrop] at er
        have htot : th + td + tp + tr ≤ ((w :: ws).length + 1) * 100 * S ^ 2 := by
          have heq : ((w :: ws).length + 1) * 100 * S ^ 2 =
              (ws.length + 1) * 100 * S ^ 2 + 100 * S ^ 2 := by
            simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
          rw [heq]; clear * - hth htd htp htr hfc0 hcl hlin; omega
        exact ⟨ctrEnd, th + td + tp + tr, Mr, htot, hcl_end.trans hcl',
          execComp (execComp (execComp eh hed) ep) er⟩

/-- Selects the `(BinaryCounter.value ctr)`-th entry of a packed word list (defaulting to
`[false, false, false]` when out of bounds): maps `[ctr, packWords ws]` to
`[ws.getD (BinaryCounter.value ctr) [false, false, false]]`. -/
def selectByBinCounterBlock : Block 1 :=
  (Block.loop selectLoopBody).seq <|
    (pushFieldIrred 2).seq <|
      (streamTransduceAt 1 0 headOrDefaultStep).seq <|
        dropMiddleFields 0 2

/-- `selectByBinCounterBlock` has strictly positive state count. -/
@[simp] theorem selectByBinCounterBlock_len_pos : 0 < selectByBinCounterBlock.len := by
  unfold selectByBinCounterBlock; exact Nat.add_pos_left selectLoopBody_len_pos _

private theorem selectByBinCounterBlock_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed selectByBinCounterBlock p base exits) (ctr : Word) (ws : List Word)
    (S : Nat) (hS12 : 12 ≤ S)
    (hF : fieldsCost [ctr, packWords ws] + (packWords ws).length + 12 ≤ S) (M : Nat) :
    ∃ t M', t ≤ (ws.length + 2) * 120 * S ^ 2 ∧
      Executes (step p) (base, [], none, encodeFields [ctr, packWords ws] ++ blanks M) t
        (exits 0, [], none,
          encodeFields [ws.getD (BinaryCounter.value ctr) [false, false, false]] ++ blanks M') := by
  unfold selectByBinCounterBlock at h
  obtain ⟨ctrEnd, t1, M1, ht1, hcl_end, e1⟩ := selectLoop_exec (sl h) S hS12 ws ctr M (by omega)
  have i2 := h.seq_right
  rw [exits1_app, entry_of_pos (Nat.add_pos_left (pushFieldIrred_len_pos 2) _)] at e1
  set rem := ws.drop (BinaryCounter.value ctr)
  set outW := ws.getD (BinaryCounter.value ctr) [false, false, false]
  have hrem_le : (packWords rem).length ≤ (packWords ws).length := by
    dsimp only [rem]; clear * -
    induction ws generalizing ctr with
    | nil => simp
    | cons w ws ih =>
        cases hk : BinaryCounter.value ctr with
        | zero => simp
        | succ k =>
            simp only [List.drop_succ_cons]
            have h1 : (packWords (ws.drop k)).length ≤ (packWords ws).length := by
              clear * -; induction ws generalizing k with
              | nil => simp
              | cons u us ihu =>
                  cases k with
                  | zero => simp
                  | succ k =>
                      rw [List.drop_succ_cons, packWords_cons]
                      have := ihu k; simp only [List.length_cons, List.length_append]; omega
            rw [packWords_cons]; simp only [List.length_cons, List.length_append]; omega
  have hout_le : outW.length ≤ (packWords rem).length + 3 := by
    have heq : outW = rem.getD 0 [false, false, false] := (drop_getD_zero ws _ _).symm
    rw [heq]; cases rem with
    | nil => simp [packWords, packWordsBody]
    | cons u us =>
        rw [List.getD_cons_zero, packWords_cons]
        simp only [List.length_cons, List.length_append, encodeWordBits_length]; omega
  have hlin : 3 * S + 2 ≤ S ^ 2 := by
    have hss : 12 * S ≤ S * S := Nat.mul_le_mul_right S hS12; rw [Nat.pow_two]; omega
  have hmB : ∀ (s : Fin 4) (b : Bool), (headOrDefaultStep s b).2.length ≤ 3 := by
    intro s b; fin_cases s <;> cases b <;> decide
  obtain ⟨t2, M2, ht2, e2⟩ := step_fs_mono (by clear * - hlin; omega :
      (3 * S + 2) + (25 * S ^ 2 + 90 * S ^ 2) ≤ 120 * S ^ 2)
    (step_fs_seq (Nat.add_pos_left (streamTransduceAt_len_pos 1 0 _) _) i2
      [ctrEnd, packWords rem] [ctrEnd, packWords rem, []] [outW] M1
      (3 * S + 2) (25 * S ^ 2 + 90 * S ^ 2)
      (fun hi => gs_push_exec [ctrEnd, packWords rem] rfl
        (by simp only [fc_cons, fc_nil, hcl_end] at hF ⊢; clear * - hF hrem_le; omega) hi M1)
      fun M3 h3 => step_fs_seq (dropMiddleFields_len_pos 0 2) h3
        [ctrEnd, packWords rem, []] [ctrEnd, packWords rem, outW] [outW] M3
        (25 * S ^ 2) (90 * S ^ 2)
        (fun hi => by
          simpa only [List.cons_append, List.nil_append] using
            gs_stream_exec (by decide) headOrDefaultStep hmB (by decide) [ctrEnd] []
              (packWords rem) [] outW rfl rfl hS12
              (by simp only [List.cons_append, List.nil_append, fc_cons, fc_nil, List.length_nil,
                    hcl_end] at hF ⊢; clear * - hF hrem_le; omega)
              (by
                have hhd := foldl_headOrDefaultStep rem []
                rw [List.nil_append, drop_getD_zero] at hhd
                exact hhd) hi M3)
        fun M4 hi => by
          simpa only [List.cons_append, List.nil_append, List.length_cons, List.length_nil] using
            gs_drop_exec [] [ctrEnd, packWords rem] outW rfl rfl hS12
              (by simp only [List.nil_append, List.cons_append, fc_cons, fc_nil, hcl_end] at hF ⊢
                  clear * - hF hrem_le hout_le; omega) hi M4)
  have htot : t1 + t2 ≤ (ws.length + 2) * 120 * S ^ 2 := by
    have hm1 : (ws.length + 1) * 100 ≤ (ws.length + 1) * 120 := Nat.mul_le_mul_left _ (by omega)
    have hm2 := Nat.mul_le_mul_right (S ^ 2) hm1
    have heq : (ws.length + 2) * 120 * S ^ 2 = (ws.length + 1) * 120 * S ^ 2 + 120 * S ^ 2 := by
      rw [show ws.length + 2 = (ws.length + 1) + 1 by omega, Nat.add_mul, Nat.one_mul,
        Nat.add_mul]
    rw [heq]; clear * - ht1 ht2 hm2; omega
  exact ⟨t1 + t2, M2, htot, execComp e1 e2⟩

attribute [irreducible] selectByBinCounterBlock

/-- Explicit single-formula GST refuter `Block 1`: on unary input `1^n`, unpairs `n` to `(m, i)`,
encodes `i % 2 ^ m` in an `m`-bit binary register, generates `packWords (clRefuterCandidates w m)`,
and extracts candidate index `i % 2 ^ m` (defaulting to `[false, false, false]`). -/
def singleGSTBlock (w : Nat) : Block 1 :=
  unpairBlock.seq <|
    unaryToFixedBinBlock.seq <|
      (gstListFromWordBlock w).seq <|
        selectByBinCounterBlock

/-- `singleGSTBlock w` has strictly positive state count. -/
@[simp] theorem singleGSTBlock_len_pos (w : Nat) : 0 < (singleGSTBlock w).len := by
  unfold singleGSTBlock; exact Nat.add_pos_left unpairBlock_len_pos _

/-- Explicit polynomial-time single-formula `BinaryMachine.Program` GST refuter for candidate `w`. -/
def singleGSTRefuterProg (w : Nat) : Program :=
  transducerProg (singleGSTBlock w)

/-- The single candidate formula word emitted by `singleGSTRefuterProg w` on unary input `1^n`. -/
def singleGSTWord (w n : Nat) : Word :=
  (clRefuterCandidates w (Nat.unpair n).1).getD ((Nat.unpair n).2 % 2 ^ (Nat.unpair n).1)
    [false, false, false]

/-- Polynomial length constant bounding `(singleGSTWord w n).length`. -/
def singleGSTLenConst (w : Nat) : Nat :=
  clDefectLenConst w + 3

/-- Polynomial length degree bounding `(singleGSTWord w n).length` as a function of `n + 1`. -/
def singleGSTLenDeg (w : Nat) : Nat :=
  clDefectLenDeg w

/-- Polynomial runtime constant bounding `singleGSTRefuterProg w` on unary input `1^n`. -/
def singleGSTConst (w : Nat) : Nat :=
  gstListFromWordConst w + 240 * (clDefectLenConst w + 2) * (gstListScaleConst w) ^ 4 + 90000

/-- Polynomial runtime degree bounding `singleGSTRefuterProg w` as a function of `n + 1`. -/
def singleGSTDeg (w : Nat) : Nat :=
  gstListFromWordDeg w + 5 * clDefectLenDeg w + 3

private theorem list_getD_length_le {ws : List Word} {k B : Nat} {d : Word}
    (h : ∀ y ∈ ws, y.length ≤ B) (hd : d.length ≤ 3) :
    (ws.getD k d).length ≤ B + 3 := by
  rw [List.getD_eq_getElem?_getD]
  cases hget : ws[k]? with
  | none => simp only [Option.getD_none]; omega
  | some y =>
      simp only [Option.getD_some]
      have := h y (List.mem_of_getElem? hget); omega

/-- Polynomial bit-length upper bound for `singleGSTWord w n`. -/
theorem singleGSTWord_length_le (w n : Nat) :
    (singleGSTWord w n).length ≤ singleGSTLenConst w * (n + 1) ^ singleGSTLenDeg w := by
  set m := (Nat.unpair n).1
  have hm_le : m ≤ n := Nat.unpair_left_le n
  have h1n : 1 ≤ (n + 1) ^ clDefectLenDeg w := Nat.one_le_pow _ _ (Nat.succ_pos n)
  have hB : ∀ y ∈ clRefuterCandidates w m,
      y.length ≤ clDefectLenConst w * (n + 1) ^ clDefectLenDeg w := fun y hy =>
    Nat.le_trans (clRefuterCandidates_mem_length_le w m y hy)
      (Nat.le_trans (clDefectFormulaWord_length_le w m)
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : m + 1 ≤ n + 1) _)))
  have hget := list_getD_length_le (k := (Nat.unpair n).2 % 2 ^ m) hB
    (by decide : ([false, false, false] : Word).length ≤ 3)
  change (singleGSTWord w n).length ≤ clDefectLenConst w * (n + 1) ^ clDefectLenDeg w + 3 at hget
  dsimp only [singleGSTLenConst, singleGSTLenDeg]
  rw [Nat.add_mul]; clear * - hget h1n; omega

/-- End-to-end polynomial-time execution specification of `singleGSTRefuterProg w`: on unary input
`List.replicate n true`, halts in at most `singleGSTConst w * (n + 1) ^ singleGSTDeg w` transitions
and writes `singleGSTWord w n` onto the output tape. -/
theorem singleGSTRefuterProg_eval (w n : Nat) :
    evaluateWord (singleGSTRefuterProg w) (List.replicate n true)
      (singleGSTConst w * (n + 1) ^ singleGSTDeg w) = some (singleGSTWord w n) := by
  have hrun : ∀ {p base exits}, Installed (singleGSTBlock w) p base exits →
      ∃ t M', t ≤ (singleGSTConst w - 2) * ((List.replicate n true).length + 1) ^ singleGSTDeg w ∧
        Executes (step p)
          (base, [], none,
            encodeFields [List.replicate n true] ++ blanks ((List.replicate n true).length + 3)) t
          (exits 0, [], none, encodeFields [singleGSTWord w n] ++ blanks M') := by
    intro p base exits h
    simp only [List.length_replicate]
    set m := (Nat.unpair n).1
    set i := (Nat.unpair n).2
    have hm_le : m ≤ n := Nat.unpair_left_le n
    have hi_le : i ≤ n := Nat.unpair_right_le n
    unfold singleGSTBlock at h
    obtain ⟨t1, M1, ht1, e1⟩ := unpairBlock_exec (sl h) n
    have i2 := h.seq_right
    rw [exits1_app, entry_of_pos (Nat.add_pos_left unaryToFixedBinBlock_len_pos _)] at e1
    obtain ⟨t2, M2, ht2, e2⟩ := unaryToFixedBinBlock_exec (sl i2) n m i hm_le hi_le M1
    have i3 := i2.seq_right
    rw [exits1_app, entry_of_pos (Nat.add_pos_left (gstListFromWordBlock_len_pos w) _)] at e2
    obtain ⟨t3, M3, ht3, e3⟩ := gstListFromWordBlock_exec w (sl i3) (fixedBin m i) M2
    rw [fixedBin_length, exits1_app, entry_of_pos selectByBinCounterBlock_len_pos] at e3
    rw [fixedBin_length] at ht3
    let L := (clDefectFormulaWord w m).length
    let S := 4 * L ^ 2 + 5 * L + 60
    have hS12 : 12 ≤ S := by dsimp [S]; omega
    have h1n : 1 ≤ n + 1 := Nat.succ_pos n
    have h1m : 1 ≤ m + 1 := Nat.succ_pos m
    have hNL := clDefectVarCount_add_two_lt_length w m
    have h4m := four_mul_le_clDefectVarCount w m
    have hL_poly : L ≤ clDefectLenConst w * (m + 1) ^ clDefectLenDeg w :=
      clDefectFormulaWord_length_le w m
    have hcl_le : (clRefuterCandidates w m).length ≤ L := clRefuterCandidates_length_le w m
    have hp_le : (packWords (clRefuterCandidates w m)).length ≤ 2 * L ^ 2 + 2 * L + 1 := by
      have hp := packWords_length_le (clRefuterCandidates w m) L (clRefuterCandidates_mem_length_le w m)
      have hm1 := Nat.mul_le_mul_right (2 * L + 2) hcl_le
      have heq : L * (2 * L + 2) = 2 * L ^ 2 + 2 * L := by
        rw [Nat.pow_two, Nat.mul_add, Nat.mul_left_comm L 2 L, Nat.mul_comm L 2]
      clear * - hp hm1 heq; omega
    have hF_sel : fieldsCost [fixedBin m i, packWords (clRefuterCandidates w m)] +
        (packWords (clRefuterCandidates w m)).length + 12 ≤ S := by
      have hm_lt_L : m < L := by dsimp only [L]; clear * - h4m hNL; omega
      simp only [fc_cons, fc_nil, fixedBin_length, S]; clear * - hp_le hm_lt_L; omega
    obtain ⟨t4, M4, ht4, e4⟩ := selectByBinCounterBlock_exec i3.seq_right (fixedBin m i)
      (clRefuterCandidates w m) S hS12 hF_sel M3
    rw [value_fixedBin] at e4
    have hS_poly : S ≤ (gstListScaleConst w) ^ 2 * (n + 1) ^ (2 * clDefectLenDeg w) := by
      have hLn : L ≤ clDefectLenConst w * (n + 1) ^ clDefectLenDeg w :=
        Nat.le_trans hL_poly (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
      have hL2 : L ^ 2 ≤ (clDefectLenConst w) ^ 2 * (n + 1) ^ (2 * clDefectLenDeg w) := by
        have h1 := Nat.pow_le_pow_left hLn 2
        rw [Nat.mul_pow, ← Nat.pow_mul, show clDefectLenDeg w * 2 = 2 * clDefectLenDeg w by omega] at h1
        exact h1
      have hLL : L ≤ L ^ 2 := by
        rw [Nat.pow_two]; exact Nat.le_mul_of_pos_left L (by clear * - hNL; omega)
      have h1_2d : 1 ≤ (n + 1) ^ (2 * clDefectLenDeg w) := Nat.one_le_pow _ _ h1n
      have h9C : 9 * (clDefectLenConst w) ^ 2 + 60 ≤ (gstListScaleConst w) ^ 2 := by
        dsimp only [gstListScaleConst]
        rw [Nat.pow_two, Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add,
          Nat.mul_assoc 40, Nat.mul_left_comm (clDefectLenConst w) 40]; omega
      have hm9 := Nat.mul_le_mul_left 9 hL2; rw [← Nat.mul_assoc] at hm9
      have hsum := Nat.add_le_add hm9 (Nat.mul_le_mul_left 60 h1_2d); rw [← Nat.add_mul] at hsum
      exact Nat.le_trans (by dsimp only [S]; clear * - hLL; omega)
        (Nat.le_trans hsum (Nat.mul_le_mul_right _ h9C))
    have ht1_p : t1 ≤ 650 * (n + 1) ^ singleGSTDeg w := by
      have h3 : (n + 3) ^ 3 ≤ 27 * (n + 1) ^ 3 := by
        have h1 := Nat.pow_le_pow_left (by omega : n + 3 ≤ 3 * (n + 1)) 3
        rw [Nat.mul_pow] at h1; exact h1
      have hpow := Nat.pow_le_pow_right h1n (by dsimp [singleGSTDeg]; omega : 3 ≤ singleGSTDeg w)
      have h1d := Nat.one_le_pow (singleGSTDeg w) (n + 1) h1n
      clear * - ht1 h3 hpow h1d; omega
    have ht2_p : t2 ≤ 80000 * (n + 1) ^ singleGSTDeg w :=
      Nat.le_trans ht2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h1n
        (by dsimp [singleGSTDeg]; omega)))
    have ht3_p : t3 ≤ gstListFromWordConst w * (n + 1) ^ singleGSTDeg w :=
      Nat.le_trans ht3 (Nat.mul_le_mul_left _ (Nat.le_trans
        (Nat.pow_le_pow_left (by omega : m + 1 ≤ n + 1) _)
        (Nat.pow_le_pow_right h1n (by dsimp [singleGSTDeg]; omega))))
    have ht4_p : t4 ≤ 240 * (clDefectLenConst w + 2) * (gstListScaleConst w) ^ 4 *
        (n + 1) ^ singleGSTDeg w := by
      have h1d : 1 ≤ (n + 1) ^ clDefectLenDeg w := Nat.one_le_pow _ _ h1n
      have hcl_n : (clRefuterCandidates w m).length + 2 ≤
          (clDefectLenConst w + 2) * (n + 1) ^ clDefectLenDeg w := by
        have hLn := Nat.le_trans hL_poly (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_left (by omega : m + 1 ≤ n + 1) _))
        rw [Nat.add_mul]; clear * - hcl_le hLn h1d; omega
      have hS2 : S ^ 2 ≤ (gstListScaleConst w) ^ 4 * (n + 1) ^ (4 * clDefectLenDeg w) := by
        have h1 := Nat.pow_le_pow_left hS_poly 2
        rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, show 2 * 2 = 4 by decide,
          show 2 * clDefectLenDeg w * 2 = 4 * clDefectLenDeg w by omega] at h1
        exact h1
      have hmul := Nat.mul_le_mul (Nat.mul_le_mul_right 120 hcl_n) hS2
      have hre : (clDefectLenConst w + 2) * (n + 1) ^ clDefectLenDeg w * 120 *
          ((gstListScaleConst w) ^ 4 * (n + 1) ^ (4 * clDefectLenDeg w)) =
          120 * (clDefectLenConst w + 2) * (gstListScaleConst w) ^ 4 *
            (n + 1) ^ (5 * clDefectLenDeg w) := by
        set A := clDefectLenConst w + 2
        set B := (gstListScaleConst w) ^ 4
        set P1 := (n + 1) ^ clDefectLenDeg w
        set P4 := (n + 1) ^ (4 * clDefectLenDeg w)
        have hpow5 : (n + 1) ^ (5 * clDefectLenDeg w) = P1 * P4 := by
          dsimp only [P1, P4]
          rw [show 5 * clDefectLenDeg w = clDefectLenDeg w + 4 * clDefectLenDeg w by omega,
            Nat.pow_add]
        rw [hpow5]
        calc
          A * P1 * 120 * (B * P4) = 120 * (A * P1) * (B * P4) := by rw [Nat.mul_comm (A * P1) 120]
          _ = 120 * A * (P1 * (B * P4)) := by rw [← Nat.mul_assoc 120 A P1, Nat.mul_assoc (120 * A)]
          _ = 120 * A * (B * (P1 * P4)) := by rw [Nat.mul_left_comm P1 B P4]
          _ = 120 * A * B * (P1 * P4) := by rw [← Nat.mul_assoc (120 * A) B]
      rw [hre] at hmul
      have hdeg := Nat.pow_le_pow_right h1n (by dsimp [singleGSTDeg]; omega :
        5 * clDefectLenDeg w ≤ singleGSTDeg w)
      have hcoeff := Nat.mul_le_mul_right ((n + 1) ^ singleGSTDeg w)
        (Nat.mul_le_mul_right ((gstListScaleConst w) ^ 4)
          (Nat.mul_le_mul_right (clDefectLenConst w + 2) (by omega : 120 ≤ 240)))
      exact Nat.le_trans ht4 (Nat.le_trans hmul (Nat.le_trans (Nat.mul_le_mul_left _ hdeg) hcoeff))
    refine ⟨t1 + t2 + t3 + t4, M4, ?_, execComp (execComp (execComp e1 e2) e3) e4⟩
    have hsum := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ht1_p ht2_p) ht3_p) ht4_p
    have hcoeff : 650 + 80000 + gstListFromWordConst w +
        240 * (clDefectLenConst w + 2) * (gstListScaleConst w) ^ 4 ≤ singleGSTConst w - 2 := by
      dsimp only [singleGSTConst]; omega
    have hmul_c := Nat.mul_le_mul_right ((n + 1) ^ singleGSTDeg w) hcoeff
    rw [Nat.add_mul (650 + 80000 + gstListFromWordConst w),
      Nat.add_mul (650 + 80000), Nat.add_mul 650 80000] at hmul_c
    clear * - hsum hmul_c; omega
  have h1n : 1 ≤ (n + 1) ^ singleGSTDeg w := Nat.one_le_pow _ _ (Nat.succ_pos n)
  have h2le : 2 ≤ singleGSTConst w := by dsimp [singleGSTConst]; omega
  have hfuel : (singleGSTConst w - 2) * ((List.replicate n true).length + 1) ^ singleGSTDeg w + 2 ≤
      singleGSTConst w * (n + 1) ^ singleGSTDeg w := by
    simp only [List.length_replicate]
    have hadd : (singleGSTConst w - 2) * (n + 1) ^ singleGSTDeg w + 2 * (n + 1) ^ singleGSTDeg w =
        singleGSTConst w * (n + 1) ^ singleGSTDeg w := by
      rw [← Nat.add_mul, Nat.sub_add_cancel h2le]
    omega
  unfold singleGSTRefuterProg
  exact evaluateWord_transducerProg_pad (singleGSTBlock_len_pos w)
    (fun _ => singleGSTWord w n) (fun k => k + 3)
    (fun k => (singleGSTConst w - 2) * (k + 1) ^ singleGSTDeg w)
    (List.replicate n true) hrun hfuel

/-- Choice-free elementary polynomial-vs-exponential domination: for every `(C, d)`, there exists
`M₀` such that `C * (m + 1) ^ d < 2 ^ m` for all `m ≥ M₀`. -/
theorem poly_lt_two_pow (C d : Nat) : ∃ M₀ : Nat, ∀ m ≥ M₀, C * (m + 1) ^ d < 2 ^ m := by
  let s := d + 1
  refine ⟨2 * s * (2 * s + C + 1), fun m hm => ?_⟩
  let q := m / (2 * s)
  have hs_pos : 0 < 2 * s := by dsimp [s]; omega
  have hq_ge : 2 * s + C + 1 ≤ q := (Nat.le_div_iff_mul_le hs_pos).mpr (by rw [Nat.mul_comm]; exact hm)
  have hm_lt : m < 2 * s * (q + 1) := Nat.lt_mul_div_succ m hs_pos
  have hq_2q : q < 2 ^ q := Nat.lt_two_pow_self
  have h2s_le : 2 * s ≤ 2 ^ q := by omega
  have hq1_le : q + 1 ≤ 2 ^ q := by omega
  have hbase : m + 1 ≤ 2 ^ (2 * q) := by
    have h1 := Nat.mul_le_mul h2s_le hq1_le
    rw [← Nat.pow_add, show q + q = 2 * q by omega] at h1
    omega
  have hpow_d : (m + 1) ^ d ≤ 2 ^ (2 * d * q) := by
    have h1 := Nat.pow_le_pow_left hbase d
    rw [← Nat.pow_mul, show 2 * q * d = 2 * d * q by
      rw [Nat.mul_assoc 2 q d, Nat.mul_comm q d, ← Nat.mul_assoc]] at h1
    exact h1
  have hC_lt : C < 2 ^ (2 * q) := by
    have := Nat.lt_two_pow_self (n := 2 * q); omega
  have hmul_lt : C * 2 ^ (2 * d * q) < 2 ^ (2 * q) * 2 ^ (2 * d * q) :=
    Nat.mul_lt_mul_of_pos_right hC_lt (Nat.pow_pos (by decide))
  have h2sq_le : 2 * s * q ≤ m := Nat.mul_div_le m (2 * s)
  have hexp : 2 ^ (2 * q) * 2 ^ (2 * d * q) = 2 ^ (2 * s * q) := by
    rw [← Nat.pow_add]
    congr 1; dsimp [s]; rw [Nat.mul_add, Nat.add_mul, Nat.mul_one]; omega
  calc
    C * (m + 1) ^ d ≤ C * 2 ^ (2 * d * q) := Nat.mul_le_mul_left C hpow_d
    _ < 2 ^ (2 * s * q) := by rw [← hexp]; exact hmul_lt
    _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) h2sq_le

/-- **Infinitely-Often Single-Formula Completeness (`singleGSTRefuterProg_infinitely_often`):**
Whenever candidate `w` has local defects at arbitrarily large input lengths, the fixed
polynomial-time `BinaryMachine` `singleGSTRefuterProg w` infinitely often outputs a single
polynomial-length formula `y` on unary `1^n` that refutes `CodedClockedFamily.run w y`. -/
theorem singleGSTRefuterProg_infinitely_often {w : Nat}
    (hdef_io : ∀ M₀ : Nat, ∃ xs : Word, M₀ ≤ xs.length ∧ hasLocalDefect w xs = true) :
    ∀ N₀ : Nat, ∃ n ≥ N₀, ∃ y : Word,
      evaluateWord (singleGSTRefuterProg w) (List.replicate n true)
        (singleGSTConst w * (n + 1) ^ singleGSTDeg w) = some y ∧
      y.length ≤ singleGSTLenConst w * (n + 1) ^ singleGSTLenDeg w ∧
      CodedClockedFamily.run w y ≠ some (satWord y) := by
  obtain ⟨M₁, hM₁⟩ := poly_lt_two_pow (clDefectLenConst w) (clDefectLenDeg w)
  intro N₀
  obtain ⟨xs, hxs_ge, hdef⟩ := hdef_io (max N₀ M₁)
  set m := xs.length
  obtain ⟨y, hy_mem, _, hne⟩ := clRefuterCandidates_complete ⟨xs, rfl, hdef⟩
  obtain ⟨i, hi_lt, hy_eq⟩ := List.mem_iff_getElem.mp hy_mem
  have hi_2m : i < 2 ^ m :=
    Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hi_lt (clRefuterCandidates_length_le w m))
      (Nat.le_trans (clDefectFormulaWord_length_le w m)
        (Nat.le_of_lt (hM₁ m (le_trans (le_max_right _ _) hxs_ge))))
  let n := Nat.pair m i
  have hm_le_n : m ≤ n := by
    have := Nat.unpair_left_le (Nat.pair m i); rwa [Nat.unpair_pair] at this
  have hword : singleGSTWord w n = y := by
    let cs := clRefuterCandidates w m
    change i < cs.length at hi_lt
    change cs[i] = y at hy_eq
    simp only [singleGSTWord, n, Nat.unpair_pair, Nat.mod_eq_of_lt hi_2m,
      List.getD_eq_getElem?_getD]
    change cs[i]?.getD [false, false, false] = y
    rw [List.getElem?_eq_getElem hi_lt, Option.getD_some, hy_eq]
  refine ⟨n, le_trans (le_max_left _ _) (le_trans hxs_ge hm_le_n), y, ?_, ?_, hne⟩
  · rw [← hword]; exact singleGSTRefuterProg_eval w n
  · rw [← hword]; exact singleGSTWord_length_le w n

/-! ## Section 6: Upgraded Multi-Way `¬ InP satWord` Equivalence

Packages both the clocked candidate-list refuter and the clocked single-formula refuter as
first-class `BinaryMachine` characterizations of `¬ SATCertificate.InP SATCertificate.satWord` and
wires them directly into `GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence`. -/

/-- Witness structure for a polynomial-time clocked `BinaryMachine` single-formula GST refuter
targeting clocked SAT solver candidate `w`: halts on every unary input `1^n` in polynomial time
with a polynomial-length formula and refutes `w` infinitely often. -/
structure ClockedSingleGSTRefuter (w : Nat) where
  refuter : Program
  cR : Nat
  kR : Nat
  cL : Nat
  kL : Nat
  eval_total : ∀ n : Nat, ∃ y : Word,
    evaluateWord refuter (List.replicate n true) (cR * (n + 1) ^ kR) = some y ∧
    y.length ≤ cL * (n + 1) ^ kL
  refutes_infinitely_often : ∀ N₀ : Nat, ∃ n ≥ N₀, ∃ y : Word,
    evaluateWord refuter (List.replicate n true) (cR * (n + 1) ^ kR) = some y ∧
    y.length ≤ cL * (n + 1) ^ kL ∧
    CodedClockedFamily.run w y ≠ some (satWord y)

/-- Proposition asserting that candidate `w` admits a polynomial-time clocked `BinaryMachine`
single-formula GST refuter that refutes `w` infinitely often. -/
def HasClockedSingleGSTRefuter (w : Nat) : Prop :=
  ∃ (refuter : Program) (cR kR cL kL : Nat),
    (∀ n : Nat, ∃ y : Word,
      evaluateWord refuter (List.replicate n true) (cR * (n + 1) ^ kR) = some y ∧
      y.length ≤ cL * (n + 1) ^ kL) ∧
    (∀ N₀ : Nat, ∃ n ≥ N₀, ∃ y : Word,
      evaluateWord refuter (List.replicate n true) (cR * (n + 1) ^ kR) = some y ∧
      y.length ≤ cL * (n + 1) ^ kL ∧
      CodedClockedFamily.run w y ≠ some (satWord y))

/-- Proposition asserting that candidate `w` admits a polynomial-time clocked `BinaryMachine`
candidate-list GST refuter outputting packed polynomial-length candidate lists containing a
counterexample at arbitrarily large defect lengths. -/
def HasClockedListGSTRefuter (w : Nat) : Prop :=
  ∃ (refuter : Program) (cR kR cL kL : Nat),
    (∀ m : Nat, ∃ ws : List Word,
      evaluateWord refuter (List.replicate m true) (cR * (m + 1) ^ kR) = some (packWords ws) ∧
      ∀ y ∈ ws, y.length ≤ cL * (m + 1) ^ kL) ∧
    (∀ M₀ : Nat, ∃ m ≥ M₀, ∃ ws : List Word,
      evaluateWord refuter (List.replicate m true) (cR * (m + 1) ^ kR) = some (packWords ws) ∧
      ∃ y ∈ ws, CodedClockedFamily.run w y ≠ some (satWord y))

/-- Soundness of clocked single-formula GST refuters: if every clocked candidate `w` admits a
clocked single-formula GST refuter, then `SATCertificate.satWord ∉ InP`. -/
theorem clocked_single_gst_refuter_implies_not_inP
    (hall : ∀ w : Nat, HasClockedSingleGSTRefuter w) :
    ¬SATCertificate.InP SATCertificate.satWord := by
  intro hP
  obtain ⟨w, hw⟩ := (inP_iff_exists_correctWithinClock SATCertificate.satWord).mp hP
  obtain ⟨_, _, _, _, _, _, hio⟩ := hall w
  obtain ⟨_, _, y, _, _, hne⟩ := hio 0
  exact hne (hw y)

/-- Soundness of clocked candidate-list GST refuters: if every clocked candidate `w` admits a
clocked candidate-list GST refuter, then `SATCertificate.satWord ∉ InP`. -/
theorem clocked_list_gst_refuter_implies_not_inP
    (hall : ∀ w : Nat, HasClockedListGSTRefuter w) :
    ¬SATCertificate.InP SATCertificate.satWord := by
  intro hP
  obtain ⟨w, hw⟩ := (inP_iff_exists_correctWithinClock SATCertificate.satWord).mp hP
  obtain ⟨_, _, _, _, _, _, hio⟩ := hall w
  obtain ⟨_, _, _, _, y, _, hne⟩ := hio 0
  exact hne (hw y)

/-- Explicit construction of a `ClockedSingleGSTRefuter w` from unbounded local defects of `w`. -/
def mkClockedSingleGSTRefuter {w : Nat}
    (hdef_io : ∀ M₀ : Nat, ∃ xs : Word, M₀ ≤ xs.length ∧ hasLocalDefect w xs = true) :
    ClockedSingleGSTRefuter w where
  refuter := singleGSTRefuterProg w
  cR := singleGSTConst w
  kR := singleGSTDeg w
  cL := singleGSTLenConst w
  kL := singleGSTLenDeg w
  eval_total := fun n => ⟨singleGSTWord w n, singleGSTRefuterProg_eval w n,
    singleGSTWord_length_le w n⟩
  refutes_infinitely_often := singleGSTRefuterProg_infinitely_often hdef_io

/-- **Exact Clocked Single-Formula GST Refuter Equivalence
(`not_inP_satWord_iff_clocked_single_gst_refuter`):**
`SATCertificate.satWord ∉ InP` iff every clocked candidate solver `w` admits an explicit
polynomial-time clocked `BinaryMachine` refuter that infinitely often outputs a single
polynomial-length counterexample formula on unary `1^n`. -/
theorem not_inP_satWord_iff_clocked_single_gst_refuter :
    ¬SATCertificate.InP SATCertificate.satWord ↔
      ∀ w : Nat, HasClockedSingleGSTRefuter w := by
  constructor
  · intro hnot w
    have h7 := GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence
    have hdef_io : ∀ M₀ : Nat, ∃ xs : Word, M₀ ≤ xs.length ∧ hasLocalDefect w xs = true := by
      have h1 := h7.1.mp hnot
      have h2 := h7.2.1.mp h1
      have h3 := h7.2.2.1.mp h2
      have h4 := h7.2.2.2.1.mp h3
      have h5 := h7.2.2.2.2.1.mp h4
      exact (h7.2.2.2.2.2.mp h5) w
    let r := mkClockedSingleGSTRefuter hdef_io
    exact ⟨r.refuter, r.cR, r.kR, r.cL, r.kL, r.eval_total, r.refutes_infinitely_often⟩
  · exact clocked_single_gst_refuter_implies_not_inP

/-- **Exact Clocked Candidate-List GST Refuter Equivalence
(`not_inP_satWord_iff_clocked_list_gst_refuter`):**
`SATCertificate.satWord ∉ InP` iff every clocked candidate solver `w` admits an explicit
polynomial-time clocked `BinaryMachine` candidate-list refuter producing counterexamples at
arbitrarily large defect lengths. -/
theorem not_inP_satWord_iff_clocked_list_gst_refuter :
    ¬SATCertificate.InP SATCertificate.satWord ↔
      ∀ w : Nat, HasClockedListGSTRefuter w := by
  constructor
  · intro hnot w
    have h7 := GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence
    have hdef_io : ∀ M₀ : Nat, ∃ xs : Word, M₀ ≤ xs.length ∧ hasLocalDefect w xs = true :=
      (h7.2.2.2.2.2.mp (h7.2.2.2.2.1.mp (h7.2.2.2.1.mp
        (h7.2.2.1.mp (h7.2.1.mp (h7.1.mp hnot)))))) w
    let r := gst_clocked_candidate_list_refuter w
    refine ⟨r.refuter, r.cR, r.kR, r.cL, r.kL,
      fun m => by
        obtain ⟨ws, hev, hlen, _⟩ := r.eval_sound m
        exact ⟨ws, hev, hlen⟩,
      fun M₀ => by
        obtain ⟨xs, hge, hdef⟩ := hdef_io M₀
        obtain ⟨ws, hev, _, hcomp⟩ := r.eval_sound xs.length
        exact ⟨xs.length, hge, ws, hev, hcomp ⟨xs, rfl, hdef⟩⟩⟩
  · exact clocked_list_gst_refuter_implies_not_inP

/-- **Upgraded Nine-Way `¬ InP satWord` Equivalence (`upgraded_not_inP_satWord_equivalence`):**
Extends `GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence` with both polynomial-time
clocked `BinaryMachine` GST refuter characterizations (candidate-list and single-formula),
keeping `SATCertificate.InP SATCertificate.satWord` completely unresolved. -/
theorem upgraded_not_inP_satWord_equivalence :
    ((¬SATCertificate.InP SATCertificate.satWord) ↔
      ∀ w : Nat, HasClockedListGSTRefuter w) ∧
    ((∀ w : Nat, HasClockedListGSTRefuter w) ↔
      ∀ w : Nat, HasClockedSingleGSTRefuter w) ∧
    ((∀ w : Nat, HasClockedSingleGSTRefuter w) ↔
      ∀ w : Nat, ∃ m : Nat, ∃ y ∈ UniformSATRefuter.gstRefuterCandidates w m,
        CodedClockedFamily.run w y ≠ some (SATCertificate.satWord y)) ∧
    ((∀ w : Nat, ∃ m : Nat, ∃ y ∈ UniformSATRefuter.gstRefuterCandidates w m,
        CodedClockedFamily.run w y ≠ some (SATCertificate.satWord y)) ↔
      ∀ w N₀ : Nat, ∃ xs : Word, N₀ ≤ xs.length ∧
        hasLocalDefect w xs = true) := by
  have h7 := GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence
  refine ⟨not_inP_satWord_iff_clocked_list_gst_refuter,
    not_inP_satWord_iff_clocked_list_gst_refuter.symm.trans
      not_inP_satWord_iff_clocked_single_gst_refuter,
    not_inP_satWord_iff_clocked_single_gst_refuter.symm.trans
      UniformSATRefuter.not_inP_satWord_iff_gst_refuter,
    h7.2.2.2.2.1.trans h7.2.2.2.2.2⟩

end PNP.ClockedGSTRefuter
