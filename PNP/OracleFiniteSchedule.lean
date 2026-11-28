import PNP.OracleFiniteInterpreter
import PNP.CodedClockedFamily

/-! A concrete fixed-parameter finite oracle schedule. Runtime state consists
only of the insertion list and its protection bound. All interpreter calls
use the original numerical oracle machine, actual encoded test circuit, and
specified polynomial clock. Results are external; baseline collapse and PA
internalization remain separate obligations. -/
namespace PNP.OracleFiniteSchedule
open PNP.OracleCircuit PNP.OracleTapeMachine
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

abbrev State := List Word × Nat
abbrev candidate := CodedClockedFamily.enumerate

def stageLength (p j : Nat) (s : State) : Nat :=
  OracleCircuitFresh.freshLength (candidate j).2.1 (candidate j).2.2 p s.2

def clock (j n : Nat) : Nat :=
  OracleCircuitFresh.fuel (candidate j).2.1 (candidate j).2.2 n

def result (baseline : Word → Bool) (p j : Nat) (s : State) : Option Bool :=
  evalCode (candidate j).1 (finiteOracle baseline s.1)
    (OracleCircuitFresh.input (stageLength p j s)) (clock j (stageLength p j s))

def asked (baseline : Word → Bool) (p j : Nat) (s : State) : List Word :=
  transcriptCode (candidate j).1 (finiteOracle baseline s.1)
    (OracleCircuitFresh.input (stageLength p j s)) (clock j (stageLength p j s))

def selected (baseline : Word → Bool) (p j : Nat) (s : State) : Option Word :=
  if result baseline p j s = some false then
    FreshBlock.choose (stageLength p j s) (clock j (stageLength p j s))
      (asked baseline p j s)
  else none

def step (baseline : Word → Bool) (p j : Nat) (s : State) : State :=
  ((selected baseline p j s).map (fun q => q :: s.1) |>.getD s.1,
    FreshBlock.protection s.2 (stageLength p j s) (asked baseline p j s))

/-- No transcript or proof history is a component of this recursion. -/
def state (baseline : Word → Bool) (p : Nat) : Nat → State
  | 0 => ([],p)
  | j+1 => step baseline p j (state baseline p j)

def family (baseline : Word → Bool) (p : Nat) : Word → Bool :=
  finiteOracle baseline (state baseline p p).1

/-- Agreement includes the endpoint of the protected prefix. -/
def Agree (baseline : Word → Bool) (L : Nat) (S T : List Word) : Prop :=
  ∀ y, y.length ≤ L → finiteOracle baseline S y = finiteOracle baseline T y

/-- Failure on the particular encoded test circuit at length `n`. -/
def Fails (baseline : Word → Bool) (i : Nat) (T : List Word) (n : Nat) : Prop :=
  ¬ ∃ b : Bool,
    evalCode (candidate i).1 (finiteOracle baseline T) (OracleCircuitFresh.input n)
      (clock i n) = some b ∧
    (b = true ↔ Sat (finiteOracle baseline T) (OracleCircuitFresh.input n))

/-- Certification requires a successful Boolean result on every input. -/
def Correct (A : Word → Bool) (i : Nat) : Prop :=
  ∀ xs : Word, ∃ b : Bool,
    evalCode (candidate i).1 A xs (ClockedDiagonal.suppliedClock (candidate i) xs) = some b ∧
      (b = true ↔ Sat A xs)

/-! Joint primitive recursion, including the changing finite insertion list. -/

theorem stageLength_primrec :
    Primrec (fun a : Nat × Nat × State => stageLength a.1 a.2.1 a.2.2) := by
  have hc := CodedClockedFamily.enumerate_primrec.comp
    (show Primrec (fun a : Nat × Nat × State => a.2.1) from by primrec)
  have hL : Primrec (fun a : Nat × Nat × State => a.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have ht : Primrec (fun a : Nat × Nat × State =>
      ((candidate a.2.1).2, (a.1,a.2.2.2))) :=
    (Primrec.snd.comp hc).pair (Primrec.fst.pair hL)
  apply (OracleCircuitFresh.freshLength_primrec.comp ht).of_eq
  intro a
  rfl

theorem clock_primrec : Primrec₂ clock := by
  have hc := CodedClockedFamily.enumerate_primrec.comp
    (show Primrec (fun a : Nat × Nat => a.1) from Primrec.fst)
  exact OracleCircuitFresh.fuel_primrec.comp
    ((Primrec.fst.comp (Primrec.snd.comp hc)).pair
      ((Primrec.snd.comp (Primrec.snd.comp hc)).pair Primrec.snd))

theorem result_primrec (baseline : Word → Bool) (hb : Primrec baseline) :
    Primrec (fun a : Nat × Nat × State => result baseline a.1 a.2.1 a.2.2) := by
  have hc := CodedClockedFamily.enumerate_primrec.comp
    (show Primrec (fun a : Nat × Nat × State => a.2.1) from by primrec)
  have hS : Primrec (fun a : Nat × Nat × State => a.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  exact (evalFinite_primrec baseline hb).comp
    (hS.pair ((Primrec.fst.comp hc).pair
      ((OracleCircuitFresh.input_primrec.comp stageLength_primrec).pair
        (clock_primrec.comp (Primrec.fst.comp Primrec.snd) stageLength_primrec))))

theorem asked_primrec (baseline : Word → Bool) (hb : Primrec baseline) :
    Primrec (fun a : Nat × Nat × State => asked baseline a.1 a.2.1 a.2.2) := by
  have hc := CodedClockedFamily.enumerate_primrec.comp
    (show Primrec (fun a : Nat × Nat × State => a.2.1) from by primrec)
  have hS : Primrec (fun a : Nat × Nat × State => a.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  exact (transcriptFinite_primrec baseline hb).comp
    (hS.pair ((Primrec.fst.comp hc).pair
      ((OracleCircuitFresh.input_primrec.comp stageLength_primrec).pair
        (clock_primrec.comp (Primrec.fst.comp Primrec.snd) stageLength_primrec))))

theorem selected_primrec (baseline : Word → Bool) (hb : Primrec baseline) :
    Primrec (fun a : Nat × Nat × State => selected baseline a.1 a.2.1 a.2.2) :=
  Primrec.ite (Primrec.eq.comp (result_primrec baseline hb) (Primrec.const (some false)))
    (FreshBlock.choose_primrec.comp (stageLength_primrec.pair
      ((clock_primrec.comp (Primrec.fst.comp Primrec.snd) stageLength_primrec).pair (asked_primrec baseline hb))))
    (Primrec.const none)

theorem step_primrec (baseline : Word → Bool) (hb : Primrec baseline) :
    Primrec (fun a : Nat × Nat × State => step baseline a.1 a.2.1 a.2.2) := by
  have hs : Primrec (fun a : Nat × Nat × State => a.2.2.1) := by primrec
  have hm : Primrec (fun a : (Nat × Nat × State) × Word => a.2 :: a.1.2.2.1) := by primrec
  have hL : Primrec (fun a : Nat × Nat × State => a.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  exact (Primrec.option_getD.comp
    (Primrec.option_map (selected_primrec baseline hb) hm.to₂) hs).pair
      (FreshBlock.protection_primrec.comp
        (hL.pair (stageLength_primrec.pair (asked_primrec baseline hb))))

theorem state_primrec (baseline : Word → Bool) (hb : Primrec baseline) :
    Primrec₂ (state baseline) := by
  exact (Primrec.nat_rec ((Primrec.const ([] : List Word)).pair Primrec.id)
    (step_primrec baseline hb).to₂).of_eq (by
      intro a b
      induction b with
      | zero => rfl
      | succ b ih => simp only [state, ih])

theorem family_primrec (baseline : Word → Bool) (hb : Primrec baseline) :
    Primrec₂ (family baseline) :=
  (finiteOracle_primrec baseline hb).comp
    (Primrec.fst.comp ((state_primrec baseline hb).comp Primrec.fst Primrec.fst)) Primrec.snd


/-! Structural facts about a single concrete stage. -/

theorem stageLength_spec (p j : Nat) (s : State) :
    p ≤ stageLength p j s ∧ s.2 < stageLength p j s ∧
      clock j (stageLength p j s) < 2 ^ stageLength p j s :=
  OracleCircuitFresh.freshLength_spec _ _ _ _

theorem selected_sound (baseline : Word → Bool) (p j : Nat) (s : State) (q : Word)
    (h : selected baseline p j s = some q) :
    (∃ z : Word, z.length = stageLength p j s ∧ q = true :: z) ∧
      q.length = stageLength p j s + 1 ∧ q ∉ asked baseline p j s := by
  unfold selected at h
  split at h
  · have hc := FreshBlock.choose_sound _ _ _ q h
    exact ⟨FreshBlock.candidate_in_block _ _ q hc.1, hc.2⟩
  · contradiction

theorem finiteOracle_cons (baseline : Word → Bool) (S : List Word) (x q : Word) :
    finiteOracle baseline (x :: S) q = OracleQueries.insertBit (finiteOracle baseline S) x q := by
  by_cases h : q = x
  · subst q; simp [finiteOracle, OracleQueries.insertBit]
  · simp [finiteOracle, OracleQueries.insertBit, h]

theorem step_oracle_none (baseline : Word → Bool) (p j : Nat) (s : State)
    (h : selected baseline p j s = none) :
    finiteOracle baseline (step baseline p j s).1 = finiteOracle baseline s.1 := by
  simp [step, h]

theorem step_oracle_some (baseline : Word → Bool) (p j : Nat) (s : State) (q : Word)
    (h : selected baseline p j s = some q) :
    finiteOracle baseline (step baseline p j s).1 =
      OracleQueries.insertBit (finiteOracle baseline s.1) q := by
  funext y
  simpa [step, h] using finiteOracle_cons baseline s.1 q y

theorem step_trace_agreement (baseline : Word → Bool) (p j : Nat) (s : State) :
    ∀ q ∈ asked baseline p j s,
      finiteOracle baseline (step baseline p j s).1 q = finiteOracle baseline s.1 q := by
  intro q hq
  cases hs : selected baseline p j s with
  | none => rw [step_oracle_none _ _ _ _ hs]
  | some x =>
      rw [step_oracle_some _ _ _ _ _ hs]
      have hn := (selected_sound baseline p j s x hs).2.2
      have hne : q ≠ x := by intro he; subst q; exact hn hq
      simp [OracleQueries.insertBit, hne]

theorem step_agreement (baseline : Word → Bool) (p j : Nat) (s : State) :
    Agree baseline s.2 s.1 (step baseline p j s).1 := by
  intro q hq
  cases hs : selected baseline p j s with
  | none => rw [step_oracle_none _ _ _ _ hs]
  | some x =>
      rw [step_oracle_some _ _ _ _ _ hs]
      have hx := (selected_sound baseline p j s x hs).2.1
      exact (FreshBlock.longer_insert_preserves _ s.2 x q
        (by have := (stageLength_spec p j s).2.1; omega) hq).symm

theorem step_bound (baseline : Word → Bool) (p j : Nat) (s : State) :
    s.2 ≤ (step baseline p j s).2 :=
  FreshBlock.protection_old _ _ _

/-- Exactly the minimal structural invariant, with no stored history. -/
def Structural (p j : Nat) (s : State) : Prop :=
  s.1.length ≤ j ∧
    (∀ q ∈ s.1, (∃ z, q = true :: z) ∧ p < q.length ∧ q.length ≤ s.2) ∧
      p ≤ s.2

theorem step_structural (baseline : Word → Bool) (p j : Nat) (s : State)
    (h : Structural p j s) : Structural p (j+1) (step baseline p j s) := by
  obtain ⟨hlen, hwords, hbound⟩ := h
  have hmono := step_bound baseline p j s
  have hold : ∀ q ∈ s.1,
      (∃ z, q = true :: z) ∧ p < q.length ∧ q.length ≤ (step baseline p j s).2 := by
    intro q hq
    exact ⟨(hwords q hq).1, (hwords q hq).2.1, (hwords q hq).2.2.trans hmono⟩
  refine ⟨?_, ?_, hbound.trans hmono⟩
  · cases hs : selected baseline p j s with
    | none => simpa [step, hs] using Nat.le_succ_of_le hlen
    | some x => simpa [step, hs] using Nat.succ_le_succ hlen
  · intro q hq
    cases hs : selected baseline p j s with
    | none => exact hold q (by simpa [step, hs] using hq)
    | some x =>
      simp only [step, hs, Option.map_some, Option.getD_some, List.mem_cons] at hq
      rcases hq with rfl | hq
      · obtain ⟨⟨z, hz, he⟩, hlength, _⟩ := selected_sound baseline p j s q hs
        refine ⟨⟨z, he⟩, ?_, ?_⟩
        · have := (stageLength_spec p j s).1; omega
        · rw [he]
          exact FreshBlock.protection_block _ _ _ z hz
      · exact hold q hq

theorem state_structural (baseline : Word → Bool) (p j : Nat) :
    Structural p j (state baseline p j) := by
  induction j with
  | zero => simp [state, Structural]
  | succ j ih => exact step_structural baseline p j _ ih


/-! Every stage defeats its own test under all future finite-table agreement.
The proof protects the old transcript even on a timeout or invalid output. -/

theorem step_robust (baseline : Word → Bool)
    (hbase : ∀ z : Word, baseline (true :: z) = false)
    (p j : Nat) (s : State) (hstruct : Structural p j s)
    (T : List Word) (hag : Agree baseline (step baseline p j s).2 (step baseline p j s).1 T) :
    Fails baseline j T (stageLength p j s) := by
  have hempty := finiteOracle_empty_block baseline s.1 s.2 (stageLength p j s) hbase
    (fun q hq => (hstruct.2.1 q hq).2.2) (stageLength_spec p j s).2.1
  have heval : evalCode (candidate j).1 (finiteOracle baseline T)
      (OracleCircuitFresh.input (stageLength p j s)) (clock j (stageLength p j s)) =
      result baseline p j s := by
    unfold result
    rw [evalCode_corresponds, evalCode_corresponds]
    apply OracleFuel.eval_eq_of_transcript_agreement
    intro q hq
    have hq' : q ∈ asked baseline p j s := by
      simpa [asked, transcriptCode_corresponds] using hq
    exact (hag q (FreshBlock.protection_trace _ _ _ q hq')).symm.trans
      (step_trace_agreement baseline p j s q hq')
  rintro ⟨b, hb, hcorrect⟩
  cases hr : result baseline p j s with
  | none => simp [heval, hr] at hb
  | some answer =>
    rw [heval, hr] at hb
    cases Option.some.inj hb
    cases b with
    | false =>
      obtain ⟨q, hq⟩ := FreshBlock.choose_exists (stageLength p j s)
        (clock j (stageLength p j s)) (asked baseline p j s)
        (stageLength_spec p j s).2.2 (transcriptCode_length_le _ _ _ _)
      have hsel : selected baseline p j s = some q := by simp [selected, hr, hq]
      obtain ⟨⟨z, hz, he⟩, _, _⟩ := selected_sound baseline p j s q hsel
      have htruth : finiteOracle baseline T (true :: z) = true := by
        have hprotect := FreshBlock.protection_block s.2 (stageLength p j s)
          (asked baseline p j s) z hz
        rw [←hag _ hprotect, ←he, step_oracle_some baseline p j s q hsel]
        simp [OracleQueries.insertBit]
      have hsat : Sat (finiteOracle baseline T)
          (OracleCircuitFresh.input (stageLength p j s)) :=
        (testCircuit_sat _ _).mpr ⟨z, hz, htruth⟩
      exact Bool.false_ne_true (hcorrect.mpr hsat)
    | true =>
      have hsel : selected baseline p j s = none := by simp [selected, hr]
      obtain ⟨z, hz, htruth⟩ := (testCircuit_sat _ _).mp (hcorrect.mp rfl)
      have hprotect := FreshBlock.protection_block s.2 (stageLength p j s)
        (asked baseline p j s) z hz
      rw [←hag _ hprotect, step_oracle_none baseline p j s hsel, hempty z hz] at htruth
      exact Bool.false_ne_true htruth

/-- Prior test lengths are recovered from recursion prefixes, never stored in
runtime state. Quantification is over finite insertion tables. -/
def Robust (baseline : Word → Bool) (p j : Nat) : Prop :=
  ∀ i < j, ∀ T : List Word,
    Agree baseline (state baseline p j).2 (state baseline p j).1 T →
      Fails baseline i T (stageLength p i (state baseline p i))

theorem state_robust (baseline : Word → Bool)
    (hbase : ∀ z : Word, baseline (true :: z) = false) (p j : Nat) :
    Robust baseline p j := by
  induction j with
  | zero => intro i hi; omega
  | succ j ih =>
    intro i hi T hag
    by_cases he : i = j
    · subst i
      exact step_robust baseline hbase p j _ (state_structural baseline p j) T hag
    · apply ih i (by omega) T
      intro q hq
      exact (step_agreement baseline p j (state baseline p j) q hq).trans
        (hag q (hq.trans (step_bound baseline p j (state baseline p j))))

/-- The complete external family theorem. It does not assert a collapse
baseline or any internal PA representation of this schedule. -/
theorem family_support_bound (baseline : Word → Bool) (p : Nat) :
    (state baseline p p).1.length ≤ p :=
  (state_structural baseline p p).1

theorem family_prefix (baseline : Word → Bool) (p : Nat) (q : Word)
    (hq : q.length ≤ p) : family baseline p q = baseline q := by
  have hnot : q ∉ (state baseline p p).1 := by
    intro hm
    have := (state_structural baseline p p).2.1 q hm
    omega
  simp [family, finiteOracle, hnot]

theorem family_defeats_test (baseline : Word → Bool)
    (hbase : ∀ z : Word, baseline (true :: z) = false) (p i : Nat) (hi : i < p) :
    Fails baseline i (state baseline p p).1 (stageLength p i (state baseline p i)) :=
  state_robust baseline hbase p p i hi _ (fun _ _ => rfl)

theorem family_defeats_candidate (baseline : Word → Bool)
    (hbase : ∀ z : Word, baseline (true :: z) = false) (p i : Nat) (hi : i < p) :
    ¬ Correct (family baseline p) i := by
  intro hcorrect
  exact family_defeats_test baseline hbase p i hi
    (hcorrect (OracleCircuitFresh.input (stageLength p i (state baseline p i))))

theorem stage_input_guard (p j : Nat) (s : State) :
    p ≤ (OracleCircuitFresh.input (stageLength p j s)).length :=
  OracleCircuitFresh.guarded_input _ _ _ _

/-- Even certification restricted to inputs at or above the family parameter
fails, since the concrete failing test lies above that guard. -/
theorem family_defeats_guarded_candidate (baseline : Word → Bool)
    (hbase : ∀ z : Word, baseline (true :: z) = false) (p i : Nat) (hi : i < p) :
    ¬ ∀ xs : Word, p ≤ xs.length → ∃ b : Bool,
      evalCode (candidate i).1 (family baseline p) xs
        (ClockedDiagonal.suppliedClock (candidate i) xs) = some b ∧
          (b = true ↔ Sat (family baseline p) xs) := by
  intro h
  exact family_defeats_test baseline hbase p i hi
    (h (OracleCircuitFresh.input (stageLength p i (state baseline p i)))
      (stage_input_guard p i (state baseline p i)))

/-- All supplied numerical program/coefficient/exponent triples are covered
with exactly the pre-existing enumeration index and the actual machine clock. -/
theorem family_defeats_program_and_bound (baseline : Word → Bool)
    (hbase : ∀ z : Word, baseline (true :: z) = false) (e c k p : Nat)
    (hi : CodedClockedFamily.index e c k < p) :
    ¬ ∀ xs : Word, ∃ b : Bool,
      evalCode e (family baseline p) xs (c * (xs.length + 1)^k) = some b ∧
        (b = true ↔ Sat (family baseline p) xs) := by
  intro h
  apply family_defeats_candidate baseline hbase p (CodedClockedFamily.index e c k) hi
  intro xs
  simpa [candidate, ClockedDiagonal.suppliedClock] using h xs

theorem uniform_finite_family (baseline : Word → Bool) (hb : Primrec baseline)
    (hbase : ∀ z : Word, baseline (true :: z) = false) :
    Primrec₂ (family baseline) ∧
    (∀ p, (state baseline p p).1.length ≤ p) ∧
    (∀ p q, q.length < p → family baseline p q = baseline q) ∧
    (∀ p i, i < p → ¬ Correct (family baseline p) i) :=
  ⟨family_primrec baseline hb, family_support_bound baseline,
    fun p q hq => family_prefix baseline p q (Nat.le_of_lt hq),
    family_defeats_candidate baseline hbase⟩

end PNP.OracleFiniteSchedule
