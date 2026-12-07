import PNP.BinaryFramedSimulation

/-!
# Exact Opcode-Weighted Framed-Call Simulation (`PNP.BinaryFramedWeighted`)

This module refines the coarse `5 * t` step bound of `BinaryFramedSimulation`
into an exact opcode-weighted step count (`traceWeight p c t`):

- `stepWeight p c` assigns `3` compiled transitions to a source left move
  (`op = 1`), `5` to a source right move (`op = 2`), and `1` to a source write
  (`op ∈ {3, 4, 5}`), bounded uniformly by `5` (`stepWeight_le`, `traceWeight_le`).
- `one_exact` and `simulates_exact` prove that `FramedCallCandidate.compile p fr tr`
  simulates any `t`-step active trace of `p` inside the guarded paired-cell
  embedding (`t ≤ lg`, `t < rg`) in exact step count `traceWeight p c t`,
  preserving the full guard-consumption and width ledger.
-/
namespace PNP.BinaryFramedWeighted
open PNP.BinaryMachine PNP.ClockedSearch PNP.FramedCallCandidate
open PNP.FramedCallLayout PNP.BinaryFramedSimulation
open PNP.BinaryCounter (executes_trans)
set_option maxHeartbeats 3000000

/-- Compiled physical cost of the source instruction at `c`: `3` for left move
(`op = 1`), `5` for right move (`op = 2`), and `1` otherwise. -/
def stepWeight (p : Program) (c : Config) : Nat :=
  match lookup p c.1 c.2.2.1 with
  | some (_,op) => if op=1 then 3 else if op=2 then 5 else 1
  | none => 1

/-- Sum of `stepWeight` along at most `t` steps of `p` from `c`; halts the
summation immediately if `step p c = none`. -/
def traceWeight (p : Program) (c : Config) : Nat → Nat
  | 0 => 0
  | t+1 => match step p c with
    | none => 0
    | some d => stepWeight p c+traceWeight p d t

/-- Zero steps have weight `0`. -/
@[simp] theorem traceWeight_zero (p : Program) (c : Config) : traceWeight p c 0=0 := rfl

/-- Unfolding `traceWeight` on an active step `step p c = some d`. -/
theorem traceWeight_step (p : Program) {c d : Config} (t : Nat) (hs : step p c=some d) :
    traceWeight p c (t+1)=stepWeight p c+traceWeight p d t := by
  simp only [traceWeight,hs]

/-- Evaluates `stepWeight p c` directly from `lookup p c.1 c.2.2.1 = some (next, op)`. -/
theorem weight_lookup (p : Program) (c : Config) (next op : Nat)
    (hl : lookup p c.1 c.2.2.1=some (next,op)) :
    stepWeight p c=if op=1 then 3 else if op=2 then 5 else 1 := by
  simp only [stepWeight,hl]

/-- Every single step weight is at most `5`. -/
theorem stepWeight_le (p : Program) (c : Config) : stepWeight p c≤5 := by
  unfold stepWeight
  cases lookup p c.1 c.2.2.1 with
  | none => decide
  | some ins =>
    rcases ins with ⟨next,op⟩
    dsimp
    split_ifs <;> decide

/-- A `t`-step trace has total compiled weight at most `5 * t`. -/
theorem traceWeight_le (p : Program) (c : Config) (t : Nat) : traceWeight p c t≤5*t := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih =>
    cases hs : step p c with
    | none => simp [traceWeight,hs]
    | some d =>
      rw [traceWeight_step p t hs]
      have hw := stepWeight_le p c
      have ht := ih d
      omega

/-- Exact single-step compiled simulation: simulates one active source step
`step p c = some d` in exact cost `stepWeight p c`, consuming at most one guard
pair when expanding onto a previously unvisited cell and preserving
`width d + lg' + rg' = width c + lg + rg`. -/
theorem one_exact (p : Program) (fr tr : Row) {c d : Config} (lg rg : Nat)
    (old : Symbol) (L R : List Symbol) (hlg : 0<lg) (hrg : 0<rg)
    (hs : step p c=some d) :
    ∃ lg' rg', lg'≤lg ∧ rg'≤rg ∧ lg≤lg'+1 ∧ rg≤rg'+1 ∧
      width d≤width c+1 ∧ width d+lg'+rg'=width c+lg+rg ∧
      Executes (step (compile p fr tr)) (embed c lg rg old L R) (stepWeight p c)
        (embed d lg' rg' old L R) := by
  rcases c with ⟨q,l,a,r⟩
  obtain ⟨next,op,t,hl,hn,ha,rfl⟩ := (PNP.BinaryObservation.step_some_iff p _ d).mp hs
  have hq := PNP.BinarySubroutineComposition.lookup_label_lt hl
  have hop : 1≤op ∧ op≤5 := (PNP.BinaryObservation.action_success_iff op (l,a,r)).mp (by simp [ha])
  rw [weight_lookup p (q,l,a,r) next op hl]
  have ⟨hoplo,hophi⟩ := hop
  interval_cases op
  · simp only [↓reduceIte]
    simp only [action,↓reduceIte,Option.some.injEq] at ha
    subst t
    cases l with
    | nil =>
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hlg)
      refine ⟨j,rg,by omega,le_rfl,by omega,by omega,?_,?_,?_⟩
      · simp [width,left]
      · simp [width,left]; omega
      · simpa only [left,List.tail_nil,List.head?_nil,Option.getD_none] using
          left_new p fr tr q next j rg r L R a old hq hl hn
    | cons b l =>
      refine ⟨lg,rg,le_rfl,le_rfl,by omega,by omega,?_,?_,?_⟩
      · simp [width,left]; omega
      · simp [width,left]; omega
      · exact left_existing p fr tr q next lg rg l r L R a b old hq hl hn
  · simp only [show ¬(2:Nat)=1 by decide,↓reduceIte]
    simp only [action,show ¬(2:Nat)=1 by decide,↓reduceIte,Option.some.injEq] at ha
    subst t
    cases r with
    | nil =>
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hrg)
      refine ⟨lg,j,le_rfl,by omega,by omega,by omega,?_,?_,?_⟩
      · simp [width,right]
      · simp [width,right]; omega
      · simpa only [right,List.tail_nil,List.head?_nil,Option.getD_none] using
          right_new p fr tr q next lg j l L R a old hq hl hn
    | cons b r =>
      refine ⟨lg,rg,le_rfl,le_rfl,by omega,by omega,?_,?_,?_⟩
      · simp [width,right]; omega
      · simp [width,right]; omega
      · exact right_existing p fr tr q next lg rg l r L R a b old hq hl hn
  · simp only [show ¬(3:Nat)=1 by decide,show ¬(3:Nat)=2 by decide,↓reduceIte]
    simp only [action,show ¬(3:Nat)=1 by decide,show ¬(3:Nat)=2 by decide,
      ↓reduceIte,Option.some.injEq] at ha
    subst t
    refine ⟨lg,rg,le_rfl,le_rfl,by omega,by omega,?_,rfl,?_⟩
    · simp [width,write]
    · exact write_cell p fr tr q next lg rg l r L R a none old 3 hq hl hn (by decide) rfl
  · simp only [show ¬(4:Nat)=1 by decide,show ¬(4:Nat)=2 by decide,↓reduceIte]
    simp only [action,show ¬(4:Nat)=1 by decide,show ¬(4:Nat)=2 by decide,
      show ¬(4:Nat)=3 by decide,↓reduceIte,Option.some.injEq] at ha
    subst t
    refine ⟨lg,rg,le_rfl,le_rfl,by omega,by omega,?_,rfl,?_⟩
    · simp [width,write]
    · exact write_cell p fr tr q next lg rg l r L R a (some false) old 4 hq hl hn (by decide) rfl
  · simp only [show ¬(5:Nat)=1 by decide,show ¬(5:Nat)=2 by decide,↓reduceIte]
    simp only [action,show ¬(5:Nat)=1 by decide,show ¬(5:Nat)=2 by decide,
      show ¬(5:Nat)=3 by decide,show ¬(5:Nat)=4 by decide,↓reduceIte,Option.some.injEq] at ha
    subst t
    refine ⟨lg,rg,le_rfl,le_rfl,by omega,by omega,?_,rfl,?_⟩
    · simp [width,write]
    · exact write_cell p fr tr q next lg rg l r L R a (some true) old 5 hq hl hn (by decide) rfl

/-- Multi-step exact opcode-weighted simulation: simulates any `t`-step active
execution `he : Executes (step p) c t d` inside the guarded embedding (`t ≤ lg`,
`t < rg`) in exact step count `traceWeight p c t`. -/
theorem simulates_exact (p : Program) (fr tr : Row) {c d : Config} {t : Nat}
    (he : Executes (step p) c t d) (lg rg : Nat) (old : Symbol) (L R : List Symbol)
    (hlg : t≤lg) (hrg : t<rg) :
    ∃ lg' rg', lg'≤lg ∧ rg'≤rg ∧ lg≤t+lg' ∧ rg≤t+rg' ∧
      width d≤width c+t ∧ width d+lg'+rg'=width c+lg+rg ∧
      Executes (step (compile p fr tr)) (embed c lg rg old L R) (traceWeight p c t)
        (embed d lg' rg' old L R) := by
  induction he generalizing lg rg with
  | refl c =>
    exact ⟨lg,rg,le_rfl,le_rfl,by omega,by omega,by omega,rfl,Executes.refl _⟩
  | @next c mid d t hs ht ih =>
    obtain ⟨lg₁,rg₁,hl₁,hr₁,hgl₁,hgr₁,hw₁,hsize₁,h₁⟩ :=
      one_exact p fr tr lg rg old L R (by omega) (by omega) hs
    obtain ⟨lg₂,rg₂,hl₂,hr₂,hgl₂,hgr₂,hw₂,hsize₂,h₂⟩ :=
      ih lg₁ rg₁ (by omega) (by omega)
    refine ⟨lg₂,rg₂,hl₂.trans hl₁,hr₂.trans hr₁,by omega,by omega,
      by omega,hsize₂.trans hsize₁,?_⟩
    rw [traceWeight_step p t hs]
    exact executes_trans h₁ h₂

end PNP.BinaryFramedWeighted
