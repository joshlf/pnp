import PNP.FiniteTesting

/-!
The semantic computability claim in §8.2. A uniformly computable Boolean
checker admits a total computable least-counterexample function when every
candidate fails. More generally, computable finite counterexample bounds are
equivalent to decidability of global correctness.

The SAT/P-versus-NP instantiation still needs a concrete polynomial-clocked
candidate enumeration and an effective halting-perturbation compiler that
stays in that enumeration. The reduction interface below states that
obligation explicitly; it is not claimed to construct a polynomial clock.
-/

namespace PNP.CounterexampleSearch

open Nat.Partrec (Code)
open Nat.Partrec.Code

variable {W : Type*} [Primcodable W]

def Correct (check : W → Nat → Bool) (w : W) : Prop := ∀ x, check w x = true

def CounterexampleBound (check : W → Nat → Bool) (bound : W → Nat) : Prop :=
  ∀ w, ¬ Correct check w → ∃ x ≤ bound w, check w x = false

def HasComputableBound (check : W → Nat → Bool) : Prop :=
  ∃ bound : W → Nat, Computable bound ∧ CounterexampleBound check bound

omit [Primcodable W] in
theorem not_correct_iff (check : W → Nat → Bool) (w : W) :
    ¬ Correct check w ↔ ∃ x, check w x = false := by
  simp [Correct]

/-- Actual least-witness search with its termination justified by the supplied
fact that every candidate has a counterexample. -/
def leastFailure (check : W → Nat → Bool)
    (fails : ∀ w, ∃ x, check w x = false) (w : W) : Nat := Nat.find (fails w)

omit [Primcodable W] in
theorem leastFailure_spec (check : W → Nat → Bool)
    (fails : ∀ w, ∃ x, check w x = false) (w : W) :
    check w (leastFailure check fails w) = false := Nat.find_spec (fails w)

omit [Primcodable W] in
theorem leastFailure_min (check : W → Nat → Bool)
    (fails : ∀ w, ∃ x, check w x = false) (w : W) {x : Nat}
    (hx : x < leastFailure check fails w) : check w x = true := by
  have h := Nat.find_min (fails w) hx
  simpa using h

theorem leastFailure_computable (check : W → Nat → Bool)
    (hcheck : Computable₂ check) (fails : ∀ w, ∃ x, check w x = false) :
    Computable (leastFailure check fails) := by
  apply Computable.find
  apply Computable.computablePred
  simpa using Primrec.not.to_comp.comp hcheck

/-- The newly visible converse of §8.2: failure of every candidate suffices
for a total computable code-dependent counterexample bound. -/
theorem has_bound_of_all_fail (check : W → Nat → Bool) (hcheck : Computable₂ check)
    (fails : ∀ w, ¬ Correct check w) : HasComputableBound check := by
  let witnesses := fun w => (not_correct_iff check w).mp (fails w)
  exact ⟨leastFailure check witnesses, leastFailure_computable check hcheck witnesses,
    fun w _ => ⟨leastFailure check witnesses w, le_rfl, leastFailure_spec check witnesses w⟩⟩

/-- Mathlib's partial-recursive code completeness supplies a real program for
the least witness, with input candidates encoded by their `Primcodable` code. -/
theorem leastFailure_program (check : W → Nat → Bool)
    (hcheck : Computable₂ check) (fails : ∀ w, ∃ x, check w x = false) :
    ∃ program : Code, ∀ w,
      eval program (Encodable.encode w) = Part.some (leastFailure check fails w) := by
  obtain ⟨program, hp⟩ := exists_code.mp (leastFailure_computable check hcheck fails)
  refine ⟨program, ?_⟩
  intro w
  simpa using congrFun hp (Encodable.encode w)

/-- Check the first `n` tests, excluding `n`. -/
def prefixPass (check : W → Nat → Bool) (w : W) : Nat → Bool
  | 0 => true
  | n + 1 => prefixPass check w n && check w n

omit [Primcodable W] in
theorem prefixPass_iff (check : W → Nat → Bool) (w : W) (n : Nat) :
    prefixPass check w n = true ↔ ∀ x < n, check w x = true := by
  induction n with
  | zero => simp [prefixPass]
  | succ n ih =>
      simp only [prefixPass, Bool.and_eq_true, ih]
      constructor
      · rintro ⟨hp, hn⟩ x hx
        by_cases hxn : x < n
        · exact hp x hxn
        · have he : x = n := by omega
          simpa [he] using hn
      · intro hp
        exact ⟨fun x hx => hp x (by omega), hp n (by omega)⟩

theorem prefixPass_computable (check : W → Nat → Bool) (hcheck : Computable₂ check) :
    Computable₂ (prefixPass check) := by
  have hr := Computable.nat_rec (α := W × Nat) Computable.snd (Computable.const true)
    ((Primrec.and.to_comp.comp (Computable.snd.comp Computable.snd)
      (hcheck.comp (Computable.fst.comp Computable.fst)
        (Computable.fst.comp Computable.snd))).to₂)
  exact hr.of_eq (by intro p; induction p.2 <;> simp [prefixPass, *])

omit [Primcodable W] in
theorem bounded_prefix_iff_correct (check : W → Nat → Bool) (bound : W → Nat)
    (hbound : CounterexampleBound check bound) (w : W) :
    prefixPass check w (bound w + 1) = true ↔ Correct check w := by
  rw [prefixPass_iff]
  constructor
  · intro hp
    by_contra hc
    obtain ⟨x, hx, hf⟩ := hbound w hc
    have ht := hp x (by omega)
    simp [hf] at ht
  · exact fun hc x _ => hc x

/-- Finite testing below a computable bound really decides global correctness. -/
theorem correctness_computable_of_bound (check : W → Nat → Bool)
    (hcheck : Computable₂ check) (hb : HasComputableBound check) :
    ComputablePred (Correct check) := by
  obtain ⟨bound, hbound, hspec⟩ := hb
  have hp : Computable (fun w => prefixPass check w (bound w + 1)) :=
    (prefixPass_computable check hcheck).comp Computable.id (Computable.succ.comp hbound)
  have hc : ComputablePred (fun w => prefixPass check w (bound w + 1) = true) := by
    apply Computable.computablePred
    simpa using hp
  exact hc.of_eq (bounded_prefix_iff_correct check bound hspec)

/-- If correctness itself is computable, return zero on correct candidates
and otherwise search for their first counterexample. -/
theorem bound_of_correctness_computable (check : W → Nat → Bool)
    (hcheck : Computable₂ check) (hc : ComputablePred (Correct check)) :
    HasComputableBound check := by
  classical
  let P : W → Nat → Prop := fun w x => Correct check w ∨ check w x = false
  have hp : ComputablePred (fun p : W × Nat => P p.1 p.2) := by
    apply Computable.computablePred
    simpa [P] using Primrec.or.to_comp.comp (hc.decide.comp Computable.fst)
      (Primrec.not.to_comp.comp hcheck)
  have he : ∀ w, ∃ x, P w x := by
    intro w
    by_cases h : Correct check w
    · exact ⟨0, Or.inl h⟩
    · obtain ⟨x, hx⟩ := (not_correct_iff check w).mp h
      exact ⟨x, Or.inr hx⟩
  refine ⟨fun w => Nat.find (he w), Computable.find hp he, ?_⟩
  intro w hw
  exact ⟨Nat.find (he w), le_rfl, (Nat.find_spec (he w)).resolve_left hw⟩

theorem has_bound_iff_correctness_computable (check : W → Nat → Bool)
    (hcheck : Computable₂ check) :
    HasComputableBound check ↔ ComputablePred (Correct check) :=
  ⟨correctness_computable_of_bound check hcheck,
    bound_of_correctness_computable check hcheck⟩

/-- A supplied effective compiler reducing nonhalting to this candidate
family's correctness rules out every computable counterexample bound. -/
theorem no_bound_of_nonhalting_compiler (check : W → Nat → Bool)
    (hcheck : Computable₂ check) (compile : Code → W) (hc : Computable compile)
    (hspec : ∀ code, Correct check (compile code) ↔ ¬ (eval code 0).Dom) :
    ¬ HasComputableBound check := by
  classical
  intro hb
  have hcorrect := correctness_computable_of_bound check hcheck hb
  have hr : ComputablePred (fun code => Correct check (compile code)) :=
    (hcorrect.decide.comp hc).computablePred
  have hn := hr.of_eq hspec
  exact ComputablePred.halting_problem 0
    (hn.not.of_eq (fun _ => Classical.not_not))

/-- The explicit remaining compiler obligation for a polynomial-clocked SAT
instantiation: from any correct candidate, uniformly produce candidate codes
whose correctness is equivalent to nonhalting. The computable compiler and
its specification are hypotheses, not an implemented polynomial-time theorem. -/
def HasPerturbationCompilers (check : W → Nat → Bool) : Prop :=
  ∀ good, Correct check good → ∃ compile : Code → W, Computable compile ∧
    ∀ code, Correct check (compile code) ↔ ¬ (eval code 0).Dom

/-- The full semantic equivalence holds for any concrete checking family once
its perturbation compiler is supplied. The all-fail direction needs only the
computable checker and is already unconditional in `has_bound_of_all_fail`. -/
theorem has_bound_iff_all_fail_of_compilers (check : W → Nat → Bool)
    (hcheck : Computable₂ check) (hcompilers : HasPerturbationCompilers check) :
    HasComputableBound check ↔ ∀ w, ¬ Correct check w := by
  constructor
  · intro hb w hw
    obtain ⟨compile, hc, hspec⟩ := hcompilers w hw
    exact no_bound_of_nonhalting_compiler check hcheck compile hc hspec hb
  · exact has_bound_of_all_fail check hcheck

/-- A completely implemented decidable checker for the earlier concrete family
of total perturbed Boolean functions. `evaln` is not a machine-step clock. -/
def perturbCheck (baseline : Nat → Bool) (code : Code) (n : Nat) : Bool :=
  decide (PNP.FiniteTesting.perturb baseline code n = baseline n)

theorem perturbCheck_computable (baseline : Nat → Bool) :
    Computable₂ (perturbCheck baseline) := by
  have he : Computable (fun p : Code × Nat => evaln p.2 p.1 0) :=
    primrec_evaln.to_comp.comp
      ((Computable.snd.pair Computable.fst).pair (Computable.const 0))
  have hh := Primrec.not.to_comp.comp (Primrec.option_isSome.to_comp.comp he)
  apply hh.of_eq
  intro p
  cases he : evaln p.2 p.1 0 <;> cases hb : baseline p.2 <;>
    simp [perturbCheck, PNP.FiniteTesting.perturb, he, hb]

theorem perturbCheck_correct_iff (baseline : Nat → Bool) (code : Code) :
    Correct (perturbCheck baseline) code ↔ ¬ (eval code 0).Dom := by
  simpa [Correct, perturbCheck, PNP.FiniteTesting.Agrees] using
    PNP.FiniteTesting.agrees_iff_nonhalting baseline code

/-- No compiler assumption occurs for this concrete total-function family.
The theorem does not identify these programs as polynomially clocked SAT
candidates. Their total program compiler is `FiniteTesting.perturb_program_compiler`. -/
theorem perturbCheck_has_no_computable_bound (baseline : Nat → Bool) :
    ¬ HasComputableBound (perturbCheck baseline) :=
  no_bound_of_nonhalting_compiler (perturbCheck baseline)
    (perturbCheck_computable baseline) id Computable.id
    (perturbCheck_correct_iff baseline)

end PNP.CounterexampleSearch
