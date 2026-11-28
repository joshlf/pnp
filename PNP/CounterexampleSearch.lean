import PNP.FiniteTesting

/-!
Computable counterexample bounds and decidability of global correctness for
uniformly computable Boolean checkers `check : W → Nat → Bool`.

Main results:
- When every candidate `w : W` fails on some test `x`, unbounded search gives a
  total computable least-counterexample function (`has_bound_of_all_fail`).
- In general, existence of a computable counterexample bound is equivalent to
  computability of the global correctness predicate `Correct check`
  (`has_bound_iff_correctness_computable`).
- Any effective reduction from nonhalting to `Correct check` rules out all
  computable counterexample bounds (`no_bound_of_nonhalting_compiler`), yielding
  the equivalence `HasComputableBound check ↔ ∀ w, ¬ Correct check w` whenever
  perturbation compilers exist (`has_bound_iff_all_fail_of_compilers`).

Instantiating this interface for polynomially clocked SAT candidates still
requires a concrete polynomial-clocked enumeration and an effective
halting-perturbation compiler staying inside that enumeration; `HasPerturbationCompilers`
records that obligation explicitly without claiming to construct a polynomial clock.
-/

namespace PNP.CounterexampleSearch

open Nat.Partrec (Code)
open Nat.Partrec.Code

variable {W : Type*} [Primcodable W]

/-- Global correctness of candidate `w`: `check w x` returns `true` on every
test index `x : Nat`. -/
def Correct (check : W → Nat → Bool) (w : W) : Prop := ∀ x, check w x = true

/-- A function `bound : W → Nat` is a counterexample bound for `check` if every
incorrect candidate fails on some test `x ≤ bound w`. -/
def CounterexampleBound (check : W → Nat → Bool) (bound : W → Nat) : Prop :=
  ∀ w, ¬ Correct check w → ∃ x ≤ bound w, check w x = false

/-- Existence of a computable function bounding the first counterexample of
every incorrect candidate. -/
def HasComputableBound (check : W → Nat → Bool) : Prop :=
  ∃ bound : W → Nat, Computable bound ∧ CounterexampleBound check bound

omit [Primcodable W] in
/-- A candidate fails to be globally correct iff it returns `false` on at least
one test index. -/
theorem not_correct_iff (check : W → Nat → Bool) (w : W) :
    ¬ Correct check w ↔ ∃ x, check w x = false := by
  simp [Correct]

/-- Least-counterexample search using `Nat.find`, with termination justified by
the hypothesis `fails` that every candidate has a failing test. -/
def leastFailure (check : W → Nat → Bool)
    (fails : ∀ w, ∃ x, check w x = false) (w : W) : Nat := Nat.find (fails w)

omit [Primcodable W] in
/-- The index returned by `leastFailure` actually witnesses failure of `w`. -/
theorem leastFailure_spec (check : W → Nat → Bool)
    (fails : ∀ w, ∃ x, check w x = false) (w : W) :
    check w (leastFailure check fails w) = false := Nat.find_spec (fails w)

omit [Primcodable W] in
/-- Minimality of `leastFailure`: every test strictly below it passes. -/
theorem leastFailure_min (check : W → Nat → Bool)
    (fails : ∀ w, ∃ x, check w x = false) (w : W) {x : Nat}
    (hx : x < leastFailure check fails w) : check w x = true := by
  have h := Nat.find_min (fails w) hx
  simpa using h

/-- When `check` is computable in both arguments and every candidate fails,
`leastFailure` is total computable via `Computable.find`. -/
theorem leastFailure_computable (check : W → Nat → Bool)
    (hcheck : Computable₂ check) (fails : ∀ w, ∃ x, check w x = false) :
    Computable (leastFailure check fails) := by
  apply Computable.find
  apply Computable.computablePred
  simpa using Primrec.not.to_comp.comp hcheck

/-- If every candidate fails some test, then `leastFailure` provides a total
computable code-dependent counterexample bound. -/
theorem has_bound_of_all_fail (check : W → Nat → Bool) (hcheck : Computable₂ check)
    (fails : ∀ w, ¬ Correct check w) : HasComputableBound check := by
  let witnesses := fun w => (not_correct_iff check w).mp (fails w)
  exact ⟨leastFailure check witnesses, leastFailure_computable check hcheck witnesses,
    fun w _ => ⟨leastFailure check witnesses w, le_rfl, leastFailure_spec check witnesses w⟩⟩

/-- Mathlib's partial-recursive code completeness supplies a concrete `Code`
computing `leastFailure` on `Primcodable`-encoded candidates. -/
theorem leastFailure_program (check : W → Nat → Bool)
    (hcheck : Computable₂ check) (fails : ∀ w, ∃ x, check w x = false) :
    ∃ program : Code, ∀ w,
      eval program (Encodable.encode w) = Part.some (leastFailure check fails w) := by
  obtain ⟨program, hp⟩ := exists_code.mp (leastFailure_computable check hcheck fails)
  refine ⟨program, ?_⟩
  intro w
  simpa using congrFun hp (Encodable.encode w)

/-- Evaluate `check w` on the prefix of tests `0, ..., n - 1` (excluding `n`). -/
def prefixPass (check : W → Nat → Bool) (w : W) : Nat → Bool
  | 0 => true
  | n + 1 => prefixPass check w n && check w n

omit [Primcodable W] in
/-- `prefixPass check w n` is `true` iff every test strictly below `n` passes. -/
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

/-- Bounded prefix checking `prefixPass check` is computable whenever `check`
is computable in both arguments. -/
theorem prefixPass_computable (check : W → Nat → Bool) (hcheck : Computable₂ check) :
    Computable₂ (prefixPass check) := by
  have hr := Computable.nat_rec (α := W × Nat) Computable.snd (Computable.const true)
    ((Primrec.and.to_comp.comp (Computable.snd.comp Computable.snd)
      (hcheck.comp (Computable.fst.comp Computable.fst)
        (Computable.fst.comp Computable.snd))).to₂)
  exact hr.of_eq (by intro p; induction p.2 <;> simp [prefixPass, *])

omit [Primcodable W] in
/-- Given a counterexample bound `bound`, passing tests `0 .. bound w` is
equivalent to global correctness. -/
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

/-- A computable counterexample bound makes global correctness decidable via
finite prefix testing up to `bound w`. -/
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

/-- Conversely, if global correctness is computable, return `0` on correct
candidates and search for the first counterexample on incorrect ones. -/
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

/-- For any computable checker, having a computable counterexample bound is
equivalent to decidability of `Correct check`. -/
theorem has_bound_iff_correctness_computable (check : W → Nat → Bool)
    (hcheck : Computable₂ check) :
    HasComputableBound check ↔ ComputablePred (Correct check) :=
  ⟨correctness_computable_of_bound check hcheck,
    bound_of_correctness_computable check hcheck⟩

/-- Any computable reduction from nonhalting on input `0` to `Correct check`
rules out every computable counterexample bound, since a bound would decide the
halting problem. -/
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

/-- Explicit compiler obligation for an instantiation such as polynomially
clocked SAT candidates: from any correct candidate, uniformly produce candidate
codes whose correctness is equivalent to nonhalting. The computable compiler
and its specification are hypotheses, not a constructed polynomial-time theorem. -/
def HasPerturbationCompilers (check : W → Nat → Bool) : Prop :=
  ∀ good, Correct check good → ∃ compile : Code → W, Computable compile ∧
    ∀ code, Correct check (compile code) ↔ ¬ (eval code 0).Dom

/-- Under `HasPerturbationCompilers`, a computable counterexample bound exists
iff every candidate fails. The reverse direction needs only `hcheck` and is
already proved unconditionally in `has_bound_of_all_fail`. -/
theorem has_bound_iff_all_fail_of_compilers (check : W → Nat → Bool)
    (hcheck : Computable₂ check) (hcompilers : HasPerturbationCompilers check) :
    HasComputableBound check ↔ ∀ w, ¬ Correct check w := by
  constructor
  · intro hb w hw
    obtain ⟨compile, hc, hspec⟩ := hcompilers w hw
    exact no_bound_of_nonhalting_compiler check hcheck compile hc hspec hb
  · exact has_bound_of_all_fail check hcheck

/-- Decidable checker for the concrete total perturbed Boolean functions from
`FiniteTesting`: tests agreement with `baseline` at `n`. Note that `evaln`
inside `perturb` is a recursion-step fuel, not a machine-step clock. -/
def perturbCheck (baseline : Nat → Bool) (code : Code) (n : Nat) : Bool :=
  decide (PNP.FiniteTesting.perturb baseline code n = baseline n)

/-- `perturbCheck baseline` is computable in `(code, n)`, independent of whether
`baseline` itself is computable, because agreement depends only on whether
`evaln n code 0` is `none`. -/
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

/-- `perturbCheck baseline` accepts `code` globally iff `code` fails to halt on
input `0`. -/
theorem perturbCheck_correct_iff (baseline : Nat → Bool) (code : Code) :
    Correct (perturbCheck baseline) code ↔ ¬ (eval code 0).Dom := by
  simpa [Correct, perturbCheck, PNP.FiniteTesting.Agrees] using
    PNP.FiniteTesting.agrees_iff_nonhalting baseline code

/-- Unconditional impossibility of a computable counterexample bound for
`perturbCheck baseline`. This theorem does not identify these programs as
polynomially clocked SAT candidates; their total program compiler is
`FiniteTesting.perturb_program_compiler`. -/
theorem perturbCheck_has_no_computable_bound (baseline : Nat → Bool) :
    ¬ HasComputableBound (perturbCheck baseline) :=
  no_bound_of_nonhalting_compiler (perturbCheck baseline)
    (perturbCheck_computable baseline) id Computable.id
    (perturbCheck_correct_iff baseline)

end PNP.CounterexampleSearch
