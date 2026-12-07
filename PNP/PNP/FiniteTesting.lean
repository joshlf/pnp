import Mathlib.Computability.Halting

/-!
# Undecidability and the failure of computable finite-testing bounds

This module uses Mathlib's actual partial-recursive program codes and its
halting undecidability theorem. Every perturbed function is total, and the
family is uniformly computable when its baseline is computable.

`Code.evaln` is a primitive-recursive approximation, not a machine step clock.
Consequently these theorems do not yet assert that the perturbed functions are
polynomial-time SAT algorithms, or prove the P=NP-conditional complexity claim.
-/

namespace PNP.FiniteTesting

open Nat.Partrec (Code)
open Nat.Partrec.Code

/-- Flip the baseline answer exactly when bounded evaluation observes halting
of the indexed partial-recursive program on input zero. -/
def perturb (baseline : Nat → Bool) (code : Code) (n : Nat) : Bool :=
  if (evaln n code 0).isSome then !baseline n else baseline n

/-- Global agreement predicate asserting `perturb baseline code n = baseline n` for every `n : Nat`. -/
def Agrees (baseline : Nat → Bool) (code : Code) : Prop :=
  ∀ n, perturb baseline code n = baseline n

/-- At input `n`, `perturb baseline code n` agrees with `baseline n` iff `evaln n code 0 = none`. -/
theorem perturb_agrees_iff_none (baseline : Nat → Bool) (code : Code) (n : Nat) :
    perturb baseline code n = baseline n ↔ evaln n code 0 = none := by
  cases h : evaln n code 0 <;> cases hb : baseline n <;> simp [perturb, h, hb]

/-- Monotonicity of non-halting under `evaln`: if `code` does not halt within `n` steps, it does not halt within `m ≤ n` steps. -/
theorem evaln_none_of_le {code : Code} {m n : Nat} (hmn : m ≤ n)
    (hn : evaln n code 0 = none) : evaln m code 0 = none := by
  cases hm : evaln m code 0 with
  | none => rfl
  | some x =>
      have hmem : x ∈ evaln m code 0 := hm
      have hlarger := evaln_mono hmn hmem
      simp [hn] at hlarger

/-- `perturb baseline code` agrees everywhere with `baseline` iff `eval code 0` diverges (`¬(eval code 0).Dom`). -/
theorem agrees_iff_nonhalting (baseline : Nat → Bool) (code : Code) :
    Agrees baseline code ↔ ¬ (eval code 0).Dom := by
  constructor
  · intro h hdom
    obtain ⟨x, hx⟩ := Part.dom_iff_mem.mp hdom
    obtain ⟨n, hn⟩ := evaln_complete.mp hx
    have heq := (perturb_agrees_iff_none baseline code n).mp (h n)
    simp [heq] at hn
  · intro h n
    apply (perturb_agrees_iff_none baseline code n).mpr
    cases heq : evaln n code 0 with
    | none => rfl
    | some x =>
        have hmem : x ∈ evaln n code 0 := heq
        have hx := evaln_sound hmem
        exact False.elim (h (Part.dom_iff_mem.mpr ⟨x, hx⟩))

/-- If `baseline` is computable, then the perturbed family `(code, n) ↦ perturb baseline code n` is computable. -/
theorem perturb_computable (baseline : Nat → Bool) (hb : Computable baseline) :
    Computable (fun p : Code × Nat => perturb baseline p.1 p.2) := by
  have he : Computable (fun p : Code × Nat => evaln p.2 p.1 0) :=
    primrec_evaln.to_comp.comp
      ((Computable.snd.pair Computable.fst).pair (Computable.const 0))
  have hh := Primrec.option_isSome.to_comp.comp he
  have hb' : Computable (fun p : Code × Nat => baseline p.2) := hb.comp Computable.snd
  exact (Computable.cond hh (Primrec.not.to_comp.comp hb') hb').of_eq
    (by intro p; simp [perturb, Bool.cond_eq_ite])

/-- Correctness relative to even a fixed baseline is undecidable on this
explicit family of total functions. The reduction is halting at input zero. -/
theorem agreement_not_computable (baseline : Nat → Bool) :
    ¬ ComputablePred (Agrees baseline) := by
  intro h
  have hnonhalt := h.of_eq (fun code => agrees_iff_nonhalting baseline code)
  exact ComputablePred.halting_problem 0
    (hnonhalt.not.of_eq (fun _ => Classical.not_not))

/-- Agreement of `perturb baseline code` with `baseline` on all `n ≤ bound` is equivalent to `evaln bound code 0 = none`. -/
theorem finite_agreement_iff (baseline : Nat → Bool) (code : Code) (bound : Nat) :
    (∀ n ≤ bound, perturb baseline code n = baseline n) ↔
      evaln bound code 0 = none := by
  constructor
  · exact fun h => (perturb_agrees_iff_none baseline code bound).mp (h bound (by omega))
  · intro h n hn
    exact (perturb_agrees_iff_none baseline code n).mpr (evaln_none_of_le hn h)

/-- There is no computable, code-dependent finite testing bound that turns
agreement on that finite prefix into agreement everywhere for this family.
This is unconditional and does not rely on a compiler interface assumption. -/
theorem no_computable_finite_testing_bound (baseline : Nat → Bool) :
    ¬ ∃ bound : Code → Nat, Computable bound ∧
      ∀ code, (∀ n ≤ bound code, perturb baseline code n = baseline n) →
        Agrees baseline code := by
  rintro ⟨bound, hbound, hcomplete⟩
  have he : Computable (fun code => evaln (bound code) code 0) :=
    primrec_evaln.to_comp.comp
      ((hbound.pair Computable.id).pair (Computable.const 0))
  have hh : ComputablePred (fun code => (evaln (bound code) code 0).isSome = true) :=
    Computable.computablePred (by simpa using Primrec.option_isSome.to_comp.comp he)
  apply ComputablePred.halting_problem 0
  apply hh.of_eq
  intro code
  constructor
  · intro h
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp h
    exact Part.dom_iff_mem.mpr ⟨x, evaln_sound hx⟩
  · intro hdom
    cases heq : evaln (bound code) code 0 with
    | some x => simp
    | none =>
        have hagrees := hcomplete code ((finite_agreement_iff baseline code _).mpr heq)
        exact False.elim ((agrees_iff_nonhalting baseline code).mp hagrees hdom)

/-- The actual s-m-n compiler is obtained from the uniformly computable
implementation and Mathlib's code completeness theorem. Its output program is
total on every natural input and returns the encoded perturbed Boolean answer.
No correctness-preserving compiler is postulated as a hypothesis. -/
theorem perturb_program_compiler (baseline : Nat → Bool) (hb : Computable baseline) :
    ∃ compile : Code → Code, Computable compile ∧ ∀ code n,
      eval (compile code) n = Part.some (Encodable.encode (perturb baseline code n)) := by
  obtain ⟨template, ht⟩ := exists_code.mp (perturb_computable baseline hb)
  refine ⟨fun code => curry template (Encodable.encode code),
    (primrec₂_curry.comp (Primrec.const template) Primrec.encode).to_comp, ?_⟩
  intro code n
  rw [eval_curry, ht]
  simp

/-- Even if the testing guarantee is restricted to total program codes, no
computable code-dependent finite prefix can certify correctness of all such
programs. The preceding theorem constructs every code used in the reduction. -/
theorem no_computable_testing_bound_for_total_codes
    (baseline : Nat → Bool) (hb : Computable baseline) :
    ¬ ∃ bound : Code → Nat, Computable bound ∧
      ∀ program, (∀ n, (eval program n).Dom) →
        (∀ n ≤ bound program, eval program n = Part.some (Encodable.encode (baseline n))) →
        ∀ n, eval program n = Part.some (Encodable.encode (baseline n)) := by
  rintro ⟨bound, hbound, hcomplete⟩
  obtain ⟨compile, hcompile, heval⟩ := perturb_program_compiler baseline hb
  apply no_computable_finite_testing_bound baseline
  refine ⟨fun code => bound (compile code), hbound.comp hcompile, ?_⟩
  intro code hprefix n
  have htotal : ∀ m, (eval (compile code) m).Dom := by
    intro m
    rw [heval]
    trivial
  have hfinite : ∀ m ≤ bound (compile code),
      eval (compile code) m = Part.some (Encodable.encode (baseline m)) := by
    intro m hm
    rw [heval, hprefix m hm]
  have hglobal := hcomplete (compile code) htotal hfinite n
  rw [heval] at hglobal
  exact Encodable.encode_injective (Part.some_injective hglobal)

end PNP.FiniteTesting
