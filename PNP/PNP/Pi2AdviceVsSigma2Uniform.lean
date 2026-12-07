import PNP.BoundedTranslation
import PNP.HeytingKleeneSlash
import PNP.HFSWordTable
import PNP.WitnessBoundedSwitch
import PNP.ConstructivePrenex
import PNP.ArithmeticPowerLaws
import PNP.ReifiedPartrec

/-!
# $\Pi_2^0$ Fixed-Bound Advice vs. $\Sigma_2^0$ Class-Level Non-Uniform Advice (`PNP.Pi2AdviceVsSigma2Uniform`)

This module establishes the sharp logical separation between fixed-polynomial
non-uniform advice ($\Pi_2^0$) and class-level degree-quantified polynomial
advice ($\Sigma_2^0$) across `Peano`, `StandardRoot.Heyting`, `OpenHeyting`,
and `OpenInduction.H`:

1. **Pointwise $\Pi_2^0$ extraction and computable witness search**: For any
   `Bounded` binary relation `R`, `Peano ⊢ ∀¹ (∃¹ R)` yields pointwise standard
   witnesses in `Peano`, `Heyting`, `OpenHeyting`, and `OpenInduction.H`,
   pointwise double-negation stability, and a total axiom-free
   (`Lean.collectAxioms = #[]`) `Nat.Partrec.Code` witness finder
   (`pi2WitnessFinderCode`) when `R` is reified as a `PrimrecAST`.
2. **Uniform Friedman–Dragalin $\Pi_2^0$-conservativity**: Implements
   Friedman's 1978 $A$-translation (`friedman`, `friedman_lj`, `friedman_openTheory`),
   proves bounded-formula elimination (`friedman_bounded_elim`), and derives
   Markov's rule (`friedman_pi2_markov_rule`) and full uniform
   $\Pi_2^0$-conservativity (`friedman_pi2_conservativity`) over
   `StandardRoot.Heyting`, `OpenHeyting`, and `OpenInduction.H`.
3. **Fixed-degree vs. class-level advice separation**: Fixed-degree HFS advice
   (`FixedSizeAdvice Check c k`) is $\Pi_2^0$ and therefore enjoys uniform
   `Peano`/`Heyting`/`OpenHeyting` conservativity and double-negation stability
   (`fixedSizeAdvice_conservativity`, `fixedSizeAdvice_q1_q2`). By contrast,
   class-level degree-quantified advice (`ClassLevelPolyAdvice := ∃¹ switchedAdviceCert`,
   with `PrenexBounded switchedAdviceCert`) holds at degree `0` on `Nat` and is
   provable in `Peano`, yet under `[Consistent Peano]` admits no `Peano`-provable
   standard degree `d` and is neither provable nor double-negation stable in
   `Heyting` or `OpenHeyting` (`classLevelPolyAdvice_separation`).
-/

namespace PNP.Pi2AdviceVsSigma2Uniform

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.LJ LJ.Derivation
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PNP.StandardRoot PNP.LJPropositional PNP.TranslationErasure PNP.EqualityTransport
open PNP.BoundedErasure PNP.BoundedTranslation PNP.HeytingKleeneSlash PNP.ReadingTranslation
open PNP.ArithmeticCoding PNP.ArithmeticEvaluator PNP.ArithmeticPowerLaws PNP.HFSWordTable
open PNP.ReifiedPartrec

/-! ## 1. Pointwise $\Pi_2^0$ Extraction & Axiom-Free Witness Finder -/

/-- Every syntactically `Bounded` semisentence lies in `Foundation`'s `𝚺ᴬ₁` hierarchy. -/
theorem bounded_is_sigma1 {n : Nat} {S : ArithmeticSemisentence n} (h0 : Bounded S) :
    ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 S := by
  induction h0 with
  | matrix h => exact Bounding.Hierarchy.of_open h
  | and _ _ i1 i2 => exact i1.and i2 | or _ _ i1 i2 => exact i1.or i2
  | ball _ ih => simp [Semiformula.ballLT, ih] | bex _ ih => simp [Semiformula.bexsLT, ih]

/-- Specialize `#1` of `R : ArithmeticSemisentence 2` to numeral `↑n`. -/
abbrev pi2Fiber (R : ArithmeticSemisentence 2) (n : Nat) : ArithmeticSemisentence 1 :=
  (Rew.subst ![(↑n : ClosedTerm ℒₒᵣ)]).q ▹ R

private lemma subst_pi2Fiber (R : ArithmeticSemisentence 2) (c n : Nat) :
    (pi2Fiber R n)/[(↑c : ClosedTerm ℒₒᵣ)] = R/[(↑c : ClosedTerm ℒₒᵣ), (↑n : ClosedTerm ℒₒᵣ)] := by
  have hcl (ω : Rew ℒₒᵣ Empty 0 Empty 0) (u : ClosedTerm ℒₒᵣ) : ω u = u := by
    rw [show ω = Rew.id by ext x; exact Fin.elim0 x; exact Empty.elim x]; simp
  dsimp [pi2Fiber, Rewriting.subst]; rw [← TransitiveRewriting.comp_app]; apply Rewriting.smul_ext'
  ext j
  · rcases j with ⟨_ | _ | _, hj⟩; rfl; exact hcl ((Rew.subst ![(↑c : ClosedTerm ℒₒᵣ)]).comp Rew.bShift) ↑n; omega
  · exact Empty.elim j

private lemma nat_witness_of_pa {R : ArithmeticSemisentence 2} (hpa : Peano ⊢ ∀¹ (∃¹ R)) (n : Nat) :
    ∃ c : Nat, R.Evalb (M := Nat) ![c, n] := by
  have hnat := Theory.Proof.sound hpa (inferInstance : Nat↓[ℒₒᵣ] ⊧* Peano)
  simp only [models_iff, Semiformula.eval_all, Semiformula.eval_ex] at hnat
  exact let ⟨c, hc⟩ := hnat n; ⟨c, by simpa [Semiformula.Evalb, Matrix.fun_eq_vec_two, Matrix.constant_eq_singleton] using hc⟩

private lemma pa_instance_of_nat_bounded {R : ArithmeticSemisentence 2} (hR : Bounded R)
    {c n : Nat} (ht : R.Evalb (M := Nat) ![c, n]) :
    Peano ⊢ R/[(↑c : ClosedTerm ℒₒᵣ), (↑n : ClosedTerm ℒₒᵣ)] := by
  apply sigma_one_completeness (bounded_is_sigma1 (hR.rew _))
  have hval : (Semiterm.val (M := Nat) ![] Empty.elim ∘
      ⇑(Rew.subst ![(↑c : ClosedTerm ℒₒᵣ), (↑n : ClosedTerm ℒₒᵣ)]) ∘ Semiterm.bvar) = ![c, n] := by
    funext j; rcases j with ⟨_ | _ | _, hj⟩ <;> [simp [Function.comp_def, Matrix.empty_eq]; simp [Function.comp_def, Matrix.empty_eq]; omega]
  simpa [models_iff, Rewriting.subst, Semiformula.eval_rew, hval, Empty.eq_elim, Semiformula.Evalb] using ht

/-- Pointwise constructive $\Pi_2^0$ extraction over `Peano`, `Heyting`, `OpenHeyting`, and `OpenInduction.H`. -/
theorem pi2_pointwise_constructive_extraction
    (R : ArithmeticSemisentence 2) (hR : Bounded R) (hpa : Peano ⊢ ∀¹ (∃¹ R)) (n : Nat) :
    (∃ c : Nat, Peano ⊢ R/[(↑c : ClosedTerm ℒₒᵣ), (↑n : ClosedTerm ℒₒᵣ)]) ∧
    (Heyting ⊢ ∃¹ (intuitionisticReading (pi2Fiber R n))) ∧
    (OpenHeyting ⊢ ∃¹ (intuitionisticReading (pi2Fiber R n))) ∧
    (PNP.OpenInduction.H ⊢ ((∃¹ (intuitionisticReading (pi2Fiber R n)) : Sentenceᵢ ℒₒᵣ) : Propositionᵢ ℒₒᵣ)) := by
  obtain ⟨c, hc⟩ := nat_witness_of_pa hpa n
  have hpa_inst := pa_instance_of_nat_bounded hR hc
  have hhey : Heyting ⊢ ∃¹ (intuitionisticReading (pi2Fiber R n)) :=
    (existential_iff_pa_certificate (pi2Fiber R n) (.matrix (hR.rew _))).mpr ⟨c, (subst_pi2Fiber R c n).symm ▸ hpa_inst⟩
  exact ⟨⟨c, hpa_inst⟩, hhey, (openHeyting_provable_iff _).mpr hhey, (openTheory_provable_iff _).mpr hhey⟩

/-- Pointwise constructive witnessing and double-negation stability hold for every `Peano`-provable $\Pi_2^0$ sentence. -/
theorem pi2_pointwise_q1_q2 (R : ArithmeticSemisentence 2) (hR : Bounded R) (hpa : Peano ⊢ ∀¹ (∃¹ R)) (n : Nat) :
    (Heyting ⊢ ∃¹ (intuitionisticReading (pi2Fiber R n))) ∧
    (Heyting ⊢ (∼∼(∃¹ (intuitionisticReading (pi2Fiber R n))) 🡒 ∃¹ (intuitionisticReading (pi2Fiber R n)))) ∧
    (OpenHeyting ⊢ ∃¹ (intuitionisticReading (pi2Fiber R n))) ∧
    (OpenHeyting ⊢ (∼∼(∃¹ (intuitionisticReading (pi2Fiber R n))) 🡒 ∃¹ (intuitionisticReading (pi2Fiber R n)))) := by
  obtain ⟨_, hhey, hoh, _⟩ := pi2_pointwise_constructive_extraction R hR hpa n
  exact ⟨hhey, Nonempty.map PNP.ObjectLogic.implyOfProof hhey, hoh, Nonempty.map PNP.ObjectLogic.implyOfProof hoh⟩

/-- Executable axiom-free (`Lean.collectAxioms = #[]`) `Nat.Partrec.Code` witness finder compiled from a `PrimrecAST`. -/
def pi2WitnessFinderCode (predAST : PrimrecAST) : Nat.Partrec.Code := rfindBoolCode (compileAST predAST)

/-- Unbounded partial-recursive witness search over `rBool n c`. -/
def pi2WitnessSearch (rBool : Nat → Nat → Bool) (n : Nat) : Part Nat := Nat.rfind fun c => Part.some (rBool n c)

/-- Unbounded witness search `pi2WitnessSearch rBool` is partial recursive whenever `rBool` is primitive recursive. -/
theorem pi2WitnessSearch_partrec {rBool : Nat → Nat → Bool} (hr : Primrec₂ rBool) :
    Partrec (pi2WitnessSearch rBool) := Partrec.rfind hr.to_comp

/-- If `Peano ⊢ ∀¹ (∃¹ R)` for a `Bounded` matrix `R` represented by `rBool`, then `pi2WitnessSearch rBool n` halts on every `n` with a `Peano`- and `Heyting`-provable witness. -/
theorem pi2WitnessSearch_total_of_pa (R : ArithmeticSemisentence 2) (hR : Bounded R)
    (rBool : Nat → Nat → Bool) (hrep : ∀ n c : Nat, rBool n c = true ↔ R.Evalb (M := Nat) ![c, n])
    (hpa : Peano ⊢ ∀¹ (∃¹ R)) (n : Nat) :
    (pi2WitnessSearch rBool n).Dom ∧
    ∀ c : Nat, c ∈ pi2WitnessSearch rBool n →
      rBool n c = true ∧ R.Evalb (M := Nat) ![c, n] ∧
      (Peano ⊢ R/[(↑c : ClosedTerm ℒₒᵣ), (↑n : ClosedTerm ℒₒᵣ)]) ∧
      (Heyting ⊢ intuitionisticReading (R/[(↑c : ClosedTerm ℒₒᵣ), (↑n : ClosedTerm ℒₒᵣ)])) := by
  obtain ⟨c₀, hc₀⟩ := nat_witness_of_pa hpa n
  refine ⟨Nat.rfind_dom.mpr ⟨c₀, by simp [(hrep n c₀).mpr hc₀], fun {_} _ => trivial⟩, fun c hc => ?_⟩
  have htrue : rBool n c = true := by simpa [pi2WitnessSearch] using Nat.rfind_spec hc
  have hev : R.Evalb (M := Nat) ![c, n] := (hrep n c).mp htrue
  have hpa_c := pa_instance_of_nat_bounded hR hev
  exact ⟨htrue, hev, hpa_c, (BoundedTranslation.reading_provable_iff_pa _ (.matrix (hR.rew _))).mpr hpa_c⟩

/-- Existence of a `Nat.Partrec.Code` totally implementing `pi2WitnessSearch rBool` whenever `Peano ⊢ ∀¹ (∃¹ R)` and `rBool` is primitive recursive. -/
theorem pi2WitnessFinder_of_primrec (R : ArithmeticSemisentence 2) (hR : Bounded R)
    (rBool : Nat → Nat → Bool) (hr : Primrec₂ rBool)
    (hrep : ∀ n c : Nat, rBool n c = true ↔ R.Evalb (M := Nat) ![c, n]) (hpa : Peano ⊢ ∀¹ (∃¹ R)) :
    ∃ code : Nat.Partrec.Code, ∀ n : Nat, code.eval n = pi2WitnessSearch rBool n ∧ (code.eval n).Dom := by
  obtain ⟨code, hcode⟩ := Nat.Partrec.Code.exists_code.mp (pi2WitnessSearch_partrec hr)
  refine ⟨code, fun n => let hev : code.eval n = pi2WitnessSearch rBool n := by simpa [Part.map_id'] using congrFun hcode n
    ⟨hev, hev ▸ (pi2WitnessSearch_total_of_pa R hR rBool hrep hpa n).1⟩⟩

/-- Totality of the explicit compiled finder `pi2WitnessFinderCode predAST` whenever `predAST` represents a `Peano`-provably total `Bounded` relation `R`. -/
theorem pi2WitnessFinderCode_total_of_pa (predAST : PrimrecAST) (R : ArithmeticSemisentence 2) (hR : Bounded R)
    (rBool : Nat → Nat → Bool) (hast : ∀ n c : Nat, evalAST predAST (Nat.pair n c) = (rBool n c).toNat)
    (hrep : ∀ n c : Nat, rBool n c = true ↔ R.Evalb (M := Nat) ![c, n]) (hpa : Peano ⊢ ∀¹ (∃¹ R)) (n : Nat) :
    (pi2WitnessFinderCode predAST).eval n = pi2WitnessSearch rBool n ∧ ((pi2WitnessFinderCode predAST).eval n).Dom := by
  have heq : (pi2WitnessFinderCode predAST).eval n = pi2WitnessSearch rBool n :=
    rfindBoolCode_eval_bool (fun a c => by rw [compileAST_sound predAST (Nat.pair a c), hast a c]) n
  exact ⟨heq, heq ▸ (pi2WitnessSearch_total_of_pa R hR rBool hrep hpa n).1⟩

/-! ## 2. Uniform Friedman–Dragalin $\Pi_2^0$-Conservativity -/

/-- Lift a `0`-bound-variable open formula under `n` binders without capturing free variables. -/
def bLift (n : Nat) : Rew ℒₒᵣ Nat 0 Nat n := Rew.bind Fin.elim0 Semiterm.fvar

/-- Lifting a closed-bound proposition across `0` binders (`bLift 0`) is the identity rewrite. -/
@[simp] lemma bLift_zero : bLift 0 = Rew.id := by ext i; exact i.elim0; rfl
private lemma bShift_comp_bLift (n : Nat) : (Rew.bShift : Rew ℒₒᵣ Nat n Nat (n + 1)).comp (bLift n) = bLift (n + 1) := by
  ext i; exact i.elim0; simp [bLift, Rew.comp_app]

/-- Friedman's 1978 $A$-translation on `Semipropositionᵢ ℒₒᵣ`: replaces `⊥` by `A` and
every atomic relation `r(v)` by `r(v) ⋎ A` (lifted past `n` binders via `bLift n`). -/
def friedman (A : Propositionᵢ ℒₒᵣ) : {n : Nat} → Semipropositionᵢ ℒₒᵣ n → Semipropositionᵢ ℒₒᵣ n
  | n, .falsum => bLift n ▹ A
  | n, .rel r ts => .rel r ts ⋎ (bLift n ▹ A)
  | _, .and φ ψ => friedman A φ ⋏ friedman A ψ
  | _, .or φ ψ => friedman A φ ⋎ friedman A ψ
  | _, .imp φ ψ => friedman A φ 🡒 friedman A ψ
  | _, .all φ => ∀¹ (friedman A φ)
  | _, .exs φ => ∃¹ (friedman A φ)

/-- Friedman's $A$-translation on optional `LJ` succedent heads (`none ↦ A`, `some φ ↦ friedman A φ`). -/
def friedmanHead (A : Propositionᵢ ℒₒᵣ) : LJ.Head ℒₒᵣ → Propositionᵢ ℒₒᵣ
  | none => A | some φ => friedman A φ

/-- Unfolding rule for `friedman A ⊥`. -/
@[simp] lemma friedman_falsum (A : Propositionᵢ ℒₒᵣ) : friedman A (⊥ : Propositionᵢ ℒₒᵣ) = A := by simp [friedman]
/-- Unfolding rule for `friedman A (.rel r ts)`. -/
@[simp] lemma friedman_rel {k} (A : Propositionᵢ ℒₒᵣ) (r : (ℒₒᵣ).Rel k) (ts : Fin k → SyntacticTerm ℒₒᵣ) : friedman A (.rel r ts) = .rel r ts ⋎ A := by simp [friedman]
/-- Unfolding rule for `friedman A (φ ⋏ ψ)`. -/
@[simp] lemma friedman_and {n} (A : Propositionᵢ ℒₒᵣ) (φ ψ : Semipropositionᵢ ℒₒᵣ n) : friedman A (φ ⋏ ψ) = friedman A φ ⋏ friedman A ψ := rfl
/-- Unfolding rule for `friedman A (φ ⋎ ψ)`. -/
@[simp] lemma friedman_or {n} (A : Propositionᵢ ℒₒᵣ) (φ ψ : Semipropositionᵢ ℒₒᵣ n) : friedman A (φ ⋎ ψ) = friedman A φ ⋎ friedman A ψ := rfl
/-- Unfolding rule for `friedman A (φ 🡒 ψ)`. -/
@[simp] lemma friedman_imp {n} (A : Propositionᵢ ℒₒᵣ) (φ ψ : Semipropositionᵢ ℒₒᵣ n) : friedman A (φ 🡒 ψ) = friedman A φ 🡒 friedman A ψ := rfl
/-- Unfolding rule for `friedman A (∀¹ φ)`. -/
@[simp] lemma friedman_all {n} (A : Propositionᵢ ℒₒᵣ) (φ : Semipropositionᵢ ℒₒᵣ (n + 1)) : friedman A (∀¹ φ) = ∀¹ (friedman A φ) := rfl
/-- Unfolding rule for `friedman A (∃¹ φ)`. -/
@[simp] lemma friedman_exs {n} (A : Propositionᵢ ℒₒᵣ) (φ : Semipropositionᵢ ℒₒᵣ (n + 1)) : friedman A (∃¹ φ) = ∃¹ (friedman A φ) := rfl
/-- Unfolding rule for `friedman A (∼φ)` as `friedman A φ 🡒 A`. -/
@[simp] lemma friedman_neg₀ (A φ : Propositionᵢ ℒₒᵣ) : friedman A (∼φ) = (friedman A φ 🡒 A) := by simp [Semiformulaᵢ.neg_def]
private lemma friedman_allClosure {n} (A : Propositionᵢ ℒₒᵣ) (φ : Semipropositionᵢ ℒₒᵣ n) : friedman A (∀¹* φ) = ∀¹* (friedman A φ) := by
  induction n with | zero => rfl | succ n ih => simpa only [allClosure_succ, friedman_all] using ih (∀¹ φ)

/-- Master substitution commutation for `friedman`. -/
theorem friedman_rew {n₁ n₂ : Nat} (A : Propositionᵢ ℒₒᵣ) (ω : Rew ℒₒᵣ Nat n₁ Nat n₂)
    (ω₀ : Rew ℒₒᵣ Nat 0 Nat 0) (hω : ∀ x : Nat, ω &x = bLift n₂ (ω₀ &x)) (φ : Semipropositionᵢ ℒₒᵣ n₁) :
    ω ▹ friedman A φ = friedman (ω₀ ▹ A) (ω ▹ φ) := by
  have hcomp : ∀ {m₁ m₂} (ρ : Rew ℒₒᵣ Nat m₁ Nat m₂), (∀ x, ρ &x = bLift m₂ (ω₀ &x)) → ρ.comp (bLift m₁) = (bLift m₂).comp ω₀ :=
    fun ρ hρ => by ext i; exact i.elim0; simp [bLift, Rew.comp_app, hρ]
  have hq : ∀ {m₁ m₂} (ρ : Rew ℒₒᵣ Nat m₁ Nat m₂), (∀ x, ρ &x = bLift m₂ (ω₀ &x)) → ∀ x, ρ.q &x = bLift (m₂ + 1) (ω₀ &x) :=
    fun ρ hρ x => by rw [Rew.q_fvar, hρ x, ← bShift_comp_bLift]; rfl
  induction φ using Semiformulaᵢ.rec' generalizing n₂ with
  | hFalsum => change ω ▹ (bLift _ ▹ A) = bLift n₂ ▹ (ω₀ ▹ A); rw [← TransitiveRewriting.comp_app, ← TransitiveRewriting.comp_app, hcomp ω hω]
  | hRel r ts =>
      change ω ▹ (.rel r ts ⋎ (bLift _ ▹ A)) = .rel r (ω ∘ ts) ⋎ (bLift n₂ ▹ (ω₀ ▹ A))
      simp only [LogicalConnective.HomClass.map_or, Semiformulaᵢ.rew_rel_eq_comp]
      rw [← TransitiveRewriting.comp_app, ← TransitiveRewriting.comp_app, hcomp ω hω]
  | hAnd _ _ ih₁ ih₂ => simp only [friedman, LogicalConnective.HomClass.map_and, ih₁ ω hω, ih₂ ω hω]
  | hOr _ _ ih₁ ih₂ => simp only [friedman, LogicalConnective.HomClass.map_or, ih₁ ω hω, ih₂ ω hω]
  | hImp _ _ ih₁ ih₂ => simp only [friedman, LogicalConnective.HomClass.map_imply, ih₁ ω hω, ih₂ ω hω]
  | hAll _ ih => simp only [friedman, Rewriting.app_all, ih ω.q (hq ω hω)]
  | hExs _ ih => simp only [friedman, Rewriting.app_exs, ih ω.q (hq ω hω)]

/-- `friedman` commutes with free-variable shifting `Rewriting.shift`. -/
lemma friedman_shift {n} (A : Propositionᵢ ℒₒᵣ) (φ : Semipropositionᵢ ℒₒᵣ n) : Rewriting.shift (friedman A φ) = friedman (Rewriting.shift A) (Rewriting.shift φ) :=
  friedman_rew A Rew.shift Rew.shift (fun _ => rfl) φ
/-- `friedman` commutes with freeing bound variable `#0` (`Rewriting.free`). -/
lemma friedman_free {n} (A : Propositionᵢ ℒₒᵣ) (φ : Semipropositionᵢ ℒₒᵣ (n + 1)) : Rewriting.free (friedman A φ) = friedman (Rewriting.shift A) (Rewriting.free φ) :=
  friedman_rew A Rew.free Rew.shift (fun _ => rfl) φ
/-- `friedman` commutes with simultaneous term substitution `φ ⇜ ts`. -/
lemma friedman_substs {n₁ n₂} (A : Propositionᵢ ℒₒᵣ) (φ : Semipropositionᵢ ℒₒᵣ n₁) (ts : Fin n₁ → Semiterm ℒₒᵣ Nat n₂) : (friedman A φ) ⇜ ts = friedman A (φ ⇜ ts) := by
  simpa using friedman_rew A (Rew.subst ts) Rew.id (fun _ => rfl) φ
/-- `friedman` commutes with single-variable term substitution `φ/[t]`. -/
lemma friedman_subst (A : Propositionᵢ ℒₒᵣ) (φ : Semipropositionᵢ ℒₒᵣ 1) (t : SyntacticTerm ℒₒᵣ) : (friedman A φ)/[t] = friedman A (φ/[t]) := friedman_substs A φ ![t]

/-- Ex falso quodlibet under Friedman's translation: `A` entails `friedman A φ` in pure `LJ`. -/
def efqFriedman (A : Propositionᵢ ℒₒᵣ) : (φ : Propositionᵢ ℒₒᵣ) → ⦃A⦄ ⊢ᴸᴶ¹ friedman A φ
  | .falsum => (eta A).cast rfl (by simp [friedman])
  | .rel r v => (positiveOrRight (φ := .rel r v) (eta A)).cast rfl (by simp [friedman])
  | .and φ ψ => positiveAnd (efqFriedman A φ) (efqFriedman A ψ)
  | .or φ ψ => positiveOrLeft (efqFriedman A φ)
  | .imp φ ψ => positiveImply ((efqFriedman A ψ).weakening (φ := friedman A φ))
  | .all φ => positiveForall <| (efqFriedman (Rewriting.shift A) (Rewriting.free φ)).cast (by simp) (by simp [friedman_free])
  | .exs φ => positiveExists (t := ‘0’) <| (efqFriedman A (φ/[‘0’])).cast rfl (by simp [friedman_subst])
termination_by φ => φ.complexity
decreasing_by
  all_goals simp only [Semiformulaᵢ.complexity_and', Semiformulaᵢ.complexity_or', Semiformulaᵢ.complexity_imp',
    Semiformulaᵢ.complexity_all', Semiformulaᵢ.complexity_exs', Rewriting.free, Rewriting.subst, Semiformulaᵢ.complexity_rew]; omega

/-- Structural preservation of all 18 `LJ.Derivation` rules under Friedman's $A$-translation. -/
def friedman_lj {Γ : LJ.Sequent ℒₒᵣ} {Ξ : LJ.Head ℒₒᵣ} :
    (Γ ⊢ᴸᴶ¹ Ξ) → ∀ A : Propositionᵢ ℒₒᵣ, Γ.map (friedman A) ⊢ᴸᴶ¹ some (friedmanHead A Ξ)
  | .identity R v, A => (eta (friedman A (.rel R v))).cast (by simp) rfl
  | .cut (Γ := Γ) (Δ := Δ) (φ := φ) dφ d, A => (cut (Γ := Γ.map (friedman A)) (Δ := Δ.map (friedman A)) (φ := friedman A φ) (friedman_lj dφ A) ((friedman_lj d A).cast (by simp) rfl)).cast (by simp) rfl
  | .contraction (Γ := Γ) (φ := φ) d, A => (contraction (Γ := Γ.map (friedman A)) (φ := friedman A φ) ((friedman_lj d A).cast (by simp) rfl)).cast (by simp) rfl
  | .weakening (Γ := Γ) (φ := φ) d, A => (weakening (Γ := Γ.map (friedman A)) (φ := friedman A φ) (friedman_lj d A)).cast (by simp) rfl
  | .weakeningRight (φ := φ) d, A => cutOne (friedman_lj d A) (efqFriedman A φ)
  | .verum, A => (positiveImply (Γ := 0) (φ := A) (ψ := A) ((eta A).cast (by simp) rfl)).cast (by simp) (by simp [friedmanHead, friedman])
  | .falsum, A => (eta A).cast (by simp) rfl
  | .positiveImply (Γ := Γ) (φ := φ) (ψ := ψ) d, A => positiveImply (Γ := Γ.map (friedman A)) (φ := friedman A φ) (ψ := friedman A ψ) ((friedman_lj d A).cast (by simp) rfl)
  | .negativeImply (Γ := Γ) (Δ := Δ) (φ := φ) (ψ := ψ) dφ dψ, A => (negativeImply (Γ := Γ.map (friedman A)) (Δ := Δ.map (friedman A)) (φ := friedman A φ) (ψ := friedman A ψ) (friedman_lj dφ A) ((friedman_lj dψ A).cast (by simp) rfl)).cast (by simp) rfl
  | .positiveAnd dφ dψ, A => positiveAnd (friedman_lj dφ A) (friedman_lj dψ A)
  | .negativeAnd (Γ := Γ) (φ := φ) (ψ := ψ) d, A => (negativeAnd (Γ := Γ.map (friedman A)) (φ := friedman A φ) (ψ := friedman A ψ) ((friedman_lj d A).cast (by simp) rfl)).cast (by simp) rfl
  | .positiveOrLeft d, A => positiveOrLeft (friedman_lj d A)
  | .positiveOrRight d, A => positiveOrRight (friedman_lj d A)
  | .negativeOr (Γ := Γ) (φ := φ) (ψ := ψ) dφ dψ, A => (negativeOr (Γ := Γ.map (friedman A)) (φ := friedman A φ) (ψ := friedman A ψ) ((friedman_lj dφ A).cast (by simp) rfl) ((friedman_lj dψ A).cast (by simp) rfl)).cast (by simp) rfl
  | .positiveForall (Γ := Γ) (φ := φ) d, A => positiveForall (Γ := Γ.map (friedman A)) (φ := friedman A φ) <| (friedman_lj d (Rewriting.shift A)).cast (by simp [Rewriting.shifts, Multiset.map_map, friedman_shift]) (by simp [friedmanHead, friedman_free])
  | .negativeForall (Γ := Γ) (φ := φ) (t := t) d, A => (negativeForall (Γ := Γ.map (friedman A)) (φ := friedman A φ) (t := t) ((friedman_lj d A).cast (by simp [friedman_subst]) rfl)).cast (by simp) rfl
  | .positiveExists (Γ := Γ) (φ := φ) (t := t) d, A => positiveExists (Γ := Γ.map (friedman A)) (φ := friedman A φ) (t := t) ((friedman_lj d A).cast rfl (by simp [friedmanHead, friedman_subst]))
  | .negativeExists (Γ := Γ) (Ξ := Ξ) (φ := φ) d, A => (negativeExists (Γ := Γ.map (friedman A)) (Ξ := some (friedmanHead A Ξ)) (φ := friedman A φ) ((friedman_lj d (Rewriting.shift A)).cast (by simp [Rewriting.shifts, Multiset.map_map, friedman_shift, friedman_free]) (by cases Ξ <;> simp [friedmanHead, LJ.Head.shift, friedman_shift]))).cast (by simp) rfl

/-! ### O(1) `Entailment.Int` Combinators & `Heyting` Axiom Preservation -/

private theorem h_or_distrib_or (P Q A : Propositionᵢ ℒₒᵣ) : H ⊢ ((P ⋎ A) ⋎ (Q ⋎ A)) 🡒 ((P ⋎ Q) ⋎ A) :=
  Entailment.CA_of_C_of_C (Entailment.CA_of_C_of_C (Entailment.C_trans Entailment.or₁ Entailment.or₁) Entailment.or₂)
    (Entailment.CA_of_C_of_C (Entailment.C_trans Entailment.or₂ Entailment.or₁) Entailment.or₂)

private theorem h_or_distrib_and (P Q A : Propositionᵢ ℒₒᵣ) : H ⊢ ((P ⋎ A) ⋏ (Q ⋎ A)) 🡒 ((P ⋏ Q) ⋎ A) := by
  open Entailment in
  exact CK_of_CC <| CA_of_C_of_C (FiniteContext.deduct' <| CA_of_C_of_C (C_trans (and₃ ⨀ FiniteContext.id) or₁) or₂) (C_trans or₂ implyK)

private theorem h_dec_elim_nrel {P A : Propositionᵢ ℒₒᵣ} (hdec : H ⊢ P ⋎ ∼P) : H ⊢ ((P ⋎ A) 🡒 A) 🡒 (∼P ⋎ A) := by
  open Entailment in
  exact FiniteContext.deduct' <| of_C_of_C_of_A (FiniteContext.deduct <| A_intro_right <|
    mdp (FiniteContext.by_axm (by simp) : [P, (P ⋎ A) 🡒 A] ⊢[H] (P ⋎ A) 🡒 A)
      (A_intro_left (FiniteContext.by_axm (by simp) : [P, (P ⋎ A) 🡒 A] ⊢[H] P))) or₁ (FiniteContext.of hdec)

/-- Monotonicity of Friedman's translation on faithful readings of classical formulas: `H ⊢ intuitionisticReading B → friedman A (intuitionisticReading B)`. -/
theorem reading_imp_friedman {ξ : Type*} {n : Nat} (B : Semiformula ℒₒᵣ ξ n) :
    ∀ (ω : Rew ℒₒᵣ ξ n Nat 0) (A : Propositionᵢ ℒₒᵣ), H ⊢ intuitionisticReading (ω ▹ B) 🡒 friedman A (intuitionisticReading (ω ▹ B)) := by
  induction B using Semiformula.rec' with
  | hrel _ _ => intro ω A; simp only [Semiformula.rew_rel, intuitionisticReading, friedman_rel]; exact Entailment.or₁
  | hnrel _ _ =>
      intro ω A; simp only [Semiformula.rew_nrel, intuitionisticReading, friedman_neg₀, friedman_rel]
      exact Entailment.FiniteContext.deduct' (Entailment.CA_of_C_of_C (Entailment.C_of_N Entailment.FiniteContext.id) Entailment.C_id)
  | hverum => intro ω A; simp only [LogicalConnective.HomClass.map_top, intuitionisticReading, Semiformulaᵢ.verum_def, friedman_imp, friedman_falsum]; exact Entailment.C_of_conseq Entailment.C_id
  | hfalsum => intro ω A; simp only [LogicalConnective.HomClass.map_bot, intuitionisticReading, friedman_falsum]; exact Entailment.efq
  | hand _ _ ih₁ ih₂ => intro ω A; exact Entailment.CKK_of_C_of_C (ih₁ ω A) (ih₂ ω A)
  | hor _ _ ih₁ ih₂ => intro ω A; exact Entailment.CAA_of_C_of_C (ih₁ ω A) (ih₂ ω A)
  | hall B₁ ih =>
      intro ω A
      have hb : H ⊢ Rewriting.free (intuitionisticReading (ω.q ▹ B₁)) 🡒 Rewriting.free (friedman A (intuitionisticReading (ω.q ▹ B₁))) := by
        simpa only [TransitiveRewriting.comp_app, ← reading_rew, friedman_free] using ih (Rew.free.comp ω.q) (Rewriting.shift A)
      simpa only [Rewriting.app_all, intuitionisticReading, friedman_all] using OpenTheory.allImp hb
  | hexs B₁ ih =>
      intro ω A
      have hb : H ⊢ Rewriting.free (intuitionisticReading (ω.q ▹ B₁)) 🡒 Rewriting.free (friedman A (intuitionisticReading (ω.q ▹ B₁))) := by
        simpa only [TransitiveRewriting.comp_app, ← reading_rew, friedman_free] using ih (Rew.free.comp ω.q) (Rewriting.shift A)
      simpa only [Rewriting.app_exs, intuitionisticReading, friedman_exs] using OpenTheory.existsImp hb

private theorem closeBoundParametersᵢ {n} (φ : Semipropositionᵢ ℒₒᵣ n) (h : ∀ ω : Rew ℒₒᵣ Nat n Nat 0, H ⊢ ω ▹ φ) : H ⊢ ∀¹* φ := by
  induction n with
  | zero => simpa using h Rew.id
  | succ n ih =>
      rw [allClosure_succ]; exact ih (∀¹ φ) fun ω => OpenTheory.generalize (by have hx := h (Rew.free.comp ω.q); simp only [TransitiveRewriting.comp_app] at hx; exact hx)

private lemma rew_boundedSuccInd_eq {n} (B' : Semipropositionᵢ ℒₒᵣ (n + 1)) (ω : Rew ℒₒᵣ Nat n Nat 0) :
    ω ▹ ((B' ⇜ (Rew.emb ∘ atZero n)) 🡒 ((∀¹ (B' 🡒 (B' ⇜ (Rew.emb ∘ atSuccessor n)))) 🡒 ∀¹ B')) =
    PNP.ArithmeticTranslation.succIndI (ω.q ▹ B') := by
  have h1 : (Rew.subst ![‘#0 + 1’]).comp (Rew.bShift : Rew ℒₒᵣ Nat 0 Nat 1) = Rew.bShift := by ext j; exact j.elim0; simp [Rew.comp_app]
  simp only [PNP.ArithmeticTranslation.succIndI, LogicalConnective.HomClass.map_imply, Rewriting.app_all, Rewriting.subst, ← TransitiveRewriting.comp_app]
  congr 1
  · apply Rewriting.smul_ext'
    ext i
    · cases i using Fin.cases <;> simp [Rew.comp_app, atZero]
    · simp [Rew.comp_app]
  · congr 3; apply Rewriting.smul_ext'; ext i
    · cases i using Fin.cases with
      | zero => simp [Rew.comp_app, atSuccessor]
      | succ i => simpa [Rew.comp_app, atSuccessor] using (congrArg (fun r : Rew ℒₒᵣ Nat 0 Nat 1 => r (ω #i)) h1).symm
    · simpa [Rew.comp_app] using (congrArg (fun r : Rew ℒₒᵣ Nat 0 Nat 1 => r (ω &i)) h1).symm

/-- Every `Heyting` axiom (`PeanoMinus` readings and parameterized induction) is preserved under `friedman`. -/
theorem friedman_heyting_axiom {C : Sentenceᵢ ℒₒᵣ} (hC : C ∈ Heyting) (A : Propositionᵢ ℒₒᵣ) :
    H ⊢ friedman A (C : Propositionᵢ ℒₒᵣ) := by
  rcases hC with ⟨B, hB, rfl⟩ | ⟨n, B, rfl⟩
  · have hax : H ⊢ intuitionisticReading (Rew.emb ▹ B) := by simpa only [reading_rew] using OpenTheory.byAxiom (T := H) (Or.inl ⟨B, hB, rfl⟩)
    simpa only [reading_rew] using Entailment.mdp (reading_imp_friedman B Rew.emb A) hax
  · rw [Rewriting.emb_allClosure, friedman_allClosure]; apply closeBoundParametersᵢ; intro ω
    have hbody : friedman A (Rewriting.emb (boundedSuccInd B) : Semipropositionᵢ ℒₒᵣ n) =
        ((friedman A (Rewriting.emb B) ⇜ (Rew.emb ∘ atZero n)) 🡒
          ((∀¹ (friedman A (Rewriting.emb B) 🡒 (friedman A (Rewriting.emb B) ⇜ (Rew.emb ∘ atSuccessor n)))) 🡒 ∀¹ (friedman A (Rewriting.emb B)))) := by
      simp only [boundedSuccInd, LogicalConnective.HomClass.map_imply, Rewriting.app_all, Rew.q_emb,
        Rewriting.emb_subst_eq_subst_emb, friedman_imp, friedman_all, friedman_substs]; rfl
    rw [hbody, rew_boundedSuccInd_eq]; exact PNP.OpenInduction.open_induction _

/-- Friedman's $A$-translation preserves derivability in `OpenInduction.H`. -/
theorem friedman_openTheory {φ : Propositionᵢ ℒₒᵣ} (h : H ⊢ φ) (A : Propositionᵢ ℒₒᵣ) : H ⊢ friedman A φ := by
  obtain ⟨d⟩ := h
  have hm : ∀ (M : Multiset (Propositionᵢ ℒₒᵣ)) (ψ : Propositionᵢ ℒₒᵣ), (M ⊢ᴸᴶ¹ some ψ) → (∀ C ∈ M, H ⊢ C) → H ⊢ ψ := by
    intro M; induction M using Multiset.induction with
    | empty => intro ψ dm _; exact ⟨⟨0, by simp, dm.cast (by simp) rfl⟩⟩
    | @cons C M ih =>
        intro ψ dm hM
        have hseq : C ::ₘ M = M + ⦃C⦄ := by rw [← Multiset.singleton_add, add_comm]; rfl
        exact Entailment.mdp (ih (C 🡒 ψ) (positiveImply (dm.cast hseq rfl)) fun D hD => hM D (Multiset.mem_cons_of_mem hD))
          (hM C (Multiset.mem_cons_self C M))
  refine hm _ _ (friedman_lj d.derivation A) fun C hC => ?_
  obtain ⟨D, hD, rfl⟩ := Multiset.mem_map.mp hC; obtain ⟨B, hB, rfl⟩ := Multiset.mem_map.mp hD
  exact friedman_heyting_axiom (d.axioms_mem B hB) A

/-! ### Bounded-Formula Elimination & Uniform Friedman–Dragalin Conservation -/

private def ballLift (P : Semipropositionᵢ ℒₒᵣ 1) : Semipropositionᵢ ℒₒᵣ 1 :=
  ∀¹ (ltI #0 #1 🡒 (Rew.bind ![#0] Semiterm.fvar ▹ P))

private lemma rew_ballLift (P : Semipropositionᵢ ℒₒᵣ 1) (ω : Rew ℒₒᵣ Nat 1 Nat 0) (ω₀ : Rew ℒₒᵣ Nat 0 Nat 0)
    (hω : ∀ x, ω &x = ω₀ &x) : ω ▹ ballLift P = BoundedErasure.ball (ω₀.q ▹ P) (ω #0) := by
  have hq : ω.q.comp (Rew.bind ![#0] Semiterm.fvar) = ω₀.q := by
    ext i; · have := Fin.eq_zero i; subst this; simp [Rew.comp_app]
    · simp [Rew.comp_app, hω]
  have h1 : ω.q #1 = Rew.bShift (ω #0) := by have : (#1 : Semiterm ℒₒᵣ Nat 2) = #(Fin.succ (0 : Fin 1)) := rfl; rw [this]; simp [Rew.q]
  simp [ballLift, BoundedErasure.ball, ← TransitiveRewriting.comp_app, hq, rew_ltI, h1]

private lemma rew_bLift1 (A : Propositionᵢ ℒₒᵣ) (ω : Rew ℒₒᵣ Nat 1 Nat 0) (ω₀ : Rew ℒₒᵣ Nat 0 Nat 0)
    (hω : ∀ x, ω &x = ω₀ &x) : ω ▹ (bLift 1 ▹ A) = ω₀ ▹ A := by
  rw [← TransitiveRewriting.comp_app]; apply Rewriting.smul_ext'; ext i; exact i.elim0; simp [bLift, Rew.comp_app, hω]

private lemma rew_ballPull (P : Semipropositionᵢ ℒₒᵣ 1) (A : Propositionᵢ ℒₒᵣ)
    (ω : Rew ℒₒᵣ Nat 1 Nat 0) (ω₀ : Rew ℒₒᵣ Nat 0 Nat 0) (hω : ∀ x, ω &x = ω₀ &x) :
    ω ▹ (ballLift (P ⋎ (bLift 1 ▹ A)) 🡒 (ballLift P ⋎ (bLift 1 ▹ A))) =
      (BoundedErasure.ball ((ω₀.q ▹ P) ⋎ (bLift 1 ▹ (ω₀ ▹ A))) (ω #0) 🡒 (BoundedErasure.ball (ω₀.q ▹ P) (ω #0) ⋎ (ω₀ ▹ A))) := by
  have hq_b : ω₀.q ▹ (bLift 1 ▹ A) = bLift 1 ▹ (ω₀ ▹ A) := by
    rw [← TransitiveRewriting.comp_app, ← TransitiveRewriting.comp_app]; apply Rewriting.smul_ext'
    ext i; exact i.elim0; change Rew.bShift (ω₀ &i) = bLift 1 (ω₀ &i); rw [← bShift_comp_bLift 0, bLift_zero]; rfl
  simp [rew_ballLift _ ω ω₀ hω, rew_bLift1 A ω ω₀ hω, hq_b]

/-- Parameterized bounded induction pulls a constant disjunct `A` out of a bounded universal. -/
theorem ball_or_pull (P : Semipropositionᵢ ℒₒᵣ 1) (A : Propositionᵢ ℒₒᵣ) (u : SyntacticTerm ℒₒᵣ) :
    H ⊢ BoundedErasure.ball (P ⋎ (bLift 1 ▹ A)) u 🡒 (BoundedErasure.ball P u ⋎ A) := by
  let I : Semipropositionᵢ ℒₒᵣ 1 := ballLift (P ⋎ (bLift 1 ▹ A)) 🡒 (ballLift P ⋎ (bLift 1 ▹ A))
  have hsubst : ∀ v : SyntacticTerm ℒₒᵣ, I/[v] = (BoundedErasure.ball (P ⋎ (bLift 1 ▹ A)) v 🡒 (BoundedErasure.ball P v ⋎ A)) :=
    fun v => by simpa [I, Rewriting.subst] using rew_ballPull P A (Rew.subst ![v]) Rew.id (fun _ => rfl)
  have hb : H ⊢ I/[‘0’] := by rw [hsubst]; exact Entailment.C_of_conseq (Entailment.A_intro_left ((Entailment.iff_of_E (ball_zero P)).mpr Entailment.verum))
  have hs : H ⊢ ∀¹ (I 🡒 (I ⇜ ![‘#0 + 1’])) := by
    apply OpenTheory.generalize; let Q := Rewriting.shift P; let B := Rewriting.shift A
    have hfreeI : Rewriting.free I = (BoundedErasure.ball (Q ⋎ (bLift 1 ▹ B)) (&0) 🡒 (BoundedErasure.ball Q (&0) ⋎ B)) := by
      simpa [I, Q, B, Rewriting.free, Rewriting.shift] using rew_ballPull P A Rew.free Rew.shift (fun _ => rfl)
    have hstepI : Rewriting.free (I ⇜ ![‘#0 + 1’]) = (BoundedErasure.ball (Q ⋎ (bLift 1 ▹ B)) ‘&0 + 1’ 🡒 (BoundedErasure.ball Q ‘&0 + 1’ ⋎ B)) := by
      have hρ := rew_ballPull P A (Rew.free.comp (Rew.subst ![(‘#0 + 1’ : Semiterm ℒₒᵣ Nat 1)])) Rew.shift (fun _ => by simp [Rew.comp_app])
      have hρ0 : (Rew.free.comp (Rew.subst ![(‘#0 + 1’ : Semiterm ℒₒᵣ Nat 1)])) #0 = ‘&0 + 1’ := by simp [Rew.comp_app]
      dsimp only [I]; rw [Rewriting.free, Rewriting.subst, ← TransitiveRewriting.comp_app, hρ, hρ0]; simp [Q, B, Rewriting.shift]
    rw [LogicalConnective.HomClass.map_imply, hfreeI, hstepI]
    have hbB : (bLift 1 ▹ B)/[(&0 : SyntacticTerm ℒₒᵣ)] = B := by simpa [Rewriting.subst] using rew_bLift1 B (Rew.subst ![&0]) Rew.id (fun _ => rfl)
    open Entailment in
    apply FiniteContext.deduct'; apply FiniteContext.deduct
    let Γ : List (Propositionᵢ ℒₒᵣ) := [BoundedErasure.ball (Q ⋎ (bLift 1 ▹ B)) ‘&0 + 1’, BoundedErasure.ball (Q ⋎ (bLift 1 ▹ B)) (&0) 🡒 (BoundedErasure.ball Q (&0) ⋎ B)]
    have hboth : Γ ⊢[H] BoundedErasure.ball (Q ⋎ (bLift 1 ▹ B)) (&0) ⋏ (Q/[&0] ⋎ B) := by
      simpa [LogicalConnective.HomClass.map_or, hbB] using
        mdp (FiniteContext.of (C_of_E_mp (ball_successor (Q ⋎ (bLift 1 ▹ B)) (&0)))) (FiniteContext.by_axm (.head _))
    exact mdp (FiniteContext.of (CAA_of_C_left (C_of_E_mpr (ball_successor Q (&0))))) <|
      mdp (FiniteContext.of (h_or_distrib_and _ _ _))
        (K_intro (mdp (FiniteContext.by_axm (.tail _ (.head _))) (K_left hboth)) (K_right hboth))
  simpa only [hsubst] using OpenTheory.specialize (Entailment.mdp (Entailment.mdp (PNP.OpenInduction.open_induction I) hb) hs) u

private theorem friedman_open_elim {ξ : Type*} {n} (S : Semiformula ℒₒᵣ ξ n) (hS : S.Open) :
    ∀ (ω : Rew ℒₒᵣ ξ n Nat 0) (A : Propositionᵢ ℒₒᵣ), H ⊢ friedman A (intuitionisticReading (ω ▹ S)) 🡒 (intuitionisticReading (ω ▹ S) ⋎ A) := by
  induction S using Semiformula.rec' with
  | hrel _ _ => intro ω A; simp only [Semiformula.rew_rel, intuitionisticReading, friedman_rel]; exact Entailment.C_id
  | hnrel r ts => intro ω A
                  have hdec : H ⊢ Semiformulaᵢ.rel r (ω ∘ ts) ⋎ ∼Semiformulaᵢ.rel r (ω ∘ ts) := by
                    cases r <;> simpa only [← Matrix.fun_eq_vec_two (ω ∘ ts)] using atom_decidable _ ((ω ∘ ts) 0) ((ω ∘ ts) 1)
                  simpa only [Semiformula.rew_nrel, intuitionisticReading, friedman_neg₀, friedman_rel, Function.comp_def] using h_dec_elim_nrel (A := A) hdec
  | hverum => intro ω A; simp only [LogicalConnective.HomClass.map_top, intuitionisticReading]; exact Entailment.C_of_conseq (Entailment.A_intro_left Entailment.verum)
  | hfalsum => intro ω A; simp only [LogicalConnective.HomClass.map_bot, intuitionisticReading, friedman_falsum]; exact Entailment.or₂
  | hand S₁ S₂ ih₁ ih₂ => intro ω A; have ⟨h₁, h₂⟩ : S₁.Open ∧ S₂.Open := by simpa using hS
                          exact Entailment.C_trans (Entailment.CKK_of_C_of_C (ih₁ h₁ ω A) (ih₂ h₂ ω A)) (h_or_distrib_and _ _ _)
  | hor S₁ S₂ ih₁ ih₂ => intro ω A; have ⟨h₁, h₂⟩ : S₁.Open ∧ S₂.Open := by simpa using hS
                         exact Entailment.C_trans (Entailment.CAA_of_C_of_C (ih₁ h₁ ω A) (ih₂ h₂ ω A)) (h_or_distrib_or _ _ _)
  | hall => simp at hS | hexs => simp at hS

/-- Friedman elimination for all syntactically `Bounded` formulas: `H ⊢ friedman A (Sᵢ) 🡒 (Sᵢ ⋎ A)`. -/
theorem friedman_bounded_elim {ξ : Type*} {n} {S : Semiformula ℒₒᵣ ξ n} (hS : Bounded S) :
    ∀ (ω : Rew ℒₒᵣ ξ n Nat 0) (A : Propositionᵢ ℒₒᵣ), H ⊢ friedman A (intuitionisticReading (ω ▹ S)) 🡒 (intuitionisticReading (ω ▹ S) ⋎ A) := by
  have free_ltI (u : SyntacticTerm ℒₒᵣ) : Rewriting.free (ltI #0 (Rew.bShift u)) = ltI (&0) (Rew.shift u) := by
    simp [ltI, Rewriting.free, Semiformulaᵢ.rew_rel, Matrix.fun_eq_vec_two]
  induction hS with
  | matrix h => exact friedman_open_elim _ h
  | and _ _ ih₁ ih₂ => intro ω A; exact Entailment.C_trans (Entailment.CKK_of_C_of_C (ih₁ ω A) (ih₂ ω A)) (h_or_distrib_and _ _ _)
  | or _ _ ih₁ ih₂ => intro ω A; exact Entailment.C_trans (Entailment.CAA_of_C_of_C (ih₁ ω A) (ih₂ ω A)) (h_or_distrib_or _ _ _)
  | @bex n S t _ ih =>
      intro ω A; let P := intuitionisticReading (ω.q ▹ S); let u := ω t
      have hbody : H ⊢ friedman (Rewriting.shift A) (Rewriting.free P) 🡒 (Rewriting.free P ⋎ Rewriting.shift A) := by
        simpa only [P, TransitiveRewriting.comp_app, ← reading_rew] using ih (Rew.free.comp ω.q) (Rewriting.shift A)
      have hbi : H ⊢ (ltI (&0) (Rew.shift u) ⋏ Rewriting.free P) 🡒 bex (Rewriting.shift P) (Rew.shift u) := by simpa using bex_intro (Rewriting.shift P) (Rew.shift u) (&0)
      have hfree : H ⊢ Rewriting.free (friedman A (ltI #0 (Rew.bShift u) ⋏ P)) 🡒 Rewriting.shift (bex P u ⋎ A) := by
        rw [friedman_free, LogicalConnective.HomClass.map_and, friedman_and, free_ltI, friedman_rel, LogicalConnective.HomClass.map_or, shift_bex]
        exact Entailment.C_trans (Entailment.C_trans (Entailment.CKK_of_C_of_C Entailment.C_id hbody) (h_or_distrib_and _ _ _)) (Entailment.CAA_of_C_left hbi)
      simpa only [rew_bexsLT, bex_alignment, bex, friedman_exs] using OpenTheory.existsElim hfree
  | @ball n S t _ ih =>
      intro ω A; let P := intuitionisticReading (ω.q ▹ S); let u := ω t
      have hbody : H ⊢ friedman (Rewriting.shift A) (Rewriting.free P) 🡒 (Rewriting.free P ⋎ Rewriting.shift A) := by
        simpa only [P, TransitiveRewriting.comp_app, ← reading_rew] using ih (Rew.free.comp ω.q) (Rewriting.shift A)
      have hstep : H ⊢ Rewriting.free (friedman A (∼ltI #0 (Rew.bShift u) ⋎ P)) 🡒 Rewriting.free (ltI #0 (Rew.bShift u) 🡒 (P ⋎ (bLift 1 ▹ A))) := by
        have hbL : Rewriting.free (bLift 1 ▹ A) = Rewriting.shift A := rew_bLift1 A Rew.free Rew.shift (fun _ => rfl)
        rw [friedman_free, LogicalConnective.HomClass.map_or, LogicalConnective.HomClass.map_neg,
          LogicalConnective.HomClass.map_imply, LogicalConnective.HomClass.map_or, free_ltI, hbL, friedman_or, friedman_neg₀, friedman_rel]
        exact Entailment.CA_of_C_of_C
          (Entailment.C_trans (h_dec_elim_nrel (A := Rewriting.shift A) (atom_decidable .lt (&0) (Rew.shift u)))
            (Entailment.CA_of_C_of_C Entailment.CNC (Entailment.C_trans Entailment.or₂ Entailment.implyK)))
          (Entailment.C_trans hbody Entailment.implyK)
      have heq : intuitionisticReading ((ω.q ▹ S).ballLT u) = ∀¹ (∼ltI #0 (Rew.bShift u) ⋎ P) := by
        simp [Semiformula.ballLT, Semiformula.ball_eq, Semiformula.imp_eq, intuitionisticReading, Semiformula.Operator.lt_def, ltI, P]; rfl
      simpa only [rew_ballLT] using Entailment.C_trans (Entailment.C_trans (heq ▸ OpenTheory.allImp hstep) (ball_or_pull P A u))
        (Entailment.CAA_of_C_left (Entailment.C_of_E_mpr (ball_alignment (ω.q ▹ S) u)))

private lemma subst0_q_comp_emb :
    ((Rew.subst ![(&0 : SyntacticTerm ℒₒᵣ)]).q.comp Rew.emb : Rew ℒₒᵣ Empty 2 Nat 1) = Rew.free.q.comp Rew.emb := by
  ext i; · cases i using Fin.cases with | zero => simp [Rew.comp_app] | succ j => cases j using Fin.cases with | zero => rfl | succ k => exact k.elim0
  · exact Empty.elim i

private lemma friedman_exists_markov (R : ArithmeticSemisentence 2) (hR : Bounded R)
    (hnnA : H ⊢ ∼∼(∃¹ intuitionisticReading ((Rew.free.q.comp Rew.emb : Rew ℒₒᵣ Empty 2 Nat 1) ▹ R))) :
    Heyting ⊢ ∀¹ (∃¹ intuitionisticReading R) := by
  let ω₀ : Rew ℒₒᵣ Empty 2 Nat 1 := Rew.free.q.comp Rew.emb
  let R0 : ArithmeticSemiproposition 1 := ω₀ ▹ R
  let A : Propositionᵢ ℒₒᵣ := ∃¹ (intuitionisticReading R0)
  have hfrA : H ⊢ (friedman A A 🡒 A) 🡒 A := by simpa only [friedman_neg₀] using friedman_openTheory hnnA A
  have hAA : H ⊢ friedman A A 🡒 A := OpenTheory.existsElim <| by
    have hb : H ⊢ Rewriting.free (friedman A (intuitionisticReading R0)) 🡒 (Rewriting.free (intuitionisticReading R0) ⋎ Rewriting.shift A) := by
      rw [friedman_free]; simpa only [R0, TransitiveRewriting.comp_app, ← reading_rew] using friedman_bounded_elim hR (Rew.free.comp ω₀) (Rewriting.shift A)
    exact Entailment.C_trans hb (Entailment.CA_of_C_of_C (by simpa [A, Rewriting.shift] using OpenTheory.existsIntro (T := H) (Rewriting.shift (intuitionisticReading R0)) (&0)) Entailment.C_id)
  have hAeq : A = Rewriting.free (Rewriting.emb (∃¹ intuitionisticReading R)) := by
    simp [A, R0, ω₀, reading_rew, Rewriting.free, Rewriting.emb, ← TransitiveRewriting.comp_app]
  exact OpenTheory.toTheory (T := H) (by simpa only [Rewriting.app_all, Rew.q_emb] using OpenTheory.generalize (hAeq ▸ Entailment.mdp hfrA hAA))

/-- Constructive uniform $\Pi_2^0$ Markov's rule in `Heyting` via Friedman's $A$-translation. -/
theorem friedman_pi2_markov_rule (R : ArithmeticSemisentence 2) (hR : Bounded R) :
    (Heyting ⊢ ∀¹ (∼∼(∃¹ intuitionisticReading R))) ↔ (Heyting ⊢ ∀¹ (∃¹ intuitionisticReading R)) := by
  constructor
  · intro hnn
    have hs := OpenTheory.specialize (by simpa only [Rewriting.app_all, Rew.q_emb] using OpenTheory.ofTheory (T := H) hnn) (&0)
    exact friedman_exists_markov R hR (by
      simpa only [LogicalConnective.HomClass.map_neg, reading_rew, Rewriting.subst, Rewriting.emb,
        Rewriting.app_exs, ← TransitiveRewriting.comp_app, Rew.q_emb, subst0_q_comp_emb] using hs)
  · intro h
    have hs := OpenTheory.specialize (by simpa only [Rewriting.app_all, Rew.q_emb] using OpenTheory.ofTheory (T := H) h) (&0)
    have ho : H ⊢ Rewriting.free (Rewriting.emb (∃¹ intuitionisticReading R)) := by
      simpa only [Rewriting.subst, Rewriting.free, Rewriting.emb, Rewriting.app_exs, ← TransitiveRewriting.comp_app, Rew.q_emb, subst0_q_comp_emb] using hs
    exact OpenTheory.toTheory (T := H) (by simpa only [Rewriting.app_all, Rew.q_emb, LogicalConnective.HomClass.map_neg] using OpenTheory.generalize (Entailment.mdp Entailment.dni ho))

/-- **Uniform Friedman–Dragalin $\Pi_2^0$-Conservativity (`Heyting`):**
For any `Bounded` `R : ArithmeticSemisentence 2`, `Peano ⊢ ∀¹ (∃¹ R)` iff
`StandardRoot.Heyting ⊢ ∀¹ (∃¹ intuitionisticReading R)`. -/
theorem friedman_pi2_conservativity (R : ArithmeticSemisentence 2) (hR : Bounded R) :
    (Peano ⊢ ∀¹ (∃¹ R)) ↔ (Heyting ⊢ ∀¹ (∃¹ intuitionisticReading R)) := by
  constructor
  · intro hpa
    let ω₀ : Rew ℒₒᵣ Empty 2 Nat 1 := Rew.free.q.comp Rew.emb
    let R0 : ArithmeticSemiproposition 1 := ω₀ ▹ R
    have hspec : H ⊢ (∃¹ R0)ᴺ := by
      have hnn : H ⊢ ∀¹ (Rewriting.emb (∃¹ R)ᴺ : Semipropositionᵢ ℒₒᵣ 1) := by
        simpa only [Semiformula.doubleNegation_all, Rewriting.app_all, Rew.q_emb] using
          OpenTheory.ofTheory (T := H) (PNP.HANegativeTranslation.pa_to_heyting hpa)
      simpa only [R0, ω₀, Semiformula.emb_doubleNegation, Semiformula.subst_doubleNegation,
        Rewriting.subst, Rewriting.app_exs, ← TransitiveRewriting.comp_app, Rew.q_emb, subst0_q_comp_emb] using OpenTheory.specialize hnn (&0)
    have hneg_ex : H ⊢ (∃¹ R0)ᴺ 🡒 ∼∼(∃¹ R0ᴺ) :=
      OpenTheory.ofPure ⟨positiveImply ((PNP.NegativeTranslation.negForallNegIffDoubleNegExists R0ᴺ).1.cast (by simp) rfl)⟩
    have herase : H ⊢ Rewriting.free R0ᴺ 🡘 Rewriting.free (intuitionisticReading R0) := by
      simpa only [R0, TransitiveRewriting.comp_app, ← Semiformula.rew_doubleNegation, ← reading_rew] using
        (bounded_decidable_erasure_rew hR (Rew.free.comp ω₀)).2
    exact friedman_exists_markov R hR <| Entailment.mdp
      (Entailment.C_of_E_mp <| Entailment.ENN_of_E <| Entailment.ENN_of_E <|
        Entailment.E_intro (OpenTheory.existsImp (Entailment.C_of_E_mp herase)) (OpenTheory.existsImp (Entailment.C_of_E_mpr herase)))
      (Entailment.mdp hneg_ex hspec)
  · intro hhey
    exact (PNP.HAClassicalEmbedding.reading_provable_iff (∀¹ (∃¹ R))).mp (PNP.HAClassicalEmbedding.heyting_to_pa hhey)

/-- Uniform Friedman–Dragalin $\Pi_2^0$-conservativity transferred to `OpenHeyting`. -/
theorem friedman_pi2_openHeyting_conservativity (R : ArithmeticSemisentence 2) (hR : Bounded R) :
    (Peano ⊢ ∀¹ (∃¹ R)) ↔ (OpenHeyting ⊢ ∀¹ (∃¹ intuitionisticReading R)) :=
  (friedman_pi2_conservativity R hR).trans (openHeyting_provable_iff _).symm

/-- Uniform Friedman–Dragalin $\Pi_2^0$-conservativity transferred to `OpenInduction.H`. -/
theorem friedman_pi2_openTheory_conservativity (R : ArithmeticSemisentence 2) (hR : Bounded R) :
    (Peano ⊢ ∀¹ (∃¹ R)) ↔ (PNP.OpenInduction.H ⊢ ((∀¹ (∃¹ intuitionisticReading R) : Sentenceᵢ ℒₒᵣ) : Propositionᵢ ℒₒᵣ)) :=
  (friedman_pi2_conservativity R hR).trans (openTheory_provable_iff _).symm

/-! ## 3. Fixed-Polynomial Non-Uniform Advice (`FixedSizeAdvice`) -/

/-- Syntactic `ℒₒᵣ` term `t^k` built by iterating multiplication `k` times. -/
def powTerm {m : Nat} (t : Semiterm ℒₒᵣ Empty m) : Nat → Semiterm ℒₒᵣ Empty m
  | 0 => ‘1’ | k + 1 => ‘!!(powTerm t k) * !!t’
/-- Syntactic polynomial bound term `c * (t + 1)^k` in `ℒₒᵣ`. -/
def polyBoundTerm {m : Nat} (c k : Nat) (t : Semiterm ℒₒᵣ Empty m) : Semiterm ℒₒᵣ Empty m := ‘↑c * !!(powTerm ‘!!t + 1’ k)’
/-- `𝚺ᴬ₀` predicate asserting that `a` is an HFS sequence of length at most `c * (n + 1)^k`. -/
def adviceSizeBound (c k : Nat) : 𝚺ᴬ₀.Semisentence 2 := .mkSigma “a n. :Seq a ∧ ∃ l <⁺ !!(polyBoundTerm c k #1), !lhDef l a”
/-- Combined `Bounded` advice matrix requiring `a` to satisfy `adviceSizeBound c k` and `Check a n`. -/
def AdviceMatrix (Check : ArithmeticSemisentence 2) (c k : Nat) : ArithmeticSemisentence 2 := (adviceSizeBound c k).val ⋏ Check
/-- Fixed-polynomial non-uniform advice sentence `∀ n ∃ a, AdviceMatrix Check c k a n`. -/
def FixedSizeAdvice (Check : ArithmeticSemisentence 2) (c k : Nat) : ArithmeticSentence := ∀¹ (∃¹ (AdviceMatrix Check c k))
/-- Bounded table-advice check asserting that HFS table `a` agrees with `Lang` on all `x < n`. -/
def tableAdviceCheck (Lang : ArithmeticSemisentence 1) : ArithmeticSemisentence 2 := “a n. ∀ x < n, (!tableMemDef.val a x ↔ !Lang x)”

/-- `AdviceMatrix Check c k` is syntactically `Bounded` whenever `Check` is `Bounded`. -/
theorem adviceMatrix_bounded {Check : ArithmeticSemisentence 2} (hCheck : Bounded Check) (c k : Nat) : Bounded (AdviceMatrix Check c k) :=
  .and (PNP.ArithmeticCertificateNormalForm.bounded_of_closure (Bounding.Hierarchy.zero_iff_bounded.mp (adviceSizeBound c k).sigma_prop)) hCheck

/-- `tableAdviceCheck Lang` is syntactically `Bounded` whenever `Lang` is `Bounded`. -/
theorem tableAdviceCheck_bounded {Lang : ArithmeticSemisentence 1} (hLang : Bounded Lang) : Bounded (tableAdviceCheck Lang) :=
  have htab : Bounded tableMemDef.val := PNP.ArithmeticCertificateNormalForm.bounded_of_closure (Bounding.Hierarchy.zero_iff_bounded.mp tableMemDef.sigma_prop)
  Bounded.ball (.and (.or (htab.rew _).neg (hLang.rew _)) (.or (hLang.rew _).neg (htab.rew _)))

/-- Uniform `Peano`/`Heyting`/`OpenHeyting` conservativity for every `FixedSizeAdvice Check c k` with `Bounded Check`. -/
theorem fixedSizeAdvice_conservativity (Check : ArithmeticSemisentence 2) (hCheck : Bounded Check) (c k : Nat) :
    ((Peano ⊢ FixedSizeAdvice Check c k) ↔ (Heyting ⊢ ∀¹ (∃¹ intuitionisticReading (AdviceMatrix Check c k)))) ∧
    ((Peano ⊢ FixedSizeAdvice Check c k) ↔ (OpenHeyting ⊢ ∀¹ (∃¹ intuitionisticReading (AdviceMatrix Check c k)))) :=
  ⟨friedman_pi2_conservativity _ (adviceMatrix_bounded hCheck c k), friedman_pi2_openHeyting_conservativity _ (adviceMatrix_bounded hCheck c k)⟩

/-- From `Peano ⊢ FixedSizeAdvice Check c k` (`Bounded Check`), derives uniform `Heyting`/`OpenHeyting` provability, double-negation stability, and pointwise standard `Peano`-certified advice codes. -/
theorem fixedSizeAdvice_q1_q2 (Check : ArithmeticSemisentence 2) (hCheck : Bounded Check) (c k : Nat) (hpa : Peano ⊢ FixedSizeAdvice Check c k) :
    (Heyting ⊢ ∀¹ (∃¹ intuitionisticReading (AdviceMatrix Check c k))) ∧
    (Heyting ⊢ (∼∼(∀¹ (∃¹ intuitionisticReading (AdviceMatrix Check c k))) 🡒 ∀¹ (∃¹ intuitionisticReading (AdviceMatrix Check c k)))) ∧
    (OpenHeyting ⊢ ∀¹ (∃¹ intuitionisticReading (AdviceMatrix Check c k))) ∧
    (OpenHeyting ⊢ (∼∼(∀¹ (∃¹ intuitionisticReading (AdviceMatrix Check c k))) 🡒 ∀¹ (∃¹ intuitionisticReading (AdviceMatrix Check c k)))) ∧
    (∀ n : Nat, ∃ a : Nat, Peano ⊢ (AdviceMatrix Check c k)/[(↑a : ClosedTerm ℒₒᵣ), (↑n : ClosedTerm ℒₒᵣ)]) := by
  obtain ⟨c1, c2⟩ := fixedSizeAdvice_conservativity Check hCheck c k
  have hhey := c1.mp hpa; have hoh := c2.mp hpa
  exact ⟨hhey, Nonempty.map PNP.ObjectLogic.implyOfProof hhey, hoh, Nonempty.map PNP.ObjectLogic.implyOfProof hoh,
    fun n => (pi2_pointwise_constructive_extraction _ (adviceMatrix_bounded hCheck c k) hpa n).1⟩

/-! ## 4. Class-Level Polynomial Advice (`ClassLevelPolyAdvice`) -/

/-- `𝚷ᴬ₁` degree-`d` HFS advice specification switched by `WitnessBoundedSwitch.leastHitDef`. -/
noncomputable def switchedAdvicePi : 𝚷ᴬ₁.Semisentence 1 := .mkPi
  “d. ∀ n B a₀, !powerDef.val B d (n + 1) → !repeatDef.val a₀ B 0 0 →
    (∃ a <⁺ a₀, :Seq a ∧ ∃ l <⁺ B, !lhDef l a) ∧
    (∀ r <⁺ n, !PNP.WitnessBoundedSwitch.leastHitDef.val r →
      ∀ req, !powerDef.val req (r + 1) (n + 1) → ∃ a <⁺ a₀, :Seq a ∧ ∃ l <⁺ B, !lhDef l a ∧ req ≤ l)”

/-- `PrenexBounded` normal form `∀¹ (collectPi1 switchedAdvicePi)` certifying degree-`d` switched advice. -/
noncomputable def switchedAdviceCert : ArithmeticSemisentence 1 := ∀¹ (PNP.ConstructivePrenex.collectPi1 switchedAdvicePi.val)
/-- Class-level degree-quantified polynomial advice sentence `∃ d, switchedAdviceCert d`. -/
noncomputable def ClassLevelPolyAdvice : ArithmeticSentence := ∃¹ switchedAdviceCert
/-- `switchedAdviceCert` satisfies the syntactic `PrenexBounded` predicate. -/
theorem switchedAdviceCert_supported : PrenexBounded switchedAdviceCert :=
  PNP.ConstructivePrenex.collectPi1_prenexBounded switchedAdvicePi.pi_prop

section SwitchedAdviceSemantics
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* Peano]

private lemma switchedAdvicePi_eval (d : V) :
    switchedAdvicePi.val.Evalb ![d] ↔
      ∀ n : V, (∃ a : V, a ≤ repeatAppend 0 0 (power (n + 1) d) ∧ Seq a ∧ lh a ≤ power (n + 1) d) ∧
        (∀ r : V, r ≤ n → PNP.WitnessBoundedSwitch.leastHitDef.val.Evalb ![r] →
          ∃ a : V, a ≤ repeatAppend 0 0 (power (n + 1) d) ∧ Seq a ∧ lh a ≤ power (n + 1) d ∧ power (n + 1) (r + 1) ≤ lh a) := by
  have hev : switchedAdvicePi.val.Evalb ![d] ↔
      ∀ n B a₀ : V, B = power (n + 1) d → a₀ = repeatAppend 0 0 B →
        (∃ a ≤ a₀, Seq a ∧ ∃ l ≤ B, l = lh a) ∧
        (∀ r ≤ n, PNP.WitnessBoundedSwitch.leastHitDef.val.Evalb ![r] →
          ∀ req : V, req = power (n + 1) (r + 1) → ∃ a ≤ a₀, Seq a ∧ ∃ l ≤ B, l = lh a ∧ req ≤ l) := by
    simp [switchedAdvicePi, Semiformula.Evalb, -PNP.WitnessBoundedSwitch.leastHitDef_eval]
  rw [hev]; constructor
  · intro h n; obtain ⟨⟨a₁, ha₁, hs₁, _, hl₁, rfl⟩, h₂⟩ := h n _ _ rfl rfl
    exact ⟨⟨a₁, ha₁, hs₁, hl₁⟩, fun r hr hhit => let ⟨a₂, ha₂, hs₂, _, hl₂, rfl, hreq⟩ := h₂ r hr hhit _ rfl; ⟨a₂, ha₂, hs₂, hl₂, hreq⟩⟩
  · intro h n B a₀ hB ha₀; subst hB; subst ha₀; obtain ⟨⟨a₁, ha₁, hs₁, hl₁⟩, h₂⟩ := h n
    exact ⟨⟨a₁, ha₁, hs₁, lh a₁, hl₁, rfl⟩, fun r hr hhit req hreq => hreq ▸ let ⟨a₂, ha₂, hs₂, hl₂, hge⟩ := h₂ r hr hhit; ⟨a₂, ha₂, hs₂, lh a₂, hl₂, rfl, hge⟩⟩

private lemma switchedAdviceCert_eval (d : V) : switchedAdviceCert.Evalb ![d] ↔ switchedAdvicePi.val.Evalb ![d] := by
  have hs := Theory.Proof.sound (PNP.ConstructivePrenex.collectPi1_provable_one switchedAdvicePi.pi_prop) (inferInstance : V↓[ℒₒᵣ] ⊧* Peano)
  simp [models_iff] at hs; simpa [switchedAdviceCert, Semiformula.Evalb] using (hs d).symm

private lemma power_strict_of_base_ge_two {b m k : V} (hb : 2 ≤ b) (hmk : m < k) : power b m < power b k := by
  have h1 : (1 : V) < b := lt_of_lt_of_le one_lt_two hb
  exact (by rw [power_succ]; simpa using mul_lt_mul_of_pos_left h1 (power_pos (lt_trans _root_.zero_lt_one h1) m) :
    power b m < power b (m + 1)).trans_le (power_exp_mono (le_of_lt h1) (lt_iff_succ_le.mp hmk))

private lemma switchedAdvicePi_of_no_hit (hno : ¬∃ p : V, Proof Peano p (⌜(⊥ : ArithmeticSentence)⌝ : V)) :
    switchedAdvicePi.val.Evalb ![(0 : V)] := by
  rw [switchedAdvicePi_eval]; intro n
  exact ⟨⟨0, Arithmetic.zero_le _, sequence_zero, by simp⟩, fun r _ hr => False.elim <|
    hno ((PNP.WitnessBoundedTrigger.exists_hit_iff_proof (V := V)).mp ⟨r, ((PNP.WitnessBoundedSwitch.leastHitDef_eval r).mp hr).1⟩)⟩

private lemma switchedAdvicePi_of_leastHit {r₀ : V} (hr₀ : PNP.WitnessBoundedSwitch.leastHitDef.val.Evalb ![r₀]) :
    switchedAdvicePi.val.Evalb ![r₀ + 1] := by
  rw [switchedAdvicePi_eval]; intro n; let B : V := power (n + 1) (r₀ + 1)
  have hlB : lh (repeatAppend (0 : V) 0 B) = B := by rw [repeat_length (0 : V) 0 B sequence_zero]; simp [← emptyset_def]
  exact ⟨⟨repeatAppend 0 0 B, le_refl _, repeat_sequence 0 0 B sequence_zero, hlB.le⟩,
    fun r _ hr => ⟨repeatAppend 0 0 B, le_refl _, repeat_sequence 0 0 B sequence_zero, hlB.le, by rw [PNP.WitnessBoundedSwitch.leastHit_unique hr hr₀, hlB]⟩⟩

end SwitchedAdviceSemantics

attribute [irreducible] switchedAdviceCert

/-- Under `Consistent Peano`, degree `0` satisfies `switchedAdviceCert` in the standard model `Nat`. -/
theorem switchedAdviceCert_degree_zero_nat [Entailment.Consistent Peano] : switchedAdviceCert.Evalb (M := Nat) ![0] := by
  rw [switchedAdviceCert_eval]; exact switchedAdvicePi_of_no_hit ((standard_consistent Peano).mpr inferInstance)

/-- `Peano` unconditionally proves `ClassLevelPolyAdvice` (by case-splitting in any model `M` on whether `M` has a PA contradiction proof). -/
theorem pa_classLevelPolyAdvice : Peano ⊢ ClassLevelPolyAdvice := by
  apply complete.{0} Peano _; intro M _ _; simp only [models_iff, ClassLevelPolyAdvice, Semiformula.eval_ex]
  by_cases h : ∃ p : M, Proof Peano p (⌜(⊥ : ArithmeticSentence)⌝ : M)
  · obtain ⟨r₀, hr₀⟩ := PNP.WitnessBoundedSwitch.exists_leastHit h
    exact ⟨r₀ + 1, by simpa [Semiformula.Evalb] using (switchedAdviceCert_eval (r₀ + 1)).mpr (switchedAdvicePi_of_leastHit hr₀)⟩
  · exact ⟨0, by simpa [Semiformula.Evalb] using (switchedAdviceCert_eval (0 : M)).mpr (switchedAdvicePi_of_no_hit h)⟩

/-- Both `Heyting` and `OpenHeyting` prove `∼∼(∃¹ intuitionisticReading switchedAdviceCert)`. -/
theorem heyting_doubleNeg_classLevelPolyAdvice :
    (Heyting ⊢ ∼∼(∃¹ intuitionisticReading switchedAdviceCert)) ∧ (OpenHeyting ⊢ ∼∼(∃¹ intuitionisticReading switchedAdviceCert)) := by
  have her : H ⊢ (((∃¹ switchedAdviceCertᴺ : Sentenceᵢ ℒₒᵣ) : Propositionᵢ ℒₒᵣ) 🡘 ((∃¹ intuitionisticReading switchedAdviceCert : Sentenceᵢ ℒₒᵣ) : Propositionᵢ ℒₒᵣ)) := by
    simpa only [LogicalConnective.HomClass.map_iff] using OpenTheory.ofTheory (T := H) (heyting_existential_erasure switchedAdviceCert switchedAdviceCert_supported)
  have hnn : Heyting ⊢ ∼∼(∃¹ intuitionisticReading switchedAdviceCert) := OpenTheory.toTheory (T := H) <| by
    simpa only [LogicalConnective.HomClass.map_neg] using Entailment.mdp (Entailment.C_of_E_mp <| Entailment.ENN_of_E <| Entailment.ENN_of_E her)
      (by simpa only [LogicalConnective.HomClass.map_neg] using OpenTheory.ofTheory (T := H) ((PNP.NegativeCertificates.pa_existential_iff_heyting_double_negation switchedAdviceCert).mp pa_classLevelPolyAdvice))
  exact ⟨hnn, (openHeyting_provable_iff _).mpr hnn⟩

/-- For any standard degree `d`, `Peano` proves that `switchedAdviceCert/[↑d]` forces any contradiction proof to have code `≤ d`. -/
theorem switchedAdviceCert_forces_cutoff (d : Nat) :
    Peano ⊢ switchedAdviceCert/[(↑d : ClosedTerm ℒₒᵣ)] 🡒 (PNP.FiniteObstruction.someProof 🡒 PNP.FiniteObstruction.boundedProofLE d) := by
  apply complete.{0} Peano _; intro M _ _
  simp [models_iff, PNP.FiniteObstruction.someProof_eval, PNP.FiniteObstruction.boundedProofLE_eval, Semiformula.eval_substs, numeral_eq_natCast]
  intro hd p hp; obtain ⟨r, hr⟩ := PNP.WitnessBoundedSwitch.exists_leastHit ⟨p, hp⟩
  have hr_le_d : r ≤ (d : M) := by
    by_contra hlt
    obtain ⟨_, _, _, hlB, hge⟩ := (((switchedAdvicePi_eval (d : M)).mp ((switchedAdviceCert_eval (d : M)).mp (by simpa [Semiformula.Evalb] using hd))) (r + 1)).2 r le_self_add hr
    have h2 : (2 : M) ≤ r + 1 + 1 := by simp [one_add_one_eq_two, add_assoc]
    exact not_lt_of_ge (hge.trans hlB) (power_strict_of_base_ge_two h2 (lt_trans (lt_of_not_ge hlt) (lt_add_one r)))
  obtain ⟨q, hqr, hqprf⟩ := PNP.WitnessBoundedTrigger.hit_implies_proof r ((PNP.WitnessBoundedSwitch.leastHitDef_eval r).mp hr).1
  exact ⟨q, hqr.trans hr_le_d, hqprf⟩

/-- Under `Consistent Peano`, no standard degree `d : Nat` satisfies `Peano ⊢ switchedAdviceCert/[↑d]`. -/
theorem switchedAdviceCert_no_standard_degree [Entailment.Consistent Peano] (d : Nat) : Peano ⊬ switchedAdviceCert/[(↑d : ClosedTerm ℒₒᵣ)] :=
  PNP.FiniteObstruction.finite_obstruction_inclusive _ d (switchedAdviceCert_forces_cutoff d)

/-- **Complete Class-Level Advice Separation (`ClassLevelPolyAdvice`):**
Degree `0` holds on `Nat`; unconditionally `Peano ⊢ ∃¹ switchedAdviceCert` and
`Heyting`/`OpenHeyting ⊢ ∼∼∃¹ ...`; yet under `[Consistent Peano]` no standard
degree `d` is `Peano`-provable and neither `Heyting` nor `OpenHeyting` proves
the existential or its double-negation stability. -/
theorem classLevelPolyAdvice_separation [Entailment.Consistent Peano] :
    switchedAdviceCert.Evalb (M := Nat) ![0] ∧ (Peano ⊢ ClassLevelPolyAdvice) ∧
    (Heyting ⊢ ∼∼(∃¹ intuitionisticReading switchedAdviceCert)) ∧ (OpenHeyting ⊢ ∼∼(∃¹ intuitionisticReading switchedAdviceCert)) ∧
    (∀ d : Nat, Peano ⊬ switchedAdviceCert/[(↑d : ClosedTerm ℒₒᵣ)]) ∧
    (Heyting ⊬ ∃¹ intuitionisticReading switchedAdviceCert) ∧ (OpenHeyting ⊬ ∃¹ intuitionisticReading switchedAdviceCert) ∧
    (Heyting ⊬ (∼∼(∃¹ intuitionisticReading switchedAdviceCert) 🡒 ∃¹ intuitionisticReading switchedAdviceCert)) ∧
    (OpenHeyting ⊬ (∼∼(∃¹ intuitionisticReading switchedAdviceCert) 🡒 ∃¹ intuitionisticReading switchedAdviceCert)) := by
  obtain ⟨hnnH, hnnOH⟩ := heyting_doubleNeg_classLevelPolyAdvice
  have hnotH : Heyting ⊬ ∃¹ intuitionisticReading switchedAdviceCert := fun hh =>
    let ⟨d, hd⟩ := (existential_iff_pa_certificate switchedAdviceCert switchedAdviceCert_supported).mp hh
    switchedAdviceCert_no_standard_degree d hd
  have hnotOH : OpenHeyting ⊬ ∃¹ intuitionisticReading switchedAdviceCert := fun ho => hnotH ((openHeyting_provable_iff _).mp ho)
  exact ⟨switchedAdviceCert_degree_zero_nat, pa_classLevelPolyAdvice, hnnH, hnnOH, switchedAdviceCert_no_standard_degree,
    hnotH, hnotOH, PNP.ObjectLogic.not_stable hnnH hnotH, PNP.ObjectLogic.not_stable hnnOH hnotOH⟩

end PNP.Pi2AdviceVsSigma2Uniform
