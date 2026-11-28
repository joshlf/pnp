import PNP.ArithmeticRawProgramSwitch
import PNP.ExistentialClockErasure
import PNP.WitnessBoundedSwitch

/-!
# `PrenexBounded` Existential-Clock Syntax for Raw-Program Switches (`PNP.RawProgramSwitchSyntax`)

This module puts two raw-program consistency-switch constructions into the
visible existential-clock `rawCert M` normal form (`∃¹ ∃¹ M` with `PrenexBounded M`)
required by `PNP.ExistentialClockErasure`, and derives their faithful and
negative-translation `Heyting` unprovability/non-stability consequences:

1. **General `𝚷ᴬ₁` normalization (`rawCertPi`, `exists_prenex_rawCert`)**:
   Whenever an arithmetic language `L` admits `𝚺ᴬ₁` positive and negative
   definitions `Lpos`, `Lneg` in `Peano`, its raw-program polynomial-time
   certificate `rawCertificate L` is `Peano`-equivalent to `rawCert (∀¹ B)` for
   a `Bounded` 4-ary matrix `B`.
2. **Part A — Original raw-program switch (`M_orig`, `orig_classical_switch`,
   `orig_faithful_consequences`, `orig_negative_consequences`)**: Applies
   `exists_prenex_rawCert` to `ArithmeticRawProgramSwitch.language` (switched
   by `leastProof`), yielding `Peano ⊢ ∃¹ (rawCert M_orig)` with no PA-provable
   standard program code `e : Nat`, and hence in `Heyting` provability of
   `∼∼∃¹` alongside unprovability of both `∃¹` and its double-negation stability
   (under `Consistent Peano`).
3. **Part B — Separate `Primrec` witness-stage raw-program switch
   (`witnessRawLanguage`, `witnessRawCert`, `M_witness`,
   `witness_faithful_consequences`, `witness_negative_consequences`)**: Builds
   a primitive-recursive language `witnessRawLanguage` switched by the
   computable witness-stage predicate `leastHitDef`, proves it is `Δ₁` in
   `Peano`, empty on `Nat` under `Consistent Peano`, and satisfies the same
   classical and intuitionistic separation over `rawCert M_witness`.

## Modeling Note

`origBoundedMatrix` and `witnessBoundedMatrix` are obtained via
`Classical.choose` from `ISigma1.exists_matrix_provable_pi` and are therefore
`noncomputable`. All non-extractability and non-stability theorems are
conditional on `[Entailment.Consistent Peano]`.
-/

namespace PNP.RawProgramSwitchSyntax
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PNP.ArithmeticCoding PNP.ArithmeticEvaluator PNP.LanguageTransport PNP.StandardRoot
open PNP.ArithmeticRawProgramDiagonal PNP.ArithmeticRawProgramSwitch PNP.BoundedTranslation PNP.ArithmeticCertificateNormalForm
open PNP.ExistentialClockErasure PNP.ReadingTranslation PNP.WitnessBoundedTrigger PNP.WitnessBoundedSwitch
open PNP.FiniteObstruction ArithmeticRectangularSolver Bounding.HierarchySymbol.Semiformula
open Semiformula (Evalb eval_substs eval_all eval_ex eval_allClosure)
open LogicalConnective.HomClass (map_and map_iff)
open LogicalConnective.Prop (and_eq iff_eq neg_eq bot_eq)

section Core
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- `𝚺ᴬ₁` definition of `¬Fast e n`: program `e` fails to halt (returns `0`) on
`testWord e n` within `2^n` steps. -/
def notFastDef : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “e n. ∃ y t, !testWordDef.val y e n ∧ !powerDef.val t n 2 ∧ !evaluateDef.val 0 e y t”
/-- `𝚺ᴬ₁` definition of `First p e n`: `n` is the least index `≥ p` at which
`Fast e n` holds. -/
def firstPositive : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “p e n. p ≤ n ∧ !fastDef.val e n ∧ ∀ j < n, (j < p ∨ !notFastDef.val e j)”
/-- `𝚺ᴬ₁` definition of `¬First p e n`. -/
def firstNegative : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “p e n. n < p ∨ !notFastDef.val e n ∨ ∃ j < n, p ≤ j ∧ !fastDef.val e j”
/-- `𝚺ᴬ₁` positive definition of the diagonalized raw-program family `Family p x`. -/
def rawFamilyPositive : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “p x. ∃ e < p, ∃ n, !firstPositive.val p e n ∧ !testWordDef.val x e n ∧ ∃ t, !powerDef.val t n 2 ∧ !evaluateDef.val 1 e x t”
/-- `𝚺ᴬ₁` negative definition of `¬Family p x`, bounding the search over `n` by
`lh x` because `testWord e n` has length strictly larger than `n`. -/
def rawFamilyNegative : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “p x. ∃ m, !lhDef.val m x ∧ ∀ e < p, ∀ n < m, (!firstNegative.val p e n ∨
    (∃ y, !testWordDef.val y e n ∧ ¬ x = y) ∨ (∃ t z, !powerDef.val t n 2 ∧ !evaluateDef.val z e x t ∧ ¬ z = 1))”

/-- Semantic characterization of `notFastDef` as `¬Fast e n` in any `𝗜𝚺₁` model. -/
@[simp] theorem notFastDef_eval (e n : V) : notFastDef.val.Evalb ![e, n] ↔ ¬Fast e n := by
  simp [notFastDef, Fast, pos_iff_ne_zero, eq_comm]
/-- Semantic characterization of `firstPositive` as `First p e n` in any `𝗜𝚺₁` model. -/
@[simp] theorem firstPositive_eval (p e n : V) : firstPositive.val.Evalb ![p, e, n] ↔ First p e n := by
  simp [firstPositive, First, or_iff_not_imp_left]; exact fun _ _ => ⟨fun h j hp hj => h j hj hp, fun h j hj hp => h j hp hj⟩
/-- Semantic characterization of `firstNegative` as `¬First p e n` in any `𝗜𝚺₁` model. -/
@[simp] theorem firstNegative_eval (p e n : V) : firstNegative.val.Evalb ![p, e, n] ↔ ¬First p e n := by
  simp [firstNegative, First, or_iff_not_imp_left, and_left_comm]
/-- Semantic characterization of `rawFamilyPositive` as `Family p x` in any `𝗜𝚺₁` model. -/
@[simp] theorem rawFamilyPositive_eval (p x : V) : rawFamilyPositive.val.Evalb ![p, x] ↔ Family p x := by
  simp [rawFamilyPositive, Family, eq_comm]
  exact exists_congr fun _ => and_congr_right fun _ => exists_congr fun _ => and_congr_right fun _ => and_congr_right fun h => by rw [h]
/-- Semantic characterization of `rawFamilyNegative` as `¬Family p x` in any `𝗜𝚺₁` model. -/
@[simp] theorem rawFamilyNegative_eval (p x : V) : rawFamilyNegative.val.Evalb ![p, x] ↔ ¬Family p x := by
  simp [rawFamilyNegative, eval_substs, or_iff_not_imp_left, not_not]
  exact ⟨fun h ⟨e, he, n, hf, hx, hv⟩ => h e he n (hx ▸ by rw [testWord_length]; exact lt_of_le_of_lt le_add_self (lt_add_one _)) hf hx (hx ▸ hv),
    fun hn e he n _ hf hx hv => hn ⟨e, he, n, hf, hx, hx ▸ hv⟩⟩

private theorem cert_eval_iff {A : ArithmeticSemisentence 1} {e c k : V} :
    (certificate relation A).Evalb ![pack e c k] ↔
      ∀ x : V, (A.Evalb ![x] → evaluate e x (c * power (WordNormalization.length x + 1) k) = 2) ∧
        (¬A.Evalb ![x] → evaluate e x (c * power (WordNormalization.length x + 1) k) = 1) := by
  simp [certificate, eval_substs, Matrix.fun_eq_vec_three, one_add_one_eq_two]
end Core

/-- `𝚷ᴬ₁` 3-ary clock-verification matrix `(k, c, e)` built from `𝚺ᴬ₁` positive
and negative language definitions `Lpos` and `Lneg`. -/
def rawCertPi (Lpos Lneg : 𝚺ᴬ₁.Semisentence 1) : 𝚷ᴬ₁.Semisentence 3 := .mkPi
  “k c e. ∀ w, ¬!packDef.val w e c k ∨ ∀ x, (¬!Lpos.val x ∨ ¬!failureDef.val w x 1) ∧ (¬!Lneg.val x ∨ ¬!failureDef.val w x 0)”

/-- Any arithmetic language `L` with `Peano`-verified `𝚺ᴬ₁` positive and
negative definitions admits a `Bounded` 4-ary matrix `B` such that
`Peano ⊢ ∀ e, rawCertificate L e ↔ rawCert (∀¹ B) e`. -/
theorem exists_prenex_rawCert (L : ArithmeticSemisentence 1) (Lpos Lneg : 𝚺ᴬ₁.Semisentence 1)
    (hL : ∀ {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* Peano] (x : M),
      (Lpos.val.Evalb ![x] ↔ L.Evalb ![x]) ∧ (Lneg.val.Evalb ![x] ↔ ¬L.Evalb ![x])) :
    ∃ B : ArithmeticSemisentence 4, Bounded B ∧ Peano ⊢ ∀¹ (rawCertificate L 🡘 rawCert (∀¹ B)) := by
  obtain ⟨A, hA⟩ := ISigma1.exists_matrix_provable_pi (rawCertPi Lpos Lneg).pi_prop
  refine ⟨A.val, bounded_of_closure A.bounded, complete.{0} Peano _ fun M _ hM => ?_⟩
  have hs := Theory.Proof.sound (Entailment.WeakerThan.pbl hA : Peano ⊢ _) hM
  simp only [Nat.reduceAdd, models_iff, eval_allClosure, map_iff, eval_all, Nat.succ_eq_add_one, iff_eq, rawCert, eval_ex] at hs ⊢
  intro e; rw [rawCertificate_eval]; refine exists_congr fun c => exists_congr fun k => ?_
  rw [← show (rawCertPi Lpos Lneg).val.Evalb ![k, c, e] ↔ ∀ x : M, A.val.Evalb ![x, k, c, e] by
      simpa [Evalb, Matrix.fun_eq_vec_four] using hs ![k, c, e], cert_eval_iff]
  simp [rawCertPi, eval_substs, Matrix.fun_eq_vec_three, Matrix.fun_eq_vec_four,
    or_iff_not_imp_left, not_not, one_add_one_eq_two, fun x => (hL x).1, fun x => (hL x).2]

private theorem transport_raw_switch {A B : ArithmeticSemisentence 1}
    (heq : Peano ⊢ ∀¹ (A 🡘 B)) (hex : Peano ⊢ ∃¹ A) (hno : ∀ e : Nat, Peano ⊬ A/[(↑e : ClosedTerm ℒₒᵣ)]) :
    (Peano ⊢ ∃¹ B) ∧ ∀ e : Nat, Peano ⊬ B/[(↑e : ClosedTerm ℒₒᵣ)] :=
  have hiff (M : Type) [ORingStructure M] (hM : M↓[ℒₒᵣ] ⊧* Peano) (x : M) : A.Evalb ![x] ↔ B.Evalb ![x] := by
    have hs := Theory.Proof.sound heq hM; simp only [models_iff, eval_all, map_iff, iff_eq] at hs; exact hs x
  ⟨(Entailment.iff_of_E <| complete.{0} Peano _ fun M _ hM => by
      simp only [models_iff, map_iff, iff_eq, eval_ex]; exact exists_congr (hiff M hM)).mp hex,
   fun e hb => hno e <| (Entailment.iff_of_E <| complete.{0} Peano _ fun M _ hM => by
      simpa [models_iff, eval_substs, Matrix.constant_eq_singleton] using hiff M hM (ORingStructure.numeral e)).mpr hb⟩

/-! ### Part A: Original `ArithmeticRawProgramSwitch.matrix` -/
/-- `𝚺ᴬ₁` positive definition of `ArithmeticRawProgramSwitch.language`. -/
noncomputable def origLanguagePositive : 𝚺ᴬ₁.Semisentence 1 := .mkSigma
  “x. ∃ n, !lhDef.val n x ∧ ∃ p <⁺ n, !leastProof.sigma.val p ∧ !rawFamilyPositive.val p x”
/-- `𝚺ᴬ₁` negative definition of `¬ArithmeticRawProgramSwitch.language`. -/
noncomputable def origLanguageNegative : 𝚺ᴬ₁.Semisentence 1 := .mkSigma
  “x. ∃ n, !lhDef.val n x ∧ ∀ p <⁺ n, (¬!leastProof.pi.val p ∨ !rawFamilyNegative.val p x)”

/-- Existence of a `Bounded` 4-ary matrix `B` with `Peano ⊢ ∀ e, ArithmeticRawProgramSwitch.matrix e ↔ rawCert (∀¹ B) e`. -/
theorem exists_orig_matrix : ∃ B : ArithmeticSemisentence 4, Bounded B ∧ Peano ⊢ ∀¹ (ArithmeticRawProgramSwitch.matrix 🡘 rawCert (∀¹ B)) :=
  exists_prenex_rawCert ArithmeticRawProgramSwitch.language origLanguagePositive origLanguageNegative fun {M} _ _ x => by
    have hpi (p : M) : leastProof.pi.val.Evalb ![p] ↔ leastProof.sigma.val.Evalb ![p] := by simp [leastProof]
    simp [ArithmeticRawProgramSwitch.language, boundedSwitched, origLanguagePositive, origLanguageNegative, eval_substs, Matrix.fun_eq_vec_two, hpi, or_iff_not_imp_left]

/-- Chosen `Bounded` 4-ary matrix for `ArithmeticRawProgramSwitch.matrix`. -/
noncomputable def origBoundedMatrix : ArithmeticSemisentence 4 := Classical.choose exists_orig_matrix
/-- `PrenexBounded` 3-ary clock matrix `∀¹ origBoundedMatrix`. -/
noncomputable def M_orig : ArithmeticSemisentence 3 := ∀¹ origBoundedMatrix
/-- `origBoundedMatrix` is syntactically `Bounded`. -/
theorem origBoundedMatrix_supported : Bounded origBoundedMatrix := (Classical.choose_spec exists_orig_matrix).1
/-- `M_orig` satisfies `PrenexBounded`. -/
theorem M_orig_supported : PrenexBounded M_orig := .universal (.matrix origBoundedMatrix_supported)
/-- `Peano` proves equivalence between `ArithmeticRawProgramSwitch.matrix` and `rawCert M_orig`. -/
theorem pa_orig_matrix_equiv : Peano ⊢ ∀¹ (ArithmeticRawProgramSwitch.matrix 🡘 rawCert M_orig) := (Classical.choose_spec exists_orig_matrix).2
/-- Classical switch transferred to `rawCert M_orig`: under `Consistent Peano`,
`Peano ⊢ ∃¹ (rawCert M_orig)` while `Peano ⊬ (rawCert M_orig)/[↑e]` for every `e : Nat`. -/
theorem orig_classical_switch [Entailment.Consistent Peano] :
    (Peano ⊢ ∃¹ (rawCert M_orig)) ∧ ∀ e : Nat, Peano ⊬ (rawCert M_orig)/[(↑e : ClosedTerm ℒₒᵣ)] :=
  transport_raw_switch pa_orig_matrix_equiv pa_solver_exists no_named_program
/-- Faithful intuitionistic consequences for `rawCert M_orig`: under `Consistent Peano`,
`Heyting` proves `∼∼∃¹` while proving neither `∃¹` nor its double-negation stability. -/
theorem orig_faithful_consequences [Entailment.Consistent Peano] :
    (Heyting ⊢ ∼∼(∃¹ (intuitionisticReading (rawCert M_orig)))) ∧ (Heyting ⊬ ∃¹ (intuitionisticReading (rawCert M_orig))) ∧
    (Heyting ⊬ (∼∼(∃¹ (intuitionisticReading (rawCert M_orig))) 🡒 ∃¹ (intuitionisticReading (rawCert M_orig)))) :=
  rawCert_faithful_consequences M_orig M_orig_supported orig_classical_switch.1 orig_classical_switch.2
/-- Negative-translation consequences for `rawCert M_orig`: under `Consistent Peano`,
`Heyting` proves `∼∼(∃¹ (rawCert M_orig)ᴺ)` while proving neither `∃¹ (rawCert M_orig)ᴺ`
nor its double-negation stability. -/
theorem orig_negative_consequences [Entailment.Consistent Peano] :
    (Heyting ⊢ ∼∼(∃¹ (rawCert M_orig)ᴺ)) ∧ (Heyting ⊬ ∃¹ (rawCert M_orig)ᴺ) ∧ (Heyting ⊬ (∼∼(∃¹ (rawCert M_orig)ᴺ) 🡒 ∃¹ (rawCert M_orig)ᴺ)) :=
  rawCert_negative_consequences M_orig orig_classical_switch.1 orig_classical_switch.2

/-! ### Part B: Separate `Primrec` Witness-Stage (`leastHitDef`) Raw-Program Switch -/
/-- External binary language switched at the least witness-stage hit `r ≤ |xs|`. -/
noncomputable def witnessRawLanguage (xs : List Bool) : Bool :=
  (List.range (xs.length + 1)).any fun r => leastHit r && PNP.RawProgramDiagonal.language r xs
/-- First-order arithmetic formula representing `witnessRawLanguage`. -/
noncomputable def witnessRawLanguageDef : ArithmeticSemisentence 1 :=
  “x. ∃ n, !lhDef.val n x ∧ ∃ r <⁺ n, !leastHitDef.val r ∧ !familyDef r x”
/-- `𝚺ᴬ₁` positive definition of `witnessRawLanguageDef`. -/
noncomputable def witnessLanguagePositive : 𝚺ᴬ₁.Semisentence 1 := .mkSigma
  “x. ∃ n, !lhDef.val n x ∧ ∃ r <⁺ n, !leastHitDef.val r ∧ !rawFamilyPositive.val r x”
/-- `𝚺ᴬ₁` negative definition of `¬witnessRawLanguageDef`. -/
noncomputable def witnessLanguageNegative : 𝚺ᴬ₁.Semisentence 1 := .mkSigma
  “x. ∃ n, !lhDef.val n x ∧ ∀ r <⁺ n, (¬!leastHitDef.val r ∨ !rawFamilyNegative.val r x)”
/-- `𝚷ᴬ₁` definition of `witnessRawLanguageDef` as `¬witnessLanguageNegative`. -/
noncomputable def witnessLanguagePi : 𝚷ᴬ₁.Semisentence 1 := .mkPi “x. ¬!witnessLanguageNegative.val x”
/-- Raw-program polynomial-time certificate `rawCertificate witnessRawLanguageDef`. -/
noncomputable def witnessRawCert : ArithmeticSemisentence 1 := rawCertificate witnessRawLanguageDef

section WitnessEval
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
/-- Semantic characterization of `witnessRawLanguageDef` in any `𝗜𝚺₁` model. -/
@[simp] theorem witnessRawLanguageDef_eval (x : V) : witnessRawLanguageDef.Evalb ![x] ↔ ∃ r : V, r ≤ lh x ∧ leastHitDef.val.Evalb ![r] ∧ Family r x := by
  simp [witnessRawLanguageDef, -leastHitDef_eval, eval_substs, Matrix.fun_eq_vec_two]
/-- Semantic agreement of `witnessLanguagePositive` with `witnessRawLanguageDef` in any `𝗜𝚺₁` model. -/
@[simp] theorem witnessLanguagePositive_eval (x : V) : witnessLanguagePositive.val.Evalb ![x] ↔ witnessRawLanguageDef.Evalb ![x] := by
  simp [witnessLanguagePositive, -leastHitDef_eval, eval_substs, Matrix.fun_eq_vec_two]
/-- Semantic agreement of `witnessLanguageNegative` with `¬witnessRawLanguageDef` in any `𝗜𝚺₁` model. -/
@[simp] theorem witnessLanguageNegative_eval (x : V) : witnessLanguageNegative.val.Evalb ![x] ↔ ¬witnessRawLanguageDef.Evalb ![x] := by
  simp [witnessLanguageNegative, -leastHitDef_eval, eval_substs, Matrix.fun_eq_vec_two, or_iff_not_imp_left]
/-- Whenever `r` is the unique `leastHitDef` in `V`, `witnessRawLanguageDef`
coincides with `Family r` on every `x : V` (because every `x ∈ Family r` has
`r ≤ lh x`). -/
theorem witnessRawLanguage_at_least {r : V} (hr : leastHitDef.val.Evalb ![r]) (x : V) : witnessRawLanguageDef.Evalb ![x] ↔ Family r x := by
  rw [witnessRawLanguageDef_eval]
  exact ⟨fun ⟨_, _, hs, hx⟩ => leastHit_unique hs hr ▸ hx,
    by rintro ⟨e, he, n, hfirst, rfl, heval⟩; exact ⟨r, by rw [testWord_length]; exact hfirst.1.trans (le_add_self.trans le_self_add), hr, e, he, n, hfirst, rfl, heval⟩⟩
/-- When `V` contains no PA contradiction proof, `witnessRawLanguageDef` is empty on `V`. -/
theorem witnessRawLanguage_without_hit (h : ¬∃ p : V, Proof Peano p (⌜(⊥ : ArithmeticSentence)⌝ : V)) (x : V) : ¬witnessRawLanguageDef.Evalb ![x] :=
  fun hx => ((witnessRawLanguageDef_eval x).mp hx).elim fun r hr => h (exists_hit_iff_proof.mp ⟨r, ((leastHitDef_eval r).mp hr.2.1).1⟩)
end WitnessEval

/-- `Peano` proves that `witnessRawLanguageDef` is `Δ₁` (equivalent to both
`witnessLanguagePositive` and `witnessLanguagePi`). -/
theorem pa_witnessRawLanguage_delta1 : Peano ⊢ ∀¹
    ((witnessRawLanguageDef 🡘 witnessLanguagePositive.val) ⋏ (witnessRawLanguageDef 🡘 witnessLanguagePi.val)) :=
  complete.{0} Peano _ fun _ _ _ => by
    simp only [witnessLanguagePi, Fin.Fin1.eq_one, Fin.isValue, Rewriting.subst1_bvar0_eq, val_mkPi, models_iff,
      eval_all, Nat.succ_eq_add_one, Nat.reduceAdd, map_and, map_iff, witnessLanguagePositive_eval, iff_eq,
      LogicalConnective.HomClass.map_neg, witnessLanguageNegative_eval, neg_eq, not_not, and_eq, and_self, implies_true]

/-- `witnessRawLanguage` is primitive recursive as a binary language `List Bool → Bool`. -/
theorem witnessRawLanguage_primrec : Primrec witnessRawLanguage := by
  have hr : PrimrecRel (fun (xs : List Bool) (r : Nat) => leastHit r = true ∧ PNP.RawProgramDiagonal.language r xs = true) :=
    (Primrec.eq.comp (leastHit_primrec.comp Primrec.snd) (Primrec.const true)).and
      (Primrec.eq.comp (PNP.RawProgramDiagonal.language_primrec.comp Primrec.snd Primrec.fst) (Primrec.const true))
  exact (PrimrecPred.exists_lt' (Primrec.nat_add.comp Primrec.list_length (Primrec.const 1)) hr).decide.of_eq
    fun xs => Bool.eq_iff_iff.mpr (by simp only [witnessRawLanguage, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq])

/-- External-to-internal correspondence: `witnessRawLanguage xs = true` iff
`witnessRawLanguageDef` holds of `encodeWord xs` in `Nat`. -/
theorem witnessRawLanguage_correspondence (xs : List Bool) :
    witnessRawLanguage xs = true ↔ witnessRawLanguageDef.Evalb ![encodeWord (V := Nat) xs] := by
  rw [witnessRawLanguageDef_eval]
  simp only [witnessRawLanguage, List.any_eq_true, List.mem_range, Bool.and_eq_true, encodeWord_length, ← leastHit_iff,
    ← familyDef_eval, family_external, Nat.lt_succ_iff, Arithmetic.le_def, Nat.le_iff_lt_or_eq, or_comm]; simp

/-- Under `Consistent Peano`, `witnessRawLanguageDef` is false on every standard `x : Nat`. -/
theorem witnessRawLanguageDef_nat_empty [Entailment.Consistent Peano] (x : Nat) : ¬witnessRawLanguageDef.Evalb ![x] :=
  witnessRawLanguage_without_hit ((standard_consistent Peano).mpr inferInstance) x
/-- Under `Consistent Peano`, `witnessRawLanguage` is the constant-`false` language on `List Bool`. -/
theorem witnessRawLanguage_empty [Entailment.Consistent Peano] (xs : List Bool) : witnessRawLanguage xs = false :=
  Bool.eq_false_iff.mpr fun h => witnessRawLanguageDef_nat_empty _ ((witnessRawLanguage_correspondence xs).mp h)

/-- `Peano` proves `∃¹ witnessRawCert` by case-splitting inside an arbitrary
model `M` on whether `M` contains a PA contradiction proof. -/
theorem pa_witnessRawCert_exists : Peano ⊢ ∃¹ witnessRawCert := complete.{0} Peano _ fun M _ hM => by
  simp only [models_iff, eval_ex, witnessRawCert]
  by_cases h : ∃ p : M, Proof Peano p (⌜(⊥ : ArithmeticSentence)⌝ : M)
  · obtain ⟨r, hr⟩ := exists_leastHit h; obtain ⟨e, he⟩ := raw_solver_exists (V := M) r
    exact ⟨e, (rawCertificate_eval _ _).mpr ⟨1, 1, cert_eval_iff.mpr fun x => by simpa only [witnessRawLanguage_at_least hr, power_one, one_mul] using he x⟩⟩
  · obtain ⟨e, he⟩ : ∃ e : M, (rawCertificate emptyLanguage).Evalb ![e] := by
      simpa only [models_iff, eval_ex, Matrix.constant_eq_singleton, baseline] using
        Theory.Proof.sound ArithmeticRawProgramSwitch.pa_baseline_solvable hM
    obtain ⟨c, k, hck⟩ := (rawCertificate_eval _ _).mp he
    exact ⟨e, (rawCertificate_eval _ _).mpr ⟨c, k, cert_eval_iff.mpr fun x => by
      simpa only [emptyLanguage, Evalb, LogicalConnective.HomClass.map_bot, bot_eq, witnessRawLanguage_without_hit h] using cert_eval_iff.mp hck x⟩⟩

/-- Any named standard decider `e : Nat` for `witnessRawLanguageDef` forces a PA
contradiction proof (if one exists) to have code `≤ e`, because `Family r`
diagonalizes against every program `< r` at every polynomial clock. -/
theorem named_witnessRawCert_forces_cutoff (e : Nat) : Peano ⊢ witnessRawCert/[(↑e : ClosedTerm ℒₒᵣ)] 🡒 (someProof 🡒 boundedProofLE e) :=
  complete.{0} Peano _ fun M _ _ => by
    simp [models_iff, witnessRawCert, someProof_eval, boundedProofLE_eval, eval_substs, -witnessRawLanguageDef_eval, -rawCertificate_eval]
    intro he p hp; let m : M := ORingStructure.numeral e
    obtain ⟨c, k, hck⟩ := (rawCertificate_eval _ m).mp he; obtain ⟨r, hr⟩ := exists_leastHit ⟨p, hp⟩
    have hbound : r ≤ m := by
      by_contra hn; exact defeats_all_clocks r m c k (lt_of_not_ge hn) fun x => by simpa only [witnessRawLanguage_at_least hr] using cert_eval_iff.mp hck x
    obtain ⟨q, hqr, hq⟩ := hit_implies_proof r ((leastHitDef_eval r).mp hr).1; exact ⟨q, hqr.trans hbound, hq⟩

/-- Under `Consistent Peano`, `Peano` proves `witnessRawCert/[↑e]` for no standard `e : Nat`. -/
theorem no_named_witnessRawCert [Entailment.Consistent Peano] (e : Nat) : Peano ⊬ witnessRawCert/[(↑e : ClosedTerm ℒₒᵣ)] :=
  finite_obstruction_inclusive _ e (named_witnessRawCert_forces_cutoff e)
/-- Classical raw-program switch for `witnessRawCert` under `Consistent Peano`. -/
theorem witness_raw_switch [Entailment.Consistent Peano] :
    (Peano ⊢ ∃¹ witnessRawCert) ∧ ∀ e : Nat, Peano ⊬ witnessRawCert/[(↑e : ClosedTerm ℒₒᵣ)] := ⟨pa_witnessRawCert_exists, no_named_witnessRawCert⟩

/-- Existence of a `Bounded` 4-ary matrix `B` with `Peano ⊢ ∀ e, witnessRawCert e ↔ rawCert (∀¹ B) e`. -/
theorem exists_witness_matrix : ∃ B : ArithmeticSemisentence 4, Bounded B ∧ Peano ⊢ ∀¹ (witnessRawCert 🡘 rawCert (∀¹ B)) :=
  exists_prenex_rawCert witnessRawLanguageDef witnessLanguagePositive witnessLanguageNegative fun x => ⟨witnessLanguagePositive_eval x, witnessLanguageNegative_eval x⟩
/-- Chosen `Bounded` 4-ary matrix for `witnessRawCert`. -/
noncomputable def witnessBoundedMatrix : ArithmeticSemisentence 4 := Classical.choose exists_witness_matrix
/-- `PrenexBounded` 3-ary clock matrix `∀¹ witnessBoundedMatrix`. -/
noncomputable def M_witness : ArithmeticSemisentence 3 := ∀¹ witnessBoundedMatrix
/-- `witnessBoundedMatrix` is syntactically `Bounded`. -/
theorem witnessBoundedMatrix_supported : Bounded witnessBoundedMatrix := (Classical.choose_spec exists_witness_matrix).1
/-- `M_witness` satisfies `PrenexBounded`. -/
theorem M_witness_supported : PrenexBounded M_witness := .universal (.matrix witnessBoundedMatrix_supported)
/-- `Peano` proves equivalence between `witnessRawCert` and `rawCert M_witness`. -/
theorem pa_witness_matrix_equiv : Peano ⊢ ∀¹ (witnessRawCert 🡘 rawCert M_witness) := (Classical.choose_spec exists_witness_matrix).2
/-- Classical switch transferred to `rawCert M_witness` under `Consistent Peano`. -/
theorem witness_classical_switch [Entailment.Consistent Peano] :
    (Peano ⊢ ∃¹ (rawCert M_witness)) ∧ ∀ e : Nat, Peano ⊬ (rawCert M_witness)/[(↑e : ClosedTerm ℒₒᵣ)] :=
  transport_raw_switch pa_witness_matrix_equiv pa_witnessRawCert_exists no_named_witnessRawCert
/-- Faithful intuitionistic consequences for `rawCert M_witness`: under
`Consistent Peano`, `Heyting` proves `∼∼∃¹` while proving neither `∃¹` nor its
double-negation stability. -/
theorem witness_faithful_consequences [Entailment.Consistent Peano] :
    (Heyting ⊢ ∼∼(∃¹ (intuitionisticReading (rawCert M_witness)))) ∧ (Heyting ⊬ ∃¹ (intuitionisticReading (rawCert M_witness))) ∧
    (Heyting ⊬ (∼∼(∃¹ (intuitionisticReading (rawCert M_witness))) 🡒 ∃¹ (intuitionisticReading (rawCert M_witness)))) :=
  rawCert_faithful_consequences M_witness M_witness_supported witness_classical_switch.1 witness_classical_switch.2
/-- Negative-translation consequences for `rawCert M_witness` under `Consistent Peano`. -/
theorem witness_negative_consequences [Entailment.Consistent Peano] :
    (Heyting ⊢ ∼∼(∃¹ (rawCert M_witness)ᴺ)) ∧ (Heyting ⊬ ∃¹ (rawCert M_witness)ᴺ) ∧ (Heyting ⊬ (∼∼(∃¹ (rawCert M_witness)ᴺ) 🡒 ∃¹ (rawCert M_witness)ᴺ)) :=
  rawCert_negative_consequences M_witness witness_classical_switch.1 witness_classical_switch.2

end PNP.RawProgramSwitchSyntax
