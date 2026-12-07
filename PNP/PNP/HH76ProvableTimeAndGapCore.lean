/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SlowProgram
import PNP.SATCertificate
import Foundation.FirstOrder.Incompleteness.Examples

/-!
# Provable Polynomial Time and Runtime Independence (`PNP.HH76ProvableTimeAndGapCore`)

This module formalizes provably polynomial-time computation `ProvP(T)` relative to first-order
arithmetic theories `T` (`Peano` and consistent extensions `T ⊇ 𝗜𝚺₁`), Hartmanis–Hopcroft '76
runtime independence (`M_F`), and Hartmanis '79 provable-time soundness and diagonalization gaps:

* J. Hartmanis and J. E. Hopcroft, *"Independence results in computer science"*, *SIGACT News*
  **8**(4):13–24 (1976), `doi:10.1145/1008335.1008336`.
* Juris Hartmanis, *"Relations between diagonalization, proof systems, and complexity gaps"*,
  *Theoretical Computer Science* **8**(2):239–253 (1979), `doi:10.1016/0304-3975(79)90047-1`
  (preliminary STOC '77, `doi:10.1145/800105.803412`).

## Main Sections and Results

1. **Provable Polynomial-Time Complexity (`ProvablePolyProg`, `ProvablePolyLangPres`):**
   Defines arithmetic time bounds (`timeBound`, `polyTimeSentence`) for `BinaryMachine` programs,
   proves that explicit numeral time bounds (`T ⊢ timeBound/[↑e, ↑c, ↑k]`) yield `PolyTimeCode e`
   under `[Entailment.Consistent T]`, and proves that full existential polynomial-time
   provability (`ProvablePolyProg T e`, `ProvablePolyLangPres T Φ`) yields genuine `PolyTimeCode e`
   and `SATCertificate.InP` under `[ℕ↓[ℒₒᵣ] ⊧* T]`.
2. **HH '76 Runtime-Independent Machine `M_F` (`mfProgram`, `mfCode`):**
   Constructs a concrete `BinaryMachine.Program` `mfProgram` (`mfCode`) that searches for a
   `Peano` proof of `⊥` up to input length `|x|` (halting in `O(|x|)` register steps and
   quadratic `c_mf_nat * (|x| + 1)^2` tape steps when none is found, yet delaying `2^(|x| + 1)`
   steps when one is found), proves `Peano ⊢ polyTimeSentence mfCode 🡘 Peano.consistent.val`,
   and derives two-sided runtime independence `(Peano ⊬ polyTimeSentence mfCode) ∧
   (Peano ⊬ ∼polyTimeSentence mfCode)`.
3. **Why Bare Consistency Is Insufficient (`Peano ∪ Peano.Incon` Counterexamples):**
   Shows that `T_incon := Peano ∪ Peano.Incon` satisfies `Entailment.Consistent T_incon`, yet
   breaks two-sided `M_F` runtime independence (`T_incon ⊢ ∼polyTimeSentence mfCode`), falsely
   certifies polynomial time for a `Nat`-diverging proof-search machine `divOnConCode`, and falsely
   certifies polynomial time for a non-`InP` presented language `phiBad`.

## Modeling Scope

`mfProgram` achieves `O(|x|)` register-machine step complexity and quadratic `c_mf_nat * (|x| + 1)^2`
single-tape `BinaryMachine` step complexity on `Nat`; both bounds are polynomial and explicitly
distinguished.
-/

namespace PNP.HH76ProvableTimeAndGapCore

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open Bounding.HierarchySymbol
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PNP.ReifiedPartrec PNP.ComputablePeanoProof PNP.PrimitiveProofPredicate
open PNP.ArithmeticCoding PNP.ArithmeticEvaluator PNP.ArithmeticPowerLaws
open PNP.ArithmeticRegisterExecution PNP.WordNormalization PNP.HFSWordTable
open PNP.BinaryBlock PNP.RegisterMachineBlock
open PNP.SlowProgram
open Semiformula (Evalb eval_substs eval_rew eval_ex eval_all eval_operator)
open LogicalConnective (HomClass)
open LogicalConnective.HomClass (map_iff map_imply map_and map_neg)
open LogicalConnective.Prop (iff_eq arrow_eq and_eq neg_eq)
open Matrix (comp₁ comp₂ comp₃ comp₄ cons_val_zero cons_val_one cons_val_succ constant_eq_singleton)
open Semiterm (val_operator val_bvar)

local instance (priority := high) {V : Type*} [ORingStructure V] : Nonempty V := ⟨0⟩

section FastH
set_option linter.unusedSectionVars false
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
private abbrev HPred (Γ : SigmaPiDelta) {k : Nat} (P : (Fin k → V) → Prop) :=
  (Bounding.HierarchySymbol.mk (ℬ := ℬ[<, ℒₒᵣ]) Γ 1).Definable P
private abbrev S1Fun {k : Nat} (f : (Fin k → V) → V) := 𝚺ᴬ₁.DefinableFunction f
private abbrev fv := @DefinableFunction.var
private abbrev fc := @DefinableFunction.const
private abbrev f1 := @DefinableFunction₁.comp
private abbrev f2 := @DefinableFunction₂.comp
private abbrev pA := @Definable.and
private abbrev pO := @Definable.or
private abbrev pI := @Definable.imp
private abbrev pAll := @Definable.all
private abbrev pBall := @Definable.arithmetic_ball_lt
private theorem pE {Γ : SigmaPiDelta} {k : Nat} {a b : (Fin k → V) → V} :
    S1Fun a → S1Fun b → HPred Γ (fun v => a v = b v) := DefinableRel.comp DefinableRel.eq
private theorem pNE {Γ : SigmaPiDelta} {k : Nat} {a b : (Fin k → V) → V}
    (ha : S1Fun a) (hb : S1Fun b) :
    HPred Γ (fun v => a v ≠ b v) := Definable.not (pE ha hb)
private theorem pL {Γ : SigmaPiDelta} {k : Nat} {a b : (Fin k → V) → V} :
    S1Fun a → S1Fun b → HPred Γ (fun v => a v < b v) := DefinableRel.comp DefinableRel.lt
private theorem pD2 {Γ : SigmaPiDelta} {k : Nat} {P : V → V → Prop} [h : 𝚫ᴬ₁-Relation[V] P]
    {a b : (Fin k → V) → V} : S1Fun a → S1Fun b → HPred Γ (fun v => P (a v) (b v)) :=
  DefinableRel.comp h.of_deltaOne
local instance : 𝚺ᴬ₁-Function₁[V] (π₁ ·) := (inferInstance : 𝚺ᴬ₀-Function₁[V] (π₁ ·) via pi₁Def).to_definable.of_zero
local instance : 𝚺ᴬ₁-Function₁[V] (π₂ ·) := (inferInstance : 𝚺ᴬ₀-Function₁[V] (π₂ ·) via pi₂Def).to_definable.of_zero
end FastH

/-! ### 1. Provable Polynomial-Time Complexity (`ProvablePolyProg` & `ProvablePolyLangPres`) -/

/-- Binary word type `List Bool`. -/
abbrev Word := List Bool

/-- Arithmetic sentence asserting that `BinaryMachine` program code `e` halts on every input `x`
within some polynomial clock `c * (|x| + 1)^k`. -/
def polyTimeSentence (e : Nat) : ArithmeticSentence :=
  ∃¹ ∃¹ (timeBound/[(↑e : Semiterm ℒₒᵣ Empty 2), #1, #0])

/-- Semisentence `polyTimeFormula(e)` asserting `∃ c k, timeBound(e, c, k)`. -/
def polyTimeFormula : ArithmeticSemisentence 1 :=
  ∃¹ ∃¹ (timeBound/[#2, #1, #0])

/-- Exact polynomial-time halting of `BinaryMachine` code `e` on `Nat`. -/
def PolyTimeCode (e : Nat) : Prop :=
  ∃ c k : Nat, ∀ xs : Word, PNP.BinaryMachine.evalCode e xs (c * (xs.length + 1) ^ k) ≠ none

/-- Exact `P`-decider relation for `BinaryMachine` code `e` and binary language `L`. -/
def PolyTimeDeciderCode (e : Nat) (L : Word → Bool) : Prop :=
  ∃ c k : Nat, ∀ xs : Word, PNP.BinaryMachine.evalCode e xs (c * (xs.length + 1) ^ k) = some (L xs)

/-- Existential provable polynomial-time complexity `ProvP_prog(T)` for program code `e`. -/
def ProvablePolyProg (T : ArithmeticTheory) (e : Nat) : Prop :=
  T ⊢ polyTimeSentence e

/-- Explicit-degree provable polynomial-time complexity for program code `e`. -/
def ExplicitProvablePolyProg (T : ArithmeticTheory) (e : Nat) : Prop :=
  ∃ c k : Nat, T ⊢ timeBound/[(↑e : ClosedTerm ℒₒᵣ), ↑c, ↑k]

/-- Arithmetic sentence asserting that program code `e` outputs `2` (`some true`) iff `Φ(x)` holds
at every input `x` when running within `c * (|x| + 1)^k` steps. -/
def langSpecCorrect (Φ : ArithmeticSemisentence 1) (e c k : Nat) : ArithmeticSentence :=
  “∀ x, ∃ l p, !WordNormalization.lengthDef.val l x ∧ !powerDef.val p ↑k (l + 1) ∧
    ((!evaluateDef.val 2 ↑e x (↑c * p) ↔ !Φ x) ∧
     (!evaluateDef.val 1 ↑e x (↑c * p) ↔ ¬!Φ x))”

/-- Language-presentation class `ProvP(T)` on arithmetic specifications `Φ`: there exist standard
program `(e, c, k)` `T`-provably deciding `Φ` within polynomial time `c * (|x| + 1)^k`. -/
def ProvablePolyLangPres (T : ArithmeticTheory) (Φ : ArithmeticSemisentence 1) : Prop :=
  ∃ e c k : Nat, T ⊢ langSpecCorrect Φ e c k ⋏ timeBound/[(↑e : ClosedTerm ℒₒᵣ), ↑c, ↑k]

/-- Standard-`Nat` semantics `langOf Φ` for a 1-ary arithmetic specification `Φ`. -/
noncomputable def langOf (Φ : ArithmeticSemisentence 1) : Word → Bool :=
  haveI := Classical.propDecidable
  fun xs => decide (Φ.Evalb (M := Nat) ![encodeWordNat xs])

/-- Presented `P` membership for an arithmetic language specification `Φ`. -/
def InPLangPres (Φ : ArithmeticSemisentence 1) : Prop :=
  SATCertificate.InP (langOf Φ)

private theorem fin2_eq {α : Type*} {f g : Fin 2 → α} (h0 : f 0 = g 0) (h1 : f 1 = g 1) : f = g :=
  funext (Fin.cases h0 (Fin.cases h1 fun i => i.elim0))

private theorem fin3_eq {α : Type*} {f g : Fin 3 → α}
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2) : f = g :=
  funext (Fin.cases h0 (Fin.cases h1 (Fin.cases h2 fun i => i.elim0)))

private theorem val_closed_num {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (n : Nat) :
    Semiterm.val (M := V) ![] Empty.elim (↑n : ClosedTerm ℒₒᵣ) = (n : V) := by
  simp [numeral_eq_natCast]

private theorem power_natCast {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (m k : Nat) :
    power (V := V) (m : V) (k : V) = ((m ^ k : Nat) : V) := by
  induction k with
  | zero => simp [power_zero]
  | succ k ih => rw [Nat.cast_add, Nat.cast_one, power_succ, ih, Nat.pow_succ, Nat.cast_mul, mul_comm]

private theorem op_add {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] (w : Fin 2 → V) :
    (Semiterm.Operator.Add.add (L := ℒₒᵣ)).val w = w 0 + w 1 := by
  rw [Matrix.fun_eq_vec_two w]; simp

private theorem op_mul {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] (w : Fin 2 → V) :
    (Semiterm.Operator.Mul.mul (L := ℒₒᵣ)).val w = w 0 * w 1 := by
  rw [Matrix.fun_eq_vec_two w]; simp

private theorem op_num {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] (n : Nat) (w : Fin 0 → V) :
    (Semiterm.Operator.numeral ℒₒᵣ n).val w = (n : V) := by
  rw [Matrix.empty_eq w]; simp [numeral_eq_natCast]

/-- Semantic characterization of instantiated `timeBound/[↑e, ↑c, ↑k]` in any `IΣ₁` model. -/
theorem models_timeBound_subst3 {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    (e c k : Nat) :
    (V↓[ℒₒᵣ] ⊧ timeBound/[(↑e : ClosedTerm ℒₒᵣ), ↑c, ↑k]) ↔
      ∀ x : V, evaluate (e : V) x ((c : V) * power (WordNormalization.length x + 1) (k : V)) ≠ 0 := by
  have hv : (Semiterm.val (M := V) ![] Empty.elim ∘
      ⇑(Rew.subst ![(↑e : ClosedTerm ℒₒᵣ), ↑c, ↑k]) ∘ Semiterm.bvar) = ![(e : V), (c : V), (k : V)] :=
    fin3_eq (val_closed_num e) (val_closed_num c) (val_closed_num k)
  simp only [models_iff, Rewriting.subst, eval_rew, hv, Empty.eq_elim]
  exact runsWithin_eval (e : V) (c : V) (k : V)

/-- Semantic characterization of `langSpecCorrect Φ e c k` in any `IΣ₁` model. -/
theorem models_langSpecCorrect {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    (Φ : ArithmeticSemisentence 1) (e c k : Nat) :
    (V↓[ℒₒᵣ] ⊧ langSpecCorrect Φ e c k) ↔
      ∀ x : V,
        (evaluate (e : V) x ((c : V) * power (WordNormalization.length x + 1) (k : V)) = 2 ↔
          Φ.Evalb ![x]) ∧
        (evaluate (e : V) x ((c : V) * power (WordNormalization.length x + 1) (k : V)) = 1 ↔
          ¬Φ.Evalb ![x]) := by
  refine Iff.trans (b := ∀ x : V,
      ∃ l p : V, l = WordNormalization.length x ∧ p = power (l + 1) (k : V) ∧
        (((2 : V) = evaluate (e : V) x ((c : V) * p) ↔ Φ.Evalb ![x]) ∧
         ((1 : V) = evaluate (e : V) x ((c : V) * p) ↔ ¬Φ.Evalb ![x])))
    (by
      simp only [langSpecCorrect, models_iff, eval_all, eval_ex, map_and, map_iff, HomClass.map_neg,
        eval_substs, and_eq, iff_eq, neg_eq, WordNormalization.length_defined.iff,
        power_defined.iff, evaluate_defined.iff, Evalb]
      simp [numeral_eq_natCast]) ?_
  refine forall_congr' fun x => ⟨?_, ?_⟩
  · rintro ⟨l, p, rfl, rfl, h1, h2⟩
    exact ⟨⟨fun he => h1.mp he.symm, fun hφ => (h1.mpr hφ).symm⟩,
      ⟨fun he => h2.mp he.symm, fun hφ => (h2.mpr hφ).symm⟩⟩
  · intro h
    refine ⟨WordNormalization.length x, power (WordNormalization.length x + 1) (k : V), rfl, rfl, ?_, ?_⟩
    · exact ⟨fun he => h.1.mp he.symm, fun hφ => (h.1.mpr hφ).symm⟩
    · exact ⟨fun he => h.2.mp he.symm, fun hφ => (h.2.mpr hφ).symm⟩

private theorem models_polyTimeSentence {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    (e : Nat) :
    (V↓[ℒₒᵣ] ⊧ polyTimeSentence e) ↔
      ∃ c k : V, ∀ x : V, evaluate (e : V) x (c * power (WordNormalization.length x + 1) k) ≠ 0 := by
  simp only [polyTimeSentence, models_iff, eval_ex, Rewriting.subst, eval_rew, Empty.eq_elim]
  refine exists_congr fun c => exists_congr fun k => ?_
  have hv : (Semiterm.val (M := V) ![k, c] Empty.elim ∘
      ⇑(Rew.subst ![(↑e : Semiterm ℒₒᵣ Empty 2), #1, #0]) ∘ Semiterm.bvar) = ![(e : V), c, k] :=
    fin3_eq (by simp [numeral_eq_natCast]) rfl rfl
  simp only [hv]
  exact runsWithin_eval (e : V) c k

private theorem nat_eval_timeBound_iff (e c k : Nat) (xs : Word) :
    evaluate (V := Nat) (e : Nat) (encodeWordNat xs)
      ((c : Nat) * power (WordNormalization.length (encodeWordNat xs) + 1) (k : Nat)) ≠ 0 ↔
      PNP.BinaryMachine.evalCode e xs (c * (xs.length + 1) ^ k) ≠ none := by
  have hlen : (WordNormalization.length (V := Nat) (encodeWordNat xs) : Nat) = xs.length := by
    simp [encodeWordNat_eq, WordNormalization.length_encodeWord]
  have hpow : power (V := Nat) (WordNormalization.length (encodeWordNat xs) + 1) k = (xs.length + 1) ^ k := by
    rw [power_nat, hlen]
  have hev : evaluate (V := Nat) e (encodeWordNat xs) (c * (xs.length + 1) ^ k) =
      Encodable.encode (PNP.BinaryMachine.evalCode e xs (c * (xs.length + 1) ^ k)) := by
    simpa [encodeWordNat_eq] using
      PNP.ArithmeticCorrespondence.evaluate_code_encodeWord e xs (c * (xs.length + 1) ^ k)
  rw [hpow, show ((c : Nat) * (xs.length + 1) ^ k) = c * (xs.length + 1) ^ k from rfl, hev]
  cases h : PNP.BinaryMachine.evalCode e xs (c * (xs.length + 1) ^ k) with
  | none => simp [Encodable.encode]
  | some b => cases b <;> simp [Encodable.encode]

private theorem polyTimeFormula_eval {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (e : V) :
    polyTimeFormula.Evalb ![e] ↔
      ∃ c k : V, ∀ x : V, evaluate e x (c * power (WordNormalization.length x + 1) k) ≠ 0 := by
  unfold polyTimeFormula
  simp only [Evalb, eval_ex, Rewriting.subst, eval_rew, Empty.eq_elim]
  refine exists_congr fun c => exists_congr fun k => ?_
  have hv : (Semiterm.val (M := V) (![k, c, e] : Fin 3 → V) Empty.elim ∘
      ⇑(Rew.subst (L := ℒₒᵣ) ![#2, #1, #0]) ∘ Semiterm.bvar) = ![e, c, k] :=
    fin3_eq rfl rfl rfl
  simp only [hv]
  exact runsWithin_eval e c k

/-- Any explicit `(c, k)` time bound provable in `T` yields existential provable poly-time in `T`. -/
theorem explicitProvablePolyProg_imp_provablePolyProg (T : ArithmeticTheory) [𝗜𝚺₁ ⪯ T] {e : Nat}
    (h : ExplicitProvablePolyProg T e) : ProvablePolyProg T e := by
  rcases h with ⟨c, k, hc⟩
  refine complete.{0} T _ fun M _ hM => ?_
  have hI : M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := ModelsTheory.of_provably_subtheory M 𝗜𝚺₁ T inferInstance
  have hm := (models_timeBound_subst3 (V := M) e c k).mp (Theory.Proof.sound hc hM)
  exact (models_polyTimeSentence (V := M) e).mpr ⟨(c : M), (k : M), hm⟩

/-- If an arithmetic theory `T ⊇ 𝗜𝚺₁` is consistent and proves `timeBound/[↑e, ↑c, ↑k]` for standard
numerals `(c, k)`, then program `e` actually halts within `c * (|x| + 1)^k` steps on `Nat`. -/
theorem explicitProvablePolyProg_imp_polyTimeCode (T : ArithmeticTheory) [Entailment.Consistent T]
    [𝗜𝚺₁ ⪯ T] {e : Nat} (h : ExplicitProvablePolyProg T e) : PolyTimeCode e := by
  rcases h with ⟨c, k, hc⟩
  refine ⟨c, k, fun xs => ?_⟩
  intro hnone
  have hzero : evaluate (V := Nat) e (encodeWordNat xs) (c * (xs.length + 1) ^ k) = 0 := by
    by_contra hnz
    have hpow : power (V := Nat) (WordNormalization.length (encodeWordNat xs) + 1) k = (xs.length + 1) ^ k := by
      have hl : (WordNormalization.length (V := Nat) (encodeWordNat xs) : Nat) = xs.length := by
        simp [encodeWordNat_eq, WordNormalization.length_encodeWord]
      rw [power_nat, hl]
    exact ((nat_eval_timeBound_iff e c k xs).mp (hpow ▸ hnz)) hnone
  let σ : ArithmeticSentence :=
    “!evaluateDef.val 0 !!(↑e) !!(↑(encodeWordNat xs)) (!!(↑c) * !!(↑((xs.length + 1) ^ k)))”
  have hσ_sig : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 σ := by simp [σ]
  have hσ_nat : ℕ↓[ℒₒᵣ] ⊧ σ := by
    simpa [σ, models_iff, numeral_eq_natCast] using hzero.symm
  have hσ_I : (𝗜𝚺₁ : ArithmeticTheory) ⊢ σ := sigma_one_completeness hσ_sig hσ_nat
  have hσ_T : T ⊢ σ := Entailment.WeakerThan.pbl hσ_I
  have hbot : T ⊢ ⊥ := complete.{0} T _ fun M _ hM => by
    have hI : M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := ModelsTheory.of_provably_subtheory M 𝗜𝚺₁ T inferInstance
    have ht1 := (models_timeBound_subst3 (V := M) e c k).mp (Theory.Proof.sound hc hM)
    have ht2 := Theory.Proof.sound hσ_T hM
    simp only [σ, models_iff, eval_substs] at ht2
    have hlen : WordNormalization.length (V := M) ((encodeWordNat xs : Nat) : M) = ((xs.length : Nat) : M) := by
      rw [encodeWordNat_cast (V := M) xs]
      exact WordNormalization.length_encodeWord (V := M) xs
    have hpow : power (V := M) (WordNormalization.length ((encodeWordNat xs : Nat) : M) + 1) (k : M) =
        (((xs.length + 1) ^ k : Nat) : M) := by
      rw [hlen, ← Nat.cast_one, ← Nat.cast_add]; exact power_natCast (xs.length + 1) k
    have hneq := ht1 ((encodeWordNat xs : Nat) : M)
    rw [hpow] at hneq
    have hev : (0 : M) = evaluate (e : M) ((encodeWordNat xs : Nat) : M)
        ((c : M) * (((xs.length + 1) ^ k : Nat) : M)) := by
      simpa [evaluate_defined.iff, numeral_eq_natCast, Nat.cast_mul] using ht2
    exact hneq hev.symm
  exact (Entailment.consistent_iff_unprovable_bot.mp inferInstance) hbot

/-- Standard-model soundness (`[ℕ↓[ℒₒᵣ] ⊧* T]`): existential provable polynomial time in `T`
implies genuine polynomial-time halting `PolyTimeCode e` on `Nat`. -/
theorem provablePolyProg_imp_polyTimeCode (T : ArithmeticTheory) [hNat : ℕ↓[ℒₒᵣ] ⊧* T] [𝗜𝚺₁ ⪯ T]
    {e : Nat} (h : ProvablePolyProg T e) : PolyTimeCode e := by
  have hs := (models_polyTimeSentence (V := Nat) e).mp (Theory.Proof.sound h hNat)
  obtain ⟨c, k, hck⟩ := hs
  refine ⟨c, k, fun xs => (nat_eval_timeBound_iff e c k xs).mp ?_⟩
  simpa [natCast_nat] using hck (encodeWordNat xs)

/-- Standard-model soundness for presented languages: `ProvablePolyLangPres T Φ` implies
`InPLangPres Φ` (`SATCertificate.InP (langOf Φ)`) under `[ℕ↓[ℒₒᵣ] ⊧* T]`. -/
theorem provablePolyLangPres_imp_inP (T : ArithmeticTheory) [hNat : ℕ↓[ℒₒᵣ] ⊧* T] [𝗜𝚺₁ ⪯ T]
    {Φ : ArithmeticSemisentence 1} (h : ProvablePolyLangPres T Φ) : InPLangPres Φ := by
  classical
  rcases h with ⟨e, c, k, hp⟩
  have hsound := Theory.Proof.sound hp hNat
  have ⟨hsound_left, _⟩ : (ℕ↓[ℒₒᵣ] ⊧ langSpecCorrect Φ e c k) ∧
      (ℕ↓[ℒₒᵣ] ⊧ timeBound/[(↑e : ClosedTerm ℒₒᵣ), ↑c, ↑k]) := by
    simpa [models_iff] using hsound
  have hcorr := (models_langSpecCorrect (V := Nat) Φ e c k).mp hsound_left
  refine ⟨PNP.BinaryMachine.decodeProgram e, c, k, fun xs => ?_⟩
  have hlen : WordNormalization.length (V := Nat) (encodeWordNat xs) = xs.length := by
    simp [encodeWordNat_eq, WordNormalization.length_encodeWord]
  have hpow : power (V := Nat) (xs.length + 1) k = (xs.length + 1) ^ k := power_nat _ _
  have hx := hcorr (encodeWordNat xs)
  simp only [natCast_nat, hlen, hpow] at hx
  have hev_eq : evaluate (V := Nat) e (encodeWordNat xs) (c * (xs.length + 1) ^ k) =
      Encodable.encode (PNP.BinaryMachine.evalCode e xs (c * (xs.length + 1) ^ k)) := by
    simpa [encodeWordNat_eq] using
      PNP.ArithmeticCorrespondence.evaluate_code_encodeWord e xs (c * (xs.length + 1) ^ k)
  change PNP.BinaryMachine.evalCode e xs (c * (xs.length + 1) ^ k) = some (langOf Φ xs)
  by_cases hphi : Φ.Evalb (M := Nat) ![encodeWordNat xs]
  · have h2 : evaluate (V := Nat) e (encodeWordNat xs) (c * (xs.length + 1) ^ k) = 2 :=
      hx.1.mpr hphi
    rw [hev_eq] at h2
    have hres : PNP.BinaryMachine.evalCode e xs (c * (xs.length + 1) ^ k) = some true :=
      Encodable.encode_injective h2
    simpa [langOf, hphi] using hres
  · have h1 : evaluate (V := Nat) e (encodeWordNat xs) (c * (xs.length + 1) ^ k) = 1 :=
      hx.2.mpr hphi
    rw [hev_eq] at h1
    have hres : PNP.BinaryMachine.evalCode e xs (c * (xs.length + 1) ^ k) = some false :=
      Encodable.encode_injective h1
    simpa [langOf, hphi] using hres

/-- Specialization to `Peano`: `ProvablePolyProg Peano e → PolyTimeCode e`. -/
theorem provablePolyProg_peano_subset_polyTimeCode {e : Nat} (h : ProvablePolyProg Peano e) :
    PolyTimeCode e :=
  provablePolyProg_imp_polyTimeCode Peano h

/-! ### 2. HH '76 Runtime-Independent Machine `M_F` (`mfProgram`, `mfCode`) -/

/-- Register-machine delay gadget computing `2 ^ (n + 1)` into `R₆` and counting down to `0`,
taking at least `2 ^ (n + 1)` register steps whenever entered with `R₁ = n` and `R₄..R₉ = 0`. -/
def expDelay2Prog : RawRegProg :=
  seqProg (incNProg 2 4)
    (seqProg (seqProg (copyProg 1 5 7) (incProg 5))
      (seqProg (incProg 6)
        (seqProg (whilePos 5 (seqProg (mulProg 6 4 8 7 9) (seqProg (clearProg 6) (moveAdd 8 6))))
          (clearProg 6))))

/-- Well-formedness of `expDelay2Prog` over `R ≥ 10` registers. -/
theorem wf_expDelay2Prog {R : Nat} (hR : 10 ≤ R) : WFProg R expDelay2Prog :=
  wf_seq (wf_incN 2 (by omega))
    (wf_seq (wf_seq (wf_copy (s := 1) (d := 5) (t := 7) (by omega) (by omega) (by omega)) (wf_inc (by omega)))
      (wf_seq (wf_inc (by omega))
        (wf_seq (wf_whilePos (by omega)
          (wf_seq (wf_mul (ra := 6) (rb := 4) (rd := 8) (cnt := 7) (tmp := 9)
            (by omega) (by omega) (by omega) (by omega) (by omega))
            (wf_seq (wf_clear (by omega)) (wf_moveAdd (by omega) (by omega)))))
          (wf_clear (by omega)))))

section ExpDelayExec
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

private noncomputable def expDelayStV (E r2 k : V) : V :=
  regSet 9 0 (regSet 8 0 (regSet 7 0 (regSet 6 (power 2 k) (regSet 5 (E - k) r2))))

private theorem expDelayStV_definable (E r2 : V) : 𝚺ᴬ₁-Function₁[V] (expDelayStV E r2) :=
  show S1Fun (V := V) (fun v : Fin 1 → V =>
      regSet 9 0 (regSet 8 0 (regSet 7 0 (regSet 6 (power 2 (v 0)) (regSet 5 (E - v 0) r2))))) from
    f2 (fc 0) (f2 (fc 0) (f2 (fc 0) (f2 (f2 (fc 2) (fv 0)) (f2 (f2 (fc E) (fv 0)) (fc r2)))))

private theorem expDelay2Prog_execV {R : Nat} (hR : 10 ≤ R) (regs : V)
    (hz : ∀ i, 4 ≤ i → i < 10 → regGet i regs = 0) :
    let n := regGet 1 regs
    ∃ u regs', power 2 (n + 1) ≤ u ∧ BlockExecV R expDelay2Prog regs u regs' := by
  let n := regGet 1 regs
  let E := n + 1
  let P := power 2 E
  have hi4 := incNProg_execV (R := R) (j := 4) 2 (by omega) regs
  have hg4 : regGet 4 regs = 0 := hz 4 (by decide) (by decide)
  rw [hg4, zero_add] at hi4
  let r1 := regSet 4 2 regs
  obtain ⟨u_cp, hc⟩ := copyProg_execV (R := R) (s := 1) (d := 5) (t := 7)
    (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) r1
  have hg1_r1 : regGet 1 r1 = n := by dsimp only [r1]; rw [regGet_regSet_ne (by decide)]
  have hg7_r1 : regGet 7 r1 = 0 := by
    dsimp only [r1]; rw [regGet_regSet_ne (by decide)]; exact hz 7 (by decide) (by decide)
  rw [hg1_r1] at hc
  have hnoop7 : regSet 7 (0 : V) (regSet 5 n r1) = regSet 5 n r1 := by
    have h7' : regGet 7 (regSet 5 n r1) = 0 := by rw [regGet_regSet_ne (by decide)]; exact hg7_r1
    simpa [h7'] using regSet_self_eq 7 (regSet 5 n r1)
  rw [hnoop7] at hc
  have hi5 := incProg_execV (R := R) (j := 5) (by omega) (regSet 5 n r1)
  rw [regGet_regSet_self] at hi5
  have hph2_raw := seqProg_execV (wf_copy (s := 1) (d := 5) (t := 7) (by omega) (by omega) (by omega)) hc hi5
  let r3 := regSet 5 E r1
  have hph2 : BlockExecV R (seqProg (copyProg 1 5 7) (incProg 5)) r1 (u_cp + 1) r3 := by
    simpa [r3, E, regSet_overwrite] using hph2_raw
  have hi6 := incProg_execV (R := R) (j := 6) (by omega) r3
  have hg6_r3 : regGet 6 r3 = 0 := by
    dsimp only [r3, r1]; rw [regGet_regSet_ne (by decide), regGet_regSet_ne (by decide)]
    exact hz 6 (by decide) (by decide)
  rw [hg6_r3, zero_add] at hi6
  let r4 := regSet 6 1 r3
  let st : V → V := expDelayStV E r3
  have hst_def : 𝚺ᴬ₁-Function₁[V] st := expDelayStV_definable E r3
  obtain ⟨upow, _, hpow_ex⟩ := whilePos_loop_execV (R := R) (j := 5)
    (B := seqProg (mulProg 6 4 8 7 9) (seqProg (clearProg 6) (moveAdd 8 6)))
    (by omega) st E
    (fun k hk => ⟨by
      dsimp only [st, expDelayStV]
      rw [regGet_regSet_ne (by decide : 5 ≠ 9), regGet_regSet_ne (by decide : 5 ≠ 8),
        regGet_regSet_ne (by decide : 5 ≠ 7), regGet_regSet_ne (by decide : 5 ≠ 6), regGet_regSet_self]
      exact ne_of_gt (tsub_pos_of_lt hk), by
      have hg5_st : regGet 5 (st k) = E - k := by
        dsimp only [st, expDelayStV]
        rw [regGet_regSet_ne (by decide : 5 ≠ 9), regGet_regSet_ne (by decide : 5 ≠ 8),
          regGet_regSet_ne (by decide : 5 ≠ 7), regGet_regSet_ne (by decide : 5 ≠ 6), regGet_regSet_self]
      rw [hg5_st, Arithmetic.sub_sub]
      let rk := regSet 5 (E - (k + 1)) (st k)
      obtain ⟨_, hm⟩ := mulProg_execV (R := R) (ra := 6) (rb := 4) (rd := 8) (cnt := 7) (tmp := 9)
        (by omega) (by omega) (by omega) (by omega) (by omega)
        (by decide) (by decide) (by decide) rk
      have hg6_rk : regGet 6 rk = power 2 k := by
        dsimp only [rk, st, expDelayStV]; simp [regGet_regSet_eq]
      have hg4_rk : regGet 4 rk = 2 := by
        dsimp only [rk, st, expDelayStV, r3, r1]; simp [regGet_regSet_eq]
      rw [hg6_rk, hg4_rk] at hm
      let rm := regSet 9 0 (regSet 7 0 (regSet 8 (power 2 k * 2) rk))
      have hclr6 := clearProg_execV (R := R) (j := 6) (by omega) rm
      have hg6_rm : regGet 6 rm = power 2 k := by
        dsimp only [rm]; simp [regGet_regSet_eq, hg6_rk]
      rw [hg6_rm] at hclr6
      obtain ⟨_, _, hmv⟩ := moveAdd_execV (R := R) (s := 8) (d := 6) (by omega) (by omega) (by decide)
        (regSet 6 0 rm)
      have hg8_rm0 : regGet 8 (regSet 6 0 rm) = power 2 (k + 1) := by
        dsimp only [rm]; simp [regGet_regSet_eq, power_succ, mul_comm]
      have hg6_rm0 : regGet 6 (regSet 6 0 rm) = 0 := regGet_regSet_self _ _ _
      rw [hg8_rm0, hg6_rm0, zero_add] at hmv
      have hbody := seqProg_execV (wf_mul (ra := 6) (rb := 4) (rd := 8) (cnt := 7) (tmp := 9)
        (by omega) (by omega) (by omega) (by omega) (by omega)) hm
        (seqProg_execV (wf_clear (by omega)) hclr6 hmv)
      have heq : regSet 8 0 (regSet 6 (power 2 (k + 1)) (regSet 6 0 rm)) = st (k + 1) := by
        apply regs_eq_of_drop_eq 10
        · simp only [rm, rk, st, expDelayStV, regDrop_regSet_of_lt (by decide : 9 < 10),
            regDrop_regSet_of_lt (by decide : 8 < 10), regDrop_regSet_of_lt (by decide : 7 < 10),
            regDrop_regSet_of_lt (by decide : 6 < 10), regDrop_regSet_of_lt (by decide : 5 < 10)]
        · intro i hi
          rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 by omega)
            with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [rm, rk, st, expDelayStV, regGet_regSet_eq]
      exact ⟨_, heq ▸ hbody⟩⟩)
    (by dsimp only [st, expDelayStV]; simp [regGet_regSet_eq, tsub_self])
  have hs0 : st 0 = r4 := by
    apply regs_eq_of_drop_eq 10
    · simp only [st, expDelayStV, r4, regDrop_regSet_of_lt (by decide : 9 < 10),
        regDrop_regSet_of_lt (by decide : 8 < 10), regDrop_regSet_of_lt (by decide : 7 < 10),
        regDrop_regSet_of_lt (by decide : 6 < 10), regDrop_regSet_of_lt (by decide : 5 < 10)]
    · intro i hi
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 by omega)
        with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [st, expDelayStV, r4, r3, r1, regGet_regSet_eq, tsub_zero] <;>
        first | exact (hz 7 (by decide) (by decide)).symm
              | exact (hz 8 (by decide) (by decide)).symm
              | exact (hz 9 (by decide) (by decide)).symm
  rw [hs0] at hpow_ex
  have hcnt := clearProg_execV (R := R) (j := 6) (by omega) (st E)
  have hg6_stE : regGet 6 (st E) = P := by
    dsimp only [st, expDelayStV, P]; simp [regGet_regSet_eq]
  rw [hg6_stE] at hcnt
  have hfull := seqProg_execV (wf_incN 2 (by omega)) hi4
    (seqProg_execV (wf_seq (wf_copy (s := 1) (d := 5) (t := 7) (by omega) (by omega) (by omega))
      (wf_inc (by omega))) hph2
      (seqProg_execV (wf_inc (by omega)) hi6
        (seqProg_execV (wf_whilePos (by omega)
          (wf_seq (wf_mul (ra := 6) (rb := 4) (rd := 8) (cnt := 7) (tmp := 9)
            (by omega) (by omega) (by omega) (by omega) (by omega))
            (wf_seq (wf_clear (by omega)) (wf_moveAdd (by omega) (by omega)))))
          hpow_ex hcnt)))
  refine ⟨_, _, ?_, hfull⟩
  exact le_trans le_self_add (le_trans le_add_self (le_trans le_add_self (le_trans le_add_self le_add_self)))

end ExpDelayExec

/-- Parameterized fuel-metered HH '76 runtime-independent register machine over `(ast, φ₀)`. -/
def mfRegProgAux (ast : PrimrecAST) (φ₀ : Nat) : Nat × RawRegProg :=
  let (rS, pS) := searchASTProg ast φ₀
  let rTot := rS + 10
  let off := setupSlowProg.length
  let pcDelay := off + 3 * pS.length
  let pcHalt := pcDelay + expDelay2Prog.length
  (rTot, setupSlowProg ++ meterProg rS off pcDelay pcHalt pS ++
    retargetProg pcDelay pcHalt expDelay2Prog ++ [mkHalt])

/-- Parameterized compiled `BinaryMachine.Program` for `mfRegProgAux`. -/
def mfProgramAux (ast : PrimrecAST) (φ₀ : Nat) : PNP.BinaryMachine.Program :=
  compileUnboundedProg (mfRegProgAux ast φ₀).1 (mfRegProgAux ast φ₀).2 false

/-- Parameterized Gödel code `Encodable.encode (mfProgramAux ast φ₀)`. -/
def mfCodeAux (ast : PrimrecAST) (φ₀ : Nat) : Nat :=
  Encodable.encode (mfProgramAux ast φ₀)

/-- Parameterized quadratic `BinaryMachine` coefficient for `mfProgramAux`. -/
def cMfNatAux (ast : PrimrecAST) (φ₀ : Nat) : Nat :=
  96 * ((mfRegProgAux ast φ₀).1 + 8) + 1

/-- Fuel-metered HH '76 runtime-independent register machine: runs `searchASTProg checkProofPeanoAST 13`
for at most `|x|` simulated register steps; if a `Peano` proof of `⊥` is found by step `|x|`, runs
`expDelay2Prog` taking `≥ 2 ^ (|x| + 1)` steps, and otherwise halts immediately in `≤ 6 * |x| + 2`
register steps. -/
def mfRegProg : Nat × RawRegProg :=
  mfRegProgAux checkProofPeanoAST 13

/-- Compiled `BinaryMachine.Program` realizing the HH '76 runtime-independent machine `M_F`. -/
def mfProgram : PNP.BinaryMachine.Program :=
  mfProgramAux checkProofPeanoAST 13

/-- Numerical Gödel code `Encodable.encode mfProgram` of `M_F`. -/
def mfCode : Nat := mfCodeAux checkProofPeanoAST 13

/-- Quadratic `BinaryMachine` time-bound coefficient for `mfProgram` on `Nat` under `Consistent Peano`. -/
def c_mf_nat : Nat := cMfNatAux checkProofPeanoAST 13

section MFExecution
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

@[simp] private theorem mf_push10_zeros (v0 v1 v2 : V) :
    push10 v0 v1 v2 (0 : V) 0 0 0 0 0 0 0 = ⟪v0, ⟪v1, ⟪v2, 0⟫⟫⟫ := by
  simp [push10]

@[simp] private theorem mf_regGet_push10_add10 (j : Nat) (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 sub : V) :
    regGet (j + 10) (push10 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 sub) = regGet j sub := by
  simp [push10, regGet]

@[simp] private theorem mf_regSet_push10_add10 (j : Nat) (val v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 sub : V) :
    regSet (j + 10) val (push10 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 sub) =
      push10 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 (regSet j val sub) := by
  simp [push10, regSet]

private theorem mf_slotTgtV_natCast (len off pcDelay q : Nat) :
    slotTgtV (V := V) len off pcDelay (q : V) = (slotTgt len off pcDelay q : V) := by
  unfold slotTgtV slotTgt
  by_cases hq : q < len
  · have hqV : (q : V) < (len : V) := by exact_mod_cast hq
    simp [hq, hqV]
  · have hqV : ¬ ((q : V) < (len : V)) := by exact_mod_cast hq
    simp [hq, hqV]

private noncomputable def mfMeterCfgV (len off pcDelay : Nat) (n k c : V) : V :=
  ⟪slotTgtV len off pcDelay (π₁ c), push10 0 n (n - k) k 0 0 0 0 0 0 (π₂ c)⟫

private instance mfMeterCfgV_definable (len off pcDelay : Nat) (n : V) :
    𝚺ᴬ₁-Function₂[V] (mfMeterCfgV len off pcDelay n) :=
  show S1Fun (V := V) (fun v : Fin 2 → V =>
      ⟪slotTgtV len off pcDelay (π₁ (v 1)),
        ⟪0, ⟪n, ⟪n - v 0, ⟪v 0, ⟪0, ⟪0, ⟪0, ⟪0, ⟪0, ⟪0, π₂ (v 1)⟫⟫⟫⟫⟫⟫⟫⟫⟫⟫⟫) from
    f2 (f1 (f1 (fv 1)))
      (f2 (fc 0) (f2 (fc n) (f2 (f2 (fc n) (fv 0)) (f2 (fv 0) (f2 (fc 0) (f2 (fc 0)
        (f2 (fc 0) (f2 (fc 0) (f2 (fc 0) (f2 (fc 0) (f1 (fv 1))))))))))))

private theorem mf_installedAt_zero_of_wf {P B : RawRegProg} {r : Nat} (hwf : WFProg r B)
    (hlen : B.length ≤ P.length) (hpre : ∀ k < B.length, P[k]? = B[k]?) :
    InstalledAt P 0 B.length B := by
  refine ⟨hlen, by simpa using hlen, fun k hk => ?_⟩
  rw [Nat.zero_add, hpre k hk, List.getElem?_eq_getElem hk, Option.map_some]
  congr 1
  obtain ⟨_, _, h3, h4⟩ := hwf B[k] (List.getElem_mem hk)
  rcases hins : B[k] with ⟨op, na, nb⟩
  rw [hins] at h3 h4
  dsimp only [retargetInstr, mapTgt] at h3 h4 ⊢
  ext <;> dsimp only <;> split_ifs <;> omega

private theorem mf_inst_search_iter_aux (bInit bIter tail : RawRegProg) :
    InstalledAt (bInit ++ retargetProg bInit.length (bInit.length + bIter.length) bIter ++ tail)
      bInit.length (bInit.length + bIter.length) bIter := by
  refine ⟨by simp, by simp, fun k hk => ?_⟩
  rw [List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left, List.getElem?_append_left (by simp [hk])]
  simp [retargetProg, hk]

private theorem mf_installed_setup (ast : PrimrecAST) (φ₀ : Nat) :
    InstalledAt (mfRegProgAux ast φ₀).2 0 setupSlowProg.length setupSlowProg :=
  mf_installedAt_zero_of_wf (wf_setupSlow (R := (searchASTProg ast φ₀).1 + 10) (by omega))
    (by dsimp only [mfRegProgAux]; simp)
    fun _ hk => by
      dsimp only [mfRegProgAux]
      rw [List.append_assoc, List.append_assoc, List.getElem?_append_left hk]

private theorem mf_installed_delay (ast : PrimrecAST) (φ₀ : Nat) :
    let (_, pS) := searchASTProg ast φ₀
    let pcDelay := setupSlowProg.length + 3 * pS.length
    InstalledAt (mfRegProgAux ast φ₀).2 pcDelay (pcDelay + expDelay2Prog.length) expDelay2Prog := by
  dsimp only [mfRegProgAux]
  let rS := (searchASTProg ast φ₀).1
  let pS := (searchASTProg ast φ₀).2
  let off := setupSlowProg.length
  let pcDelay := off + 3 * pS.length
  have hlen : (setupSlowProg ++ meterProg rS off pcDelay (pcDelay + expDelay2Prog.length) pS).length = pcDelay := by
    simp [pcDelay, off]
  have h := mf_inst_search_iter_aux
    (setupSlowProg ++ meterProg rS off pcDelay (pcDelay + expDelay2Prog.length) pS) expDelay2Prog [mkHalt]
  rwa [hlen] at h

private theorem meterProgAux_get' (rS len off pcDelay pcHalt : Nat)
    (k₀ : Nat) (ps : RawRegProg) (j : Nat) (hj : j < ps.length) (r : Nat) (hr : r < 3) :
    GetElem?.getElem? (meterProgAux rS len off pcDelay pcHalt k₀ ps) (3 * j + r) =
      GetElem?.getElem? (meterSlot rS len off pcDelay pcHalt (k₀ + j) ps[j]) r := by
  induction ps generalizing k₀ j with
  | nil => exact absurd hj (Nat.not_lt_zero _)
  | cons ins rest ih =>
    cases j with
    | zero =>
      simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero, meterProgAux]
      rw [List.getElem?_append_left (by rw [meterSlot_length]; exact hr)]
      rfl
    | succ j =>
      have hj' : j < rest.length := Nat.lt_of_succ_lt_succ hj
      rw [show 3 * (j + 1) + r = 3 + (3 * j + r) by omega]
      simp only [meterProgAux]
      rw [List.getElem?_append_right (by rw [meterSlot_length]; omega), meterSlot_length,
        Nat.add_sub_cancel_left, ih (k₀ + 1) j hj', Nat.add_right_comm]
      rfl

private theorem mf_meter_get (ast : PrimrecAST) (φ₀ : Nat) {pc : Nat}
    (hpc : pc < (searchASTProg ast φ₀).2.length) {r : Nat} (hr : r < 3) :
    let rS := (searchASTProg ast φ₀).1
    let pS := (searchASTProg ast φ₀).2
    let off := setupSlowProg.length
    let pcDelay := off + 3 * pS.length
    let pcHalt := pcDelay + expDelay2Prog.length
    GetElem?.getElem? (mfRegProgAux ast φ₀).2 (off + 3 * pc + r) =
      GetElem?.getElem? (meterSlot rS pS.length off pcDelay pcHalt pc pS[pc]) r := by
  dsimp only [mfRegProgAux]
  let rS := (searchASTProg ast φ₀).1
  let pS := (searchASTProg ast φ₀).2
  let off := setupSlowProg.length
  let pcDelay := off + 3 * pS.length
  let pcHalt := pcDelay + expDelay2Prog.length
  rw [show off + 3 * pc + r = off + (3 * pc + r) by omega,
    List.append_assoc, List.append_assoc,
    List.getElem?_append_right (Nat.le_add_right off _), Nat.add_sub_cancel_left,
    List.getElem?_append_left (by simp [meterProg]; omega),
    meterProg, meterProgAux_get' rS pS.length off pcDelay pcHalt 0 pS pc hpc r hr, Nat.zero_add]

private theorem mf_halt_get (ast : PrimrecAST) (φ₀ : Nat) :
    let pS := (searchASTProg ast φ₀).2
    let pcHalt := setupSlowProg.length + 3 * pS.length + expDelay2Prog.length
    (mfRegProgAux ast φ₀).2[pcHalt]? = some mkHalt := by
  dsimp only [mfRegProgAux]
  let rS := (searchASTProg ast φ₀).1
  let pS := (searchASTProg ast φ₀).2
  let off := setupSlowProg.length
  let pcDelay := off + 3 * pS.length
  let pcHalt := pcDelay + expDelay2Prog.length
  have hlen : (setupSlowProg ++ meterProg rS off pcDelay pcHalt pS ++
      retargetProg pcDelay pcHalt expDelay2Prog).length = pcHalt := by
    simp [pcHalt, pcDelay, off]; omega
  rw [List.getElem?_append_right (by rw [hlen]), hlen, Nat.sub_self]
  rfl

private theorem mf_init_to_meterV (ast : PrimrecAST) (φ₀ : Nat) (n : V) :
    let pS := (searchASTProg ast φ₀).2
    let rTot := (mfRegProgAux ast φ₀).1
    let off := setupSlowProg.length
    let pcDelay := off + 3 * pS.length
    ∃ u_set : V, u_set ≤ 3 * n + 1 ∧
      RegExecV rTot (mfRegProgAux ast φ₀).2 (initCfgV rTot n) u_set
        (mfMeterCfgV pS.length off pcDelay n 0 0) := by
  let rS := (searchASTProg ast φ₀).1
  let pS := (searchASTProg ast φ₀).2
  let off := setupSlowProg.length
  let pcDelay := off + 3 * pS.length
  have hrTot : (mfRegProgAux ast φ₀).1 = rS + 10 := rfl
  have hpS_pos : 0 < pS.length := by dsimp only [pS, searchASTProg]; simp
  obtain ⟨u_set, hu_set, hset_b⟩ := setupSlowProg_execV (R := (mfRegProgAux ast φ₀).1) (by omega) n
  have hset := installedAt_execV (mf_installed_setup ast φ₀) hset_b
  have hent_set : entryAt 0 off setupSlowProg = 0 := by
    unfold entryAt; dsimp only [off, setupSlowProg]; simp
  have hinit_eq : initCfgV (mfRegProgAux ast φ₀).1 n = ⟪0, ⟪n, 0⟫⟫ := by
    have h0 : (mfRegProgAux ast φ₀).1 ≠ 0 := by omega
    simp [initCfgV, initRegsV, h0]
  have hm0 : mfMeterCfgV pS.length off pcDelay n 0 0 =
      ⟪(off : V), regSet 0 0 (regSet 1 n (regSet 2 n ⟪n, 0⟫))⟫ := by
    have hpc0 : slotTgtV (V := V) pS.length off pcDelay (π₁ (0 : V)) = (off : V) := by
      rw [pi₁_zero, show (0 : V) = ((0 : Nat) : V) from rfl, mf_slotTgtV_natCast]
      simp [slotTgt, hpS_pos]
    dsimp only [mfMeterCfgV]
    rw [hpc0, pi₂_zero, tsub_zero, mf_push10_zeros]
    simp [regSet, pi₁_zero, pi₂_zero]
  rw [hent_set, Nat.cast_zero, ← hinit_eq, ← hm0] at hset
  exact ⟨u_set, hu_set, hset⟩

private theorem mf_meter_stepV (ast : PrimrecAST) (φ₀ : Nat) {n k c : V} (hk : k < n)
    (hact : regStepOptV (searchASTProg ast φ₀).1 (searchASTProg ast φ₀).2 c ≠ 0) :
    let rS := (searchASTProg ast φ₀).1
    let pS := (searchASTProg ast φ₀).2
    let off := setupSlowProg.length
    let pcDelay := off + 3 * pS.length
    RegExecV (mfRegProgAux ast φ₀).1 (mfRegProgAux ast φ₀).2
      (mfMeterCfgV pS.length off pcDelay n k c) (1 + (1 + 1))
      (mfMeterCfgV pS.length off pcDelay n (k + 1) (regNextV rS pS c)) := by
  let rS := (searchASTProg ast φ₀).1
  let pS := (searchASTProg ast φ₀).2
  let off := setupSlowProg.length
  let pcDelay := off + 3 * pS.length
  let pcHalt := pcDelay + expDelay2Prog.length
  have hrTot : (mfRegProgAux ast φ₀).1 = rS + 10 := rfl
  rcases regStepOptV_pc_cases rS pS c with ⟨pc, hpc, hpc_eq⟩ | h0
  · have hc : c = ⟪(pc : V), π₂ c⟫ := by rw [← hpc_eq, pair_unpair]
    have hluS : regStepOptV rS pS c = execInstrOptV rS pS[pc] (π₂ c) := by
      conv_lhs => rw [hc]
      rw [regStepOptV_lookup_nat, List.getElem?_eq_getElem hpc]
    rcases hins : pS[pc] with ⟨op, na, nb⟩
    have hf : instrHalts rS op = false := by
      cases hh : instrHalts rS op
      · rfl
      · rw [hluS, hins, execInstrOptV] at hact; simp [hh] at hact
    have hslot_pc : slotTgtV pS.length off pcDelay (π₁ c) = ((off + 3 * pc : Nat) : V) := by
      rw [hpc_eq, mf_slotTgtV_natCast]; simp [slotTgt, hpc]
    have hg0 : (mfRegProgAux ast φ₀).2[off + 3 * pc]? = some (mkDec 2 pcHalt (off + 3 * pc + 1)) := by
      have h := mf_meter_get ast φ₀ hpc (r := 0) (by decide)
      dsimp only at h
      rw [Nat.add_zero, hins] at h
      simpa [meterSlot, rS, pS, off, pcDelay, pcHalt, hf] using h
    have hg1 : (mfRegProgAux ast φ₀).2[off + 3 * pc + 1]? = some (mkInc 3 (off + 3 * pc + 2)) := by
      have h := mf_meter_get ast φ₀ hpc (r := 1) (by decide)
      dsimp only at h
      rw [hins] at h
      simpa [meterSlot, rS, pS, off, pcDelay, pcHalt, hf] using h
    have hg2 : (mfRegProgAux ast φ₀).2[off + 3 * pc + 2]? =
        some (op + 20, (slotTgt pS.length off pcDelay na, slotTgt pS.length off pcDelay nb)) := by
      have h := mf_meter_get ast φ₀ hpc (r := 2) (by decide)
      dsimp only at h
      rw [hins] at h
      simpa [meterSlot, rS, pS, off, pcDelay, pcHalt, hf] using h
    let regs0 := push10 0 n (n - k) k 0 0 0 0 0 0 (π₂ c)
    let regs1 := push10 0 n (n - (k + 1)) k 0 0 0 0 0 0 (π₂ c)
    let regs2 := push10 0 n (n - (k + 1)) (k + 1) 0 0 0 0 0 0 (π₂ c)
    have hs1 : RegExecV (mfRegProgAux ast φ₀).1 (mfRegProgAux ast φ₀).2
        ⟪((off + 3 * pc : Nat) : V), regs0⟫ 1 ⟪((off + 3 * pc + 1 : Nat) : V), regs1⟫ := by
      apply RegExecV.step
      rw [regStepOptV_lookup_nat, hg0]
      have hnz2 : regGet 2 regs0 ≠ 0 := by
        dsimp only [regs0, push10]; simp only [regGet, pi₁_pair, pi₂_pair]
        exact ne_of_gt (tsub_pos_of_lt hk)
      have hupd2 : regSet 2 (regGet 2 regs0 - 1) regs0 = regs1 := by
        dsimp only [regs0, regs1, push10]
        simp [regGet, regSet, Arithmetic.sub_sub]
      have hfd : instrHalts (mfRegProgAux ast φ₀).1 (2 * 2 + 2) = false := by
        rw [instrHalts_eq_false_iff]; omega
      simp only [mkDec] at *; simp [execInstrOptV, hfd, hnz2, hupd2]
    have hs2 : RegExecV (mfRegProgAux ast φ₀).1 (mfRegProgAux ast φ₀).2
        ⟪((off + 3 * pc + 1 : Nat) : V), regs1⟫ 1 ⟪((off + 3 * pc + 2 : Nat) : V), regs2⟫ := by
      apply RegExecV.step
      rw [regStepOptV_lookup_nat, hg1]
      have hupd3 : regSet 3 (regGet 3 regs1 + 1) regs1 = regs2 := by
        dsimp only [regs1, regs2, push10]; simp [regGet, regSet]
      have hfi : instrHalts (mfRegProgAux ast φ₀).1 (2 * 3 + 1) = false := by
        rw [instrHalts_eq_false_iff]; omega
      simp only [mkInc] at *; simp [execInstrOptV, hfi, hupd3]
    have hs3 : RegExecV (mfRegProgAux ast φ₀).1 (mfRegProgAux ast φ₀).2
        ⟪((off + 3 * pc + 2 : Nat) : V), regs2⟫ 1
        (mfMeterCfgV pS.length off pcDelay n (k + 1) (regNextV rS pS c)) := by
      apply RegExecV.step
      rw [regStepOptV_lookup_nat, hg2]
      have hf20 : instrHalts (mfRegProgAux ast φ₀).1 (op + 20) = false := by
        rw [instrHalts_eq_false_iff]; rw [instrHalts_eq_false_iff] at hf; omega
      have hdiv20 : (op + 20 - 1) / 2 = (op - 1) / 2 + 10 := by
        rw [instrHalts_eq_false_iff] at hf; omega
      have hmod20 : (op + 20) % 2 = op % 2 := by omega
      unfold regNextV
      rw [hluS, hins]
      dsimp only [execInstrOptV]
      simp only [hf, hf20, Bool.false_eq_true, ↓reduceIte, hdiv20, hmod20]
      by_cases hm : op % 2 = 1
      · simp [hm, regs2, mfMeterCfgV, mf_slotTgtV_natCast]
      · simp only [hm, ↓reduceIte, regs2, mf_regGet_push10_add10]
        by_cases hz : regGet ((op - 1) / 2) (π₂ c) = 0 <;>
          simp [hz, mfMeterCfgV, mf_slotTgtV_natCast]
    have hcfg0 : mfMeterCfgV pS.length off pcDelay n k c = ⟪((off + 3 * pc : Nat) : V), regs0⟫ := by
      dsimp only [mfMeterCfgV, regs0]; rw [hslot_pc]
    dsimp only; rw [hcfg0]
    exact hs1.trans (hs2.trans hs3)
  · exact absurd h0 hact

private theorem mf_meter_runV (ast : PrimrecAST) (φ₀ : Nat) {n m : V} (hmn : m ≤ n)
    (hact : ∀ u < m, regStepOptV (searchASTProg ast φ₀).1 (searchASTProg ast φ₀).2
      (regRunCfgV (searchASTProg ast φ₀).1 (searchASTProg ast φ₀).2 0 u) ≠ 0) :
    let rS := (searchASTProg ast φ₀).1
    let pS := (searchASTProg ast φ₀).2
    let off := setupSlowProg.length
    let pcDelay := off + 3 * pS.length
    regRunCfgV (mfRegProgAux ast φ₀).1 (mfRegProgAux ast φ₀).2
        (mfMeterCfgV pS.length off pcDelay n 0 0) (3 * m) =
      mfMeterCfgV pS.length off pcDelay n m (regRunCfgV rS pS 0 m) := by
  let rS := (searchASTProg ast φ₀).1
  let pS := (searchASTProg ast φ₀).2
  let off := setupSlowProg.length
  let pcDelay := off + 3 * pS.length
  have hcfg_def : 𝚺ᴬ₁-Function₂[V] (mfMeterCfgV pS.length off pcDelay n) :=
    mfMeterCfgV_definable pS.length off pcDelay n
  have hloop : ∀ k : V, m < k ∨
      regRunCfgV (mfRegProgAux ast φ₀).1 (mfRegProgAux ast φ₀).2
          (mfMeterCfgV pS.length off pcDelay n 0 0) (3 * k) =
        mfMeterCfgV pS.length off pcDelay n k (regRunCfgV rS pS 0 k) := by
    intro k
    induction k using ISigma1.sigma1_succ_induction
    · exact pO (pL (fc m) (fv 0))
        (pE (f2 (fc (mfMeterCfgV pS.length off pcDelay n 0 0)) (f2 (fc 3) (fv 0)))
          (f2 (fv 0) (f2 (fc (0 : V)) (fv 0))))
    case zero => exact Or.inr (by simp)
    case succ k ih =>
      by_cases hk : k < m
      · right
        rcases ih with hgt | hrun
        · exact False.elim ((not_lt_of_ge (le_of_lt hk)) hgt)
        · have hst := mf_meter_stepV ast φ₀ (lt_of_lt_of_le hk hmn) (hact k hk)
          dsimp only at hst
          rw [show 3 * (k + 1) = 3 * k + (1 + (1 + 1)) by ring,
            regRunCfgV_add, hrun, hst.1, regRunCfgV_succ]
      · exact Or.inl (lt_succ_iff_le.mpr (le_of_not_gt hk))
  rcases hloop m with hgt | hrun
  · exact False.elim (Arithmetic.lt_irrefl m hgt)
  · exact hrun

/-- Parameterized linear timeout branch for `mfRegProgAux`. -/
theorem mfRegProgAux_timeoutV (ast : PrimrecAST) (φ₀ : Nat) (n : V)
    (hact : ∀ u ≤ n, regStepOptV (searchASTProg ast φ₀).1 (searchASTProg ast φ₀).2
      (regRunCfgV (searchASTProg ast φ₀).1 (searchASTProg ast φ₀).2 0 u) ≠ 0) :
    ∃ T_reg : V, T_reg ≤ 6 * n + 2 ∧
      RegHaltsInV (mfRegProgAux ast φ₀).1 (mfRegProgAux ast φ₀).2
        (initCfgV (mfRegProgAux ast φ₀).1 n) T_reg := by
  let rS := (searchASTProg ast φ₀).1
  let pS := (searchASTProg ast φ₀).2
  let off := setupSlowProg.length
  let pcDelay := off + 3 * pS.length
  let pcHalt := pcDelay + expDelay2Prog.length
  have hrTot : (mfRegProgAux ast φ₀).1 = rS + 10 := rfl
  obtain ⟨u_set, hu_set, hset⟩ := mf_init_to_meterV ast φ₀ n
  have hrun_m := mf_meter_runV ast φ₀ (le_refl n) (fun u hu => hact u (le_of_lt hu))
  dsimp only at hrun_m
  let cn := regRunCfgV rS pS 0 n
  have hact_n := hact n (le_refl n)
  rcases regStepOptV_pc_cases rS pS cn with ⟨pc, hpc, hpc_eq⟩ | h0
  · have hcn : cn = ⟪(pc : V), π₂ cn⟫ := by rw [← hpc_eq, pair_unpair]
    have hluS : regStepOptV rS pS cn = execInstrOptV rS pS[pc] (π₂ cn) := by
      conv_lhs => rw [hcn]
      rw [regStepOptV_lookup_nat, List.getElem?_eq_getElem hpc]
    rcases hins : pS[pc] with ⟨op, na, nb⟩
    have hf : instrHalts rS op = false := by
      cases hh : instrHalts rS op
      · rfl
      · rw [hluS, hins, execInstrOptV] at hact_n; simp [hh] at hact_n
    have hslot_pc : slotTgtV pS.length off pcDelay (π₁ cn) = ((off + 3 * pc : Nat) : V) := by
      rw [hpc_eq, mf_slotTgtV_natCast]; simp [slotTgt, hpc]
    have hg0 : (mfRegProgAux ast φ₀).2[off + 3 * pc]? = some (mkDec 2 pcHalt (off + 3 * pc + 1)) := by
      have h := mf_meter_get ast φ₀ hpc (r := 0) (by decide)
      dsimp only at h
      rw [Nat.add_zero, hins] at h
      simpa [meterSlot, rS, pS, off, pcDelay, pcHalt, hf] using h
    let regsn := push10 0 n 0 n 0 0 0 0 0 0 (π₂ cn)
    have hm_eq : mfMeterCfgV pS.length off pcDelay n n cn = ⟪((off + 3 * pc : Nat) : V), regsn⟫ := by
      dsimp only [mfMeterCfgV, regsn]; rw [hslot_pc, tsub_self]
    rw [hm_eq] at hrun_m
    have hstep_to : regStepOptV (mfRegProgAux ast φ₀).1 (mfRegProgAux ast φ₀).2
        ⟪((off + 3 * pc : Nat) : V), regsn⟫ = ⟪(pcHalt : V), regsn⟫ + 1 := by
      rw [regStepOptV_lookup_nat, hg0]
      have hz2 : regGet 2 regsn = 0 := by dsimp only [regsn, push10]; simp [regGet]
      have hfd : instrHalts (mfRegProgAux ast φ₀).1 (2 * 2 + 2) = false := by
        rw [instrHalts_eq_false_iff]; omega
      simp only [mkDec] at *; simp [execInstrOptV, hfd, hz2]
    have hex_pre := regExecV_of_run_active
      (by rw [regRunCfgV_add, hset.1, hrun_m] :
        regRunCfgV (mfRegProgAux ast φ₀).1 (mfRegProgAux ast φ₀).2
            (initCfgV (mfRegProgAux ast φ₀).1 n) (u_set + 3 * n) =
          ⟪((off + 3 * pc : Nat) : V), regsn⟫)
      (by rw [hstep_to]; exact (zero_ne_add_one _).symm)
    have hex_all := hex_pre.trans (RegExecV.step hstep_to)
    have hhalt : regStepOptV (mfRegProgAux ast φ₀).1 (mfRegProgAux ast φ₀).2
        ⟪(pcHalt : V), regsn⟫ = 0 := by
      have hh := mf_halt_get ast φ₀
      dsimp only at hh
      rw [regStepOptV_lookup_nat, hh]
      simp [mkHalt, execInstrOptV, instrHalts]
    refine ⟨(u_set + 3 * n) + 1, ?_, RegHaltsInV.of_exec hex_all hhalt⟩
    calc (u_set + 3 * n) + 1 ≤ ((3 * n + 1) + 3 * n) + 1 :=
          add_le_add (add_le_add hu_set (le_refl _)) (le_refl 1)
      _ = 6 * n + 2 := by ring
  · exact absurd h0 hact_n

/-- Parameterized superpolynomial `2 ^ (n + 1)` delay branch for `mfRegProgAux`. -/
theorem mfRegProgAux_delayV (ast : PrimrecAST) (φ₀ : Nat) {s n : V}
    (hhaltS : RegHaltsInV (searchASTProg ast φ₀).1 (searchASTProg ast φ₀).2 0 s)
    (hsn : s ≤ n) :
    ∃ T_reg : V, power 2 (n + 1) ≤ T_reg ∧
      RegHaltsInV (mfRegProgAux ast φ₀).1 (mfRegProgAux ast φ₀).2
        (initCfgV (mfRegProgAux ast φ₀).1 n) T_reg := by
  let rS := (searchASTProg ast φ₀).1
  let pS := (searchASTProg ast φ₀).2
  let off := setupSlowProg.length
  let pcDelay := off + 3 * pS.length
  let pcHalt := pcDelay + expDelay2Prog.length
  have hrTot : (mfRegProgAux ast φ₀).1 = rS + 10 := rfl
  obtain ⟨u_set, _, hset⟩ := mf_init_to_meterV ast φ₀ n
  have hrun_m := mf_meter_runV ast φ₀ hsn hhaltS.2
  let cs := regRunCfgV rS pS 0 s
  let regsd := push10 0 n (n - s) s 0 0 0 0 0 0 (π₂ cs)
  have hreach_delay : ∃ u_jmp : V, u_jmp ≤ 1 ∧
      regRunCfgV (mfRegProgAux ast φ₀).1 (mfRegProgAux ast φ₀).2
          (initCfgV (mfRegProgAux ast φ₀).1 n) ((u_set + 3 * s) + u_jmp) =
        ⟪(pcDelay : V), regsd⟫ := by
    by_cases hlt : π₁ cs < (pS.length : V)
    · have hlt' : π₁ cs < ORingStructure.numeral pS.length := by
        simpa [numeral_eq_natCast] using hlt
      obtain ⟨idx, hidx⟩ := lt_numeral_iff.mp hlt'
      let pc := idx.val
      have hpc : pc < pS.length := idx.isLt
      have hpc_eq : π₁ cs = (pc : V) := by simpa [pc, numeral_eq_natCast] using hidx
      have hcs : cs = ⟪(pc : V), π₂ cs⟫ := by rw [← hpc_eq, pair_unpair]
      have hluS : regStepOptV rS pS cs = execInstrOptV rS pS[pc] (π₂ cs) := by
        conv_lhs => rw [hcs]
        rw [regStepOptV_lookup_nat, List.getElem?_eq_getElem hpc]
      rcases hins : pS[pc] with ⟨op, na, nb⟩
      have hht : instrHalts rS op = true := by
        cases hh : instrHalts rS op
        · have h0 := hhaltS.1
          rw [hluS, hins, execInstrOptV] at h0
          simp only [hh, Bool.false_eq_true, ↓reduceIte] at h0
          by_cases hm : op % 2 = 1
          · simp [hm] at h0
          · by_cases hz : regGet ((op - 1) / 2) (π₂ cs) = 0 <;> simp [hm, hz] at h0
        · rfl
      have hslot_pc : slotTgtV pS.length off pcDelay (π₁ cs) = ((off + 3 * pc : Nat) : V) := by
        rw [hpc_eq, mf_slotTgtV_natCast]; simp [slotTgt, hpc]
      have hg0 : (mfRegProgAux ast φ₀).2[off + 3 * pc]? = some (mkDec 0 pcDelay pcDelay) := by
        have h := mf_meter_get ast φ₀ hpc (r := 0) (by decide)
        dsimp only at h
        rw [Nat.add_zero, hins] at h
        simpa [meterSlot, rS, pS, off, pcDelay, pcHalt, hht] using h
      have hstep_jmp : regStepOptV (mfRegProgAux ast φ₀).1 (mfRegProgAux ast φ₀).2
          ⟪((off + 3 * pc : Nat) : V), regsd⟫ = ⟪(pcDelay : V), regsd⟫ + 1 := by
        rw [regStepOptV_lookup_nat, hg0]
        have hz0 : regGet 0 regsd = 0 := by dsimp only [regsd, push10]; simp [regGet]
        have hfd : instrHalts (mfRegProgAux ast φ₀).1 (2 * 0 + 2) = false := by
          rw [instrHalts_eq_false_iff]; omega
        simp only [mkDec] at *; simp [execInstrOptV, hfd, hz0]
      refine ⟨1, le_refl 1, ?_⟩
      rw [add_assoc u_set (3 * s) 1, regRunCfgV_add, hset.1, regRunCfgV_succ, hrun_m]
      dsimp only [mfMeterCfgV]
      rw [hslot_pc, regNextV, hstep_jmp]
      simp [regsd]
    · refine ⟨0, Arithmetic.zero_le 1, ?_⟩
      rw [add_zero, regRunCfgV_add, hset.1, hrun_m]
      have hslot_ge : slotTgtV pS.length off pcDelay (π₁ cs) = (pcDelay : V) := by
        dsimp only [slotTgtV]; simp [hlt]
      dsimp only [mfMeterCfgV]
      change ⟪slotTgtV pS.length off pcDelay (π₁ cs), regsd⟫ = ⟪(pcDelay : V), regsd⟫
      rw [hslot_ge]
  obtain ⟨u_jmp, _, hrun_del⟩ := hreach_delay
  have hz_regsd : ∀ i, 4 ≤ i → i < 10 → regGet i regsd = 0 := by
    intro i hi4 hi10
    rcases (show i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [regsd, push10, regGet, pi₁_pair, pi₂_pair]
  obtain ⟨u_del, regs_fin, hdel_lo, hdel_b⟩ :=
    expDelay2Prog_execV (R := (mfRegProgAux ast φ₀).1) (by omega) regsd hz_regsd
  have hg1_regsd : regGet 1 regsd = n := by dsimp only [regsd, push10]; simp [regGet]
  rw [hg1_regsd] at hdel_lo
  have hdel_pos : 0 < expDelay2Prog.length := by dsimp only [expDelay2Prog]; simp [clearProg, seqProg]
  have hent_del : entryAt (setupSlowProg.length + 3 * pS.length)
      (setupSlowProg.length + 3 * pS.length + expDelay2Prog.length) expDelay2Prog = pcDelay := by
    unfold entryAt; split_ifs with h0
    · exact absurd h0 (Nat.ne_of_gt hdel_pos)
    · rfl
  have hdel_ex : RegExecV (mfRegProgAux ast φ₀).1 (mfRegProgAux ast φ₀).2
      ⟪(pcDelay : V), regsd⟫ u_del ⟪(pcHalt : V), regs_fin⟫ := by
    have h0 := installedAt_execV (mf_installed_delay ast φ₀) hdel_b
    change RegExecV (mfRegProgAux ast φ₀).1 (mfRegProgAux ast φ₀).2
      ⟪((entryAt (setupSlowProg.length + 3 * pS.length)
          (setupSlowProg.length + 3 * pS.length + expDelay2Prog.length) expDelay2Prog : Nat) : V),
        regsd⟫
      u_del ⟪((pcHalt : Nat) : V), regs_fin⟫ at h0
    rwa [hent_del] at h0
  have hact_del : regStepOptV (mfRegProgAux ast φ₀).1 (mfRegProgAux ast φ₀).2
      ⟪(pcDelay : V), regsd⟫ ≠ 0 := by
    simpa [regRunCfgV_zero] using
      hdel_ex.2 0 (lt_of_lt_of_le (by norm_num : (0 : V) < 1)
        ((one_le_power (by norm_num : (1 : V) ≤ 2) (n + 1)).trans hdel_lo))
  have hex_pre := regExecV_of_run_active hrun_del hact_del
  have hex_all := hex_pre.trans hdel_ex
  have hhalt : regStepOptV (mfRegProgAux ast φ₀).1 (mfRegProgAux ast φ₀).2
      ⟪(pcHalt : V), regs_fin⟫ = 0 := by
    have hh := mf_halt_get ast φ₀
    dsimp only at hh
    rw [regStepOptV_lookup_nat, hh]
    simp [mkHalt, execInstrOptV, instrHalts]
  exact ⟨_, le_trans hdel_lo le_add_self, RegHaltsInV.of_exec hex_all hhalt⟩

/-- Linear `O(|x|)` register-step timeout branch for `mfRegProg`: when `searchASTProg` stays
active through `n` steps, `mfRegProg` halts in `≤ 6 * n + 2` register steps. -/
theorem mfRegProg_timeoutV (n : V)
    (hact : ∀ u ≤ n, regStepOptV (searchASTProg checkProofPeanoAST 13).1
      (searchASTProg checkProofPeanoAST 13).2
      (regRunCfgV (searchASTProg checkProofPeanoAST 13).1
        (searchASTProg checkProofPeanoAST 13).2 0 u) ≠ 0) :
    ∃ T_reg : V, T_reg ≤ 6 * n + 2 ∧
      RegHaltsInV mfRegProg.1 mfRegProg.2 (initCfgV mfRegProg.1 n) T_reg :=
  mfRegProgAux_timeoutV checkProofPeanoAST 13 n hact

/-- Superpolynomial `2 ^ (n + 1)` delay branch for `mfRegProg`: if `searchASTProg` halts at step
`s ≤ n`, then `mfRegProg` executes for at least `2 ^ (n + 1)` register steps before halting. -/
theorem mfRegProg_delayV {s n : V}
    (hhaltS : RegHaltsInV (searchASTProg checkProofPeanoAST 13).1
      (searchASTProg checkProofPeanoAST 13).2 0 s)
    (hsn : s ≤ n) :
    ∃ T_reg : V, power 2 (n + 1) ≤ T_reg ∧
      RegHaltsInV mfRegProg.1 mfRegProg.2 (initCfgV mfRegProg.1 n) T_reg :=
  mfRegProgAux_delayV checkProofPeanoAST 13 hhaltS hsn

private theorem mfRegProgAux_pos (ast : PrimrecAST) (φ₀ : Nat) : 0 < (mfRegProgAux ast φ₀).1 := by
  dsimp only [mfRegProgAux]; omega

private theorem searchASTProg_r_pos (ast : PrimrecAST) (φ₀ : Nat) : 0 < (searchASTProg ast φ₀).1 := by
  dsimp only [searchASTProg]; omega

private theorem mf_quadratic_without_proofV_aux (ast : PrimrecAST) (φ₀ : Nat) [V↓[ℒₒᵣ] ⊧* Peano]
    (hcheck : ∀ d : V,
      (toBlueprint_construction ast V).result ![] ⟪d, (φ₀ : V)⟫ ≠ 0 →
        Proof Peano d (⌜(⊥ : ArithmeticSentence)⌝ : V))
    (hno : ¬∃ d : V, Proof Peano d (⌜(⊥ : ArithmeticSentence)⌝ : V)) (x : V) :
    evaluate (mfCodeAux ast φ₀ : V) x
      ((cMfNatAux ast φ₀ : V) * power (WordNormalization.length x + 1) (2 : V)) = 1 := by
  let n := WordNormalization.length x
  have hact : ∀ u ≤ n, regStepOptV (searchASTProg ast φ₀).1
      (searchASTProg ast φ₀).2
      (regRunCfgV (searchASTProg ast φ₀).1 (searchASTProg ast φ₀).2 0 u) ≠ 0 := by
    intro u _ h0
    obtain ⟨d, _, hd⟩ := searchASTProg_witness_of_stepZeroV ast φ₀ u h0
    exact hno ⟨d, hcheck d hd⟩
  obtain ⟨T_reg, hT_hi, hhalt⟩ := mfRegProgAux_timeoutV ast φ₀ n hact
  have hr_pos : 0 < (mfRegProgAux ast φ₀).1 := mfRegProgAux_pos ast φ₀
  obtain ⟨T_tot, _, htot_hi, hge, _⟩ :=
    compileUnboundedProg_evalV_of_halts hr_pos (mfRegProgAux ast φ₀).2 false x hhalt
  change evaluate ((Encodable.encode (mfProgramAux ast φ₀) : Nat) : V) x _ = 1
  apply hge
  -- Bound `16 * (T_reg + 1) * (T_reg + 2*n + rTot + 4) + 1` by `cMfNatAux * (n + 1)^2`.
  have h1 : T_reg + 1 ≤ 6 * (n + 1) := by
    rw [mul_add, mul_one]
    exact (add_le_add hT_hi (le_refl 1)).trans (by rw [add_assoc]; exact add_le_add (le_refl _) (by norm_num))
  have h2a : 6 * n + 2 + 2 * n + ((mfRegProgAux ast φ₀).1 : V) + 4 ≤
      8 * n + 8 + ((mfRegProgAux ast φ₀).1 : V) := by
    rw [show 6 * n + 2 + 2 * n = 8 * n + 2 by rw [add_right_comm, ← add_mul]; norm_num,
      add_right_comm (8 * n) 2 ((mfRegProgAux ast φ₀).1 : V),
      add_assoc (8 * n + ((mfRegProgAux ast φ₀).1 : V)) 2 4,
      add_right_comm (8 * n) ((mfRegProgAux ast φ₀).1 : V)]
    exact add_le_add (add_le_add (le_refl _) (by norm_num)) (le_refl _)
  have h2b : 8 * n + 8 + ((mfRegProgAux ast φ₀).1 : V) ≤
      (((mfRegProgAux ast φ₀).1 : V) + 8) * (n + 1) := by
    rw [add_mul, mul_add, mul_add, mul_one, mul_one,
      add_comm (((mfRegProgAux ast φ₀).1 : V) * n + ((mfRegProgAux ast φ₀).1 : V))]
    exact add_le_add (le_refl _) le_add_self
  have h2 : T_reg + 2 * n + ((mfRegProgAux ast φ₀).1 : V) + 4 ≤
      (((mfRegProgAux ast φ₀).1 : V) + 8) * (n + 1) :=
    (add_le_add (add_le_add (add_le_add hT_hi (le_refl _)) (le_refl _)) (le_refl _)).trans
      (h2a.trans h2b)
  have hp2 : power (n + 1) (2 : V) = (n + 1) * (n + 1) := by
    rw [show (2 : V) = 1 + 1 by norm_num, power_succ, power_one]
  dsimp only [cMfNatAux]
  push_cast
  have h3 : 16 * (6 * (n + 1)) * ((((mfRegProgAux ast φ₀).1 : V) + 8) * (n + 1)) =
      96 * (((mfRegProgAux ast φ₀).1 : V) + 8) * power (n + 1) (2 : V) := by
    rw [hp2, ← mul_assoc 16 6, show (16 : V) * 6 = 96 by norm_num, mul_assoc 96 (n + 1),
      mul_left_comm (n + 1) (((mfRegProgAux ast φ₀).1 : V) + 8), ← mul_assoc 96]
  have h4 := htot_hi.trans
    (add_le_add (_root_.mul_le_mul (Arithmetic.mul_le_mul_left h1) h2 (Arithmetic.zero_le _) (Arithmetic.zero_le _))
      (le_refl 1))
  rw [h3] at h4
  rw [add_mul, one_mul]
  exact h4.trans (add_le_add (le_refl _) (one_le_power le_add_self 2))

private theorem mf_not_poly_of_proofV_aux (ast : PrimrecAST) (φ₀ : Nat) [V↓[ℒₒᵣ] ⊧* Peano]
    (hcheck : ∀ d : V,
      Proof Peano d (⌜(⊥ : ArithmeticSentence)⌝ : V) →
        (toBlueprint_construction ast V).result ![] ⟪d, (φ₀ : V)⟫ ≠ 0)
    (hex : ∃ d : V, Proof Peano d (⌜(⊥ : ArithmeticSentence)⌝ : V)) (c k : V) :
    ∃ x : V, evaluate (mfCodeAux ast φ₀ : V) x (c * power (WordNormalization.length x + 1) k) = 0 := by
  have hex_ast : ∃ d : V, (toBlueprint_construction ast V).result ![] ⟪d, (φ₀ : V)⟫ ≠ 0 :=
    hex.elim fun d hd => ⟨d, hcheck d hd⟩
  obtain ⟨s, hhaltS⟩ := (searchASTProg_halts_iff ast φ₀).mpr hex_ast
  let M := dominationWitness (c * power 2 k) k s
  have hdom := explicit_domination (c * power 2 k) k s
  let x := testWord (0 : V) M
  have hlen : WordNormalization.length x = M + 1 := by simp [x, WordNormalization.length_testWord]
  have hsn : s ≤ WordNormalization.length x := hdom.1.trans (hlen ▸ le_self_add)
  obtain ⟨T_reg, hT_lo, hhalt_mf⟩ := mfRegProgAux_delayV ast φ₀ hhaltS hsn
  have hr_pos : 0 < (mfRegProgAux ast φ₀).1 := mfRegProgAux_pos ast φ₀
  obtain ⟨T_tot, htot_lo, _, _, hlt⟩ :=
    compileUnboundedProg_evalV_of_halts hr_pos (mfRegProgAux ast φ₀).2 false x hhalt_mf
  refine ⟨x, hlt _ ?_⟩
  have hpow_le : c * power (WordNormalization.length x + 1) k ≤ power 2 (WordNormalization.length x + 1) := by
    have hM2 : WordNormalization.length x + 1 ≤ 2 * (M + 1) := by
      rw [hlen, two_mul]; exact add_le_add (le_refl _) le_add_self
    have h1 : c * power (WordNormalization.length x + 1) k ≤ (c * power 2 k) * power (M + 1) k := by
      calc c * power (WordNormalization.length x + 1) k
          ≤ c * power (2 * (M + 1)) k := Arithmetic.mul_le_mul_left (power_base_mono hM2 k)
        _ = (c * power 2 k) * power (M + 1) k := by rw [mul_power, mul_assoc]
    have h2 : (c * power 2 k) * power (M + 1) k < power 2 (M + 1 + 1) := by
      rw [power_succ]
      calc (c * power 2 k) * power (M + 1) k < power 2 M := hdom.2
        _ = power 2 M * 1 := (mul_one _).symm
        _ ≤ power 2 M * 2 := Arithmetic.mul_le_mul_left one_le_two
        _ ≤ power 2 (M + 1) * 2 := Arithmetic.mul_le_mul_right (power_exp_mono (by norm_num) le_self_add)
    have h3 := lt_of_le_of_lt h1 h2
    rw [← hlen] at h3
    exact le_of_lt h3
  exact lt_of_le_of_lt (hpow_le.trans hT_lo) (lt_of_lt_of_le (lt_add_one T_reg) htot_lo)

private theorem pa_mf_polyTime_iff_consistent_aux (ast : PrimrecAST) (φ₀ : Nat)
    (hiff : ∀ {W : Type} [ORingStructure W] [W↓[ℒₒᵣ] ⊧* Peano] (d : W),
      (toBlueprint_construction ast W).result ![] ⟪d, (φ₀ : W)⟫ ≠ 0 ↔
        Proof Peano d (⌜(⊥ : ArithmeticSentence)⌝ : W)) :
    Peano ⊢ polyTimeSentence (mfCodeAux ast φ₀) 🡘 Peano.consistent.val := by
  refine complete.{0} Peano _ fun M _ _ => ?_
  rw [models_iff, map_iff, iff_eq, ← models_iff, ← models_iff, models_polyTimeSentence]
  have hcon : (M↓[ℒₒᵣ] ⊧ Peano.consistent.val) ↔
      ¬∃ d : M, Proof Peano d (⌜(⊥ : ArithmeticSentence)⌝ : M) := by
    simp [Theory.Consistent, Provable, models_iff]
  rw [hcon]
  constructor
  · rintro ⟨c, k, hk⟩ ⟨d, hd⟩
    obtain ⟨x, hx⟩ := mf_not_poly_of_proofV_aux ast φ₀ (V := M) (fun d h => (hiff d).mpr h) ⟨d, hd⟩ c k
    exact hk x hx
  · intro hno
    exact ⟨(cMfNatAux ast φ₀ : M), (2 : M), fun x => by
      rw [mf_quadratic_without_proofV_aux ast φ₀ (fun d h => (hiff d).mp h) hno x]
      exact Arithmetic.one_ne_zero⟩

/-- When no `Peano` proof of `⊥` exists in `V ⊧* Peano`, `mfCode` halts with `1` (`some false`)
on every input `x : V` within `c_mf_nat * (|x| + 1)^2` `BinaryMachine` steps. -/
theorem mf_quadratic_without_proofV [V↓[ℒₒᵣ] ⊧* Peano]
    (hno : ¬∃ d : V, Proof Peano d (⌜(⊥ : ArithmeticSentence)⌝ : V)) (x : V) :
    evaluate (mfCode : V) x ((c_mf_nat : V) * power (WordNormalization.length x + 1) (2 : V)) = 1 :=
  mf_quadratic_without_proofV_aux checkProofPeanoAST 13
    (fun d h => (checkProofPeanoAST_result_ne_zero_iff_proof _ d).mp h) hno x

/-- Whenever any `Peano` proof of `⊥` exists in `V ⊧* Peano`, `mfCode` breaks every polynomial clock
`(c, k)` in `V`. -/
theorem mf_not_poly_of_proofV [V↓[ℒₒᵣ] ⊧* Peano]
    (hex : ∃ d : V, Proof Peano d (⌜(⊥ : ArithmeticSentence)⌝ : V)) (c k : V) :
    ∃ x : V, evaluate (mfCode : V) x (c * power (WordNormalization.length x + 1) k) = 0 :=
  mf_not_poly_of_proofV_aux checkProofPeanoAST 13
    (fun d h => (checkProofPeanoAST_result_ne_zero_iff_proof _ d).mpr h) hex c k

/-- Fundamental equivalence in `Peano` for the HH '76 machine `M_F`: `Peano` proves that `mfCode`
runs in polynomial time if and only if `Peano` is consistent (`Peano.consistent`). -/
theorem pa_mf_polyTime_iff_consistent :
    Peano ⊢ polyTimeSentence mfCode 🡘 Peano.consistent.val :=
  pa_mf_polyTime_iff_consistent_aux checkProofPeanoAST 13
    (fun d => checkProofPeanoAST_result_ne_zero_iff_proof _ d)

private theorem polyTimeCode_mfCode_aux (ast : PrimrecAST) (φ₀ : Nat) [Entailment.Consistent Peano]
    (hcheck : ∀ d : Nat,
      (toBlueprint_construction ast Nat).result ![] ⟪d, (φ₀ : Nat)⟫ ≠ 0 →
        Proof Peano d (⌜(⊥ : ArithmeticSentence)⌝ : Nat)) :
    PolyTimeCode (mfCodeAux ast φ₀) := by
  refine ⟨cMfNatAux ast φ₀, 2, fun xs hnone => ?_⟩
  have hno : ¬∃ d : Nat, Proof Peano d (⌜(⊥ : ArithmeticSentence)⌝ : Nat) := by
    rintro ⟨d, hd⟩
    have hcon : Peano.Consistent ℕ := (standard_consistent Peano).mpr inferInstance
    exact hcon ⟨d, hd⟩
  have hev := mf_quadratic_without_proofV_aux ast φ₀ (V := Nat)
    (fun d h => hcheck d (by simpa [natCast_nat] using h)) hno (encodeWordNat xs)
  simp only [natCast_nat, power_nat, encodeWordNat_eq, WordNormalization.length_encodeWord] at hev
  have hev0 : evaluate (V := Nat) (mfCodeAux ast φ₀) (encodeWordNat xs)
      (cMfNatAux ast φ₀ * (xs.length + 1) ^ 2) = 0 := by
    have hce := PNP.ArithmeticCorrespondence.evaluate_code_encodeWord
      (mfCodeAux ast φ₀) xs (cMfNatAux ast φ₀ * (xs.length + 1) ^ 2)
    simpa [encodeWordNat_eq, hnone, Encodable.encode] using hce
  rw [encodeWordNat_eq] at hev0
  exact Nat.one_ne_zero (by simpa only [] using hev.symm.trans hev0)

/-- Assuming `Consistent Peano`, `mfProgram` (`mfCode`) halts with `some false` on every standard
input within `O(|x|)` register steps (`≤ 6 * |x| + 2`) and quadratic `c_mf_nat * (|x| + 1)^2`
`BinaryMachine` steps, so `PolyTimeCode mfCode` holds. -/
theorem hh76_mf_polyTimeCode [Entailment.Consistent Peano] : PolyTimeCode mfCode :=
  polyTimeCode_mfCode_aux checkProofPeanoAST 13
    fun d h => (checkProofPeanoAST_result_ne_zero_iff_proof _ d).mp h

/-- Under `[Entailment.Consistent Peano]`, `Peano` cannot prove `polyTimeSentence mfCode`. -/
theorem hh76_mf_unprovable_polyTime [Entailment.Consistent Peano] :
    Peano ⊬ polyTimeSentence mfCode := fun hp =>
  consistent_unprovable Peano (Entailment.mdp (Entailment.C_of_E_mp pa_mf_polyTime_iff_consistent) hp)

/-- Under `[Peano.SoundOnHierarchy 𝚺 1]` (or `[ℕ↓[ℒₒᵣ] ⊧* Peano]`), `Peano` cannot prove
`∼polyTimeSentence mfCode`. -/
theorem hh76_mf_unprovable_notPolyTime [Peano.SoundOnHierarchy 𝚺 1] :
    Peano ⊬ ∼polyTimeSentence mfCode := fun hnp =>
  inconsistent_unprovable Peano
    (Entailment.mdp (Entailment.contra (Entailment.C_of_E_mpr pa_mf_polyTime_iff_consistent)) hnp)

/-- **HH '76 Two-Sided Runtime Independence (`M_F`):** `mfCode` genuinely runs in quadratic
`BinaryMachine` (and linear register) polynomial time on `Nat`, yet `Peano` can prove neither that
`mfCode` runs in polynomial time nor that it fails to run in polynomial time. -/
theorem hh76_mf_runtime_independence :
    PolyTimeCode mfCode ∧ (Peano ⊬ polyTimeSentence mfCode) ∧ (Peano ⊬ ∼polyTimeSentence mfCode) :=
  ⟨hh76_mf_polyTimeCode, hh76_mf_unprovable_polyTime, hh76_mf_unprovable_notPolyTime⟩

end MFExecution

/-! ### 3. Falsifier Fix 1: Why Bare Consistency Breaks `ProvP(T) ⊆ InP` and `M_F` Independence -/

/-- Unsound consistent extension `Peano + ¬Con(Peano)`. -/
abbrev T_incon : ArithmeticTheory := Peano ∪ Peano.Incon

/-- Assuming `Consistent Peano`, `T_incon = Peano ∪ Peano.Incon` is itself consistent (by Gödel's
Second Incompleteness Theorem, `Peano ⊬ Peano.consistent`). -/
theorem consistent_tIncon [Entailment.Consistent Peano] : Entailment.Consistent T_incon := by
  rw [Entailment.consistent_iff_unprovable_bot]
  intro hbot
  have hcons : Peano ⊢ Peano.consistent.val := by
    refine complete.{0} Peano _ fun M _ hM => ?_
    by_contra hnc
    have hM' : M↓[ℒₒᵣ] ⊧* T_incon := by
      refine models_theory_iff.mpr fun φ hφ => ?_
      rcases hφ with hpa | hin
      · exact (models_theory_iff.mp hM) _ hpa
      · simp only [Theory.Incon, Set.mem_singleton_iff] at hin
        subst hin
        simpa [models_iff] using hnc
    exact absurd (Theory.Proof.sound hbot hM') (by simp)
  exact consistent_unprovable Peano hcons

/-- `T_incon` violates `Σ₁`-soundness (in fact it proves the false `Σ₁` sentence `∼Peano.consistent`). -/
theorem tIncon_not_sigma1Sound [Entailment.Consistent Peano] :
    ¬T_incon.SoundOnHierarchy 𝚺 1 := fun hs => by
  have haxm : T_incon ⊢ ∼Peano.consistent.val :=
    Entailment.by_axm (Or.inr (Set.mem_singleton (∼Peano.consistent.val : ArithmeticSentence)))
  have hhier : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 (∼Peano.consistent.val) := by simp
  have hnat : ℕ↓[ℒₒᵣ] ⊧ ∼Peano.consistent.val :=
    @ArithmeticTheory.soundOnHierarchy T_incon 𝚺 1 hs _ haxm hhier
  have hcon : ℕ↓[ℒₒᵣ] ⊧ Peano.consistent.val := by
    simpa [models_iff, consistent.defined] using (standard_consistent Peano).mpr inferInstance
  exact absurd hcon (by simpa [models_iff] using hnat)

/-- `T_incon` proves `∼polyTimeSentence mfCode`, showing that bare `Entailment.Consistent` does not
suffice for two-sided runtime independence of `M_F`. -/
theorem tIncon_proves_not_mf_polyTime : T_incon ⊢ ∼polyTimeSentence mfCode := by
  have hiff : T_incon ⊢ polyTimeSentence mfCode 🡘 Peano.consistent.val :=
    Entailment.WeakerThan.pbl pa_mf_polyTime_iff_consistent
  have hinc : T_incon ⊢ ∼Peano.consistent.val :=
    Entailment.by_axm (Or.inr (Set.mem_singleton (∼Peano.consistent.val : ArithmeticSentence)))
  exact Entailment.mdp (Entailment.contra (Entailment.C_of_E_mp hiff)) hinc

/-- Shift every non-halt jump target of a `RawRegProg` by offset `k` for standalone prefixing. -/
def shiftRawProg (k : Nat) (P : RawRegProg) : RawRegProg :=
  P.map fun ins => if ins.1 = 0 then ins else (ins.1, (ins.2.1 + k, ins.2.2 + k))

/-- Parameterized register machine clearing `R₀` and running `searchASTProg ast φ₀` unboundedly. -/
def divOnConRegProgAux (ast : PrimrecAST) (φ₀ : Nat) : Nat × RawRegProg :=
  let (rS, pS) := searchASTProg ast φ₀
  (rS, clearProg 0 ++ shiftRawProg 1 pS)

/-- Register machine clearing input length `R₀` and running `searchASTProg checkProofPeanoAST 13`
unboundedly until a `Peano` proof of `⊥` is found (`O(|x|)` in `T_incon`, diverging in `Nat`). -/
def divOnConRegProg : Nat × RawRegProg :=
  divOnConRegProgAux checkProofPeanoAST 13

/-- Parameterized compiled `BinaryMachine.Program` for `divOnConRegProgAux`. -/
def divOnConProgramAux (ast : PrimrecAST) (φ₀ : Nat) : PNP.BinaryMachine.Program :=
  compileUnboundedProg (divOnConRegProgAux ast φ₀).1 (divOnConRegProgAux ast φ₀).2 false

/-- Parameterized numerical Gödel code for `divOnConProgramAux`. -/
def divOnConCodeAux (ast : PrimrecAST) (φ₀ : Nat) : Nat :=
  Encodable.encode (divOnConProgramAux ast φ₀)

/-- Compiled `BinaryMachine.Program` for `divOnConRegProg`. -/
def divOnConProgram : PNP.BinaryMachine.Program :=
  divOnConProgramAux checkProofPeanoAST 13

/-- Numerical Gödel code `Encodable.encode divOnConProgram`. -/
def divOnConCode : Nat := divOnConCodeAux checkProofPeanoAST 13

private theorem divOnCon_inst0 (ast : PrimrecAST) (φ₀ : Nat) :
    InstalledAt (divOnConRegProgAux ast φ₀).2 0 1 (clearProg 0) := by
  dsimp only [divOnConRegProgAux]
  refine ⟨by simp [clearProg, whilePos], by simp [clearProg, whilePos], fun k hk => ?_⟩
  have hk0 : k = 0 := by have hlen1 : (clearProg 0).length = 1 := rfl; omega
  subst hk0
  simp [clearProg, whilePos, mkDec, retargetInstr, mapTgt]

private theorem shiftRawProg_step_spec (ast : PrimrecAST) (φ₀ : Nat) {V : Type*}
    [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] :
    let rS := (searchASTProg ast φ₀).1
    let pS := (searchASTProg ast φ₀).2
    ∀ c : V,
      (regStepOptV rS (divOnConRegProgAux ast φ₀).2 ⟪π₁ c + 1, π₂ c⟫ = 0 ↔ regStepOptV rS pS c = 0) ∧
      (regStepOptV rS pS c ≠ 0 →
        regNextV rS (divOnConRegProgAux ast φ₀).2 ⟪π₁ c + 1, π₂ c⟫ =
          ⟪π₁ (regNextV rS pS c) + 1, π₂ (regNextV rS pS c)⟫) := by
  intro rS pS c
  by_cases hlt : π₁ c < (pS.length : V)
  · have hlt' : π₁ c < ORingStructure.numeral pS.length := by
      simpa [numeral_eq_natCast] using hlt
    obtain ⟨idx, hidx⟩ := lt_numeral_iff.mp hlt'
    let pc := idx.val
    have hpc : pc < pS.length := idx.isLt
    have hpc_eq : π₁ c = (pc : V) := by simpa [pc, numeral_eq_natCast] using hidx
    have hcc : c = ⟪(pc : V), π₂ c⟫ := by rw [← hpc_eq, pair_unpair]
    have hluS : regStepOptV rS pS c = execInstrOptV rS pS[pc] (π₂ c) := by
      conv_lhs => rw [hcc]
      rw [regStepOptV_lookup_nat, List.getElem?_eq_getElem hpc]
    rcases hins : pS[pc] with ⟨op, na, nb⟩
    have hluD : regStepOptV rS (divOnConRegProgAux ast φ₀).2 ⟪π₁ c + 1, π₂ c⟫ =
        execInstrOptV rS (if op = 0 then (op, na, nb) else (op, na + 1, nb + 1)) (π₂ c) := by
      rw [hpc_eq, ← Nat.cast_one, ← Nat.cast_add, regStepOptV_lookup_nat]
      dsimp only [divOnConRegProgAux]
      have hlen1 : (clearProg 0).length = 1 := rfl
      rw [List.getElem?_append_right (by omega), hlen1,
        Nat.add_sub_cancel, shiftRawProg, List.getElem?_map,
        List.getElem?_eq_getElem hpc, Option.map_some, hins]
    constructor
    · rw [hluD, hluS, hins]
      by_cases hop : op = 0
      · simp [hop, execInstrOptV, instrHalts]
      · simp only [hop, ↓reduceIte, execInstrOptV]
        cases hh : instrHalts rS op
        · simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases hm : op % 2 = 1
          · simp [hm]
          · by_cases hz : regGet ((op - 1) / 2) (π₂ c) = 0 <;> simp [hm, hz]
        · simp
    · intro hc
      have hf : instrHalts rS op = false := by
        cases hh : instrHalts rS op
        · rfl
        · rw [hluS, hins, execInstrOptV] at hc; simp [hh] at hc
      have hop0 : op ≠ 0 := (instrHalts_eq_false_iff rS op).mp hf |>.1
      unfold regNextV
      rw [hluD, hluS, hins, ite_eq_right_iff.mpr fun h => absurd h hop0]
      dsimp only [execInstrOptV]
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      by_cases hm : op % 2 = 1
      · simp [hm, Nat.cast_add]
      · by_cases hz : regGet ((op - 1) / 2) (π₂ c) = 0 <;> simp [hm, hz, Nat.cast_add]
  · have hge : (pS.length : V) ≤ π₁ c := le_of_not_gt hlt
    have hs0 : regStepOptV rS pS c = 0 := regStepOptV_ge rS pS c hge
    have hlenD : (divOnConRegProgAux ast φ₀).2.length = 1 + pS.length := by
      dsimp only [divOnConRegProgAux, shiftRawProg]
      have h1 : (clearProg 0).length = 1 := rfl
      rw [List.length_append, h1, List.length_map]
    have hgeD : ((divOnConRegProgAux ast φ₀).2.length : V) ≤ π₁ ⟪π₁ c + 1, π₂ c⟫ := by
      rw [pi₁_pair, hlenD, Nat.cast_add, Nat.cast_one, add_comm (1 : V)]
      exact add_le_add hge (le_refl 1)
    have hd0 : regStepOptV rS (divOnConRegProgAux ast φ₀).2 ⟪π₁ c + 1, π₂ c⟫ = 0 :=
      regStepOptV_ge rS (divOnConRegProgAux ast φ₀).2 _ hgeD
    exact ⟨by simp [hd0, hs0], fun hne => absurd hs0 hne⟩

private theorem divOnCon_sim_searchV (ast : PrimrecAST) (φ₀ : Nat) {V : Type*}
    [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (t : V) :
    let rS := (searchASTProg ast φ₀).1
    let pS := (searchASTProg ast φ₀).2
    (∀ u < t, regStepOptV rS pS (regRunCfgV rS pS 0 u) ≠ 0) →
      regRunCfgV rS (divOnConRegProgAux ast φ₀).2 ⟪1, 0⟫ t =
        ⟪π₁ (regRunCfgV rS pS 0 t) + 1, π₂ (regRunCfgV rS pS 0 t)⟫ ∧
      ∀ u < t, regStepOptV rS (divOnConRegProgAux ast φ₀).2
          (regRunCfgV rS (divOnConRegProgAux ast φ₀).2 ⟪1, 0⟫ u) ≠ 0 := by
  intro rS pS hact
  have hall : ∀ k : V, t < k ∨
      ((∀ u < k, regStepOptV rS pS (regRunCfgV rS pS 0 u) ≠ 0) →
        regRunCfgV rS (divOnConRegProgAux ast φ₀).2 ⟪1, 0⟫ k =
          ⟪π₁ (regRunCfgV rS pS 0 k) + 1, π₂ (regRunCfgV rS pS 0 k)⟫) := by
    intro k
    induction k using ISigma1.sigma1_succ_induction
    · exact pO (pL (fc t) (fv 0))
        (pI (pBall (fv 0) (pNE (f1 (f2 (fc (0 : V)) (fv 0))) (fc (0 : V))))
          (pE (f2 (fc (⟪1, 0⟫ : V)) (fv 0))
            (f2 (f2 (f1 (f2 (fc (0 : V)) (fv 0))) (fc (1 : V)))
              (f1 (f2 (fc (0 : V)) (fv 0))))))
    case zero => exact Or.inr fun _ => by simp [pi₁_zero, pi₂_zero]
    case succ k ih =>
      by_cases hk : k < t
      · right; intro hactk
        rcases ih with hgt | hrun
        · exact False.elim ((not_lt_of_ge (le_of_lt hk)) hgt)
        · have hkrun := hrun fun u hu => hactk u (lt_trans hu (lt_add_one k))
          rw [regRunCfgV_succ, regRunCfgV_succ, hkrun]
          exact (shiftRawProg_step_spec ast φ₀ _).2 (hactk k (lt_add_one k))
      · exact Or.inl (lt_succ_iff_le.mpr (le_of_not_gt hk))
  have hmain : regRunCfgV rS (divOnConRegProgAux ast φ₀).2 ⟪1, 0⟫ t =
      ⟪π₁ (regRunCfgV rS pS 0 t) + 1, π₂ (regRunCfgV rS pS 0 t)⟫ :=
    (hall t).resolve_left (Arithmetic.lt_irrefl t) hact
  refine ⟨hmain, fun u hu => ?_⟩
  have hurun := (hall u).resolve_left (not_lt_of_ge (le_of_lt hu)) fun w hw => hact w (lt_trans hw hu)
  rw [hurun]
  exact ((shiftRawProg_step_spec ast φ₀ _).1).not.mpr (hact u hu)

private theorem haltsIn_no_longer {α : Type} (step : α → Option α) {s cfg' : α} {u T : Nat}
    (hh : PNP.ClockedSearch.HaltsIn step s u) (hgt : u < T)
    (he : PNP.ClockedSearch.Executes step s T cfg') : False := by
  obtain ⟨cfg, hcu, hnone⟩ := hh
  induction he generalizing u cfg with
  | refl => exact Nat.not_lt_zero u hgt
  | next hs he' ih =>
    cases u with
    | zero => cases hcu; exact absurd hs (by simp [hnone])
    | succ u' =>
      cases hcu with
      | next hs' hcu' =>
        rw [hs] at hs'
        cases hs'
        exact ih (Nat.lt_of_succ_lt_succ hgt) _ hcu' hnone

private theorem executes_det' {C : Type} {step : C → Option C} {c a b : C} {t : Nat}
    (ha : PNP.ClockedSearch.Executes step c t a) (hb : PNP.ClockedSearch.Executes step c t b) :
    a = b := by
  induction ha generalizing b with
  | refl _ => cases hb; rfl
  | next hs _ ih => cases hb with | next hs' hrest => rw [hs] at hs'; cases hs'; exact ih hrest

private theorem executes_trans' {C : Type} {step : C → Option C} {a b c : C} {t₁ t₂ : Nat}
    (h₁ : PNP.ClockedSearch.Executes step a t₁ b) (h₂ : PNP.ClockedSearch.Executes step b t₂ c) :
    PNP.ClockedSearch.Executes step a (t₁ + t₂) c := by
  induction h₁ with
  | refl _ => simpa [Nat.zero_add] using h₂
  | next hs _ ih => rw [Nat.succ_add]; exact PNP.ClockedSearch.Executes.next hs (ih h₂)

private theorem compileUnboundedProg_eval_none_of_never_halts
    {r : Nat} (hr : 0 < r) (prog : RawRegProg) (b : Bool) (xs : Word)
    (hnever : ∀ k : Nat, ∃ c : RegConfig,
      c.2.length = r ∧ PNP.ClockedSearch.Executes (regStepCfg r prog) (0, initUnboundedRegs r xs.length) k c ∧
      ∃ c', regStepCfg r prog c = some c')
    (fuel : Nat) :
    PNP.BinaryMachine.evalCode (Encodable.encode (compileUnboundedProg r prog b)) xs fuel = none := by
  rw [PNP.BinaryMachine.evalCode_encode]
  let p := compileUnboundedProg r prog b
  let B0 := (compileUnbounded r prog).seq (Block.haltBool b)
  have hinst : Installed B0 p 0 Fin.elim0 := Installed.toProgram B0
  have h1 := hinst.seq_left (Or.inr Nat.zero_lt_two)
  obtain ⟨hinit, _, hinstr⟩ := Installed.compileUnbounded_parts h1
  have hpos_len : 0 < (compileUnbounded r prog).len := Nat.add_pos_right _ (Nat.add_pos_left Nat.zero_lt_one _)
  have hs_init := initUnbounded_exec hinit xs
  rw [exits1] at hs_init
  obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
  have hinit_pad : xs.length :: List.replicate (r' + 1) 0 = initUnboundedRegs (r' + 1) xs.length ++ [0] := by
    simp [initUnboundedRegs, List.replicate_succ']
  rw [hinit_pad] at hs_init
  have hsim : ∀ k : Nat, ∃ ts B c,
      k ≤ ts ∧ c.2.length = r' + 1 ∧
      PNP.ClockedSearch.Executes (regStepCfg (r' + 1) prog) (0, initUnboundedRegs (r' + 1) xs.length) k c ∧
      PNP.ClockedSearch.Executes (PNP.BinaryMachine.step p)
        (unboundedTgt (r' + 1) prog.length 0 0, arena (initUnboundedRegs (r' + 1) xs.length ++ [0]), some false, [])
        ts (unboundedTgt (r' + 1) prog.length 0 c.1, arena (c.2 ++ [0]) ++ blanks B, some false, []) := by
    intro k
    induction k with
    | zero =>
      refine ⟨0, 0, (0, initUnboundedRegs (r' + 1) xs.length), le_refl 0, by simp [initUnboundedRegs],
        PNP.ClockedSearch.Executes.refl _, ?_⟩
      simpa [blanks] using PNP.ClockedSearch.Executes.refl _
    | succ k ih =>
      obtain ⟨ts, B, c, hkts, hclen, hcreg, hcexp⟩ := ih
      obtain ⟨c_cur, hclen', hcreg', c', hstep⟩ := hnever k
      have hc_eq : c_cur = c := executes_det' hcreg' hcreg
      rw [hc_eq] at hstep
      have hpc : c.1 < prog.length := by
        unfold regStepCfg regStep at hstep
        rcases hm : prog[c.1]? with _ | ins
        · rw [hm] at hstep; cases hstep
        · exact (List.getElem?_eq_some_iff.mp hm).1
      rcases hm : prog[c.1]? with _ | ⟨op, na, nb⟩
      · have hs := List.getElem?_eq_some_iff.mpr ⟨hpc, rfl⟩
        rw [hm] at hs; cases hs
      · have hi := hinstr c.1 hpc
        have hget : prog.getD c.1 mkHalt = (op, na, nb) := by simp [List.getD_eq_getElem?_getD, hm]
        rw [hget] at hi
        have hstep' : regStep (r' + 1) prog c.1 c.2 = some c' := hstep
        unfold regStep at hstep'
        rw [hm] at hstep'
        have hn0 : op ≠ 0 := by intro h0; subst h0; simp at hstep'
        have hjr : (op - 1) / 2 < r' + 1 := by
          by_contra hge
          simp [hn0, hge] at hstep'
        have hcond : ¬(op = 0 ∨ r' + 1 ≤ (op - 1) / 2) := by omega
        simp only [unboundedExits, hcond, ↓reduceIte, rawUnboundedInstr] at hi
        have hjS : (op - 1) / 2 < r' + 2 := Nat.lt_succ_of_lt hjr
        have hpad_len : (c.2 ++ [0]).length = r' + 2 := by rw [List.length_append, hclen]; rfl
        have hgd : (c.2 ++ [0]).getD ((op - 1) / 2) 0 = c.2.getD ((op - 1) / 2) 0 := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (hclen ▸ hjr)]
        have hset : ∀ v, (c.2 ++ [0]).set ((op - 1) / 2) v = c.2.set ((op - 1) / 2) v ++ [0] := fun v =>
          List.set_append_left (s := c.2) (t := [0]) _ _ (by omega)
        have h_tgt : unboundedTgt (r' + 1) prog.length 0 c.1 =
            unboundedIBase (r' + 1) 0 + c.1 * unboundedStride (r' + 2) := by
          simp only [unboundedTgt, hpc, ↓reduceIte]
        have hstep_b : ∃ t1 B1, 1 ≤ t1 ∧
            PNP.ClockedSearch.Executes (PNP.BinaryMachine.step p)
              (unboundedTgt (r' + 1) prog.length 0 c.1, arena (c.2 ++ [0]) ++ blanks B, some false, []) t1
              (unboundedTgt (r' + 1) prog.length 0 c'.1, arena (c'.2 ++ [0]) ++ blanks B1, some false, []) := by
          rw [h_tgt]
          by_cases hmod : op % 2 = 1
          · simp only [hn0, hmod, ↓reduceIte, hjr] at hstep' hi
            cases hstep'
            obtain ⟨t1, ht1_lo, _, hs1⟩ := incSlot_exec hi.retarget (c.2 ++ [0]) hpad_len hjS B []
            rw [hgd, hset] at hs1
            exact ⟨t1, B - 1, ht1_lo, hs1⟩
          · simp only [hn0, hmod, ↓reduceIte, hjr] at hstep' hi
            by_cases hz : c.2.getD ((op - 1) / 2) 0 = 0
            · simp only [hz, ↓reduceIte] at hstep'
              cases hstep'
              obtain ⟨t1, ht1_lo, _, hs1⟩ := decSlot_exec_zero hi (c.2 ++ [0]) hpad_len hjS (hgd.trans hz) B []
              exact ⟨t1, B, ht1_lo, hs1⟩
            · simp only [hz, ↓reduceIte] at hstep'
              cases hstep'
              obtain ⟨t1, B', ht1_lo, _, hs1⟩ :=
                decSlot_exec_pos hi (c.2 ++ [0]) hpad_len hjS (Nat.pos_of_ne_zero (hgd.symm ▸ hz)) B []
              rw [hgd, hset] at hs1
              exact ⟨t1, B', ht1_lo, hs1⟩
        obtain ⟨t1, B1, ht1_lo, hs1⟩ := hstep_b
        exact ⟨ts + t1, B1, c', by omega, (regStep_length hstep).trans hclen,
          executes_trans' hcreg (PNP.ClockedSearch.Executes.next hstep (PNP.ClockedSearch.Executes.refl _)),
          executes_trans' hcexp hs1⟩
  obtain ⟨ts, _, _, hkts, _, _, hcexp⟩ := hsim (fuel + 1)
  have hfull := executes_trans' hs_init hcexp
  refine PNP.BinaryMachine.timeout p xs fuel fun u hu hh =>
    haltsIn_no_longer (PNP.BinaryMachine.step p) hh (by omega) hfull

private theorem tIncon_proves_divOnCon_polyTime_aux (ast : PrimrecAST) (φ₀ : Nat)
    (hcheck : ∀ {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* Peano] (d : M),
      Proof Peano d (⌜(⊥ : ArithmeticSentence)⌝ : M) →
        (toBlueprint_construction ast M).result ![] ⟪d, (φ₀ : M)⟫ ≠ 0) :
    ProvablePolyProg T_incon (divOnConCodeAux ast φ₀) := by
  refine complete.{0} T_incon _ fun M _ hM => ?_
  have hI : M↓[ℒₒᵣ] ⊧* Peano := ModelsTheory.of_provably_subtheory M Peano T_incon inferInstance
  have hinc : ∃ d : M, Proof Peano d (⌜(⊥ : ArithmeticSentence)⌝ : M) := by
    have hs := Theory.Proof.sound (Entailment.by_axm
      (Or.inr (Set.mem_singleton (∼Peano.consistent.val : ArithmeticSentence)))) hM
    rw [models_iff, HomClass.map_neg, neg_eq, ← models_iff] at hs
    by_contra hno
    exact hs (by simp [Theory.Consistent, Provable, models_iff]; exact fun d hd => hno ⟨d, hd⟩)
  have hex_ast : ∃ d : M, (toBlueprint_construction ast M).result ![] ⟪d, (φ₀ : M)⟫ ≠ 0 :=
    hinc.elim fun d hd => ⟨d, hcheck d hd⟩
  obtain ⟨s, hhaltS⟩ := (searchASTProg_halts_iff ast φ₀).mpr hex_ast
  let rS := (searchASTProg ast φ₀).1
  have hrS_pos : 0 < rS := searchASTProg_r_pos ast φ₀
  let C : M := 16 * (s + 2) * (s + (rS : M) + 6) + 1
  rw [models_polyTimeSentence]
  refine ⟨C, 2, fun x => ?_⟩
  let n := WordNormalization.length x
  have hclr := clearProg_execV (R := rS) (j := 0) hrS_pos ⟪n, 0⟫
  have hg0 : regGet 0 (⟪n, (0 : M)⟫ : M) = n := by simp [regGet]
  have hclr_eq : regSet 0 (0 : M) ⟪n, (0 : M)⟫ = 0 := by simp [regSet]
  rw [hg0, hclr_eq] at hclr
  have hinst0 : InstalledAt (divOnConRegProgAux ast φ₀).2 0 1 (clearProg 0) :=
    divOnCon_inst0 ast φ₀
  have hex_clr := installedAt_execV hinst0 hclr
  have hent0 : entryAt 0 1 (clearProg 0) = 0 := rfl
  rw [hent0, Nat.cast_zero] at hex_clr
  have hinit : initCfgV (divOnConRegProgAux ast φ₀).1 n = ⟪0, ⟪n, 0⟫⟫ := by
    have h0 : rS ≠ 0 := Nat.ne_of_gt hrS_pos
    change initCfgV rS n = ⟪0, ⟪n, 0⟫⟫
    simp [initCfgV, initRegsV, h0]
  rw [← hinit] at hex_clr
  obtain ⟨hsim, hact_s⟩ := divOnCon_sim_searchV ast φ₀ (V := M) s hhaltS.2
  have hzero_s : regStepOptV rS (divOnConRegProgAux ast φ₀).2
      (regRunCfgV rS (divOnConRegProgAux ast φ₀).2 ⟪1, 0⟫ s) = 0 := by
    rw [hsim]; exact ((shiftRawProg_step_spec ast φ₀ _).1).mpr hhaltS.1
  have hex_s : RegExecV rS (divOnConRegProgAux ast φ₀).2 ⟪1, 0⟫ s
      (regRunCfgV rS (divOnConRegProgAux ast φ₀).2 ⟪1, 0⟫ s) :=
    ⟨rfl, hact_s⟩
  have hclr' : RegExecV rS (divOnConRegProgAux ast φ₀).2
      (initCfgV (divOnConRegProgAux ast φ₀).1 n) (n + 1) ⟪1, 0⟫ := by
    simpa [Nat.cast_one] using hex_clr
  have hhalt_d : RegHaltsInV (divOnConRegProgAux ast φ₀).1 (divOnConRegProgAux ast φ₀).2
      (initCfgV (divOnConRegProgAux ast φ₀).1 n) ((n + 1) + s) :=
    RegHaltsInV.of_exec (hclr'.trans hex_s) hzero_s
  obtain ⟨T_tot, _, htot_hi, hge, _⟩ :=
    compileUnboundedProg_evalV_of_halts hrS_pos (divOnConRegProgAux ast φ₀).2 false x hhalt_d
  have hle : T_tot ≤ C * power (n + 1) (2 : M) := by
    have hn1 : (1 : M) ≤ n + 1 := le_add_self
    have hf1 : (n + 1 + s) + 1 ≤ (s + 2) * (n + 1) := by
      calc (n + 1 + s) + 1 = (n + 1) + (s + 1) := by ring
        _ ≤ (n + 1) + (s + 1) * (n + 1) := add_le_add (le_refl _) (by
            calc s + 1 = (s + 1) * 1 := (mul_one _).symm
              _ ≤ (s + 1) * (n + 1) := Arithmetic.mul_le_mul_left hn1)
        _ = (s + 2) * (n + 1) := by ring
    have hf2 : (n + 1 + s) + 2 * n + ((divOnConRegProgAux ast φ₀).1 : M) + 4 ≤
        (s + (rS : M) + 6) * (n + 1) := by
      have hr : ((divOnConRegProgAux ast φ₀).1 : M) = (rS : M) := rfl
      rw [hr]
      calc (n + 1 + s) + 2 * n + (rS : M) + 4 = 3 * (n + 1) + (s + (rS : M) + 2) := by ring
        _ ≤ 3 * (n + 1) + (s + (rS : M) + 2) * (n + 1) := add_le_add (le_refl _) (by
            calc s + (rS : M) + 2 = (s + (rS : M) + 2) * 1 := (mul_one _).symm
              _ ≤ (s + (rS : M) + 2) * (n + 1) := Arithmetic.mul_le_mul_left hn1)
        _ = (s + (rS : M) + 5) * (n + 1) := by ring
        _ ≤ (s + (rS : M) + 6) * (n + 1) := Arithmetic.mul_le_mul_right (by
            calc s + (rS : M) + 5 = (s + (rS : M)) + 5 := by ring
              _ ≤ (s + (rS : M)) + 6 := add_le_add (le_refl _) (by norm_num)
              _ = s + (rS : M) + 6 := by ring)
    have hp2 : power (n + 1) (2 : M) = (n + 1) * (n + 1) := by
      rw [show (2 : M) = 1 + 1 by norm_num, power_succ, power_one]
    have hprod : 16 * ((s + 2) * (n + 1)) * ((s + (rS : M) + 6) * (n + 1)) =
        16 * (s + 2) * (s + (rS : M) + 6) * power (n + 1) (2 : M) := by rw [hp2]; ring
    have hh := htot_hi.trans (add_le_add (_root_.mul_le_mul (Arithmetic.mul_le_mul_left hf1) hf2
      (Arithmetic.zero_le _) (Arithmetic.zero_le _)) (le_refl 1))
    rw [hprod] at hh
    dsimp only [C]
    rw [add_mul, one_mul]
    exact hh.trans (add_le_add (le_refl _) (one_le_power hn1 2))
  have hstay : evaluate (divOnConCodeAux ast φ₀ : M) x (C * power (n + 1) (2 : M)) = 1 :=
    hge _ hle
  rw [hstay]; exact Arithmetic.one_ne_zero

/-- In `T_incon`, `divOnConCode` falsely provably halts in quadratic `O(|x|^2)` steps. -/
theorem tIncon_proves_divOnCon_polyTime : ProvablePolyProg T_incon divOnConCode :=
  tIncon_proves_divOnCon_polyTime_aux checkProofPeanoAST 13
    (fun d hd => (checkProofPeanoAST_result_ne_zero_iff_proof _ d).mpr hd)

private theorem not_polyTimeCode_divOnCon_aux [Entailment.Consistent Peano]
    (ast : PrimrecAST) (φ₀ : Nat)
    (hno_ast : ¬∃ d : Nat, (toBlueprint_construction ast Nat).result ![] ⟪d, (φ₀ : Nat)⟫ ≠ 0) :
    ¬PolyTimeCode (divOnConCodeAux ast φ₀) := by
  rintro ⟨c, k, hc⟩
  let xs : Word := []
  have hne := hc xs
  let rS := (searchASTProg ast φ₀).1
  let pS := (searchASTProg ast φ₀).2
  have hno_search : ∀ u : Nat, regStepOptV rS pS (regRunCfgV rS pS 0 u) ≠ 0 := fun u h0 =>
    hno_ast ((searchASTProg_witness_of_stepZeroV ast φ₀ u h0).elim fun d hd =>
      ⟨d, by simpa only [natCast_nat] using hd.2⟩)
  have hrS_pos : 0 < rS := searchASTProg_r_pos ast φ₀
  have hclr := clearProg_execV (R := rS) (j := 0) hrS_pos (0 : Nat)
  have hinst0 : InstalledAt (divOnConRegProgAux ast φ₀).2 0 1 (clearProg 0) :=
    divOnCon_inst0 ast φ₀
  have hex_clr := installedAt_execV hinst0 hclr
  have hclr_zero : regGet (V := Nat) 0 0 + 1 = 1 := by simp [regGet, pi₁_zero]
  have hclr_s0 : regSet (V := Nat) 0 0 0 = 0 := by simp [regSet, pi₂_zero]
  have hent0 : entryAt 0 1 (clearProg 0) = 0 := rfl
  rw [hent0, hclr_zero, hclr_s0] at hex_clr
  have hinit0_eq : initCfgV (divOnConRegProgAux ast φ₀).1 (0 : Nat) = (0 : Nat) := by
    have hdiv0 : rS ≠ 0 := Nat.ne_of_gt hrS_pos
    change initCfgV rS (0 : Nat) = 0
    simp [initCfgV, initRegsV, hdiv0]
  have hr_eq : (divOnConRegProgAux ast φ₀).1 = rS := rfl
  have hneverV : ∀ t : Nat,
      regStepOptV (divOnConRegProgAux ast φ₀).1 (divOnConRegProgAux ast φ₀).2
        (regRunCfgV (divOnConRegProgAux ast φ₀).1 (divOnConRegProgAux ast φ₀).2
          (initCfgV (divOnConRegProgAux ast φ₀).1 (0 : Nat)) t) ≠ 0 := by
    intro t
    by_cases ht : t < 1
    · have ht0 : t = 0 := by omega
      subst ht0
      rw [hinit0_eq, hr_eq]
      simpa using hex_clr.2 0 (by decide)
    · obtain ⟨u, rfl⟩ : ∃ u, t = 1 + u := ⟨t - 1, by omega⟩
      have hclru : regRunCfgV (divOnConRegProgAux ast φ₀).1 (divOnConRegProgAux ast φ₀).2
          (initCfgV (divOnConRegProgAux ast φ₀).1 (0 : Nat)) 1 = ⟪1, 0⟫ := by
        rw [hinit0_eq, hr_eq]
        simpa [nat_pair_eq] using hex_clr.1
      rw [regRunCfgV_add, hclru, hr_eq]
      exact (divOnCon_sim_searchV ast φ₀ (V := Nat) (u + 1)
        fun w _ => hno_search w).2 u (lt_add_one u)
  -- Convert `hneverV` to `HaltsIn` non-halting for `regStepCfg`.
  have hnever_nat : ∀ k : Nat, ∃ c : RegConfig,
      c.2.length = (divOnConRegProgAux ast φ₀).1 ∧
      PNP.ClockedSearch.Executes (regStepCfg (divOnConRegProgAux ast φ₀).1 (divOnConRegProgAux ast φ₀).2)
        (0, initUnboundedRegs (divOnConRegProgAux ast φ₀).1 xs.length) k c ∧
      ∃ c', regStepCfg (divOnConRegProgAux ast φ₀).1 (divOnConRegProgAux ast φ₀).2 c = some c' := by
    intro k
    induction k with
    | zero =>
      let c₀ : RegConfig := (0, initUnboundedRegs (divOnConRegProgAux ast φ₀).1 xs.length)
      have hc0_len : c₀.2.length = (divOnConRegProgAux ast φ₀).1 := by
        cases h0 : (divOnConRegProgAux ast φ₀).1 with
        | zero => exact absurd h0 (Nat.ne_of_gt hrS_pos)
        | succ m =>
          dsimp only [c₀]
          rw [h0]
          simp [initUnboundedRegs]
      have hpack : packCfg c₀ = initCfgV (divOnConRegProgAux ast φ₀).1 (0 : Nat) := by
        simp [c₀, packCfg, initCfgV, packRegs_initUnboundedRegs, xs, nat_pair_eq]
      have hnz := hneverV 0
      rw [regRunCfgV_zero, ← hpack, regStepOptV_packCfg hc0_len] at hnz
      rcases hs : regStepCfg (divOnConRegProgAux ast φ₀).1 (divOnConRegProgAux ast φ₀).2 c₀ with _ | c'
      · exact absurd (by simp [hs]) hnz
      · exact ⟨c₀, hc0_len, PNP.ClockedSearch.Executes.refl _, c', hs⟩
    | succ k ih =>
      obtain ⟨c, hclen, hce, c', hstep⟩ := ih
      let hex' := PNP.BinaryBlock.execComp hce
        (PNP.ClockedSearch.Executes.next hstep (PNP.ClockedSearch.Executes.refl _))
      have hc'_len : c'.2.length = (divOnConRegProgAux ast φ₀).1 := (regStep_length hstep).trans hclen
      have hlen0 : (initUnboundedRegs (divOnConRegProgAux ast φ₀).1 xs.length).length =
          (divOnConRegProgAux ast φ₀).1 := by
        cases h0 : (divOnConRegProgAux ast φ₀).1 with
        | zero => exact absurd h0 (Nat.ne_of_gt hrS_pos)
        | succ m => simp [initUnboundedRegs]
      have hpack0 : packCfg (0, initUnboundedRegs (divOnConRegProgAux ast φ₀).1 xs.length) =
          initCfgV (divOnConRegProgAux ast φ₀).1 (0 : Nat) := by
        simp [packCfg, initCfgV, packRegs_initUnboundedRegs, xs, nat_pair_eq]
      have hrex := ((regExecV_iff_executes (r := (divOnConRegProgAux ast φ₀).1)
        (prog := (divOnConRegProgAux ast φ₀).2)
        (c₀ := (0, initUnboundedRegs (divOnConRegProgAux ast φ₀).1 xs.length)) hlen0 (k + 1)).1
        c' hc'_len hex')
      rw [hpack0] at hrex
      have hnz := hneverV (k + 1)
      rw [hrex.1, regStepOptV_packCfg hc'_len] at hnz
      rcases hs' : regStepCfg (divOnConRegProgAux ast φ₀).1 (divOnConRegProgAux ast φ₀).2 c' with _ | c''
      · exact absurd (by simp [hs']) hnz
      · exact ⟨c', hc'_len, hex', c'', hs'⟩
  have hnone := compileUnboundedProg_eval_none_of_never_halts hrS_pos (divOnConRegProgAux ast φ₀).2 false xs
    hnever_nat (c * (xs.length + 1) ^ k)
  exact hne hnone

/-- Under `Consistent Peano`, `divOnConCode` diverges forever on every input in `Nat`, hence
`¬PolyTimeCode divOnConCode`. -/
theorem not_polyTimeCode_divOnCon [Entailment.Consistent Peano] : ¬PolyTimeCode divOnConCode :=
  not_polyTimeCode_divOnCon_aux checkProofPeanoAST 13 fun ⟨d, hd⟩ => by
    have hcon : Peano.Consistent ℕ := (standard_consistent Peano).mpr inferInstance
    exact hcon ⟨d, (checkProofPeanoAST_result_ne_zero_iff_proof Nat d).mp hd⟩

/-- Diagonal language `selfHaltLang` testing whether `evalCode (wordRank xs) xs` ever halts with
`some false`, which is outside `SATCertificate.InP` by direct diagonalization. -/
noncomputable def selfHaltLang : Word → Bool :=
  haveI := Classical.propDecidable
  fun xs => decide (∃ t : Nat, PNP.BinaryMachine.evalCode (wordRank xs) xs t = some false)

/-- Arithmetic formula defining `selfHaltLang` on encoded HFS words. -/
def selfHaltFormula : ArithmeticSemisentence 1 :=
  “x. ∃ e t, !wordRankHFSDef.val e x ∧ !evaluateDef.val 1 e x t”

private theorem selfHaltFormula_eval {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (x : V) :
    selfHaltFormula.Evalb ![x] ↔ ∃ e t : V, e = wordRankHFS x ∧ 1 = evaluate e x t := by
  simp [selfHaltFormula, Evalb, eval_ex, eval_substs]

/-- Extended arithmetic specification `phiBad := Con(PA) ∧ selfHaltFormula` (provably empty in
`T_incon`, yet matching `selfHaltLang` on `Nat` under `Consistent Peano`). -/
noncomputable def phiBad : ArithmeticSemisentence 1 :=
  “x. !Peano.consistent ∧ !selfHaltFormula x”

private theorem phiBad_eval {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (x : V) :
    phiBad.Evalb ![x] ↔ Peano.Consistent V ∧ selfHaltFormula.Evalb ![x] := by
  simp [phiBad, Evalb, eval_substs, consistent.defined]

private theorem binary_evalCode_unique {e : Nat} {xs : Word} {t₁ t₂ : Nat} {b₁ b₂ : Bool}
    (h1 : PNP.BinaryMachine.evalCode e xs t₁ = some b₁)
    (h2 : PNP.BinaryMachine.evalCode e xs t₂ = some b₂) : b₁ = b₂ := by
  simp only [PNP.BinaryMachine.evalCode, PNP.BinaryMachine.evaluate_spec] at h1 h2
  obtain ⟨u₁, hu₁, f₁, he₁, ho₁⟩ := h1
  obtain ⟨u₂, hu₂, f₂, he₂, ho₂⟩ := h2
  rcases le_total t₁ t₂ with hle | hle
  · have hA : PNP.BinaryMachine.evaluate (PNP.BinaryMachine.decodeProgram e) xs t₂ = some b₁ :=
      (PNP.BinaryMachine.evaluate_spec _ _ _ _).mpr ⟨u₁, le_trans hu₁ hle, f₁, he₁, ho₁⟩
    have hB : PNP.BinaryMachine.evaluate (PNP.BinaryMachine.decodeProgram e) xs t₂ = some b₂ :=
      (PNP.BinaryMachine.evaluate_spec _ _ _ _).mpr ⟨u₂, hu₂, f₂, he₂, ho₂⟩
    exact Option.some.inj (hA.symm.trans hB)
  · have hA : PNP.BinaryMachine.evaluate (PNP.BinaryMachine.decodeProgram e) xs t₁ = some b₁ :=
      (PNP.BinaryMachine.evaluate_spec _ _ _ _).mpr ⟨u₁, hu₁, f₁, he₁, ho₁⟩
    have hB : PNP.BinaryMachine.evaluate (PNP.BinaryMachine.decodeProgram e) xs t₁ = some b₂ :=
      (PNP.BinaryMachine.evaluate_spec _ _ _ _).mpr ⟨u₂, le_trans hu₂ hle, f₂, he₂, ho₂⟩
    exact Option.some.inj (hA.symm.trans hB)

/-- `selfHaltLang` is not in `SATCertificate.InP` (nor even decidable by any `BinaryMachine`). -/
theorem selfHaltLang_not_inP : ¬SATCertificate.InP selfHaltLang := by
  rintro ⟨p, c, k, hp⟩
  let xs := wordUnrank (Encodable.encode p)
  have hrk : wordRank xs = Encodable.encode p := wordRank_wordUnrank _
  have hev : PNP.BinaryMachine.evalCode (Encodable.encode p) xs (c * (xs.length + 1) ^ k) =
      some (selfHaltLang xs) := by
    simpa [PNP.BinaryMachine.evalCode] using hp xs
  by_cases hs : selfHaltLang xs = true
  · have hht : ∃ t : Nat, PNP.BinaryMachine.evalCode (Encodable.encode p) xs t = some false := by
      simpa [selfHaltLang, hrk] using hs
    obtain ⟨t, ht⟩ := hht
    rw [hs] at hev
    exact Bool.false_ne_true (binary_evalCode_unique ht hev)
  · have hns : ¬∃ t : Nat, PNP.BinaryMachine.evalCode (Encodable.encode p) xs t = some false := by
      simpa [selfHaltLang, hrk] using hs
    have hbf : selfHaltLang xs = false := Bool.eq_false_iff.mpr hs
    rw [hbf] at hev
    exact hns ⟨c * (xs.length + 1) ^ k, hev⟩

private theorem next_of_observe_pos_V {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (e s : V)
    (h : PNP.ArithmeticExecution.observe e s ≠ 0) : PNP.ArithmeticExecution.next e s = s := by
  have hs : PNP.ArithmeticMachine.instruction e
        (PNP.ArithmeticExecution.label s) (PNP.ArithmeticExecution.head s) ≠ 0 ∧
      sndIdx (PNP.ArithmeticMachine.instruction e
        (PNP.ArithmeticExecution.label s) (PNP.ArithmeticExecution.head s)) = 0 ∧
      (PNP.ArithmeticExecution.head s = 1 ∨ PNP.ArithmeticExecution.head s = 2) := by
    by_contra hn; exact h (by simp [PNP.ArithmeticExecution.observe, hn])
  have hop : π₂ (PNP.ArithmeticMachine.instruction e
      (PNP.ArithmeticExecution.label s) (PNP.ArithmeticExecution.head s) - 1) = 0 := by
    simpa [sndIdx] using hs.2.1
  simp [PNP.ArithmeticExecution.next, hs.1, hop, PNP.ArithmeticExecution.action]

private def falseHaltProg : PNP.BinaryMachine.Program :=
  compileUnboundedProg 1 [mkHalt] false

/-- Falsifier Fix 1 (language-presentation counterexample): bare `Consistent T_incon` falsely
places the non-`P` presented specification `phiBad` into `ProvablePolyLangPres T_incon`. -/
theorem tIncon_proves_phiBad_provablePoly : ProvablePolyLangPres T_incon phiBad := by
  refine ⟨Encodable.encode falseHaltProg, 81, 1, complete.{0} T_incon _ fun M _ hM => ?_⟩
  have hI : M↓[ℒₒᵣ] ⊧* Peano := ModelsTheory.of_provably_subtheory M Peano T_incon inferInstance
  have hinc : ¬Peano.Consistent M := by
    have hs := Theory.Proof.sound (Entailment.by_axm
      (Or.inr (Set.mem_singleton (∼Peano.consistent.val : ArithmeticSentence)))) hM
    simpa [models_iff, consistent.defined] using hs
  have hphi_f : ∀ x : M, ¬phiBad.Evalb ![x] := fun x hx =>
    hinc ((phiBad_eval x).mp hx).1
  have hev1 : ∀ x : M,
      evaluate ((Encodable.encode falseHaltProg : Nat) : M) x
        (81 * power (WordNormalization.length x + 1) 1) = 1 := by
    intro x
    have hhalt : RegHaltsInV 1 [mkHalt] (initCfgV 1 (WordNormalization.length x)) 0 := by
      have hinit0 : initCfgV (V := M) 1 (WordNormalization.length x) =
          ⟪((0 : Nat) : M), ⟪WordNormalization.length x, 0⟫⟫ := by simp [initCfgV, initRegsV]
      refine ⟨?_, fun _ hu => (not_lt_of_ge (Arithmetic.zero_le _) hu).elim⟩
      rw [regRunCfgV_zero, hinit0, regStepOptV_lookup_nat]
      simp [mkHalt, execInstrOptV, instrHalts]
    obtain ⟨T_tot, _, htot_hi, hge, _⟩ :=
      compileUnboundedProg_evalV_of_halts (by decide : 0 < 1) [mkHalt] false x hhalt
    apply hge
    calc T_tot ≤ 16 * (0 + 1) * (0 + 2 * WordNormalization.length x + ((1 : Nat) : M) + 4) + 1 := htot_hi
      _ = 32 * WordNormalization.length x + 81 := by norm_num; ring
      _ ≤ 81 * WordNormalization.length x + 81 := add_le_add (Arithmetic.mul_le_mul_right (by norm_num)) (le_refl 81)
      _ = 81 * (WordNormalization.length x + 1) := by ring
      _ = 81 * power (WordNormalization.length x + 1) 1 := by rw [power_one]
  have hno2 : ∀ x t : M, evaluate ((Encodable.encode falseHaltProg : Nat) : M) x t = 2 → False := by
    intro x t ht2
    have h1 := hev1 x
    set t₀ := 81 * power (WordNormalization.length x + 1) 1
    rcases le_total t t₀ with hle | hle
    · obtain ⟨d, hd⟩ := le_iff_exists_add.mp hle
      have hnz : PNP.ArithmeticExecution.observe ((Encodable.encode falseHaltProg : Nat) : M)
          (PNP.ArithmeticExecution.run ((Encodable.encode falseHaltProg : Nat) : M) (init x) t) ≠ 0 := by
        rw [← evaluate, ht2]; exact by norm_num
      have hfix := next_of_observe_pos_V _ _ hnz
      have h2 : evaluate ((Encodable.encode falseHaltProg : Nat) : M) x t₀ = 2 := by
        rw [hd, evaluate, PNP.ArithmeticRunLaws.run_add,
          PNP.ArithmeticRunLaws.run_fixed _ _ _ hfix, ← evaluate, ht2]
      exact (by norm_num : (2 : M) ≠ 1) (h2.symm.trans h1)
    · obtain ⟨d, hd⟩ := le_iff_exists_add.mp hle
      have hnz : PNP.ArithmeticExecution.observe ((Encodable.encode falseHaltProg : Nat) : M)
          (PNP.ArithmeticExecution.run ((Encodable.encode falseHaltProg : Nat) : M) (init x) t₀) ≠ 0 := by
        rw [← evaluate, h1]; exact Arithmetic.one_ne_zero
      have hfix := next_of_observe_pos_V _ _ hnz
      have h1' : evaluate ((Encodable.encode falseHaltProg : Nat) : M) x t = 1 := by
        rw [hd, evaluate, PNP.ArithmeticRunLaws.run_add,
          PNP.ArithmeticRunLaws.run_fixed _ _ _ hfix, ← evaluate, h1]
      exact (by norm_num : (1 : M) ≠ 2) (h1'.symm.trans ht2)
  rw [models_iff, map_and, and_eq, ← models_iff, ← models_iff]
  refine ⟨(models_langSpecCorrect (V := M) phiBad _ 81 1).mpr fun x => ?_, ?_⟩
  · refine ⟨⟨fun h2 => False.elim (hno2 x _ h2), fun hp => False.elim (hphi_f x hp)⟩,
      ⟨fun _ => hphi_f x, fun _ => by simpa using hev1 x⟩⟩
  · rw [models_timeBound_subst3]
    intro x
    have h1 : evaluate ((Encodable.encode falseHaltProg : Nat) : M) x
        (((81 : Nat) : M) * power (WordNormalization.length x + 1) ((1 : Nat) : M)) = 1 := by
      simpa using hev1 x
    rw [h1]
    exact Arithmetic.one_ne_zero

/-- Under `Consistent Peano`, `langOf phiBad = selfHaltLang`, hence `¬InPLangPres phiBad`. -/
theorem phiBad_nat_not_inP [Entailment.Consistent Peano] : ¬InPLangPres phiBad := by
  intro hP
  apply selfHaltLang_not_inP
  have hcon : Peano.Consistent ℕ := (standard_consistent Peano).mpr inferInstance
  have heq : langOf phiBad = selfHaltLang := by
    funext xs
    classical
    simp only [langOf, selfHaltLang, phiBad_eval, selfHaltFormula_eval]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨_, e, t, rfl, hev⟩
      refine ⟨t, ?_⟩
      have hnat : wordRankHFS (V := Nat) (encodeWordNat xs) = wordRank xs := by
        simpa [encodeWordNat_eq xs] using wordRankHFS_encodeWordNat xs
      rw [hnat] at hev
      have hcor := PNP.ArithmeticCorrespondence.evaluate_code_encodeWord (wordRank xs) xs t
      rw [← encodeWordNat_eq xs] at hcor
      have hev' : Encodable.encode (PNP.BinaryMachine.evalCode (wordRank xs) xs t) = 1 :=
        hcor.symm.trans hev.symm
      exact Encodable.encode_injective hev'
    · rintro ⟨t, ht⟩
      refine ⟨hcon, wordRank xs, t, ?_, ?_⟩
      · simpa [encodeWordNat_eq xs] using (wordRankHFS_encodeWordNat xs).symm
      · have hcor := PNP.ArithmeticCorrespondence.evaluate_code_encodeWord (wordRank xs) xs t
        rw [← encodeWordNat_eq xs, ht] at hcor
        exact hcor.symm
  rwa [InPLangPres, heq] at hP

/-- Combined Falsifier Fix 1 package: `T_incon = Peano ∪ Peano.Incon` is consistent yet breaks
`ProvP(T) ⊆ P` (both at program level and presented-language level) and breaks two-sided
runtime independence of `M_F`. -/
theorem bare_consistent_insufficient [Entailment.Consistent Peano] :
    Entailment.Consistent T_incon ∧ ¬T_incon.SoundOnHierarchy 𝚺 1 ∧
    (T_incon ⊢ ∼polyTimeSentence mfCode) ∧
    (ProvablePolyProg T_incon divOnConCode ∧ ¬PolyTimeCode divOnConCode) ∧
    (ProvablePolyLangPres T_incon phiBad ∧ ¬InPLangPres phiBad) :=
  ⟨consistent_tIncon, tIncon_not_sigma1Sound, tIncon_proves_not_mf_polyTime,
    ⟨tIncon_proves_divOnCon_polyTime, not_polyTimeCode_divOnCon⟩,
    ⟨tIncon_proves_phiBad_provablePoly, phiBad_nat_not_inP⟩⟩

/-! ### 4. Hartmanis '79 Provable-Runtime Gap (`ProvP_prog(Peano) ⊊ PolyTimeCode`) -/

/-- Under standard-model soundness of `Peano` (`[ℕ↓[ℒₒᵣ] ⊧* Peano]`), every `Peano`-provably
polynomial-time program lies in `PolyTimeCode`, and the inclusion is strict (`mfCode ∈ PolyTimeCode \ ProvP(Peano)`). -/
theorem provablePolyProg_peano_strict_subset_polyTimeCode [Entailment.Consistent Peano] :
    (∀ e : Nat, ProvablePolyProg Peano e → PolyTimeCode e) ∧
    (PolyTimeCode mfCode ∧ ¬ProvablePolyProg Peano mfCode) :=
  ⟨fun _ => provablePolyProg_peano_subset_polyTimeCode, hh76_mf_polyTimeCode, hh76_mf_unprovable_polyTime⟩

end PNP.HH76ProvableTimeAndGapCore
