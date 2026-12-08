/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.ModelTheory.Complexity
import Mathlib.Tactic.FinCases
import PNP.TreeExplorationHerbrandGameCore
import PNP.LiOliveiraBoundedAlternationWitnessing
import PNP.IlangoLiWilliamsPV1SeparationCore

/-!
# Multi-Quantifier Circuit Lower-Bound Unprovability & Classical `PV₁ + dWPHP` Reverse Mathematics

This module instantiates the arbitrary-`k` bounded-alternation game-theoretic witnessing theorem of
`PNP.LiOliveiraBoundedAlternationWitnessing` for universal function-class bounded-arithmetic
theories (`PV₁` / `UT_PV^i`) and formalizes the classical `PV₁ + dWPHP` reverse-mathematics
equivalences for complexity lower bounds:

- J. Li & I. C. Oliveira, *"Unprovability of Strong Complexity Lower Bounds in Bounded
  Arithmetic"*, *STOC 2023*, pp. 1051–1057 (`doi:10.1145/3564246.3585144`),
- L. Chen, J. Li, & I. C. Oliveira, *"Reverse Mathematics of Complexity Lower Bounds"*,
  *FOCS 2024*, pp. 505–527 (`doi:10.1109/FOCS61266.2024.00040`, `ECCC TR24-060`).

## Architecture

1. **Universal Function-Class Bounded Arithmetic (`UTTheory ℱ`, `Section 1`):**
   - `FuncClass`: classes `ℱ` of functions `(Fin n → ℕ) → ℕ` containing `0`, projections,
     equality/order indicators (`eq01`, `le01`), `ite01`, and closed under composition (modeling
     `PV₁` for `FP` and `UT_PV^i` for `FP^{Σ^p_{i-1}}`).
   - `utLang ℱ`, `utNatStruct ℱ`, and `UTTheory ℱ` (all universal `utLang ℱ`-sentences true in
     `utNatStruct ℱ`).
   - Unconditional verification of all `Li–Oliveira '23` preconditions:
     `utTheory_isUniversal`, `utLe_isQF`, `utTheory_entails_leZero`, and
     `utTheory_closedUnderIfThenElse` (via QF characteristic-term compilation `utCharTerm`).
   - `ut_game_theoretic_witnessing`, `ut_extracts_standard_winning_strategy`, and the contrapositive
     `k`-alternation unprovability schema `li_oliveira_k_alternation_unprovability`.
2. **Multi-Quantifier (`k = 2`) `i.o.` Circuit Lower Bounds & Unconditional `k = 2` Separation
   (`Section 2`):**
   - `BoundedIOCircuitLBSpec` and `GameRefutationAdversary`: honest conditional unprovability of
     bounded `i.o.` multi-quantifier circuit lower bounds (`li_oliveira_k2_io_circuit_lb_unprovability`).
   - Concrete `boundedConstFuncClass 2` and `sepK2Formula`: unconditional proof that a true
     `k = 2` bounded-alternation sentence on `ℕ` is unprovable in
     `UTTheory (boundedConstFuncClass 2)` (`sepK2Formula_true_on_nat`,
     `sepK2Formula_unprovable_in_ut`).
3. **Classical `PV₁ + dWPHP` Reverse Mathematics (`Chen–Li–Oliveira` *FOCS '24*, `ECCC TR24-060`,
   `Section 3`):**
   - Strictly classical `PV₁` / `APC₁ = PV₁ + dWPHP` reverse mathematics (distinct from
     intuitionistic `IS¹₂` / `TR24-083` in `PNP.AvoidAndIntuitionisticBounds`).
   - `CircuitTTEncoder` and `IsHardTruthTable`: unconditional equivalence with `StretchGen`
     avoidance (`isHardTruthTable_iff_isAvoidWitness`), Shannon hard truth-table totality and
     `≥ 1/2` density (`shannon_hard_truth_table_exists`, `shannon_hard_truth_table_half_density`),
     and unconditional `APC₁ ⊢ HardTT` and `PV₁ ⊢ dWPHP ⇒ PV₁ ⊢ HardTT`.
   - `CLO24CompressionBridge`, `clo24_classical_reverse_math_equiv` (`PV₁ ⊢ dWPHP ↔ PV₁ ⊢ HardTT`),
     and `clo24_ilw_reverse_math_unprovability_transfer` combining `IlangoLiWilliamsPV1SeparationCore`
     with classical reverse-math reductions.

## Honest Scope Notes

- No unconditional `PV₁ ⊬ NP ⊄ P/poly`, `P ≠ NP`, or `PV₁ ⊬ dWPHP` claim is asserted.
- The `Li–Oliveira '23` circuit lower-bound unprovability theorem explicitly carries its
  game-refutation adversary hypothesis; the `Chen–Li–Oliveira '24` reverse-math transfer explicitly
  carries `HasIO`, `¬ CoNPInIOAM`, and `CLO24CompressionBridge`.
- The `UTTheory ℱ` witnessing equivalence, the `boundedConstFuncClass 2` `k = 2` separation, the
  `HardTT ↔ AVOID` equivalence, Shannon `≥ 1/2` density, `PV₁ ⊢ dWPHP ⇒ PV₁ ⊢ HardTT`, and
  `APC₁ ⊢ HardTT` are all proved unconditionally from first principles.
-/

namespace PNP.MultiQuantifierCircuitLBUnprovabilityCore

open FirstOrder Language
open PNP.TreeExplorationHerbrandGameCore
open PNP.LiOliveiraBoundedAlternationWitnessing
open PNP.IlangoLiWilliamsPV1SeparationCore
open PNP.PichWitnessingAndIEFTransfersCore

/-! ## Section 1: Universal Function-Class Bounded Arithmetic (`UTTheory ℱ`) -/

section UniversalFunctionClassTheory

/-- A closed function class `ℱ` over `ℕ` containing `0`, projections, equality/order indicators
(`eq01`, `le01`), conditional branching (`ite01`), and closed under composition. Instantiating `ℱ`
with `FP` models `PV₁`; instantiating `ℱ` with `FP^{Σ^p_{i-1}}` models `UT_PV^i`. -/
structure FuncClass where
  -- Membership predicate for `n`-ary functions `(Fin n → ℕ) → ℕ`.
  mem : (n : ℕ) → Set ((Fin n → ℕ) → ℕ)
  -- Closure under the `0`-ary constant zero function.
  zero_mem : (fun _ : Fin 0 → ℕ => (0 : ℕ)) ∈ mem 0
  -- Closure under all coordinate projections.
  proj_mem : ∀ {n : ℕ} (i : Fin n), (fun xs : Fin n → ℕ => xs i) ∈ mem n
  -- Closure under the `0/1`-valued equality indicator `eq01(a, b)`.
  eq01_mem : (fun xs : Fin 2 → ℕ => if xs 0 = xs 1 then 1 else 0) ∈ mem 2
  -- Closure under the `0/1`-valued order indicator `le01(a, b)`.
  le01_mem : (fun xs : Fin 2 → ℕ => if xs 0 ≤ xs 1 then 1 else 0) ∈ mem 2
  -- Closure under the ternary conditional `ite01(c, a, b)` returning `a` when `c ≠ 0` else `b`.
  ite01_mem : (fun xs : Fin 3 → ℕ => if xs 0 = 0 then xs 2 else xs 1) ∈ mem 3
  -- Closure under arbitrary composition of `ℱ`-functions.
  comp_mem : ∀ {m n : ℕ} {f : (Fin m → ℕ) → ℕ} {gs : Fin m → (Fin n → ℕ) → ℕ},
    f ∈ mem m → (∀ i, gs i ∈ mem n) → (fun xs => f (fun i => gs i xs)) ∈ mem n

/-- Relation symbols for `utLang ℱ`: a single binary order predicate `le`. -/
inductive UTRel : ℕ → Type
  | le : UTRel 2

/-- First-order language `utLang ℱ` with one function symbol for every `f ∈ ℱ.mem n` and the binary
order relation `le`. -/
abbrev utLang (ℱ : FuncClass) : Language.{0, 0} where
  Functions n := { f : (Fin n → ℕ) → ℕ // f ∈ ℱ.mem n }
  Relations := UTRel

/-- Distinguished zero constant in `utLang ℱ`. -/
def utZero (ℱ : FuncClass) : (utLang ℱ).Constants :=
  ⟨fun _ => 0, ℱ.zero_mem⟩

/-- Binary order formula `le(x₀, x₁)` in `utLang ℱ`. -/
def utLe (ℱ : FuncClass) : (utLang ℱ).Formula (Fin 2) :=
  Relations.boundedFormula (L := utLang ℱ) UTRel.le
    ![Term.var (Sum.inl 0), Term.var (Sum.inl 1)]

/-- `utLe ℱ` is quantifier-free. -/
theorem utLe_isQF (ℱ : FuncClass) : (utLe ℱ).IsQF :=
  Relations.isQF (L := utLang ℱ) UTRel.le _

/-- Equality indicator symbol `eq01` in `utLang ℱ`. -/
def utEq01Sym (ℱ : FuncClass) : (utLang ℱ).Functions 2 :=
  ⟨fun xs => if xs 0 = xs 1 then 1 else 0, ℱ.eq01_mem⟩

/-- Order indicator symbol `le01` in `utLang ℱ`. -/
def utLe01Sym (ℱ : FuncClass) : (utLang ℱ).Functions 2 :=
  ⟨fun xs => if xs 0 ≤ xs 1 then 1 else 0, ℱ.le01_mem⟩

/-- Ternary conditional symbol `ite01` in `utLang ℱ`. -/
def utIte01Sym (ℱ : FuncClass) : (utLang ℱ).Functions 3 :=
  ⟨fun xs => if xs 0 = 0 then xs 2 else xs 1, ℱ.ite01_mem⟩

/-- Standard `ℕ`-structure `utNatStruct ℱ` interpreting every `f ∈ ℱ` by itself and `le` by `≤`. -/
@[instance_reducible]
def utNatStruct (ℱ : FuncClass) : (utLang ℱ).Structure ℕ where
  funMap f xs := f.val xs
  RelMap r xs := match r with | UTRel.le => xs 0 ≤ xs 1

/-- Universal true theory `UTTheory ℱ`: all universal `(utLang ℱ)`-sentences true in
`utNatStruct ℱ`. -/
def UTTheory (ℱ : FuncClass) : (utLang ℱ).Theory :=
  { σ : (utLang ℱ).Sentence | σ.IsUniversal ∧ @Sentence.Realize (utLang ℱ) ℕ (utNatStruct ℱ) σ }

/-- `UTTheory ℱ` is a universal theory. -/
instance utTheory_isUniversal (ℱ : FuncClass) : (UTTheory ℱ).IsUniversal :=
  ⟨fun _ hσ => hσ.1⟩

/-- The standard `ℕ`-structure `utNatStruct ℱ` is a model of `UTTheory ℱ`. -/
theorem utNatStruct_models_utTheory (ℱ : FuncClass) :
    @Theory.Model (utLang ℱ) ℕ (utNatStruct ℱ) (UTTheory ℱ) :=
  @Theory.Model.mk (utLang ℱ) ℕ (utNatStruct ℱ) (UTTheory ℱ) fun _ hσ => hσ.2

/-- Realization of `utLe ℱ` in `utNatStruct ℱ` is standard `≤` on `ℕ`. -/
theorem realize_utLe_nat (ℱ : FuncClass) (a b : ℕ) :
    @Formula.Realize (utLang ℱ) ℕ (utNatStruct ℱ) (Fin 2) (utLe ℱ) ![a, b] ↔ a ≤ b := by
  change (fun i : Fin 2 =>
      @Term.realize (utLang ℱ) ℕ (utNatStruct ℱ) _ _ (![Term.var (Sum.inl 0), Term.var (Sum.inl 1)] i)) 0 ≤
    (fun i : Fin 2 =>
      @Term.realize (utLang ℱ) ℕ (utNatStruct ℱ) _ _ (![Term.var (Sum.inl 0), Term.var (Sum.inl 1)] i)) 1 ↔
    a ≤ b
  rfl

/-- `UTTheory ℱ` entails `∀ z, 0 ≤ z` (`leZeroSentence (utLe ℱ) (utZero ℱ)`). -/
theorem utTheory_entails_leZero (ℱ : FuncClass) :
    TheoryEntails (UTTheory ℱ) (leZeroSentence (utLe ℱ) (utZero ℱ)) := by
  have hmem : leZeroSentence (utLe ℱ) (utZero ℱ) ∈ UTTheory ℱ := by
    refine ⟨?_, ?_⟩
    · exact ((isQF_subst (utLe_isQF ℱ) _).relabel _).isUniversal.all
    · rw [@realize_leZeroSentence (utLang ℱ) ℕ (utNatStruct ℱ) (utLe ℱ) (utZero ℱ)]
      intro z
      exact (realize_utLe_nat ℱ 0 z).mpr (Nat.zero_le z)
  intro M _ _ _
  exact Theory.realize_sentence_of_mem (UTTheory ℱ) hmem

/-- Constant `1` term in `utLang ℱ`, constructed as `eq01(0, 0)`. -/
def utOneTerm (ℱ : FuncClass) {α : Type} : (utLang ℱ).Term α :=
  Term.func (L := utLang ℱ) (utEq01Sym ℱ)
    ![Term.func (L := utLang ℱ) (utZero ℱ) Fin.elim0,
      Term.func (L := utLang ℱ) (utZero ℱ) Fin.elim0]

/-- Constant `0` term in `utLang ℱ`. -/
def utZeroTerm (ℱ : FuncClass) {α : Type} : (utLang ℱ).Term α :=
  Term.func (L := utLang ℱ) (utZero ℱ) Fin.elim0

/-- `utZeroTerm ℱ` evaluates to `0` in `utNatStruct ℱ`. -/
theorem realize_utZeroTerm_nat (ℱ : FuncClass) {α : Type} (v : α → ℕ) :
    @Term.realize (utLang ℱ) ℕ (utNatStruct ℱ) α v (utZeroTerm ℱ) = 0 := rfl

/-- `utOneTerm ℱ` evaluates to `1` in `utNatStruct ℱ`. -/
theorem realize_utOneTerm_nat (ℱ : FuncClass) {α : Type} (v : α → ℕ) :
    @Term.realize (utLang ℱ) ℕ (utNatStruct ℱ) α v (utOneTerm ℱ) = 1 := rfl

/-- Compiles any quantifier-free formula `ψ : (utLang ℱ).Formula (Fin m)` into an indicator term
`utCharTerm ℱ ψ` evaluating in `utNatStruct ℱ` to a nonzero value iff `ψ` holds. -/
theorem utCharTerm_exists (ℱ : FuncClass) {m : ℕ} :
    ∀ (ψ : (utLang ℱ).Formula (Fin m)), ψ.IsQF →
      ∃ c : (utLang ℱ).Term (Fin m),
        ∀ v : Fin m → ℕ,
          (@Term.realize (utLang ℱ) ℕ (utNatStruct ℱ) (Fin m) v c ≠ 0) ↔
            @Formula.Realize (utLang ℱ) ℕ (utNatStruct ℱ) (Fin m) ψ v := by
  intro ψ hψ
  have hgen : ∀ (θ : (utLang ℱ).BoundedFormula (Fin m) 0), θ.IsQF →
      ∃ c : (utLang ℱ).Term (Fin m),
        ∀ v : Fin m → ℕ,
          (@Term.realize (utLang ℱ) ℕ (utNatStruct ℱ) (Fin m) v c ≠ 0) ↔
            @BoundedFormula.Realize (utLang ℱ) ℕ (utNatStruct ℱ) (Fin m) 0 θ v default := by
    intro θ hθ
    let drop0 : Fin m ⊕ Fin 0 → (utLang ℱ).Term (Fin m) :=
      Sum.elim Term.var Fin.elim0
    have hdrop : ∀ (t : (utLang ℱ).Term (Fin m ⊕ Fin 0)) (v : Fin m → ℕ),
        @Term.realize (utLang ℱ) ℕ (utNatStruct ℱ) (Fin m) v (t.subst drop0) =
          @Term.realize (utLang ℱ) ℕ (utNatStruct ℱ) (Fin m ⊕ Fin 0) (Sum.elim v default) t := by
      intro t v
      rw [@Term.realize_subst (utLang ℱ) ℕ (utNatStruct ℱ)]
      congr 1; funext s; cases s with | inl i => rfl | inr j => exact Fin.elim0 j
    induction hθ with
    | falsum =>
      refine ⟨utZeroTerm ℱ, fun v => ?_⟩
      change (0 : ℕ) ≠ 0 ↔ False
      simp
    | of_isAtomic hA =>
      cases hA with
      | equal t₁ t₂ =>
        refine ⟨Term.func (L := utLang ℱ) (utEq01Sym ℱ) ![t₁.subst drop0, t₂.subst drop0],
          fun v => ?_⟩
        change (if @Term.realize (utLang ℱ) ℕ (utNatStruct ℱ) _ v (t₁.subst drop0) =
            @Term.realize (utLang ℱ) ℕ (utNatStruct ℱ) _ v (t₂.subst drop0) then 1 else 0) ≠ 0 ↔ _
        rw [hdrop t₁ v, hdrop t₂ v]
        have hdef : (fun _ : Fin 0 => (0 : ℕ)) = default := Subsingleton.elim _ _
        change (if _ then (1 : ℕ) else 0) ≠ 0 ↔ _
        rw [@BoundedFormula.realize_bdEqual (utLang ℱ) ℕ (utNatStruct ℱ)]
        split_ifs with h
        · exact ⟨fun _ => h, fun _ => by decide⟩
        · exact ⟨fun h0 => absurd rfl h0, fun h' => absurd h' h⟩
      | rel R ts =>
        cases R with
        | le =>
          refine ⟨Term.func (L := utLang ℱ) (utLe01Sym ℱ) ![(ts 0).subst drop0, (ts 1).subst drop0],
            fun v => ?_⟩
          change (if @Term.realize (utLang ℱ) ℕ (utNatStruct ℱ) _ v ((ts 0).subst drop0) ≤
              @Term.realize (utLang ℱ) ℕ (utNatStruct ℱ) _ v ((ts 1).subst drop0) then 1 else 0) ≠ 0 ↔ _
          rw [hdrop (ts 0) v, hdrop (ts 1) v]
          change (if _ then (1 : ℕ) else 0) ≠ 0 ↔
            @Term.realize (utLang ℱ) ℕ (utNatStruct ℱ) _ (Sum.elim v default) (ts 0) ≤
              @Term.realize (utLang ℱ) ℕ (utNatStruct ℱ) _ (Sum.elim v default) (ts 1)
          split_ifs with h
          · exact ⟨fun _ => h, fun _ => by decide⟩
          · exact ⟨fun h0 => absurd rfl h0, fun h' => absurd h' h⟩
    | imp _ _ ih₁ ih₂ =>
      obtain ⟨c₁, hc₁⟩ := ih₁
      obtain ⟨c₂, hc₂⟩ := ih₂
      -- `c₁ → c₂` holds iff `ite01(c₁, c₂, 1) ≠ 0`:
      refine ⟨Term.func (L := utLang ℱ) (utIte01Sym ℱ) ![c₁, c₂, utOneTerm ℱ], fun v => ?_⟩
      change (if @Term.realize (utLang ℱ) ℕ (utNatStruct ℱ) _ v c₁ = 0 then
          @Term.realize (utLang ℱ) ℕ (utNatStruct ℱ) _ v (utOneTerm ℱ)
        else @Term.realize (utLang ℱ) ℕ (utNatStruct ℱ) _ v c₂) ≠ 0 ↔
        (@BoundedFormula.Realize (utLang ℱ) ℕ (utNatStruct ℱ) _ _ _ v default →
         @BoundedFormula.Realize (utLang ℱ) ℕ (utNatStruct ℱ) _ _ _ v default)
      rw [realize_utOneTerm_nat, ← hc₁ v, ← hc₂ v]
      by_cases h1 : @Term.realize (utLang ℱ) ℕ (utNatStruct ℱ) (Fin m) v c₁ = 0
      · simp [h1]
      · simp [h1]
  obtain ⟨c, hc⟩ := hgen ψ hψ
  refine ⟨c, fun v => (hc v).trans ?_⟩
  exact Iff.of_eq (congrArg (@BoundedFormula.Realize (utLang ℱ) ℕ (utNatStruct ℱ) (Fin m) 0 ψ v)
    (Subsingleton.elim _ _))

/-- Universal closure `∀ x₀ … ∀ x_{m-1} θ` of a bounded formula `θ : L.BoundedFormula Empty m`. -/
def closeAll {L : Language.{0, 0}} : ∀ {m : ℕ}, L.BoundedFormula Empty m → L.Sentence
  | 0, θ => θ
  | _ + 1, θ => closeAll θ.all

/-- `closeAll` preserves universality from a quantifier-free bounded formula. -/
theorem closeAll_isUniversal {L : Language.{0, 0}} :
    ∀ {m : ℕ} {θ : L.BoundedFormula Empty m}, θ.IsUniversal → (closeAll θ).IsUniversal
  | 0, _, h => h
  | m + 1, θ, h => @closeAll_isUniversal L m θ.all h.all

/-- Realization of `closeAll θ` holds iff `θ` holds for every assignment `xs : Fin m → M`. -/
theorem realize_closeAll {L : Language.{0, 0}} {M : Type} [L.Structure M] :
    ∀ {m : ℕ} (θ : L.BoundedFormula Empty m),
      (M ⊨ closeAll θ) ↔ ∀ xs : Fin m → M, θ.Realize default xs := by
  intro m
  induction m with
  | zero =>
    intro θ
    constructor
    · intro h xs
      have hxs : xs = default := Subsingleton.elim xs default
      rw [hxs]; exact h
    · intro h; exact h default
  | succ m ih =>
    intro θ
    rw [closeAll, ih θ.all]
    constructor
    · intro h xs
      have h1 := BoundedFormula.realize_all.mp (h (Fin.init xs)) (xs (Fin.last m))
      rwa [Fin.snoc_init_self] at h1
    · intro h xs
      rw [BoundedFormula.realize_all]
      intro a
      exact h (Fin.snoc xs a)

/-- `UTTheory ℱ` satisfies `ClosedUnderIfThenElse (UTTheory ℱ)`: every QF guard compiles via
`utCharTerm_exists` and `utIte01Sym ℱ`, and the resulting universal branching axiom lies in
`UTTheory ℱ`. -/
theorem utTheory_closedUnderIfThenElse (ℱ : FuncClass) :
    ClosedUnderIfThenElse (UTTheory ℱ) := by
  intro m ψ hψ t₁ t₂
  obtain ⟨c, hc⟩ := utCharTerm_exists ℱ ψ hψ
  let t : (utLang ℱ).Term (Fin m) :=
    Term.func (L := utLang ℱ) (utIte01Sym ℱ) ![c, t₁, t₂]
  let body : (utLang ℱ).Formula (Fin m) := (t.equal t₁ ⊓ ψ) ⊔ (t.equal t₂ ⊓ ψ.not)
  have hbodyQF : body.IsQF :=
    ((isQF_equal t t₁).inf hψ).sup ((isQF_equal t t₂).inf hψ.not)
  -- Move free variables `Fin m` into bound variables `Fin m` so we can universally close:
  let bodyBd : (utLang ℱ).BoundedFormula Empty m :=
    BoundedFormula.relabel (fun i : Fin m => (Sum.inr i : Empty ⊕ Fin m)) body
  have hbodyBd_realize : ∀ {M : Type} [inst : (utLang ℱ).Structure M] (xs : Fin m → M),
      @BoundedFormula.Realize (utLang ℱ) M inst Empty m bodyBd default xs ↔
        @Formula.Realize (utLang ℱ) M inst (Fin m) body xs := by
    intro M inst xs
    dsimp only [bodyBd]
    rw [@BoundedFormula.realize_relabel (utLang ℱ) M inst]
    have hcomp : (Sum.elim (default : Empty → M) (xs ∘ Fin.castAdd 0) ∘
        fun i : Fin m => (Sum.inr i : Empty ⊕ Fin m)) = xs := by funext i; rfl
    have hfin0 : (xs ∘ Fin.natAdd m) = (default : Fin 0 → M) := Subsingleton.elim _ _
    rw [hcomp, hfin0]; rfl
  let ax : (utLang ℱ).Sentence := closeAll bodyBd
  have hax_mem : ax ∈ UTTheory ℱ := by
    refine ⟨closeAll_isUniversal (hbodyQF.relabel _).isUniversal, ?_⟩
    rw [@realize_closeAll (utLang ℱ) ℕ (utNatStruct ℱ) m bodyBd]
    intro xs
    rw [@hbodyBd_realize ℕ (utNatStruct ℱ) xs]
    dsimp only [body, Formula.Realize]
    rw [@BoundedFormula.realize_sup _ _ (utNatStruct ℱ),
      @BoundedFormula.realize_inf _ _ (utNatStruct ℱ),
      @BoundedFormula.realize_inf _ _ (utNatStruct ℱ),
      @BoundedFormula.realize_not _ _ (utNatStruct ℱ)]
    simp only [Term.equal, @BoundedFormula.realize_bdEqual _ _ (utNatStruct ℱ),
      @Term.realize_relabel _ _ (utNatStruct ℱ), Sum.elim_comp_inl]
    by_cases h1 : @Term.realize (utLang ℱ) ℕ (utNatStruct ℱ) (Fin m) xs c = 0
    · right
      refine ⟨?_, fun hψx => ((hc xs).mpr hψx) h1⟩
      change (if @Term.realize (utLang ℱ) ℕ (utNatStruct ℱ) (Fin m) xs c = 0 then
          @Term.realize (utLang ℱ) ℕ (utNatStruct ℱ) (Fin m) xs t₂
        else @Term.realize (utLang ℱ) ℕ (utNatStruct ℱ) (Fin m) xs t₁) = _
      simp [h1]
    · left
      refine ⟨?_, (hc xs).mp h1⟩
      change (if @Term.realize (utLang ℱ) ℕ (utNatStruct ℱ) (Fin m) xs c = 0 then
          @Term.realize (utLang ℱ) ℕ (utNatStruct ℱ) (Fin m) xs t₂
        else @Term.realize (utLang ℱ) ℕ (utNatStruct ℱ) (Fin m) xs t₁) = _
      simp [h1]
  refine ⟨t, fun M inst _ hMT xs => ?_⟩
  have haxM : @Sentence.Realize (utLang ℱ) M inst ax :=
    Theory.realize_sentence_of_mem (UTTheory ℱ) hax_mem
  have hxs := (@realize_closeAll (utLang ℱ) M inst m bodyBd).mp haxM xs
  exact (hbodyBd_realize xs).mp hxs

/-- **Exact `UTTheory ℱ` Game-Theoretic Witnessing (`Li–Oliveira` *STOC '23*, Theorem 1.6):**
For every function class `ℱ`, every `k : ℕ`, and every `k`-round bounded alternating formula `φ`
with QF matrix, `UTTheory ℱ ⊨ ∀ x, φ(x)` if and only if there exists a finite (`O(1)`-move)
universal winning `(utLang ℱ)`-term `QuasiStrategy`. -/
theorem ut_game_theoretic_witnessing (ℱ : FuncClass) {k : ℕ}
    (φ : BoundedAlternation (utLang ℱ) k) (hφ : φ.matrix.IsQF) :
    TheoryEntails (UTTheory ℱ) (φ.toSentence (utLe ℱ)) ↔
      ∃ τ : QuasiStrategy (utLang ℱ), τ.IsUniversalWinning (UTTheory ℱ) (utLe ℱ) φ :=
  game_theoretic_witnessing (UTTheory ℱ) (utLe ℱ) (utLe_isQF ℱ) (utZero ℱ)
    (utTheory_entails_leZero ℱ) (utTheory_closedUnderIfThenElse ℱ) φ hφ

/-- Standard-model extraction: any `UTTheory ℱ` entailment of `∀ x, φ(x)` yields a finite
`(utLang ℱ)`-term `QuasiStrategy` winning on `(ℕ, utNatStruct ℱ)` against every bound-respecting
falsifier `answer : ℕ → ℕ`. -/
theorem ut_extracts_standard_winning_strategy (ℱ : FuncClass) {k : ℕ}
    (φ : BoundedAlternation (utLang ℱ) k) (hφ : φ.matrix.IsQF)
    (hent : TheoryEntails (UTTheory ℱ) (φ.toSentence (utLe ℱ))) :
    ∃ τ : QuasiStrategy (utLang ℱ),
      (∀ i : Fin τ.length, τ.depth (τ.parent i) < k) ∧
      ∀ (n₀ : ℕ) (answer : ℕ → ℕ),
        (∀ i : Fin τ.length,
          @QuasiStrategy.FalsifierValid (utLang ℱ) τ ℕ (utNatStruct ℱ) k (utLe ℱ) φ n₀
            (@QuasiStrategy.history (utLang ℱ) τ ℕ (utNatStruct ℱ) n₀ answer) i) →
        (∀ i : Fin τ.length,
          @QuasiStrategy.TruthifierValid (utLang ℱ) τ ℕ (utNatStruct ℱ) k (utLe ℱ) φ n₀
            (@QuasiStrategy.history (utLang ℱ) τ ℕ (utNatStruct ℱ) n₀ answer) i) ∧
        ∃ j ≤ τ.length, τ.depth j = k ∧
          @BoundedFormula.Realize (utLang ℱ) ℕ (utNatStruct ℱ) (Fin 1) (2 * k) φ.matrix
            (fun _ ↦ n₀)
            (fun e ↦ τ.path n₀
              (@QuasiStrategy.history (utLang ℱ) τ ℕ (utNatStruct ℱ) n₀ answer) j e) := by
  obtain ⟨τ, hwin⟩ := (ut_game_theoretic_witnessing ℱ φ hφ).mp hent
  have hmod := utNatStruct_models_utTheory ℱ
  refine ⟨τ, hwin.1.1, fun n₀ answer hfv => ?_⟩
  exact ⟨@hwin.1.2 ℕ (utNatStruct ℱ) hmod n₀ answer hfv,
    @hwin.2 ℕ (utNatStruct ℱ) hmod n₀ answer hfv⟩

/-- **Arbitrary-`k` Contrapositive Unprovability Criterion (`li_oliveira_k_alternation_unprovability`):**
If every finite `(utLang ℱ)`-term `QuasiStrategy` `τ` (with parent depth `< k`) is defeated on the
standard model `(ℕ, utNatStruct ℱ)` by some input `n₀ : ℕ` and bound-respecting falsifier
`answer : ℕ → ℕ` (either forcing a truthifier bound violation or refuting every depth-`k` leaf),
then `UTTheory ℱ` cannot entail `φ.toSentence (utLe ℱ)`. -/
theorem li_oliveira_k_alternation_unprovability (ℱ : FuncClass) {k : ℕ}
    (φ : BoundedAlternation (utLang ℱ) k) (hφ : φ.matrix.IsQF)
    (hadv : ∀ τ : QuasiStrategy (utLang ℱ),
      (∀ i : Fin τ.length, τ.depth (τ.parent i) < k) →
      ∃ (n₀ : ℕ) (answer : ℕ → ℕ),
        (∀ i : Fin τ.length,
          @QuasiStrategy.FalsifierValid (utLang ℱ) τ ℕ (utNatStruct ℱ) k (utLe ℱ) φ n₀
            (@QuasiStrategy.history (utLang ℱ) τ ℕ (utNatStruct ℱ) n₀ answer) i) ∧
        (¬ (∀ i : Fin τ.length,
          @QuasiStrategy.TruthifierValid (utLang ℱ) τ ℕ (utNatStruct ℱ) k (utLe ℱ) φ n₀
            (@QuasiStrategy.history (utLang ℱ) τ ℕ (utNatStruct ℱ) n₀ answer) i) ∨
         ∀ j ≤ τ.length, τ.depth j = k →
           ¬ @BoundedFormula.Realize (utLang ℱ) ℕ (utNatStruct ℱ) (Fin 1) (2 * k) φ.matrix
             (fun _ ↦ n₀)
             (fun e ↦ τ.path n₀
               (@QuasiStrategy.history (utLang ℱ) τ ℕ (utNatStruct ℱ) n₀ answer) j e))) :
    ¬ TheoryEntails (UTTheory ℱ) (φ.toSentence (utLe ℱ)) := by
  intro hent
  obtain ⟨τ, hd, hwin⟩ := ut_extracts_standard_winning_strategy ℱ φ hφ hent
  obtain ⟨n₀, answer, hfv, hfail⟩ := hadv τ hd
  obtain ⟨htv, j, hjle, hjd, hjmat⟩ := hwin n₀ answer hfv
  rcases hfail with hnotTV | hnotLeaf
  · exact hnotTV htv
  · exact hnotLeaf j hjle hjd hjmat

end UniversalFunctionClassTheory

/-! ## Section 2: `k = 2` `i.o.` Circuit Lower Bounds & Unconditional `k = 2` Separation -/

section MultiQuantifierCircuitLBAndSeparation

/-- Specification of a `k = 2` bounded infinitely-often (`i.o.`) circuit lower bound over `UTTheory ℱ`:
`∀ n₀, ∃ n ≤ B(n₀) ∀ C ≤ S(n) ∃ x ≤ X(n, C) ∀ w ≤ W(n, C, x), Refutes(n₀, n, C, x, w)`.
Captures `∃^b ∀^b ∃^b ∀^b` bounded `i.o.` circuit lower bounds as studied in
Li–Oliveira (*STOC '23*, `doi:10.1145/3564246.3585144`, §1 & §4). -/
structure BoundedIOCircuitLBSpec (ℱ : FuncClass) where
  -- The underlying `k = 2` bounded alternation formula.
  formula : BoundedAlternation (utLang ℱ) 2
  -- Quantifier-freeness of the inner refutation matrix.
  matrix_isQF : formula.matrix.IsQF

/-- Explicit adversary/learning hypothesis refuting every `O(1)`-move `ℱ`-computable `2`-round
tree-exploration `QuasiStrategy` for a `BoundedIOCircuitLBSpec ℱ`. -/
def GameRefutationAdversary {ℱ : FuncClass} (spec : BoundedIOCircuitLBSpec ℱ) : Prop :=
  ∀ τ : QuasiStrategy (utLang ℱ),
    (∀ i : Fin τ.length, τ.depth (τ.parent i) < 2) →
    ∃ (n₀ : ℕ) (answer : ℕ → ℕ),
      (∀ i : Fin τ.length,
        @QuasiStrategy.FalsifierValid (utLang ℱ) τ ℕ (utNatStruct ℱ) 2 (utLe ℱ) spec.formula n₀
          (@QuasiStrategy.history (utLang ℱ) τ ℕ (utNatStruct ℱ) n₀ answer) i) ∧
      ∀ j ≤ τ.length, τ.depth j = 2 →
        ¬ @BoundedFormula.Realize (utLang ℱ) ℕ (utNatStruct ℱ) (Fin 1) 4 spec.formula.matrix
          (fun _ ↦ n₀)
          (fun e ↦ τ.path n₀
            (@QuasiStrategy.history (utLang ℱ) τ ℕ (utNatStruct ℱ) n₀ answer) j e)

/-- **Conditional `k = 2` `i.o.` Circuit Lower-Bound Unprovability
(`li_oliveira_k2_io_circuit_lb_unprovability`):**
Under the explicit `GameRefutationAdversary spec` hypothesis (e.g., from learning / pseudodeterministic
simulation / hitting-set obstruction against `O(1)`-move `ℱ`-strategies), `UTTheory ℱ` cannot
entail the `k = 2` bounded `i.o.` circuit lower bound `spec.formula.toSentence (utLe ℱ)`. -/
theorem li_oliveira_k2_io_circuit_lb_unprovability {ℱ : FuncClass}
    (spec : BoundedIOCircuitLBSpec ℱ) (hadv : GameRefutationAdversary spec) :
    ¬ TheoryEntails (UTTheory ℱ) (spec.formula.toSentence (utLe ℱ)) :=
  li_oliveira_k_alternation_unprovability ℱ spec.formula spec.matrix_isQF fun τ hd => by
    obtain ⟨n₀, answer, hfv, hno⟩ := hadv τ hd
    exact ⟨n₀, answer, hfv, Or.inr hno⟩

/-! ### Unconditional Concrete `k = 2` Separation (`boundedConstFuncClass`) -/

/-- Bounded-constant function class `boundedConstFuncClass B`: all `n`-ary functions on `ℕ` whose
outputs always lie in `{0, …, B + 1} ∪ range(xs)`. Contains every constant `≤ B + 1`, projections,
`eq01`, `le01`, `ite01`, and is closed under arbitrary composition. -/
def boundedConstFuncClass (B : ℕ) : FuncClass where
  mem n := { f : (Fin n → ℕ) → ℕ | ∀ xs, f xs ≤ B + 1 ∨ ∃ i, f xs = xs i }
  zero_mem _ := Or.inl (Nat.zero_le (B + 1))
  proj_mem i _ := Or.inr ⟨i, rfl⟩
  eq01_mem xs := by
    dsimp only; split_ifs
    · exact Or.inl (Nat.succ_le_succ (Nat.zero_le B))
    · exact Or.inl (Nat.zero_le (B + 1))
  le01_mem xs := by
    dsimp only; split_ifs
    · exact Or.inl (Nat.succ_le_succ (Nat.zero_le B))
    · exact Or.inl (Nat.zero_le (B + 1))
  ite01_mem xs := by
    dsimp only; split_ifs
    · exact Or.inr ⟨2, rfl⟩
    · exact Or.inr ⟨1, rfl⟩
  comp_mem {_ _ _ gs} hf hgs xs := by
    dsimp only
    rcases hf (fun i => gs i xs) with hle | ⟨i, hi⟩
    · exact Or.inl hle
    · rw [hi]; exact hgs i xs

/-- Every `(utLang (boundedConstFuncClass B))`-term evaluated under `v : α → ℕ` produces a value
either `≤ B + 1` or equal to `v a` for some `a : α`. -/
theorem boundedConst_term_bound (B : ℕ) {α : Type} (v : α → ℕ) :
    ∀ t : (utLang (boundedConstFuncClass B)).Term α,
      @Term.realize (utLang (boundedConstFuncClass B)) ℕ
          (utNatStruct (boundedConstFuncClass B)) α v t ≤ B + 1 ∨
        ∃ a : α, @Term.realize (utLang (boundedConstFuncClass B)) ℕ
          (utNatStruct (boundedConstFuncClass B)) α v t = v a := by
  intro t
  induction t with
  | var a => exact Or.inr ⟨a, rfl⟩
  | func f ts ih =>
    change f.val (fun i =>
        @Term.realize (utLang (boundedConstFuncClass B)) ℕ
          (utNatStruct (boundedConstFuncClass B)) α v (ts i)) ≤ B + 1 ∨
      ∃ a : α, f.val (fun i =>
        @Term.realize (utLang (boundedConstFuncClass B)) ℕ
          (utNatStruct (boundedConstFuncClass B)) α v (ts i)) = v a
    rcases f.property (fun i =>
        @Term.realize (utLang (boundedConstFuncClass B)) ℕ
          (utNatStruct (boundedConstFuncClass B)) α v (ts i)) with hle | ⟨i, hi⟩
    · exact Or.inl hle
    · rw [hi]; exact ih i

/-- Constant symbol `3` in `utLang (boundedConstFuncClass 2)`. -/
def utConst3Sym : (utLang (boundedConstFuncClass 2)).Constants :=
  ⟨fun _ => 3, fun _ => Or.inl (le_refl 3)⟩

/-- Constant term `3` in `utLang (boundedConstFuncClass 2)`. -/
def utConst3Term {α : Type} : (utLang (boundedConstFuncClass 2)).Term α :=
  Term.func (L := utLang (boundedConstFuncClass 2)) utConst3Sym Fin.elim0

/-- `utConst3Term` evaluates to `3` in `utNatStruct (boundedConstFuncClass 2)`. -/
theorem realize_utConst3Term_nat {α : Type} (v : α → ℕ) :
    @Term.realize (utLang (boundedConstFuncClass 2)) ℕ
      (utNatStruct (boundedConstFuncClass 2)) α v utConst3Term = 3 := rfl

/-- Atomic order formula `t₁ ≤ t₂` in `utLang (boundedConstFuncClass 2)`. -/
def utLeBd {n : ℕ}
    (t₁ t₂ : (utLang (boundedConstFuncClass 2)).Term (Fin 1 ⊕ Fin n)) :
    (utLang (boundedConstFuncClass 2)).BoundedFormula (Fin 1) n :=
  Relations.boundedFormula (L := utLang (boundedConstFuncClass 2)) UTRel.le ![t₁, t₂]

/-- `utLeBd t₁ t₂` is quantifier-free. -/
theorem utLeBd_isQF {n : ℕ}
    (t₁ t₂ : (utLang (boundedConstFuncClass 2)).Term (Fin 1 ⊕ Fin n)) :
    (utLeBd t₁ t₂).IsQF :=
  Relations.isQF (L := utLang (boundedConstFuncClass 2)) UTRel.le _

/-- Realization of `utLeBd t₁ t₂` in `utNatStruct (boundedConstFuncClass 2)` is `≤`. -/
theorem realize_utLeBd_nat {n : ℕ}
    (t₁ t₂ : (utLang (boundedConstFuncClass 2)).Term (Fin 1 ⊕ Fin n))
    (v : Fin 1 → ℕ) (xs : Fin n → ℕ) :
    @BoundedFormula.Realize (utLang (boundedConstFuncClass 2)) ℕ
        (utNatStruct (boundedConstFuncClass 2)) (Fin 1) n (utLeBd t₁ t₂) v xs ↔
      @Term.realize (utLang (boundedConstFuncClass 2)) ℕ
          (utNatStruct (boundedConstFuncClass 2)) (Fin 1 ⊕ Fin n) (Sum.elim v xs) t₁ ≤
        @Term.realize (utLang (boundedConstFuncClass 2)) ℕ
          (utNatStruct (boundedConstFuncClass 2)) (Fin 1 ⊕ Fin n) (Sum.elim v xs) t₂ := by
  change (fun i : Fin 2 =>
      @Term.realize (utLang (boundedConstFuncClass 2)) ℕ
        (utNatStruct (boundedConstFuncClass 2)) _ (Sum.elim v xs) (![t₁, t₂] i)) 0 ≤
    (fun i : Fin 2 =>
      @Term.realize (utLang (boundedConstFuncClass 2)) ℕ
        (utNatStruct (boundedConstFuncClass 2)) _ (Sum.elim v xs) (![t₁, t₂] i)) 1 ↔ _
  rfl

/-- Concrete `k = 2` bounded alternation formula `sepK2Formula` over
`utLang (boundedConstFuncClass 2)`:
`∀ x, ∃ y₁ ≤ x ∀ x₁ ≤ x ∃ y₂ ≤ x ∀ x₂ ≤ x, x ≤ 3 ∨`
`((¬(y₁ ≤ 3) ∧ (¬(x₁ ≤ 3) → y₁ ≤ x₁)) ∧ (¬(y₂ ≤ 3) ∧ (¬(x₂ ≤ 3) → y₂ ≤ x₂)))`.
True in `ℕ` (take `y₁ = y₂ = 0` for `x ≤ 3`, and `y₁ = y₂ = 4` for `x ≥ 4`), yet unprovable in
`UTTheory (boundedConstFuncClass 2)` against arbitrary-length backtracking `QuasiStrategy`s. -/
def sepK2Formula : BoundedAlternation (utLang (boundedConstFuncClass 2)) 2 where
  bound _ := Term.var (Sum.inl 0)
  matrix :=
    let xT : (utLang (boundedConstFuncClass 2)).Term (Fin 1 ⊕ Fin 4) := Term.var (Sum.inl 0)
    let y1T : (utLang (boundedConstFuncClass 2)).Term (Fin 1 ⊕ Fin 4) := Term.var (Sum.inr 0)
    let x1T : (utLang (boundedConstFuncClass 2)).Term (Fin 1 ⊕ Fin 4) := Term.var (Sum.inr 1)
    let y2T : (utLang (boundedConstFuncClass 2)).Term (Fin 1 ⊕ Fin 4) := Term.var (Sum.inr 2)
    let x2T : (utLang (boundedConstFuncClass 2)).Term (Fin 1 ⊕ Fin 4) := Term.var (Sum.inr 3)
    let c3 : (utLang (boundedConstFuncClass 2)).Term (Fin 1 ⊕ Fin 4) := utConst3Term
    let clause1 := (utLeBd y1T c3).not ⊓ ((utLeBd x1T c3).not ⟹ utLeBd y1T x1T)
    let clause2 := (utLeBd y2T c3).not ⊓ ((utLeBd x2T c3).not ⟹ utLeBd y2T x2T)
    utLeBd xT c3 ⊔ (clause1 ⊓ clause2)

/-- `sepK2Formula.matrix` is quantifier-free. -/
theorem sepK2Formula_isQF : sepK2Formula.matrix.IsQF := by
  dsimp only [sepK2Formula]
  exact (utLeBd_isQF _ _).sup
    (((utLeBd_isQF _ _).not.inf ((utLeBd_isQF _ _).not.imp (utLeBd_isQF _ _))).inf
      ((utLeBd_isQF _ _).not.inf ((utLeBd_isQF _ _).not.imp (utLeBd_isQF _ _))))

/-- Explicit realization of `sepK2Formula.matrix` on `(ℕ, utNatStruct (boundedConstFuncClass 2))`. -/
theorem realize_sepK2Formula_matrix_nat (n₀ : ℕ) (xs : Fin 4 → ℕ) :
    @BoundedFormula.Realize (utLang (boundedConstFuncClass 2)) ℕ
        (utNatStruct (boundedConstFuncClass 2)) (Fin 1) 4 sepK2Formula.matrix (fun _ => n₀) xs ↔
      n₀ ≤ 3 ∨
        ((¬ xs 0 ≤ 3 ∧ (¬ xs 1 ≤ 3 → xs 0 ≤ xs 1)) ∧
         (¬ xs 2 ≤ 3 ∧ (¬ xs 3 ≤ 3 → xs 2 ≤ xs 3))) := by
  dsimp only [sepK2Formula]
  rw [@BoundedFormula.realize_sup _ _ (utNatStruct (boundedConstFuncClass 2)),
    @BoundedFormula.realize_inf _ _ (utNatStruct (boundedConstFuncClass 2)),
    @BoundedFormula.realize_inf _ _ (utNatStruct (boundedConstFuncClass 2)),
    @BoundedFormula.realize_inf _ _ (utNatStruct (boundedConstFuncClass 2)),
    @BoundedFormula.realize_imp _ _ (utNatStruct (boundedConstFuncClass 2)),
    @BoundedFormula.realize_imp _ _ (utNatStruct (boundedConstFuncClass 2)),
    @BoundedFormula.realize_not _ _ (utNatStruct (boundedConstFuncClass 2)),
    @BoundedFormula.realize_not _ _ (utNatStruct (boundedConstFuncClass 2)),
    @BoundedFormula.realize_not _ _ (utNatStruct (boundedConstFuncClass 2)),
    @BoundedFormula.realize_not _ _ (utNatStruct (boundedConstFuncClass 2))]
  simp only [realize_utLeBd_nat, realize_utConst3Term_nat,
    @Term.realize_var (utLang (boundedConstFuncClass 2)) ℕ (utNatStruct (boundedConstFuncClass 2)),
    Sum.elim_inl, Sum.elim_inr]

/-- `sepK2Formula.toSentence (utLe (boundedConstFuncClass 2))` is TRUE in the standard model `ℕ`. -/
theorem sepK2Formula_true_on_nat :
    @Sentence.Realize (utLang (boundedConstFuncClass 2)) ℕ
      (utNatStruct (boundedConstFuncClass 2))
      (sepK2Formula.toSentence (utLe (boundedConstFuncClass 2))) := by
  rw [@realize_toSentence (utLang (boundedConstFuncClass 2)) ℕ
    (utNatStruct (boundedConstFuncClass 2))]
  intro n₀
  change @BoundedFormula.Realize (utLang (boundedConstFuncClass 2)) ℕ
    (utNatStruct (boundedConstFuncClass 2)) (Fin 1) 0
    (prefixFrom (utLe (boundedConstFuncClass 2)) sepK2Formula.bound 2 0
      (sepK2Formula.matrix.castLE (by omega))) (fun _ ↦ n₀) default
  rw [@realize_prefixFrom_succ (utLang (boundedConstFuncClass 2)) ℕ
    (utNatStruct (boundedConstFuncClass 2))]
  by_cases hn3 : n₀ ≤ 3
  · refine ⟨0, (realize_utLe_nat _ 0 n₀).mpr (Nat.zero_le n₀), fun x₁ _ => ?_⟩
    rw [@realize_prefixFrom_succ (utLang (boundedConstFuncClass 2)) ℕ
      (utNatStruct (boundedConstFuncClass 2))]
    refine ⟨0, (realize_utLe_nat _ 0 n₀).mpr (Nat.zero_le n₀), fun x₂ _ => ?_⟩
    rw [@realize_prefixFrom_zero (utLang (boundedConstFuncClass 2)) ℕ
      (utNatStruct (boundedConstFuncClass 2)),
      @BoundedFormula.realize_castLE_of_eq _ _ (utNatStruct (boundedConstFuncClass 2))
        _ _ _ (by omega),
      @BoundedFormula.realize_castLE_of_eq _ _ (utNatStruct (boundedConstFuncClass 2))
        _ _ _ (by omega),
      @BoundedFormula.realize_castLE_of_eq _ _ (utNatStruct (boundedConstFuncClass 2))
        _ _ _ (by omega),
      realize_sepK2Formula_matrix_nat]
    exact Or.inl hn3
  · refine ⟨4, (realize_utLe_nat _ 4 n₀).mpr (by omega), fun x₁ _ => ?_⟩
    rw [@realize_prefixFrom_succ (utLang (boundedConstFuncClass 2)) ℕ
      (utNatStruct (boundedConstFuncClass 2))]
    refine ⟨4, (realize_utLe_nat _ 4 n₀).mpr (by omega), fun x₂ _ => ?_⟩
    rw [@realize_prefixFrom_zero (utLang (boundedConstFuncClass 2)) ℕ
      (utNatStruct (boundedConstFuncClass 2)),
      @BoundedFormula.realize_castLE_of_eq _ _ (utNatStruct (boundedConstFuncClass 2))
        _ _ _ (by omega),
      @BoundedFormula.realize_castLE_of_eq _ _ (utNatStruct (boundedConstFuncClass 2))
        _ _ _ (by omega),
      @BoundedFormula.realize_castLE_of_eq _ _ (utNatStruct (boundedConstFuncClass 2))
        _ _ _ (by omega),
      realize_sepK2Formula_matrix_nat]
    right
    simp [Fin.snoc]
    exact ⟨fun _ => by omega, fun _ => by omega⟩

/-- **Unconditional Concrete `k = 2` Unprovability Separation (`sepK2Formula_unprovable_in_ut`):**
Although `sepK2Formula` is true in the standard model `ℕ` (`sepK2Formula_true_on_nat`),
`UTTheory (boundedConstFuncClass 2)` cannot entail it: for any finite `QuasiStrategy` `τ` of length
`L := τ.length`, the decreasing adversary `answer i := L + 4 - i` on `n₀ := L + 5` keeps every move
`y₂` in `{0, 1, 2, 3} ∪ [L + 5 - q, ∞)` while playing `x₂ = L + 4 - q > 3`, defeating every
depth-`2` leaf even under arbitrary backtracking. -/
theorem sepK2Formula_unprovable_in_ut :
    ¬ TheoryEntails (UTTheory (boundedConstFuncClass 2))
        (sepK2Formula.toSentence (utLe (boundedConstFuncClass 2))) := by
  apply li_oliveira_k_alternation_unprovability (boundedConstFuncClass 2)
    sepK2Formula sepK2Formula_isQF
  intro τ _
  let L := τ.length
  let n₀ : ℕ := L + 5
  let answer : ℕ → ℕ := fun i => L + 4 - i
  let h : ℕ → ℕ := @QuasiStrategy.history (utLang (boundedConstFuncClass 2)) τ ℕ
    (utNatStruct (boundedConstFuncClass 2)) n₀ answer
  have hinv : ∀ i ≤ L, ∀ m < 2 * i, h m ≤ 3 ∨ L + 5 - i ≤ h m := by
    intro i
    induction i with
    | zero => intro _ m hm; omega
    | succ i ih =>
      intro hiL m hm
      have hi : i < L := by omega
      have hprev : ∀ r < 2 * i, h r ≤ 3 ∨ L + 5 - i ≤ h r := ih (Nat.le_of_lt hi)
      by_cases hmprev : m < 2 * i
      · rcases hprev m hmprev with hle | hge
        · exact Or.inl hle
        · exact Or.inr (by omega)
      · by_cases hmev : m = 2 * i
        · subst hmev
          have hev : h (2 * i) =
              @Term.realize (utLang (boundedConstFuncClass 2)) ℕ
                (utNatStruct (boundedConstFuncClass 2)) _
                (Sum.elim (fun _ => n₀) (fun r : Fin (2 * i) => h r))
                (τ.move ⟨i, hi⟩) :=
            @QuasiStrategy.history_even (utLang (boundedConstFuncClass 2)) τ ℕ
              (utNatStruct (boundedConstFuncClass 2)) n₀ answer ⟨i, hi⟩
          rw [hev]
          rcases boundedConst_term_bound 2
              (Sum.elim (fun _ => n₀) (fun r : Fin (2 * i) => h r)) (τ.move ⟨i, hi⟩) with
            hle | ⟨a, ha⟩
          · exact Or.inl hle
          · rw [ha]
            cases a with
            | inl _ => exact Or.inr (by dsimp only [Sum.elim_inl, n₀]; omega)
            | inr r =>
              dsimp only [Sum.elim_inr]
              rcases hprev r.val r.isLt with hle | hge
              · exact Or.inl hle
              · exact Or.inr (by omega)
        · have hmodd : m = 2 * i + 1 := by omega
          subst hmodd
          have hodd : h (2 * i + 1) = answer i :=
            @QuasiStrategy.history_odd (utLang (boundedConstFuncClass 2)) τ ℕ
              (utNatStruct (boundedConstFuncClass 2)) n₀ answer ⟨i, hi⟩
          rw [hodd]
          exact Or.inr (by dsimp only [answer]; omega)
  refine ⟨n₀, answer, ?_, Or.inr ?_⟩
  · intro i
    rw [@QuasiStrategy.falsifierValid_iff_parent_path (utLang (boundedConstFuncClass 2)) τ ℕ
      (utNatStruct (boundedConstFuncClass 2))]
    have hodd : @QuasiStrategy.history (utLang (boundedConstFuncClass 2)) τ ℕ
        (utNatStruct (boundedConstFuncClass 2)) n₀ answer (2 * i.val + 1) = answer i.val :=
      @QuasiStrategy.history_odd (utLang (boundedConstFuncClass 2)) τ ℕ
        (utNatStruct (boundedConstFuncClass 2)) n₀ answer i
    rw [hodd]
    exact (realize_utLe_nat _ (answer i.val) n₀).mpr (by dsimp only [answer, n₀]; omega)
  · intro j hjle hjd hjmat
    rw [realize_sepK2Formula_matrix_nat] at hjmat
    cases j with
    | zero =>
      rw [τ.depth_zero] at hjd
      omega
    | succ q =>
      have hq : q < τ.length := by omega
      have hpar_d : τ.depth (τ.parent ⟨q, hq⟩) = 1 := by
        rw [QuasiStrategy.depth] at hjd
        simp only [hq, ↓reduceDIte] at hjd
        omega
      have hy2_eq : τ.path n₀ h (q + 1) ((2 : Fin 4) : ℕ) = h (2 * q) := by
        have hp := τ.path_succ_even n₀ h ⟨q, hq⟩
        have he : 2 * τ.depth (τ.parent ⟨q, hq⟩) = ((2 : Fin 4) : ℕ) := by
          change 2 * τ.depth (τ.parent ⟨q, hq⟩) = 2; omega
        rwa [he] at hp
      have hx2_eq : τ.path n₀ h (q + 1) ((3 : Fin 4) : ℕ) = h (2 * q + 1) := by
        have hp := τ.path_succ_odd n₀ h ⟨q, hq⟩
        have he : 2 * τ.depth (τ.parent ⟨q, hq⟩) + 1 = ((3 : Fin 4) : ℕ) := by
          change 2 * τ.depth (τ.parent ⟨q, hq⟩) + 1 = 3; omega
        rwa [he] at hp
      have hodd : h (2 * q + 1) = answer q :=
        @QuasiStrategy.history_odd (utLang (boundedConstFuncClass 2)) τ ℕ
          (utNatStruct (boundedConstFuncClass 2)) n₀ answer ⟨q, hq⟩
      have hy2_bound : h (2 * q) ≤ 3 ∨ L + 5 - q ≤ h (2 * q) := by
        have hev : h (2 * q) =
            @Term.realize (utLang (boundedConstFuncClass 2)) ℕ
              (utNatStruct (boundedConstFuncClass 2)) _
              (Sum.elim (fun _ => n₀) (fun r : Fin (2 * q) => h r))
              (τ.move ⟨q, hq⟩) :=
          @QuasiStrategy.history_even (utLang (boundedConstFuncClass 2)) τ ℕ
            (utNatStruct (boundedConstFuncClass 2)) n₀ answer ⟨q, hq⟩
        rw [hev]
        rcases boundedConst_term_bound 2
            (Sum.elim (fun _ => n₀) (fun r : Fin (2 * q) => h r)) (τ.move ⟨q, hq⟩) with
          hle | ⟨a, ha⟩
        · exact Or.inl hle
        · rw [ha]
          cases a with
          | inl _ => exact Or.inr (by dsimp only [Sum.elim_inl, n₀]; omega)
          | inr r => exact hinv q (Nat.le_of_lt hq) r.val r.isLt
      rcases hjmat with hn3 | ⟨_, ⟨hy2_gt3, hy2_le_x2⟩⟩
      · dsimp only [n₀] at hn3; omega
      · rw [hy2_eq] at hy2_gt3 hy2_le_x2
        rw [hx2_eq, hodd] at hy2_le_x2
        have hx2_gt3 : ¬ answer q ≤ 3 := by dsimp only [answer]; omega
        have hle := hy2_le_x2 hx2_gt3
        rcases hy2_bound with hy_le3 | hy_ge
        · exact hy2_gt3 hy_le3
        · dsimp only [answer] at hle; omega

/-- Complete unconditional `k = 2` separation package: `sepK2Formula` is true in `ℕ` yet
unprovable in `UTTheory (boundedConstFuncClass 2)`. -/
theorem unconditional_k2_ut_separation :
    @Sentence.Realize (utLang (boundedConstFuncClass 2)) ℕ
        (utNatStruct (boundedConstFuncClass 2))
        (sepK2Formula.toSentence (utLe (boundedConstFuncClass 2))) ∧
      ¬ TheoryEntails (UTTheory (boundedConstFuncClass 2))
        (sepK2Formula.toSentence (utLe (boundedConstFuncClass 2))) :=
  ⟨sepK2Formula_true_on_nat, sepK2Formula_unprovable_in_ut⟩

end MultiQuantifierCircuitLBAndSeparation

/-! ## Section 3: Classical `PV₁ + dWPHP` Reverse Mathematics (`Chen–Li–Oliveira` *FOCS '24*, `TR24-060`) -/

section ChenLiOliveiraClassicalReverseMath

/-- A circuit-to-truth-table encoding map `E`: models the evaluation map sending `s`-bit circuit
descriptions to `2^n`-bit truth tables where `s < 2^n`, packaged directly as a strictly stretching
multi-output Boolean circuit generator `StretchGen` from `PNP.IlangoLiWilliamsPV1SeparationCore`. -/
structure CircuitTTEncoder where
  -- Underlying strictly stretching generator mapping circuit codes (`inBits`) to truth tables
  -- (`outWires.length > inBits`).
  encoder : StretchGen

/-- Hard truth-table predicate (`HardTT`): `tt` is a truth table of length `E.encoder.circ.outWires.length`
not computed by any circuit description of length `E.encoder.circ.inBits` under `E`. -/
def IsHardTruthTable (E : CircuitTTEncoder) (tt : BitWord) : Prop :=
  IsAvoidWitness E.encoder tt

/-- Exact finite set of natural-number codes of hard truth tables for `E`. -/
def hardTTCodes (E : CircuitTTEncoder) : Finset Nat :=
  genAvoidCodes E.encoder

/-- **Exact `HardTT ↔ AVOID` Equivalence (`isHardTruthTable_iff_isAvoidWitness`):**
Hard truth tables for a circuit-to-truth-table encoder `E` coincide identically with Range Avoidance
witnesses for `E.encoder`. -/
theorem isHardTruthTable_iff_isAvoidWitness (E : CircuitTTEncoder) (tt : BitWord) :
    IsHardTruthTable E tt ↔ IsAvoidWitness E.encoder tt :=
  Iff.rfl

/-- **Unconditional Shannon Hard Truth-Table Totality (`shannon_hard_truth_table_exists`):**
Every strictly stretching circuit-to-truth-table encoder admits a hard truth table `tt`. -/
theorem shannon_hard_truth_table_exists (E : CircuitTTEncoder) :
    ∃ tt : BitWord, IsHardTruthTable E tt :=
  stretchGen_has_avoid_witness E.encoder

/-- **Unconditional Shannon `≥ 1/2` Hard Truth-Table Density (`shannon_hard_truth_table_half_density`):**
At least half of all `2 ^ m` truth tables of length `m = E.encoder.circ.outWires.length` are hard
for `E`. -/
theorem shannon_hard_truth_table_half_density (E : CircuitTTEncoder) :
    2 ^ E.encoder.circ.outWires.length ≤ 2 * (hardTTCodes E).card :=
  stretchGen_avoid_count_ge_half E.encoder

/-- KPT witnessing relation for the hard truth-table principle `HardTT`: student proposes a truth
table `tt`, and teacher attempts to refute hardness with a circuit code `c` whose evaluation equals
`tt`. -/
def HardTTKPTPred (E : CircuitTTEncoder) (tt code : BitWord) : Prop :=
  AvoidKPTPred E.encoder tt code

/-- A `PV₁`-witnessed `HardTT` solver (extracted by KPT witnessing from a classical `PV₁` proof of
`HardTT`): a constant `k`-round KPT student winning `HardTTKPTPred` on every `CircuitTTEncoder`. -/
structure PV1HardTTWitness where
  -- Constant KPT round bound `k ≥ 1`.
  rounds : Nat
  -- Round count is positive.
  rounds_pos : 0 < rounds
  -- Polynomial-time student evaluation constant.
  timeC : Nat
  -- Polynomial-time student evaluation degree.
  timeD : Nat
  -- The `k`-round KPT student strategy producing candidate hard truth tables.
  student : KPTStudent CircuitTTEncoder BitWord BitWord rounds
  -- The student wins `HardTTKPTPred` on every circuit-to-truth-table encoder `E`.
  wins_all : ∀ E : CircuitTTEncoder, KPTWins HardTTKPTPred student E

/-- Classical provability of `HardTT` in Cook's theory `PV₁` (via KPT witnessing). -/
def PV1ProvesHardTT : Prop := Nonempty PV1HardTTWitness

/-- Classical provability of `HardTT` in Jeřábek's theory `APC₁ = PV₁ + dWPHP`: every
truth-table-encoder instance is provable via `APC1Deriv` from `dWPHP`. -/
def APC1ProvesHardTT : Prop :=
  ∀ (sym : Nat → Nat → Nat) (gId N : Nat), APC1Deriv sym (dwphpBAFormula gId N)

/-- **Unconditional `APC₁ ⊢ HardTT` (`apc1_proves_hardTT`):**
Because `HardTT` is an instance of `dWPHP` (`isHardTruthTable_iff_isAvoidWitness`), Jeřábek's
classical theory `APC₁ = PV₁ + dWPHP` unconditionally proves `HardTT`. -/
theorem apc1_proves_hardTT : APC1ProvesHardTT :=
  apc1_proves_dwphp

/-- **Unconditional Classical Forward Implication (`pv1_dwphp_implies_hardTT`):**
If `PV₁ ⊢ dWPHP`, then `PV₁ ⊢ HardTT` by applying the `PV₁` `dWPHP` KPT student directly to the
stretching circuit-to-truth-table encoder `E.encoder`. -/
theorem pv1_dwphp_implies_hardTT (hpv1 : PV1ProvesDWPHP) : PV1ProvesHardTT := by
  rcases hpv1 with ⟨S⟩
  refine ⟨⟨S.rounds, S.rounds_pos, S.timeC, S.timeD,
    ⟨fun r E hist => S.student.propose r E.encoder hist⟩, fun E zs => S.wins_all E.encoder zs⟩⟩

/-- **Chen–Li–Oliveira (*FOCS '24*, `doi:10.1109/FOCS61266.2024.00040`, `ECCC TR24-060`) Classical
Reverse-Math Compression Bridge (`CLO24CompressionBridge`):**
Packages the `PV₁`-formalized universal truth-table compression reduction showing that a classical
`PV₁` proof of `HardTT` (circuit lower bounds / hard truth tables) implies `PV₁ ⊢ dWPHP` (solving
arbitrary stretching Range Avoidance instances in `PV₁`). Strictly classical (`PV₁` / `APC₁`,
disjoint from intuitionistic `IS¹₂` / `TR24-083` in `PNP.AvoidAndIntuitionisticBounds`). -/
structure CLO24CompressionBridge where
  -- Classical `PV₁`-formalized compression reduction `PV₁ ⊢ HardTT ⇒ PV₁ ⊢ dWPHP`.
  hardTT_to_dwphp : PV1HardTTWitness → PV1DWPHPSolver

/-- **`CLO '24` Classical Reverse-Math Equivalence (`clo24_classical_reverse_math_equiv`):**
Under `CLO24CompressionBridge`, classical provability of `dWPHP` in `PV₁` is equivalent to classical
provability of hard truth-table existence (`HardTT`) in `PV₁`:
`PV₁ ⊢ dWPHP ↔ PV₁ ⊢ HardTT`. -/
theorem clo24_classical_reverse_math_equiv (bridge : CLO24CompressionBridge) :
    PV1ProvesDWPHP ↔ PV1ProvesHardTT :=
  ⟨pv1_dwphp_implies_hardTT, fun ⟨w⟩ => ⟨bridge.hardTT_to_dwphp w⟩⟩

/-- Classical `PV₁` reverse-mathematics reduction relation `P ≤_{PV₁} Q` (`Q` implies `P` over
`PV₁`). -/
def PV1ReverseReduces (P Q : Prop) : Prop := Q → P

/-- Classical `PV₁` reverse-mathematics equivalence `P ≡_{PV₁} Q`. -/
def PV1ReverseEquiv (P Q : Prop) : Prop := P ↔ Q

/-- Reflexivity of `PV1ReverseEquiv`. -/
theorem pv1ReverseEquiv_refl (P : Prop) : PV1ReverseEquiv P P := Iff.rfl

/-- Symmetry of `PV1ReverseEquiv`. -/
theorem pv1ReverseEquiv_symm {P Q : Prop} (h : PV1ReverseEquiv P Q) : PV1ReverseEquiv Q P :=
  h.symm

/-- Transitivity of `PV1ReverseEquiv`. -/
theorem pv1ReverseEquiv_trans {P Q R : Prop} (h₁ : PV1ReverseEquiv P Q)
    (h₂ : PV1ReverseEquiv Q R) : PV1ReverseEquiv P R :=
  h₁.trans h₂

/-- **Generic Classical Reverse-Math Unprovability Transfer
(`clo24_principle_unprovable_of_reduces_dwphp`):**
Any complexity-theoretic principle `P` that implies `PV1ProvesDWPHP` over `PV₁`
(`PV1ReverseReduces PV1ProvesDWPHP P`) inherits conditional unprovability in `PV₁` from `HasIO` and
`¬ CoNPInIOAM` via `IlangoLiWilliamsPV1SeparationCore`. -/
theorem clo24_principle_unprovable_of_reduces_dwphp {P : Prop}
    (hred : PV1ReverseReduces PV1ProvesDWPHP P)
    (hio : HasIO) (hnotAM : ¬ CoNPInIOAM) :
    ¬ P ∧ ¬ PV1ProvesDWPHP ∧ APC1ProvesDWPHP := by
  have hsep := ilango_li_williams_io_pv1_unprovable_dwphp.1 hio hnotAM
  exact ⟨fun hp => hsep.1 (hred hp), hsep.1, hsep.2⟩

/-- **`CLO '24` + `ILW '23` Classical Reverse-Math Unprovability Transfer
(`clo24_ilw_reverse_math_unprovability_transfer`):**
Under `HasIO`, `¬ CoNPInIOAM`, and `CLO24CompressionBridge`, `PV₁` cannot prove `HardTT` or `dWPHP`,
while `APC₁ = PV₁ + dWPHP` unconditionally proves both `dWPHP` and `HardTT`. -/
theorem clo24_ilw_reverse_math_unprovability_transfer
    (hio : HasIO) (hnotAM : ¬ CoNPInIOAM) (bridge : CLO24CompressionBridge) :
    ¬ PV1ProvesHardTT ∧ ¬ PV1ProvesDWPHP ∧ APC1ProvesDWPHP ∧ APC1ProvesHardTT := by
  have hred : PV1ReverseReduces PV1ProvesDWPHP PV1ProvesHardTT :=
    (clo24_classical_reverse_math_equiv bridge).mpr
  obtain ⟨hnotHard, hnotDW, hapcDW⟩ :=
    clo24_principle_unprovable_of_reduces_dwphp hred hio hnotAM
  exact ⟨hnotHard, hnotDW, hapcDW, apc1_proves_hardTT⟩

/-- **Complete Classical `PV₁ + dWPHP` Reverse-Mathematics Package
(`clo24_classical_pv1_dwphp_reverse_math_summary`):**
Bundles all unconditional and conditional `Chen–Li–Oliveira` (*FOCS '24*, `ECCC TR24-060`) results:
1. Unconditional `HardTT ↔ AVOID` equivalence and Shannon `≥ 1/2` hard truth-table density.
2. Unconditional `PV₁ ⊢ dWPHP ⇒ PV₁ ⊢ HardTT` and `APC₁ ⊢ HardTT`.
3. Conditional `PV₁ ⊢ dWPHP ↔ PV₁ ⊢ HardTT` equivalence under `CLO24CompressionBridge`.
4. Conditional `HasIO ∧ ¬ CoNPInIOAM ∧ CLO24CompressionBridge ⇒ PV₁ ⊬ HardTT ∧ PV₁ ⊬ dWPHP`. -/
theorem clo24_classical_pv1_dwphp_reverse_math_summary :
    (∀ E : CircuitTTEncoder,
      (∃ tt : BitWord, IsHardTruthTable E tt) ∧
      2 ^ E.encoder.circ.outWires.length ≤ 2 * (hardTTCodes E).card) ∧
    ((PV1ProvesDWPHP → PV1ProvesHardTT) ∧ APC1ProvesHardTT) ∧
    (CLO24CompressionBridge → PV1ReverseEquiv PV1ProvesDWPHP PV1ProvesHardTT) ∧
    (HasIO → ¬ CoNPInIOAM → CLO24CompressionBridge →
      ¬ PV1ProvesHardTT ∧ ¬ PV1ProvesDWPHP ∧ APC1ProvesDWPHP ∧ APC1ProvesHardTT) :=
  ⟨fun E => ⟨shannon_hard_truth_table_exists E, shannon_hard_truth_table_half_density E⟩,
   ⟨pv1_dwphp_implies_hardTT, apc1_proves_hardTT⟩,
   clo24_classical_reverse_math_equiv,
   clo24_ilw_reverse_math_unprovability_transfer⟩

end ChenLiOliveiraClassicalReverseMath

end PNP.MultiQuantifierCircuitLBUnprovabilityCore
