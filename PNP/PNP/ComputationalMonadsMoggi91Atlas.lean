/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Moggi91StrongMonadKleisliCore
import PNP.Moggi91CompLambdaSemanticsCore
import PNP.Moggi91EffectMonadsAndCompletenessTheorem
import PNP.ComputablePeanoProof
import PNP.FiniteAutomata
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Computational Monads, Kleisli Semantics, and Effect Separation (Moggi 1991 Atlas)

This capstone atlas synthesizes the complete four-module formalization of Eugenio Moggi's landmark
paper *"Notions of computation and monads"* (*Information and Computation* **93**(1):55–92, July
1991, `doi:10.1016/0890-5401(91)90052-4`), together with five live cross-module structural bridges
connecting Moggi's monadic effect algebra directly to this repository's computability, automata,
alternation, self-reducibility, and complexity-barrier infrastructure:

1. **Strong Monads, Kleisli Triples, & Commutativity (`PNP.Moggi91StrongMonadKleisliCore`):**
   - Constructive round-trip equivalences `KleisliTriple ≃ TypeMonad ≃ StrongMonad` on `Type`,
     uniqueness of tensorial strength (`StrongMonad.strength_unique`), verified `KleisliCat`,
     canonical Kleisli adjunction `F_T ⊣ U_T` (`mkKleisliAdjunction`, `kleisliAdj_induces_monad`),
     exact commutativity characterization (`isCommutative_iff_bind_comm`), `MonadMorphism`, and
     `MonadTransformer` (**Flagship Theorem 1**: `moggi91_kleisli_strong_monad_equivalence`).
2. **Monadic Metalanguage `λ_ml`, Soundness, Completeness, & CBV/CBN
   (`PNP.Moggi91CompLambdaSemanticsCore`):**
   - Intrinsically-typed `λ_ml` syntax, capture-avoiding renaming and substitution, full equational
     theory `MLCEq`, direct `Type`-level strong-monad denotational semantics (`denoteType`,
     `moggi91_type_soundness`), universe-polymorphic Cartesian closed strong-monad models
     (`CCCModel.{u, v}`), syntactic Lindenbaum–Tarski quotient term model (`termCCCModel`),
     **Flagship Theorem 2** (`moggi91_soundness_and_completeness`), and CBV/CBN translations
     (`cbv_beta_v`, `cbv_eta_v`, `cbn_beta_n`).
3. **Six Computational Monads, Transformers, & Separations
   (`PNP.Moggi91EffectMonadsAndCompletenessTheorem`):**
   - All six canonical Moggi monads (`Option`/`Except E`, `State S`, `Reader R`, `Writer W`,
     `List`, `Cont R`), verified `MonadTransformer`s (`ExceptT`, `StateT`, `ReaderT`, `ContT`),
     rollback vs. preserved-state non-commutativity of `StateT (Except)` vs. `ExceptT (State)`
     including a no-bijection proof at `Empty`, the complete commutativity hierarchy,
     unprovability of `let`-commutativity (`∀ A B, ¬ MLCEq (commLR A B) (commRL A B)`), strict
     CBV-vs.-CBN separations in `Option` and `State Nat`, and concrete kernel-checked `rfl`
     witnesses (**Flagship Theorem 3**: `moggi91_effect_monads_and_separation_theorem`).
4. **Five Live Cross-Module Structural Bridges:**
   - **Bridge 1 (`PNP.FiniteAutomata`):** Expresses `rawStep` and `consume` directly as Kleisli
     extensions and compositions in `optionKleisli`, embeds arbitrary `DFA`s (including `compile`)
     into `stateStrongMonad` via `stateModify`, and models NFA transitions as `listKleisli`
     morphisms with compositional word evaluation (`nfaRun_append`).
   - **Bridge 2 (`PNP.CKSAPTimeEqPSPACETheorem`):** Expresses `n`-step reachability `ATM.Reach n`
     of any alternating machine `M : ATM C` identically as `n`-fold Kleisli iteration in
     `listKleisli`, factors `decode ∘ encode` through `optionStrongMonad.eta`, and realizes
     existential/universal game-tree branching and `ATM.dual` complementation via continuation
     double-negation duality in `contStrongMonad Bool`.
   - **Bridge 3 (`PNP.SelfReduciblePSPACE`):** Factors `parseOracleQBF ∘ encodeOracleQBF` and
     local self-testing certification (`passesQBFLocalTests_iff_correct`) directly through
     `optionStrongMonad.eta` and `optionStrongMonad.bind`.
   - **Bridge 4 (`PNP.ComputablePeanoProof`):** Constructs the canonical initial monad morphism
     `idToStrong M : MonadMorphism idStrongMonad M` lifting pure total arithmetic evaluation into
     every strong monad, and links primitive-recursive Peano proof checking with Moggi's complete
     equational calculus `MLCEq` and its semantic countermodel separation `not_MLCEq_commLR_commRL`.
   - **Bridge 5 (`PNP.GrandBarrierSynthesis`):** Unites all three Moggi (1991) Flagship Theorems,
     CBV/CBN translations, and concrete witnesses with the repository's unconditional constructive
     complexity separations and consistency-conditional four-barrier synthesis.

## Prior Art & Honest Scope Notes

- **Prior-Art Credit:** Lean 4's standard library provides `Monad`, `LawfulMonad`, `Option`,
  `Except`, `StateT`, `ReaderT`, `ExceptT`, and `List`; Mathlib provides categorical monads
  (`CategoryTheory.Monad`), Kleisli categories, and adjunctions; and prior formalizations in Coq,
  Agda, and Isabelle/HOL have mechanized aspects of Moggi's computational `λ_c`-calculus and
  monadic metalanguage. This four-module package provides a self-contained, theorem-complete Lean 4
  mechanization uniting Moggi's 1991 Kleisli/strong-monad equivalence, `λ_ml` soundness and
  quotient term-model completeness, all six canonical computational monads and four transformers,
  and sharp commutativity, transformer-stacking, and CBV-vs.-CBN separation theorems.
- **Honest Scope Notes:**
  - The core concrete effect monads and transformers (`Moggi91StrongMonadKleisliCore` and
    `Moggi91EffectMonadsAndCompletenessTheorem`) operate on `Type`-valued (`Set`-valued) strong
    monads, where tensorial strength is uniquely determined (`StrongMonad.strength_unique`).
  - Soundness (`moggi91_soundness`) is proved over arbitrary universe-polymorphic Cartesian closed
    categories equipped with a strong monad (`CCCModel.{u, v}`), while completeness
    (`moggi91_completeness`) is witnessed by the small syntactic Lindenbaum–Tarski quotient term
    model `termCCCModel : CCCModel.{0, 0}`; every small CCC with a strong monad satisfies the exact
    same equational theory `MLCEq`.
  - Algebraic effects and handlers (Plotkin–Power / Plotkin–Pretnar) beyond the basic state,
    exception, reader, writer, nondeterminism, and continuation laws proved in Module 3 lie outside
    the 1991 paper's scope.

## References

- E. Moggi, *"Notions of computation and monads"*, *Information and Computation* **93**(1):55–92,
  July 1991, `doi:10.1016/0890-5401(91)90052-4`.
-/

set_option autoImplicit false

namespace PNP.ComputationalMonadsMoggi91Atlas

open PNP.Moggi91
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic

/-! ## Bridge 1: Finite Automata as `Option`, `State`, and `List` Kleisli Morphisms -/

/-- One-symbol suffix transition of `PNP.FiniteAutomata` presented as a Kleisli morphism in
`optionKleisli` (`List α → Option (List α)`). -/
def suffixStepKleisli {α : Type} [DecidableEq α] (a : α) :
    KleisliHom optionKleisli (List α) (List α)
  | [] => none
  | b :: bs => if a = b then some bs else none

/-- Multi-symbol suffix transition built by folding Kleisli composition `>=>` in `optionKleisli`. -/
def suffixConsumeKleisli {α : Type} [DecidableEq α] :
    List α → KleisliHom optionKleisli (List α) (List α)
  | [] => kleisliId optionKleisli (List α)
  | a :: as => kleisliComp optionKleisli (suffixStepKleisli a) (suffixConsumeKleisli as)

/-- `PNP.FiniteAutomata.rawStep` is identically `optionStrongMonad.bind` along `suffixStepKleisli`. -/
theorem rawStep_eq_optionBind {α : Type} [DecidableEq α] (s : Option (List α)) (a : α) :
    PNP.FiniteAutomata.rawStep s a = optionStrongMonad.bind s (suffixStepKleisli a) := by
  cases s with
  | none => rfl
  | some xs =>
    cases xs <;> rfl

/-- `PNP.FiniteAutomata.consume` is identically `optionStrongMonad.bind` along the Kleisli-composed
morphism `suffixConsumeKleisli`. -/
theorem consume_eq_optionBind {α : Type} [DecidableEq α] (s : Option (List α)) (input : List α) :
    PNP.FiniteAutomata.consume s input = optionStrongMonad.bind s (suffixConsumeKleisli input) := by
  induction input generalizing s with
  | nil =>
    cases s <;> rfl
  | cons a as ih =>
    change PNP.FiniteAutomata.consume (PNP.FiniteAutomata.rawStep s a) as = _
    rw [ih, rawStep_eq_optionBind]
    have hassoc := optionStrongMonad.bind_assoc s (suffixStepKleisli a) (suffixConsumeKleisli as)
    refine hassoc.trans ?_
    congr 1
    funext xs
    exact (kleisliToStrong_bind optionKleisli (suffixStepKleisli a xs) (suffixConsumeKleisli as))

/-- Lift one symbol transition of any `DFA α σ` into `stateStrongMonad σ` via `stateModify`. -/
def dfaStepState {α σ : Type} (M : DFA α σ) (a : α) : MoggiState σ Unit :=
  stateModify (fun s => M.step s a)

/-- Sequence an entire input word through a `DFA α σ` inside `stateStrongMonad σ`. -/
def dfaRunState {α σ : Type} (M : DFA α σ) : List α → MoggiState σ Unit
  | [] => (stateStrongMonad σ).eta ()
  | a :: as => (stateStrongMonad σ).bind (dfaStepState M a) (fun _ => dfaRunState M as)

/-- Running a `DFA` inside `stateStrongMonad σ` produces the exact final state `M.evalFrom s input`. -/
theorem dfaRunState_eq_evalFrom {α σ : Type} (M : DFA α σ) (input : List α) (s : σ) :
    dfaRunState M input s = ((), M.evalFrom s input) := by
  induction input generalizing s with
  | nil => rfl
  | cons a as ih =>
    change dfaRunState M as (M.step s a) = ((), M.evalFrom s (a :: as))
    rw [ih, DFA.evalFrom_cons]

/-- Nondeterministic finite automaton transition function presented directly as a Kleisli map in
`listKleisli` (`α → σ → List σ`). -/
abbrev NFAKleisli (σ α : Type) : Type :=
  α → KleisliHom listKleisli σ σ

/-- Multi-step nondeterministic transition relation obtained by Kleisli composition in `listKleisli`. -/
def nfaRunKleisli {σ α : Type} (δ : NFAKleisli σ α) : List α → KleisliHom listKleisli σ σ
  | [] => kleisliId listKleisli σ
  | a :: as => kleisliComp listKleisli (δ a) (nfaRunKleisli δ as)

/-- Kleisli composition law for `nfaRunKleisli`: running `u ++ v` equals `nfaRun u >=> nfaRun v`. -/
theorem nfaRunKleisli_append {σ α : Type} (δ : NFAKleisli σ α) (u v : List α) :
    nfaRunKleisli δ (u ++ v) = kleisliComp listKleisli (nfaRunKleisli δ u) (nfaRunKleisli δ v) := by
  induction u with
  | nil =>
    exact ((mkKleisliCat listKleisli).id_comp (nfaRunKleisli δ v)).symm
  | cons a us ih =>
    change kleisliComp listKleisli (δ a) (nfaRunKleisli δ (us ++ v)) =
      kleisliComp listKleisli (kleisliComp listKleisli (δ a) (nfaRunKleisli δ us))
        (nfaRunKleisli δ v)
    rw [ih]
    exact ((mkKleisliCat listKleisli).comp_assoc (δ a) (nfaRunKleisli δ us)
      (nfaRunKleisli δ v)).symm

/-- Embed any deterministic `DFA α σ` into `NFAKleisli σ α` via `listKleisli.eta`. -/
def dfaToNFAKleisli {α σ : Type} (M : DFA α σ) : NFAKleisli σ α :=
  fun a s => listKleisli.eta (M.step s a)

/-- Running the `listKleisli`-embedded DFA returns the singleton `[M.evalFrom s input]`. -/
theorem nfaRunKleisli_dfa {α σ : Type} (M : DFA α σ) (input : List α) (s : σ) :
    nfaRunKleisli (dfaToNFAKleisli M) input s = [M.evalFrom s input] := by
  induction input generalizing s with
  | nil => rfl
  | cons a as ih =>
    have h1 : nfaRunKleisli (dfaToNFAKleisli M) (a :: as) s =
        listBind [M.step s a] (fun q => (nfaRunKleisli (dfaToNFAKleisli M) as q : List σ)) := rfl
    have h2 : listBind [M.step s a] (fun q => (nfaRunKleisli (dfaToNFAKleisli M) as q : List σ)) =
        nfaRunKleisli (dfaToNFAKleisli M) as (M.step s a) :=
      listBind_singleton (M.step s a) (fun q => (nfaRunKleisli (dfaToNFAKleisli M) as q : List σ))
    exact h1.trans (h2.trans (by rw [ih, DFA.evalFrom_cons]))

/-- **Bridge 1 (`PNP.FiniteAutomata`):**
Unifies `PNP.FiniteAutomata` (`consume`, `compile`, `decideWord_iff`, `list_language_regular`)
with Moggi's `Option`, `State`, and `List` Kleisli categories: suffix matching is `optionKleisli`
composition, compiled DFA execution is `stateStrongMonad` threading, and NFA execution is
`listKleisli` composition. -/
theorem moggi91_bridge_finite_automata {α : Type} [DecidableEq α]
    (words : List (List α)) (word input : List α) :
    PNP.FiniteAutomata.consume (some word) input =
      optionStrongMonad.bind (some word) (suffixConsumeKleisli input) ∧
    (dfaRunState (PNP.FiniteAutomata.compile words) input
      (PNP.FiniteAutomata.compile words).start).2 =
      (PNP.FiniteAutomata.compile words).eval input ∧
    (PNP.FiniteAutomata.acceptState words
      (dfaRunState (PNP.FiniteAutomata.compile words) input
        (PNP.FiniteAutomata.compile words).start).2 = true ↔ input ∈ words) ∧
    nfaRunKleisli (dfaToNFAKleisli (PNP.FiniteAutomata.compile words)) input
      (PNP.FiniteAutomata.compile words).start =
      [(PNP.FiniteAutomata.compile words).eval input] := by
  refine ⟨consume_eq_optionBind (some word) input, ?_, ?_, ?_⟩
  · exact congrArg Prod.snd (dfaRunState_eq_evalFrom (PNP.FiniteAutomata.compile words) input _)
  · rw [congrArg Prod.snd (dfaRunState_eq_evalFrom (PNP.FiniteAutomata.compile words) input _)]
    exact PNP.FiniteAutomata.decideWord_iff words input
  · exact nfaRunKleisli_dfa (PNP.FiniteAutomata.compile words) input _

/-! ## Bridge 2: Alternating Machines as `List`-Kleisli Iteration & `Cont Bool` Duality -/

/-- `n`-fold Kleisli self-composition `f^{>=> n}` in any `KleisliTriple`. -/
def kleisliPow (K : KleisliTriple) {C : Type} :
    Nat → KleisliHom K C C → KleisliHom K C C
  | 0, _ => kleisliId K C
  | n + 1, f => kleisliComp K f (kleisliPow K n f)

/-- Membership characterization for `listBind`. -/
theorem mem_listBind_iff {A B : Type} (xs : List A) (f : A → List B) (b : B) :
    b ∈ listBind xs f ↔ ∃ a ∈ xs, b ∈ f a := by
  induction xs with
  | nil =>
    simp [listBind]
  | cons a xs ih =>
    simp only [listBind, List.mem_append, List.mem_cons, ih]
    constructor
    · rintro (hb | ⟨x, hx, hbx⟩)
      · exact ⟨a, Or.inl rfl, hb⟩
      · exact ⟨x, Or.inr hx, hbx⟩
    · rintro ⟨x, rfl | hx, hbx⟩
      · exact Or.inl hbx
      · exact Or.inr ⟨x, hx, hbx⟩

/-- One-step active configuration transition of an `ATM C` presented as a `listKleisli` morphism. -/
def atmStepKleisli {C : Type} (M : PNP.CKSAlternatingTMCore.ATM C) :
    KleisliHom listKleisli C C :=
  fun c => if (M.mode c).IsActive then M.next c else []

/-- Concrete list of configurations reached from `c` in `n` steps via `n`-fold `listKleisli`
iteration of `atmStepKleisli M`. -/
def atmReachList {C : Type} (M : PNP.CKSAlternatingTMCore.ATM C) (n : Nat) (c : C) : List C :=
  kleisliPow listKleisli n (atmStepKleisli M) c

/-- Exact correspondence: `d` belongs to the `n`-fold `listKleisli` power `atmReachList M n c`
**if and only if** `M.Reach n c d`. -/
theorem mem_kleisliPow_atm_iff_reach {C : Type} (M : PNP.CKSAlternatingTMCore.ATM C)
    (n : Nat) (c d : C) :
    d ∈ atmReachList M n c ↔ M.Reach n c d := by
  induction n generalizing c with
  | zero =>
    change d ∈ [c] ↔ M.Reach 0 c d
    rw [List.mem_singleton]
    constructor
    · rintro rfl; exact .refl d
    · intro h; cases h; rfl
  | succ n ih =>
    have hstep : d ∈ atmReachList M (n + 1) c ↔
        d ∈ listBind (if (M.mode c).IsActive then M.next c else []) (atmReachList M n) := Iff.rfl
    rw [hstep, mem_listBind_iff]
    constructor
    · rintro ⟨mid, hmid, hd⟩
      split at hmid
      · rename_i hact
        exact .step hact hmid ((ih mid).mp hd)
      · cases hmid
    · intro h
      cases h with
      | step hact hnext hreach =>
        refine ⟨_, ?_, (ih _).mpr hreach⟩
        simp [hact, hnext]

/-- Existential branching operator on a finite successor list as a `Cont Bool` computation. -/
def contExist {C : Type} (xs : List C) : MoggiCont Bool C :=
  fun k => xs.any k

/-- Universal branching operator on a finite successor list as a `Cont Bool` computation. -/
def contUniv {C : Type} (xs : List C) : MoggiCont Bool C :=
  fun k => xs.all k

/-- Double-negation / De Morgan duality involution on `Cont Bool` computations. -/
def contBoolDual {A : Type} (m : MoggiCont Bool A) : MoggiCont Bool A :=
  fun k => !m (fun a => !k a)

/-- Continuation double-negation swaps existential and universal branching (`¬∃¬ = ∀`). -/
theorem contBoolDual_exist_eq_univ {C : Type} (xs : List C) :
    contBoolDual (contExist xs) = contUniv xs := by
  funext k
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [contBoolDual, contExist, contUniv, List.any_cons, List.all_cons, Bool.not_or,
      Bool.not_not]
    exact congrArg (k x && ·) ih

/-- Continuation double-negation is an involution on `Cont Bool`. -/
theorem contBoolDual_involutive {A : Type} (m : MoggiCont Bool A) :
    contBoolDual (contBoolDual m) = m := by
  funext k
  have hk : (fun a => !(!k a)) = k := by
    funext a
    exact Bool.not_not (k a)
  show (!(!m (fun a => !(!k a)))) = m k
  rw [hk, Bool.not_not]

/-- **Bridge 2 (`PNP.CKSAPTimeEqPSPACETheorem`):**
Connects Moggi's `List`, `Option`, and `Cont Bool` monads directly to Chandra–Kozen–Stockmeyer
alternating machines:
1. `n`-step `ATM.Reach n` is exact `listKleisli` iteration (`mem_kleisliPow_atm_iff_reach`),
2. bit-string configuration encoding/decoding factors through `optionStrongMonad.eta`,
3. `Cont Bool` double-negation duality swaps existential and universal branching, matching
   alternating polynomial-time complement closure (`aptime_compl`). -/
theorem moggi91_bridge_cks_alternation {C : Type} [DecidableEq C]
    (M : PNP.CKSAlternatingTMCore.ATM C) (U : Finset C) (W : Nat) (hW : U.card ≤ 2 ^ W) :
    (∀ n c d, d ∈ atmReachList M n c ↔ M.Reach n c d) ∧
    (∀ c ∈ U, PNP.CKSAPTimeEqPSPACETheorem.decode U
      (PNP.CKSAPTimeEqPSPACETheorem.encode U W c) = optionStrongMonad.eta c) ∧
    (∀ (t : Nat) (c : C),
      (M.mode c = .exist → M.eval (t + 1) c = contExist (M.next c) (M.eval t)) ∧
      (M.mode c = .univ → M.eval (t + 1) c = contUniv (M.next c) (M.eval t))) ∧
    (∀ xs : List C, contBoolDual (contExist xs) = contUniv xs) ∧
    (∀ {L : List Bool → Bool},
      PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
        PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x)) := by
  refine ⟨mem_kleisliPow_atm_iff_reach M,
          fun c hc => PNP.CKSAPTimeEqPSPACETheorem.decode_encode hW hc,
          ?_,
          contBoolDual_exist_eq_univ,
          fun h => PNP.CKSAPTimeEqPSPACETheorem.aptime_compl h⟩
  intro t c
  constructor
  · intro h; simp [PNP.CKSAlternatingTMCore.ATM.eval, h, contExist]
  · intro h; simp [PNP.CKSAlternatingTMCore.ATM.eval, h, contUniv]

/-! ## Bridge 3: Partial Parsing & Self-Testing Certification in `Option` -/

/-- Monadic composition of `parseOracleQBF` with `OracleQBF.eval A` inside `optionStrongMonad`. -/
def evalParsedOracleQBF (A : List Bool → Bool) (xs : List Bool) : optionStrongMonad.T Bool :=
  optionStrongMonad.bind (PNP.SelfReduciblePSPACE.parseOracleQBF xs)
    (fun Φ => optionStrongMonad.eta (Φ.eval A))

/-- On any well-formed encoded `OracleQBF`, monadic parse-then-evaluate reduces via `optionStrongMonad`
left-unit (`bind_eta`) to `optionStrongMonad.eta (Φ.eval A)`. -/
theorem evalParsedOracleQBF_encode (A : List Bool → Bool)
    (Φ : PNP.SelfReduciblePSPACE.OracleQBF) (hΦ : Φ.WellFormed) :
    evalParsedOracleQBF A (PNP.SelfReduciblePSPACE.encodeOracleQBF Φ) =
      optionStrongMonad.eta (Φ.eval A) := by
  unfold evalParsedOracleQBF
  rw [PNP.SelfReduciblePSPACE.parseOracleQBF_encodeOracleQBF Φ hΦ]
  exact optionStrongMonad.bind_eta Φ (fun Ψ => optionStrongMonad.eta (Ψ.eval A))

/-- **Bridge 3 (`PNP.SelfReduciblePSPACE`):**
Connects Moggi's partiality monad `optionStrongMonad` directly to `PNP.SelfReduciblePSPACE`:
well-formed `OracleQBF` parse-then-eval satisfies `optionStrongMonad.bind_eta`, and passing all
local `TQBF` self-tests is equivalent to returning `optionStrongMonad.eta (evalQBF qs f)` on
every instance. -/
theorem moggi91_bridge_self_reducible_option :
    (∀ (A : List Bool → Bool) (Φ : PNP.SelfReduciblePSPACE.OracleQBF),
      Φ.WellFormed →
        evalParsedOracleQBF A (PNP.SelfReduciblePSPACE.encodeOracleQBF Φ) =
          optionStrongMonad.eta (Φ.eval A)) ∧
    (∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
      (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
        (∀ qs f, run qs f = optionStrongMonad.eta (PNP.SelfReduciblePSPACE.evalQBF qs f))) ∧
    IsCommutative optionStrongMonad :=
  ⟨evalParsedOracleQBF_encode,
   PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct,
   optionStrongMonad_commutative⟩

/-! ## Bridge 4: Initial Pure-to-Effectful Embedding & Completeness vs. Peano Proof Checking -/

/-- Canonical initial monad morphism `idToStrong M : idStrongMonad → M` embedding pure total
values into any strong monad `M` via `M.eta`. -/
def idToStrong (M : StrongMonad) : MonadMorphism idStrongMonad M where
  app a := M.eta a
  map_eta _ := rfl
  map_bind a f := (M.bind_eta a (fun x => M.eta (f x))).symm

/-- Uniqueness of the monad morphism out of `idStrongMonad`: `idStrongMonad` is the initial object
in the category of strong monads on `Type`. -/
theorem idToStrong_unique (M : StrongMonad) (σ : MonadMorphism idStrongMonad M) :
    σ = idToStrong M := by
  apply monadMorphism_ext
  intro A a
  exact σ.map_eta a

/-- **Bridge 4 (`PNP.ComputablePeanoProof`):**
Combines the initiality of `idStrongMonad` (uniquely lifting pure primitive-recursive computation
into every strong monad `M`) with Moggi's sound-and-complete equational calculus (`MLCEq`),
semantic refutation of `let`-commutativity (`not_MLCEq_commLR_commRL`), and primitive-recursive
Peano proof verification (`primrecRel_proof_peano`, `primrecPred_badCode`). -/
theorem moggi91_bridge_computable_peano_proof :
    (∀ (M : StrongMonad) (σ : MonadMorphism idStrongMonad M), σ = idToStrong M) ∧
    (∀ {Γ : Ctx} {A : Ty} (e₁ e₂ : Term Γ A),
      (∀ M : CCCModel.{0, 0}, M.denote e₁ = M.denote e₂) ↔ MLCEq e₁ e₂) ∧
    (∀ A B : Ty, ¬ MLCEq (commLR A B) (commRL A B)) ∧
    PrimrecRel (Proof (V := Nat) Peano) ∧
    PrimrecPred PNP.FiniteObstruction.badCode :=
  ⟨idToStrong_unique,
   moggi91_soundness_and_completeness,
   not_MLCEq_commLR_commRL,
   PNP.ComputablePeanoProof.primrecRel_proof_peano,
   PNP.ComputablePeanoProof.primrecPred_badCode⟩

/-! ## Bridge 5: Master Moggi 1991 Capstone & Grand Barrier Synthesis -/

/-- **Bridge 5a (Unconditional Master Capstone — `PNP.GrandBarrierSynthesis`):**
Unites all three Moggi (1991) Flagship Theorems, CBV/CBN soundness theorems, concrete `rfl`
effect witnesses, and the repository's unconditional constructive complexity separations. -/
theorem computationalMonads_moggi91_grand_atlas :
    -- 1. Flagship Theorem 1: Kleisli ↔ StrongMonad equivalence, Kleisli adjunction, commutativity
    ((∀ K : KleisliTriple, monadToKleisli (kleisliToMonad K) = K) ∧
     (∀ M : StrongMonad, kleisliToStrong (strongToKleisli M) = M) ∧
     (∀ (M : StrongMonad) {A B : Type} (a : A) (m : M.T B),
       M.strength (a, m) = M.map (fun b => (a, b)) m) ∧
     (∀ K : KleisliTriple, Nonempty (KleisliCat K) ∧ Nonempty (KleisliAdjunction K))) ∧
    -- 2. Flagship Theorem 2: Soundness & Quotient Term-Model Completeness + CBV/CBN translations
    ((∀ {Γ : Ctx} {A : Ty} (e₁ e₂ : Term Γ A),
       (∀ M : CCCModel.{0, 0}, M.denote e₁ = M.denote e₂) ↔ MLCEq e₁ e₂) ∧
     (∀ {Γ : SCtx} {A B : STy} (e : STerm (A :: Γ) B) (v : STerm Γ A),
       IsValue v → MLCEq (cbvTrans (.app (.lam e) v)) (cbvTrans (ssubst0 e v))) ∧
     (∀ {Γ : SCtx} {A B : STy} (e₁ : STerm (A :: Γ) B) (e₂ : STerm Γ A),
       MLCEq (cbnTrans (.app (.lam e₁) e₂)) (cbnTrans (ssubst0 e₁ e₂)))) ∧
    -- 3. Flagship Theorem 3: Commutativity hierarchy, transformer stacking, CBV-vs-CBN sharpness
    ((∀ R : Type, IsCommutative (readerStrongMonad R)) ∧
     IsCommutative optionStrongMonad ∧
     (∀ W : MonoidData, IsCommutative (writerStrongMonad W) ↔ IsCommMonoid W) ∧
     (∀ {S : Type} {s₀ s₁ : S}, s₀ ≠ s₁ → ¬ IsCommutative (stateStrongMonad S)) ∧
     (∀ {E : Type} {e₀ e₁ : E}, e₀ ≠ e₁ → ¬ IsCommutative (exceptStrongMonad E)) ∧
     ¬ IsCommutative listStrongMonad ∧
     (∀ {R : Type} {r₀ r₁ : R}, r₀ ≠ r₁ → ¬ IsCommutative (contStrongMonad R)) ∧
     (∀ A B : Ty, ¬ MLCEq (commLR A B) (commRL A B)) ∧
     (¬ ∃ (toFun : (stateOverExcept Bool Unit).T Empty → (exceptOverState Bool Unit).T Empty)
         (invFun : (exceptOverState Bool Unit).T Empty → (stateOverExcept Bool Unit).T Empty),
         ∀ y, toFun (invFun y) = y) ∧
     (denoteType optionStrongMonad natBaseInterp cbvErrorEnv (cbvTrans stlcDiscardApp) ≠
       denoteType optionStrongMonad natBaseInterp cbnErrorEnv (cbnTrans stlcDiscardApp)) ∧
     (denoteType (stateStrongMonad Nat) natBaseInterp cbvDupEnv (cbvTrans stlcDupApp) 0 ≠
       denoteType (stateStrongMonad Nat) natBaseInterp cbnDupEnv (cbnTrans stlcDupApp) 0)) ∧
    -- 4. Live GrandBarrierSynthesis unconditional constructive separation core
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
       PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
     ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
     ∀ c k n : Nat, n ≥ 2 ^ (c + k + 5) →
       ¬ PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
         (PNP.KannanTheorem.kannanHardLang c k) n (c * (n + 1) ^ k)) :=
  ⟨⟨monadToKleisli_kleisliToMonad,
    kleisliToStrong_strongToKleisli,
    fun M {_ _} a m => M.strength_unique a m,
    fun K => ⟨⟨mkKleisliCat K⟩, ⟨mkKleisliAdjunction K⟩⟩⟩,
   ⟨moggi91_soundness_and_completeness,
    fun e v hv => cbv_beta_v e v hv,
    cbn_beta_n⟩,
   moggi91_effect_monads_and_separation_theorem,
   ⟨PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.1,
    PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1,
    fun c k =>
      (PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.2.1 c k).2⟩⟩

/-- **Bridge 5b (Consistency-Conditional Barrier Pairing — `PNP.GrandBarrierSynthesis`):**
Pairs Moggi's sound-and-complete monadic metalanguage with the repository's consistency-conditional
four-barrier synthesis under `[Entailment.Consistent Peano]`. -/
theorem computationalMonads_moggi91_with_barriers [Entailment.Consistent Peano] :
    (∀ {Γ : Ctx} {A : Ty} (e₁ e₂ : Term Γ A),
      (∀ M : CCCModel.{0, 0}, M.denote e₁ = M.denote e₂) ↔ MLCEq e₁ e₂) ∧
    (¬ PNP.OracleCounterexample.RelativizedQ1 ∧
     ¬ PNP.OracleCounterexample.RelativizedQ2 ∧
     ¬ PNP.OracleCounterexample.RelativizedQ3 ∧
     ¬ PNP.OracleCounterexample.RelativizedQ4) := by
  have hbar := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨moggi91_soundness_and_completeness,
         ⟨hbar.1.1.2.1, hbar.1.1.2.2.1, hbar.1.1.2.2.2.1, hbar.1.1.2.2.2.2.1⟩⟩

end PNP.ComputationalMonadsMoggi91Atlas
