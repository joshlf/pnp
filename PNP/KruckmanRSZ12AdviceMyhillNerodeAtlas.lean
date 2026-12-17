/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Ang87DFAMyhillNerodeCore
import PNP.RS59FiniteAutomataCore
import PNP.KruckmanRSZ12AdviceAutomataCore
import PNP.KruckmanRSZ12AdviceHierarchyTheorem
import PNP.KruckmanRSZ12MullerAndTreeAdviceTheorem

/-!
# Unified Myhill–Nerode Atlas for Automata with Advice (`PNP.KruckmanRSZ12AdviceMyhillNerodeAtlas`)

Zero-Mathlib top-level verification atlas unifying the complete mechanization of:
- Alex Kruckman, Sasha Rubin, John Sheridan, and Ben Zax,
  *"A Myhill-Nerode theorem for automata with advice"*,
  *3rd International Symposium on Games, Automata, Logics and Formal Verification (GandALF 2012)*,
  EPTCS Vol. 96, pp. 238–246, `doi:10.4204/EPTCS.96.18`, `arXiv:1210.2462v1`.

## Verified Theorem Map

1. **String Automata with Advice & Theorem 4 (`advice_dfa_myhill_nerode_suite`):**
   - Bridges `RS59FiniteAutomataCore.RS59DFA` and `Ang87DFAMyhillNerodeCore.AngDFA`.
   - `REGA 0 = ∅` (`rega_zero_empty`), `REGA 1 ↔ AngDFA.IsRegularLang`
     (`rega_one_iff_isRegularLang`), classical invariance under arbitrary advice, and
     universal unary regularity in `REGA 2` (`unary_regularWithAdvice`).
   - **Theorem 4** (`theorem4_myhill_nerode_with_advice`) with constructive `2 * k`-state
     witness (`boundedSliceNerode_to_adviceAutomaton`), sharpness at `k = 1`
     (`evenLength_boundedSlice_one`, `evenLength_not_one_state_advice`), and separation of
     `{0^n 1^n | n ∈ ℕ}` (`not_isRegularWithAdvice_zeroN_oneN`).
2. **Strict Advice-Alphabet Hierarchy & Proposition 5 (`advice_alphabet_hierarchy_suite`):**
   - Standalone deterministic infinite-word `MealyTransducer` and accepting-state reduction
     `M ↦ M*` (`automatonToTransducer_output`), pure-`ℕ` pigeonhole shrinking
     (`exists_shrinking_char`), and **Proposition 5** (`proposition5_diagonal_transducer`,
     `proposition5_rega_strict_hierarchy`: `REGA k ⊊ REGA (k + 1)` for all `k ≥ 1`, plus
     `REGA 0 ⊊ REGA 1`).
3. **Nonterminating Muller Automata & Propositions 7–8 (`muller_nonterminating_advice_suite`):**
   - **Proposition 7** (`proposition7_terminating_iff_muller`): unfixed-advice equivalence via
     `Q × Bool` state bit and shifted advice `B i = (A i, f (i + 1))`.
   - **Proposition 8** (`proposition8_fixed_advice_separation`): fixed-advice separation
     `L_T(A) ⊊ L_N(A)` instantiated inline from `diagWord 1`, plus direct non-regularity of
     `Pref(squaresStream)` (`squaresStream_pref_not_regular`).
4. **Tree Automata with Advice, Kozen '92 (`Theorem 12`), & `Theorem 13`
   (`tree_advice_myhill_nerode_suite`):**
   - Graft-site equivalence to downward-closed position sets (`LTree.isGraftSite_iff_def9`),
     inline **Theorem 12** (`theorem12_kozen_tree_myhill_nerode`), and sharp `k`-state
     **Theorem 13** (`theorem13_tree_myhill_nerode_with_advice`,
     `boundedTreeGraftNerode_to_k_states`).
5. **Boundary & Negative Controls (`advice_errata_and_negative_controls_suite`):**
   - Bundles the `k = 0` advice boundary, rejecting sink outside `AccState`, unshifted
     `B_i = (A_i, f_i)` failure, `k = 1` empty-tree `q₀` boundary, and `2 * k` sharpness.
-/

set_option autoImplicit false

namespace PNP.KruckmanRSZ12AdviceMyhillNerodeAtlas

open PNP.Ang87DFAMyhillNerodeCore
open PNP.RS59FiniteAutomataCore
open PNP.KruckmanRSZ12AdviceAutomataCore
open PNP.KruckmanRSZ12AdviceHierarchyTheorem
open PNP.KruckmanRSZ12MullerAndTreeAdviceTheorem

/-! ## Section 1: String Automata with Advice and Theorem 4 -/

/-- **String Advice-DFA & Theorem 4 Suite:**
Bundles `RS59DFA`/`AngDFA` bridges, `REGA 0 = ∅`, `REGA 1 ↔ IsRegularLang`, universal unary
regularity (`REGA 2`), **Theorem 4** with constructive `2 * k`-state automata, and the
`{0^n 1^n}` non-regularity separation. -/
theorem advice_dfa_myhill_nerode_suite :
    (∀ {Q α : Type} (M : RS59DFA Q α), (angDFAOfRS59 M).lang = M.acceptsBool) ∧
    (∀ {α Q : Type} (M : AngDFA α Q), (rs59OfAngDFA M).acceptsBool = M.lang) ∧
    (∀ {α : Type} (L : List α → Bool), ¬ REGA 0 L) ∧
    (∀ {α : Type} (L : List α → Bool), REGA 1 L ↔ AngDFA.IsRegularLang L) ∧
    (∀ (L : List (Fin 1) → Bool), REGA 2 L) ∧
    (∀ {α : Type} [Fintype α] (L : List α → Bool),
      IsRegularWithAdvice L ↔ ∃ k : ℕ, BoundedSliceNerode L k) ∧
    (∀ {α : Type} [Fintype α] {L : List α → Bool} {k : ℕ}, BoundedSliceNerode L k →
      ∃ (Γ : Type) (_ : Fintype Γ) (A : ℕ → Γ) (M : AdviceAutomaton α Γ (Fin k × Bool)),
        Fintype.card (Fin k × Bool) = 2 * k ∧ M.lang A = L) ∧
    ¬ IsRegularWithAdvice zeroNOneNLang :=
  ⟨fun M => angDFAOfRS59_lang M,
   fun M => rs59OfAngDFA_acceptsBool M,
   fun L => rega_zero_empty L,
   fun L => rega_one_iff_isRegularLang L,
   fun L => unary_regularWithAdvice L,
   fun L => theorem4_myhill_nerode_with_advice L,
   fun hk => boundedSliceNerode_to_adviceAutomaton hk,
   not_isRegularWithAdvice_zeroN_oneN⟩

/-! ## Section 2: Advice-Alphabet Hierarchy (`Proposition 5`) -/

/-- **Strict Advice-Alphabet Hierarchy Suite (`Proposition 5`):**
Bundles prefix-language membership in `REGA (k + 1)`, accepting-state reduction `M ↦ M*`,
pure-`ℕ` pigeonhole shrinking, transducer diagonalization `M[B] ≠ diagWord k`, and the
strict hierarchy `REGA k ⊊ REGA (k + 1)` for every `k ≥ 1` alongside `REGA 0 ⊊ REGA 1`. -/
theorem advice_alphabet_hierarchy_suite :
    (∀ {k : ℕ} (A : ℕ → Fin (k + 1)), REGA (k + 1) (prefLang A)) ∧
    (∀ {k : ℕ} {Q : Type} (M : AdviceAutomaton (Fin (k + 1)) (Fin k) Q)
      {A : ℕ → Fin (k + 1)} {B : ℕ → Fin k}, M.lang B = prefLang A →
      ∃ hstart : M.accept M.start = true, (automatonToTransducer M hstart).output B = A) ∧
    (∀ {k : ℕ} {Q : Type} [DecidableEq Q]
      (M : MealyTransducer (Fin k) (Fin (k + 1)) Q) (S : Finset Q), S.Nonempty →
      ∃ a : Fin (k + 1),
        (nextSet M S a).card < S.card ∧ (k + 1) * (nextSet M S a).card ≤ k * S.card) ∧
    (∀ (k : ℕ) {Q : Type} [Fintype Q]
      (M : MealyTransducer (Fin k) (Fin (k + 1)) Q) (B : ℕ → Fin k),
      M.output B ≠ diagWord k) ∧
    (∀ {k : ℕ}, 1 ≤ k →
      (∀ {α : Type} (L : List α → Bool), REGA k L → REGA (k + 1) L) ∧
      (∃ L : List (Fin (k + 1)) → Bool, REGA (k + 1) L ∧ ¬ REGA k L)) ∧
    ((∀ {α : Type} (L : List α → Bool), REGA 0 L → REGA 1 L) ∧
      (∃ L : List (Fin 1) → Bool, REGA 1 L ∧ ¬ REGA 0 L)) :=
  ⟨fun A => prefLang_rega A,
   fun {_k _Q} M {_A _B} hM => automatonToTransducer_output M hM,
   fun {_k _Q _dec} M S hS => exists_shrinking_char M S hS,
   fun k {_Q _fQ} M B => proposition5_diagonal_transducer k M B,
   fun hk => proposition5_rega_strict_hierarchy hk,
   rega_zero_ssubset_one⟩

/-! ## Section 3: Nonterminating Muller Automata (`Propositions 7 and 8`) -/

/-- **Muller Nonterminating Advice Suite (`Propositions 7 and 8`):**
Bundles fixed-advice containment `L_T(A) ⊆ L_N(A)`, unfixed-advice equivalence
(`IsRegularWithAdvice L ↔ IsMullerRegularWithAdvice L`), and the fixed-advice separation
`L_T(A) ⊊ L_N(A)` witnessed by `diagWord 1`. -/
theorem muller_nonterminating_advice_suite :
    (∀ {α Γ : Type} (A : ℕ → Γ) {L : List α → Bool},
      RegularWithAdvice A L → MullerRegularWithAdvice A L) ∧
    (∀ {α : Type} (L : List α → Bool),
      IsRegularWithAdvice L ↔ IsMullerRegularWithAdvice L) ∧
    (let A : ℕ → Fin 2 := diagWord 1
     let L : List (Fin 1) → Bool := fun w => decide (A w.length = 1)
     MullerRegularWithAdvice A L ∧ ¬ RegularWithAdvice A L) :=
  ⟨fun {_α _Γ} A {_L} h => terminating_subset_muller_fixed A h,
   fun L => proposition7_terminating_iff_muller L,
   proposition8_fixed_advice_separation⟩

/-! ## Section 4: Tree Automata with Advice (`Theorems 12 and 13`) -/

/-- **Tree Advice Myhill–Nerode Suite (`Theorems 12 and 13`):**
Bundles the Definition 9 graft-site correspondence, inline Kozen '92 (`Theorem 12`), and
sharp `k`-state tree Myhill–Nerode with advice (`Theorem 13`). -/
theorem tree_advice_myhill_nerode_suite :
    (∀ {α : Type} (t : LTree α) (v : List Bool),
      LTree.IsGraftSite t v ↔
        (t = .leaf ∧ v = []) ∨
          (∃ (w : List Bool) (b : Bool),
            v = w ++ [b] ∧ LTree.HasPos t w ∧ ¬ LTree.HasPos t v)) ∧
    (∀ {α : Type} (T : LTree α → Bool), IsTreeRegular T ↔ Finite (TreeNerodeState T)) ∧
    (∀ {α : Type} [Fintype α] {T : LTree α → Bool} {k : ℕ}, BoundedTreeGraftNerode T k →
      ∃ (Γ : Type) (_ : Fintype Γ) (A : List Bool → Γ)
        (M : TreeAdviceAutomaton α Γ (Fin k)), M.lang A = T) ∧
    (∀ {α : Type} [Fintype α] (T : LTree α → Bool),
      IsTreeRegularWithAdvice T ↔ ∃ k : ℕ, BoundedTreeGraftNerode T k) :=
  ⟨fun t v => LTree.isGraftSite_iff_def9 t v,
   fun T => theorem12_kozen_tree_myhill_nerode T,
   fun hk => boundedTreeGraftNerode_to_k_states hk,
   fun T => theorem13_tree_myhill_nerode_with_advice T⟩

/-! ## Section 5: Boundary Witnesses and Concrete Negative Controls -/

/-- **Boundary & Negative-Control Suite:**
Combines all concrete boundary checks and repaired counterexamples:
1. `REGA 0` emptiness (`k = 0` boundary for `REGA_k ⊊ REGA_{k+1}`),
2. Rejecting sink outside `AccState M` in `M ↦ M*`,
3. `B_i = (A_i, f_{i+1})` index shift vs. unshifted failure on `[0]`,
4. Sharp `k = 1, T = ∅` tree automaton avoiding `q₀ = 2 ∉ {1}`,
5. `2 * k` state sharpness at `k = 1` (`evenLengthLang`), and
6. Direct Nerode non-regularity of `Pref(squaresStream)`. -/
theorem advice_errata_and_negative_controls_suite :
    ((¬ REGA 0 (fun _ : List (Fin 1) => true)) ∧
      REGA 1 (fun _ : List (Fin 1) => true)) ∧
    (let A : ℕ → Fin 2 := fun _ => 0
     let M : AdviceAutomaton (Fin 2) (Fin 1) (Fin 2) :=
       { start := 0
         step := fun q _ a => if q = 0 && a == 0 then 0 else 1
         accept := fun q => q == 0 }
     M.lang (fun _ => 0) = prefLang A ∧
     (∀ b a, M.accept (M.step 1 b a) = false)) ∧
    (let A : ℕ → Bool := fun n => decide (n = 1)
     let M : MullerAdviceAutomaton (Fin 1) Bool (Fin 3) :=
       { start := 0
         step := fun q b oa =>
           match oa with
           | some _ => 0
           | none => if q = 0 then (if b then 1 else 2) else q
         acceptSets := fun S => S = {1} }
     let f : ℕ → Fin 3 → Bool := fun i q =>
       by classical exact decide (M.acceptSets (InfSet (M.blankRun A i q)))
     let T : AdviceAutomaton (Fin 1) (Bool × (Fin 3 → Bool)) (Fin 3 × Bool) :=
       { start := (M.start, f 0 M.start)
         step := fun q g a => let q' := M.step q.1 g.1 (some a); (q', g.2 q')
         accept := Prod.snd }
     let B_shifted : ℕ → Bool × (Fin 3 → Bool) := fun i => (A i, f (i + 1))
     let B_unshifted : ℕ → Bool × (Fin 3 → Bool) := fun i => (A i, f i)
     M.lang A [0] = true ∧ T.lang B_shifted [0] = true ∧ T.lang B_unshifted [0] = false) ∧
    (let T : LTree (Fin 1) → Bool := fun _ => false
     BoundedTreeGraftNerode T 1 ∧
     (∃ (M : TreeAdviceAutomaton (Fin 1) (Fin 1) (Fin 1)), M.lang (fun _ => 0) = T) ∧
     (2 ∉ ({1} : Finset ℕ))) ∧
    (BoundedSliceNerode evenLengthLang 1 ∧
      ¬ ∃ (Γ : Type) (A : ℕ → Γ) (Q : Type) (_ : Fintype Q)
          (M : AdviceAutomaton (Fin 1) Γ Q),
        Fintype.card Q ≤ 1 ∧ M.lang A = evenLengthLang) ∧
    ¬ AngDFA.IsRegularLang (prefLang squaresStream) :=
  ⟨negControl_e1_k_zero_empty,
   negControl_p2_1_sink_outside_accepting,
   negControl_e2_unshifted_advice_fails,
   negControl_e3_k1_empty_tree,
   ⟨evenLength_boundedSlice_one, evenLength_not_one_state_advice⟩,
   squaresStream_pref_not_regular⟩

end PNP.KruckmanRSZ12AdviceMyhillNerodeAtlas
