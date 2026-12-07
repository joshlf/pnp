/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Chomsky Normal Form Grammars, Non-Associative Closure, and BMM Compilation (Valiant 1975, Part I)

This module formalizes the grammatical and algebraic foundation of **Leslie G. Valiant**,
*"General context-free recognition in less than cubic time"*, *Journal of Computer and System
Sciences* **10**(2):308–315 (1975), `doi:10.1016/s0022-0000(75)80046-8`:

1. **Chomsky Normal Form (`CNFGrammar`) & Derivations (`Derives`, `Accepts`):**
   - Formalizes binary rules `A → B C` and terminal rules `A → a` over arbitrary finite
     nonterminal alphabets `V` and terminal alphabets `Σ`, proving every derived string is
     non-empty.
2. **Non-Associative Grammar-Product Semiring (`grammarProd`, `matMul`):**
   - Defines `S ⊗_G T := {A | ∃ B ∈ S, ∃ C ∈ T, G.binary A B C = true}` on `Finset V` and
     lifts it to `n × n` nonterminal-set matrices `NTMat n V`.
   - Proves distributivity over `∪`, monotonicity, and `∅` annihilation, together with an
     explicit finite witness (`nonAssocWitnessGrammar`, `grammarProd_not_associative`) proving
     that `⊗_G` and `matMul` are **not** associative in general.
3. **CYK Dynamic Programming & Non-Associative Transitive Closure (`cykTable_eq_nonAssocClosure`):**
   - Defines the strictly upper-triangular `(n + 1) × (n + 1)` initial matrix `initWordMat G w`
     and its exact non-associative transitive closure `nonAssocClosure G M`, proving the
     fixed-point equation, least-closed-matrix characterization, and uniqueness among strictly
     upper-triangular matrices.
   - Defines bottom-up CYK dynamic programming `cykTable G w`, proves
     `cykTable_eq_nonAssocClosure`, and establishes the unconditional equivalence
     `A ∈ nonAssocClosure G (initWordMat G w) i j ↔ i < j ∧ Derives G A (wordSlice w i j)`.
4. **Exact Compilation of `A ⊗_G B` to Boolean Matrix Multiplication (`bmmCompiledMatMul`):**
   - Compiles each nonterminal-matrix product `matMul G A B` via indicator matrices to
     `G.rhsPairs.card` standard `n × n` Boolean Matrix Multiplications (`bmmMul`), with
     `G.rhsPairs.card ≤ min (Fintype.card V ^ 2) G.binaryRules.card` and exact semantic
     preservation.

Baseline `O(n³)` CYK parsing in Lean follows the standard textbook formulation (cf.
`cslib-frontier`'s `Algorithms/Lean/CYK/Basic.lean`).
-/

namespace PNP.Val75CNFNonAssocClosureCore

set_option linter.unusedSectionVars false

/-! ## Section 1: Chomsky Normal Form Grammars and Derivations -/

/-- A context-free grammar in Chomsky Normal Form with start symbol `start`, binary rules
`A → B C` (`binary A B C = true`), and unit terminal rules `A → a` (`terminal A a = true`). -/
structure CNFGrammar (Alpha V : Type) where
  -- Designated start nonterminal.
  start : V
  -- Binary productions `A → B C`.
  binary : V → V → V → Bool
  -- Unit terminal productions `A → a`.
  terminal : V → Alpha → Bool

section GrammarBasics

variable {Alpha V : Type}

/-- Finset of all binary rules `(A, B, C)` enabled in `G`. -/
def CNFGrammar.binaryRules [Fintype V] [DecidableEq V] (G : CNFGrammar Alpha V) :
    Finset (V × V × V) :=
  Finset.univ.filter fun r => G.binary r.1 r.2.1 r.2.2 = true

/-- Finset of all terminal rules `(A, a)` enabled in `G`. -/
def CNFGrammar.terminalRules [Fintype V] [Fintype Alpha] [DecidableEq V] [DecidableEq Alpha]
    (G : CNFGrammar Alpha V) : Finset (V × Alpha) :=
  Finset.univ.filter fun r => G.terminal r.1 r.2 = true

/-- Total number of binary and terminal rules in `G`. -/
def CNFGrammar.ruleCount [Fintype V] [Fintype Alpha] [DecidableEq V] [DecidableEq Alpha]
    (G : CNFGrammar Alpha V) : Nat :=
  G.binaryRules.card + G.terminalRules.card

/-- Distinct right-hand-side nonterminal pairs `(B, C)` appearing in at least one binary rule
of `G`. -/
def CNFGrammar.rhsPairs [Fintype V] [DecidableEq V] (G : CNFGrammar Alpha V) : Finset (V × V) :=
  G.binaryRules.image Prod.snd

/-- Membership characterization for `G.rhsPairs`. -/
theorem CNFGrammar.mem_rhsPairs [Fintype V] [DecidableEq V] (G : CNFGrammar Alpha V) (p : V × V) :
    p ∈ G.rhsPairs ↔ ∃ A : V, G.binary A p.1 p.2 = true := by
  simp only [CNFGrammar.rhsPairs, CNFGrammar.binaryRules, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and, Prod.exists]
  constructor
  · rintro ⟨A, B, C, h, hEq⟩
    cases hEq
    exact ⟨A, h⟩
  · rintro ⟨A, h⟩
    exact ⟨A, p.1, p.2, h, rfl⟩

/-- Number of active RHS pairs is bounded by the number of binary rules of `G`. -/
theorem CNFGrammar.rhsPairs_card_le_binaryRules [Fintype V] [DecidableEq V]
    (G : CNFGrammar Alpha V) : G.rhsPairs.card ≤ G.binaryRules.card :=
  Finset.card_image_le

/-- Number of active RHS pairs is bounded by `|V|²`. -/
theorem CNFGrammar.rhsPairs_card_le_sq [Fintype V] [DecidableEq V] (G : CNFGrammar Alpha V) :
    G.rhsPairs.card ≤ Fintype.card V ^ 2 := by
  have hsub : G.rhsPairs ⊆ Finset.univ := Finset.subset_univ _
  have hcard := Finset.card_le_card hsub
  simpa [Finset.card_univ, Fintype.card_prod, Nat.pow_two] using hcard

/-- Number of active RHS pairs is bounded by the total rule count `G.ruleCount`. -/
theorem CNFGrammar.rhsPairs_card_le_ruleCount [Fintype V] [Fintype Alpha]
    [DecidableEq V] [DecidableEq Alpha] (G : CNFGrammar Alpha V) :
    G.rhsPairs.card ≤ G.ruleCount :=
  le_trans G.rhsPairs_card_le_binaryRules (Nat.le_add_right _ _)

/-- Exact derivation relation `Derives G A w` in Chomsky Normal Form. -/
inductive Derives (G : CNFGrammar Alpha V) : V → List Alpha → Prop where
  -- Terminal derivation `A ⇒ a` from `G.terminal A a = true`.
  | term {A : V} {a : Alpha} (h : G.terminal A a = true) : Derives G A [a]
  -- Binary derivation `A ⇒ u ++ v` from `G.binary A B C = true`, `B ⇒* u`, `C ⇒* v`.
  | bin {A B C : V} {u v : List Alpha} (h : G.binary A B C = true)
      (hu : Derives G B u) (hv : Derives G C v) : Derives G A (u ++ v)

/-- Acceptance of a terminal word `w` from `G.start`. -/
def Accepts (G : CNFGrammar Alpha V) (w : List Alpha) : Prop :=
  Derives G G.start w

/-- Every CNF derivation produces a non-empty string (`0 < w.length`). -/
theorem Derives.length_pos {G : CNFGrammar Alpha V} {A : V} {w : List Alpha}
    (h : Derives G A w) : 0 < w.length := by
  induction h with
  | term _ => simp
  | bin _ _ _ ihu ihv =>
      rw [List.length_append]
      exact Nat.add_pos_left ihu _

/-- Every CNF derivation produces a non-nil string. -/
theorem Derives.ne_nil {G : CNFGrammar Alpha V} {A : V} {w : List Alpha}
    (h : Derives G A w) : w ≠ [] :=
  List.ne_nil_of_length_pos h.length_pos

end GrammarBasics

/-! ## Section 2: Non-Associative Grammar-Product Semiring on Nonterminal Sets -/

section NonAssocAlgebra

variable {Alpha V : Type} [Fintype V] [DecidableEq V]

/-- Non-associative grammar product `S ⊗_G T` of nonterminal subsets `S, T : Finset V`. -/
def grammarProd (G : CNFGrammar Alpha V) (S T : Finset V) : Finset V :=
  Finset.univ.filter fun A => ∃ B ∈ S, ∃ C ∈ T, G.binary A B C = true

/-- Membership characterization for `grammarProd G S T`. -/
@[simp] theorem mem_grammarProd (G : CNFGrammar Alpha V) (S T : Finset V) (A : V) :
    A ∈ grammarProd G S T ↔ ∃ B ∈ S, ∃ C ∈ T, G.binary A B C = true := by
  simp [grammarProd]

/-- Left annihilation by `∅` for `grammarProd`. -/
@[simp] theorem grammarProd_empty_left (G : CNFGrammar Alpha V) (T : Finset V) :
    grammarProd G ∅ T = ∅ := by
  ext A
  simp

/-- Right annihilation by `∅` for `grammarProd`. -/
@[simp] theorem grammarProd_empty_right (G : CNFGrammar Alpha V) (S : Finset V) :
    grammarProd G S ∅ = ∅ := by
  ext A
  simp

/-- Left distributivity over `∪` for `grammarProd`. -/
theorem grammarProd_union_left (G : CNFGrammar Alpha V) (S₁ S₂ T : Finset V) :
    grammarProd G (S₁ ∪ S₂) T = grammarProd G S₁ T ∪ grammarProd G S₂ T := by
  ext A
  simp only [mem_grammarProd, Finset.mem_union]
  constructor
  · rintro ⟨B, hB | hB, C, hC, hbin⟩
    · exact Or.inl ⟨B, hB, C, hC, hbin⟩
    · exact Or.inr ⟨B, hB, C, hC, hbin⟩
  · rintro (⟨B, hB, C, hC, hbin⟩ | ⟨B, hB, C, hC, hbin⟩)
    · exact ⟨B, Or.inl hB, C, hC, hbin⟩
    · exact ⟨B, Or.inr hB, C, hC, hbin⟩

/-- Right distributivity over `∪` for `grammarProd`. -/
theorem grammarProd_union_right (G : CNFGrammar Alpha V) (S T₁ T₂ : Finset V) :
    grammarProd G S (T₁ ∪ T₂) = grammarProd G S T₁ ∪ grammarProd G S T₂ := by
  ext A
  simp only [mem_grammarProd, Finset.mem_union]
  constructor
  · rintro ⟨B, hB, C, hC | hC, hbin⟩
    · exact Or.inl ⟨B, hB, C, hC, hbin⟩
    · exact Or.inr ⟨B, hB, C, hC, hbin⟩
  · rintro (⟨B, hB, C, hC, hbin⟩ | ⟨B, hB, C, hC, hbin⟩)
    · exact ⟨B, hB, C, Or.inl hC, hbin⟩
    · exact ⟨B, hB, C, Or.inr hC, hbin⟩

/-- Monotonicity of `grammarProd` in both arguments. -/
theorem grammarProd_mono (G : CNFGrammar Alpha V) {S₁ S₂ T₁ T₂ : Finset V}
    (hS : S₁ ⊆ S₂) (hT : T₁ ⊆ T₂) :
    grammarProd G S₁ T₁ ⊆ grammarProd G S₂ T₂ := by
  intro A hA
  rw [mem_grammarProd] at hA ⊢
  obtain ⟨B, hB, C, hC, hbin⟩ := hA
  exact ⟨B, hS hB, C, hT hC, hbin⟩

/-- Distributivity of `grammarProd` over indexed `Finset.biUnion` on the left. -/
theorem grammarProd_biUnion_left {α : Type} (G : CNFGrammar Alpha V) (I : Finset α)
    (F : α → Finset V) (T : Finset V) :
    grammarProd G (I.biUnion F) T = I.biUnion fun a => grammarProd G (F a) T := by
  ext A
  simp only [mem_grammarProd, Finset.mem_biUnion]
  constructor
  · rintro ⟨B, ⟨a, ha, hB⟩, C, hC, hbin⟩
    exact ⟨a, ha, B, hB, C, hC, hbin⟩
  · rintro ⟨a, ha, B, hB, C, hC, hbin⟩
    exact ⟨B, ⟨a, ha, hB⟩, C, hC, hbin⟩

/-- Distributivity of `grammarProd` over indexed `Finset.biUnion` on the right. -/
theorem grammarProd_biUnion_right {α : Type} (G : CNFGrammar Alpha V) (S : Finset V)
    (I : Finset α) (F : α → Finset V) :
    grammarProd G S (I.biUnion F) = I.biUnion fun a => grammarProd G S (F a) := by
  ext A
  simp only [mem_grammarProd, Finset.mem_biUnion]
  constructor
  · rintro ⟨B, hB, C, ⟨a, ha, hC⟩, hbin⟩
    exact ⟨a, ha, B, hB, C, hC, hbin⟩
  · rintro ⟨a, ha, B, hB, C, hC, hbin⟩
    exact ⟨B, hB, C, ⟨a, ha, hC⟩, hbin⟩

end NonAssocAlgebra

/-- Explicit 4-nonterminal grammar witnessing non-associativity of `grammarProd`:
rules `0 → 1 2` and `3 → 0 2` produce `( {1} ⊗ {2} ) ⊗ {2} = {3}` whereas
`{1} ⊗ ( {2} ⊗ {2} ) = ∅`. -/
def nonAssocWitnessGrammar : CNFGrammar (Fin 3) (Fin 4) where
  start := 3
  binary a b c :=
    ((a == 0) && (b == 1) && (c == 2)) ||
    ((a == 3) && (b == 0) && (c == 2))
  terminal a s :=
    ((a == 1) && (s == 0)) ||
    ((a == 2) && (s == 1))

/-- Explicit proof that `grammarProd` is **not** associative in general. -/
theorem grammarProd_not_associative :
    grammarProd nonAssocWitnessGrammar
      (grammarProd nonAssocWitnessGrammar {1} {2}) {2} ≠
    grammarProd nonAssocWitnessGrammar {1}
      (grammarProd nonAssocWitnessGrammar {2} {2}) := by
  intro hEq
  have hL : (3 : Fin 4) ∈ grammarProd nonAssocWitnessGrammar
      (grammarProd nonAssocWitnessGrammar {1} {2}) {2} := by
    rw [mem_grammarProd]
    refine ⟨0, ?_, 2, Finset.mem_singleton_self _, rfl⟩
    rw [mem_grammarProd]
    exact ⟨1, Finset.mem_singleton_self _, 2, Finset.mem_singleton_self _, rfl⟩
  rw [hEq, mem_grammarProd] at hL
  obtain ⟨B, _, C, hC, hbin⟩ := hL
  rw [mem_grammarProd] at hC
  obtain ⟨b₁, hb₁, b₂, hb₂, hb⟩ := hC
  rw [Finset.mem_singleton] at hb₁ hb₂
  subst hb₁
  subst hb₂
  fin_cases C <;> cases hb

/-! ## Section 3: Nonterminal Matrices, Non-Associative Closure, and CYK Characterization -/

/-- `n × n` matrix of nonterminal subsets. -/
abbrev NTMat (n : Nat) (V : Type) := Fin n → Fin n → Finset V

/-- Entrywise subset ordering `A ≤ B` on `NTMat n V`. -/
def NTMat.Subset {n : Nat} {V : Type} (A B : NTMat n V) : Prop :=
  ∀ i j : Fin n, A i j ⊆ B i j

/-- All-empty matrix `0`. -/
def NTMat.empty (n : Nat) (V : Type) : NTMat n V :=
  fun _ _ => ∅

/-- Entrywise union `A ∪ B` of two `n × n` nonterminal matrices. -/
def NTMat.union {n : Nat} {V : Type} [DecidableEq V] (A B : NTMat n V) : NTMat n V :=
  fun i j => A i j ∪ B i j

/-- Strictly upper-triangular predicate: `M i j = ∅` whenever `j.val ≤ i.val`. -/
def NTMat.IsStrictlyUpper {n : Nat} {V : Type} (M : NTMat n V) : Prop :=
  ∀ i j : Fin n, j.val ≤ i.val → M i j = ∅

section MatAlgebra

variable {Alpha V : Type} [Fintype V] [DecidableEq V]

/-- Non-associative matrix multiplication `(A ⊗_G B)_{i, j} = ⋃_k (A_{i, k} ⊗_G B_{k, j})`. -/
def matMul {n : Nat} (G : CNFGrammar Alpha V) (A B : NTMat n V) : NTMat n V :=
  fun i j => Finset.univ.biUnion fun k => grammarProd G (A i k) (B k j)

/-- Membership characterization for `matMul`. -/
@[simp] theorem mem_matMul {n : Nat} (G : CNFGrammar Alpha V) (A B : NTMat n V)
    (i j : Fin n) (X : V) :
    X ∈ matMul G A B i j ↔
      ∃ k : Fin n, ∃ Y ∈ A i k, ∃ Z ∈ B k j, G.binary X Y Z = true := by
  simp [matMul, mem_grammarProd]

/-- Left annihilation by `NTMat.empty` for `matMul`. -/
@[simp] theorem matMul_empty_left {n : Nat} (G : CNFGrammar Alpha V) (B : NTMat n V) :
    matMul G (NTMat.empty n V) B = NTMat.empty n V := by
  ext i j X
  simp [NTMat.empty]

/-- Right annihilation by `NTMat.empty` for `matMul`. -/
@[simp] theorem matMul_empty_right {n : Nat} (G : CNFGrammar Alpha V) (A : NTMat n V) :
    matMul G A (NTMat.empty n V) = NTMat.empty n V := by
  ext i j X
  simp [NTMat.empty]

/-- Left distributivity over `NTMat.union` for `matMul`. -/
theorem matMul_union_left {n : Nat} (G : CNFGrammar Alpha V) (A₁ A₂ B : NTMat n V) :
    matMul G (NTMat.union A₁ A₂) B = NTMat.union (matMul G A₁ B) (matMul G A₂ B) := by
  ext i j X
  simp only [matMul, NTMat.union, Finset.mem_biUnion, Finset.mem_univ, true_and,
    grammarProd_union_left, Finset.mem_union]
  constructor
  · rintro ⟨k, h | h⟩
    · exact Or.inl ⟨k, h⟩
    · exact Or.inr ⟨k, h⟩
  · rintro (⟨k, h⟩ | ⟨k, h⟩)
    · exact ⟨k, Or.inl h⟩
    · exact ⟨k, Or.inr h⟩

/-- Right distributivity over `NTMat.union` for `matMul`. -/
theorem matMul_union_right {n : Nat} (G : CNFGrammar Alpha V) (A B₁ B₂ : NTMat n V) :
    matMul G A (NTMat.union B₁ B₂) = NTMat.union (matMul G A B₁) (matMul G A B₂) := by
  ext i j X
  simp only [matMul, NTMat.union, Finset.mem_biUnion, Finset.mem_univ, true_and,
    grammarProd_union_right, Finset.mem_union]
  constructor
  · rintro ⟨k, h | h⟩
    · exact Or.inl ⟨k, h⟩
    · exact Or.inr ⟨k, h⟩
  · rintro (⟨k, h⟩ | ⟨k, h⟩)
    · exact ⟨k, Or.inl h⟩
    · exact ⟨k, Or.inr h⟩

/-- Monotonicity of `matMul` under `NTMat.Subset`. -/
theorem matMul_mono {n : Nat} (G : CNFGrammar Alpha V) {A₁ A₂ B₁ B₂ : NTMat n V}
    (hA : NTMat.Subset A₁ A₂) (hB : NTMat.Subset B₁ B₂) :
    NTMat.Subset (matMul G A₁ B₁) (matMul G A₂ B₂) := by
  intro i j X hX
  rw [mem_matMul] at hX ⊢
  obtain ⟨k, Y, hY, Z, hZ, hbin⟩ := hX
  exact ⟨k, Y, hA i k hY, Z, hB k j hZ, hbin⟩

/-- Strict upper-triangularity is preserved by `matMul`. -/
theorem matMul_strictUpper {n : Nat} (G : CNFGrammar Alpha V) {A B : NTMat n V}
    (hA : A.IsStrictlyUpper) (hB : B.IsStrictlyUpper) :
    (matMul G A B).IsStrictlyUpper := by
  intro i j hij
  ext X
  simp only [mem_matMul, Finset.notMem_empty, iff_false]
  rintro ⟨k, Y, hY, Z, hZ, _⟩
  by_cases hik : k.val ≤ i.val
  · rw [hA i k hik] at hY
    exact Finset.notMem_empty _ hY
  · have hkj : j.val ≤ k.val := by omega
    rw [hB k j hkj] at hZ
    exact Finset.notMem_empty _ hZ

/-- Explicit matrix non-associativity witness in `NTMat 4 (Fin 4)`. -/
theorem matMul_not_associative :
    ∃ A B C : NTMat 4 (Fin 4),
      A.IsStrictlyUpper ∧ B.IsStrictlyUpper ∧ C.IsStrictlyUpper ∧
      matMul nonAssocWitnessGrammar (matMul nonAssocWitnessGrammar A B) C ≠
      matMul nonAssocWitnessGrammar A (matMul nonAssocWitnessGrammar B C) := by
  let A : NTMat 4 (Fin 4) := fun i j => if i.val = 0 ∧ j.val = 1 then {1} else ∅
  let B : NTMat 4 (Fin 4) := fun i j => if i.val = 1 ∧ j.val = 2 then {2} else ∅
  let C : NTMat 4 (Fin 4) := fun i j => if i.val = 2 ∧ j.val = 3 then {2} else ∅
  have hA : A.IsStrictlyUpper := fun i j hij => by
    dsimp [A]; split <;> [omega; rfl]
  have hB : B.IsStrictlyUpper := fun i j hij => by
    dsimp [B]; split <;> [omega; rfl]
  have hC : C.IsStrictlyUpper := fun i j hij => by
    dsimp [C]; split <;> [omega; rfl]
  refine ⟨A, B, C, hA, hB, hC, ?_⟩
  intro hEq
  have hMem : (3 : Fin 4) ∈
      matMul nonAssocWitnessGrammar (matMul nonAssocWitnessGrammar A B) C 0 3 := by
    rw [mem_matMul]
    refine ⟨2, 0, ?_, 2, ?_, rfl⟩
    · rw [mem_matMul]
      refine ⟨1, 1, ?_, 2, ?_, rfl⟩
      · simp [A]
      · simp [B]
    · simp [C]
  rw [hEq, mem_matMul] at hMem
  obtain ⟨k, Y, hY, Z, hZ, hbin⟩ := hMem
  have hk1 : k.val = 1 := by
    dsimp [A] at hY
    split at hY
    · exact (‹(0 : Fin 4).val = 0 ∧ k.val = 1›).2
    · exact absurd hY (Finset.notMem_empty _)
  rw [mem_matMul] at hZ
  obtain ⟨m, U, hU, V, hV, hbin2⟩ := hZ
  have hm2 : m.val = 2 := by
    dsimp [B] at hU
    split at hU
    · exact (‹k.val = 1 ∧ m.val = 2›).2
    · exact absurd hU (Finset.notMem_empty _)
  have hU_eq : U = 2 := by
    dsimp [B] at hU
    split at hU
    · exact Finset.mem_singleton.mp hU
    · exact absurd hU (Finset.notMem_empty _)
  have hV_eq : V = 2 := by
    dsimp [C] at hV
    split at hV
    · exact Finset.mem_singleton.mp hV
    · exact absurd hV (Finset.notMem_empty _)
  subst hU_eq
  subst hV_eq
  fin_cases Z <;> cases hbin2

/-- Closedness of a nonterminal matrix `X` under `matMul G`: `X ⊗_G X ≤ X`. -/
def IsClosed {n : Nat} (G : CNFGrammar Alpha V) (X : NTMat n V) : Prop :=
  NTMat.Subset (matMul G X X) X

/-- Gap-indexed recursive helper for `nonAssocClosure G M`: computes entries at span `(i, i + d)`. -/
def closureGap {n : Nat} (G : CNFGrammar Alpha V) (M : NTMat n V) : Nat → Nat → Finset V
  | 0, _ => ∅
  | d + 1, i =>
      if hi : i < n then
        if hj : i + (d + 1) < n then
          M ⟨i, hi⟩ ⟨i + (d + 1), hj⟩ ∪
            (Finset.range d).attach.biUnion fun ⟨t, ht⟩ =>
              have _ : t < d := Finset.mem_range.mp ht
              grammarProd G (closureGap G M (t + 1) i) (closureGap G M (d - t) (i + (t + 1)))
        else ∅
      else ∅
termination_by d _ => d
decreasing_by
  · simp_wf; omega
  · simp_wf; omega

/-- Exact non-associative transitive closure `M^+` of a strictly upper-triangular matrix `M`. -/
def nonAssocClosure {n : Nat} (G : CNFGrammar Alpha V) (M : NTMat n V) : NTMat n V :=
  fun i j => if i.val < j.val then closureGap G M (j.val - i.val) i.val else ∅

/-- `nonAssocClosure G M` is always strictly upper-triangular. -/
theorem nonAssocClosure_strictUpper {n : Nat} (G : CNFGrammar Alpha V) (M : NTMat n V) :
    (nonAssocClosure G M).IsStrictlyUpper := by
  intro i j hij
  have hnot : ¬ i.val < j.val := by omega
  simp [nonAssocClosure, hnot]

/-- Unfolding formula for `nonAssocClosure G M i j` when `i.val < j.val`. -/
theorem nonAssocClosure_apply_lt {n : Nat} (G : CNFGrammar Alpha V) (M : NTMat n V)
    {i j : Fin n} (hij : i.val < j.val) :
    nonAssocClosure G M i j =
      M i j ∪ (Finset.univ.filter fun k : Fin n => i.val < k.val ∧ k.val < j.val).biUnion
        fun k => grammarProd G (nonAssocClosure G M i k) (nonAssocClosure G M k j) := by
  obtain ⟨d, hd⟩ : ∃ d, j.val - i.val = d + 1 := ⟨j.val - i.val - 1, by omega⟩
  have hsum : i.val + (d + 1) = j.val := by omega
  simp only [nonAssocClosure, hij, ↓reduceIte, hd]
  rw [closureGap]
  simp only [i.isLt, ↓reduceDIte, hsum, j.isLt]
  have hM : M ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩ = M i j := by rfl
  rw [hM]
  congr 1
  ext X
  simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range,
    Finset.mem_filter, Finset.mem_univ]
  constructor
  · rintro ⟨t, ht, hX⟩
    have hj_lt : j.val < n := j.isLt
    have hk_lt : i.val + (t + 1) < n := by omega
    refine ⟨⟨i.val + (t + 1), hk_lt⟩, ⟨by simp, by simp; omega⟩, ?_⟩
    have hik : i.val < (⟨i.val + (t + 1), hk_lt⟩ : Fin n).val := by simp
    have hkj : (⟨i.val + (t + 1), hk_lt⟩ : Fin n).val < j.val := by simp; omega
    have hd1 : (⟨i.val + (t + 1), hk_lt⟩ : Fin n).val - i.val = t + 1 := by simp
    have hd2 : j.val - (⟨i.val + (t + 1), hk_lt⟩ : Fin n).val = d - t := by simp; omega
    simpa [nonAssocClosure, hik, hkj, hd1, hd2] using hX
  · rintro ⟨k, ⟨hik, hkj⟩, hX⟩
    refine ⟨k.val - i.val - 1, by omega, ?_⟩
    have h1 : k.val - i.val - 1 + 1 = k.val - i.val := by omega
    have h2 : d - (k.val - i.val - 1) = j.val - k.val := by omega
    have h3 : i.val + (k.val - i.val) = k.val := by omega
    simp only [hik, hkj, ↓reduceIte] at hX
    rw [h1, h2, h3]
    exact hX

/-- Exact fixed-point characterization `M^+ = M ∪ (M^+ ⊗_G M^+)` for strictly upper-triangular `M`. -/
theorem nonAssocClosure_eq_fixedPoint {n : Nat} (G : CNFGrammar Alpha V) {M : NTMat n V}
    (hM : M.IsStrictlyUpper) :
    nonAssocClosure G M =
      NTMat.union M (matMul G (nonAssocClosure G M) (nonAssocClosure G M)) := by
  ext i j X
  by_cases hij : i.val < j.val
  · rw [nonAssocClosure_apply_lt G M hij]
    simp only [NTMat.union, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
      Finset.mem_univ, true_and, mem_matMul, mem_grammarProd]
    constructor
    · rintro (h | ⟨k, _, Y, hY, Z, hZ, hbin⟩)
      · exact Or.inl h
      · exact Or.inr ⟨k, Y, hY, Z, hZ, hbin⟩
    · rintro (h | ⟨k, Y, hY, Z, hZ, hbin⟩)
      · exact Or.inl h
      · refine Or.inr ⟨k, ⟨?_, ?_⟩, Y, hY, Z, hZ, hbin⟩
        · by_contra hle
          rw [nonAssocClosure_strictUpper G M i k (by omega)] at hY
          exact Finset.notMem_empty _ hY
        · by_contra hle
          rw [nonAssocClosure_strictUpper G M k j (by omega)] at hZ
          exact Finset.notMem_empty _ hZ
  · have hle : j.val ≤ i.val := by omega
    rw [nonAssocClosure_strictUpper G M i j hle]
    simp only [NTMat.union, hM i j hle, Finset.empty_union,
      matMul_strictUpper G (nonAssocClosure_strictUpper G M) (nonAssocClosure_strictUpper G M) i j hle]

/-- `M` is entrywise contained in `nonAssocClosure G M` whenever `M` is strictly upper-triangular. -/
theorem subset_nonAssocClosure {n : Nat} (G : CNFGrammar Alpha V) {M : NTMat n V}
    (hM : M.IsStrictlyUpper) :
    NTMat.Subset M (nonAssocClosure G M) := by
  intro i j X hX
  rw [nonAssocClosure_eq_fixedPoint G hM]
  exact Finset.mem_union_left _ hX

/-- `nonAssocClosure G M` is closed under `matMul G`. -/
theorem nonAssocClosure_closed {n : Nat} (G : CNFGrammar Alpha V) {M : NTMat n V}
    (hM : M.IsStrictlyUpper) :
    IsClosed G (nonAssocClosure G M) := by
  intro i j X hX
  rw [nonAssocClosure_eq_fixedPoint G hM]
  exact Finset.mem_union_right _ hX

/-- `nonAssocClosure G M` is the **least** `matMul G`-closed matrix containing `M`. -/
theorem nonAssocClosure_least {n : Nat} (G : CNFGrammar Alpha V) (M X : NTMat n V)
    (hMX : NTMat.Subset M X) (hX : IsClosed G X) :
    NTMat.Subset (nonAssocClosure G M) X := by
  intro i j
  suffices h : ∀ d : Nat, ∀ i j : Fin n, j.val - i.val = d → nonAssocClosure G M i j ⊆ X i j from
    h (j.val - i.val) i j rfl
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
      intro i j hd A hA
      by_cases hij : i.val < j.val
      · rw [nonAssocClosure_apply_lt G M hij, Finset.mem_union] at hA
        rcases hA with hM | hB
        · exact hMX i j hM
        · rw [Finset.mem_biUnion] at hB
          obtain ⟨k, hk, hprod⟩ := hB
          rw [Finset.mem_filter] at hk
          obtain ⟨_, hik, hkj⟩ := hk
          rw [mem_grammarProd] at hprod
          obtain ⟨B, hB, C, hC, hbin⟩ := hprod
          have hBk : B ∈ X i k := ih (k.val - i.val) (by omega) i k rfl hB
          have hCk : C ∈ X k j := ih (j.val - k.val) (by omega) k j rfl hC
          apply hX i j
          rw [mem_matMul]
          exact ⟨k, B, hBk, C, hCk, hbin⟩
      · have hle : j.val ≤ i.val := by omega
        rw [nonAssocClosure_strictUpper G M i j hle] at hA
        exact absurd hA (Finset.notMem_empty _)

/-- Any strictly upper-triangular matrix satisfying `X = M ∪ (X ⊗_G X)` equals `nonAssocClosure G M`. -/
theorem strictUpper_fixedPoint_unique {n : Nat} (G : CNFGrammar Alpha V) {M X : NTMat n V}
    (hM : M.IsStrictlyUpper) (hX_up : X.IsStrictlyUpper)
    (hFix : X = NTMat.union M (matMul G X X)) :
    X = nonAssocClosure G M := by
  have hSub : NTMat.Subset (nonAssocClosure G M) X := by
    apply nonAssocClosure_least G M X
    · intro i j A hA
      rw [hFix]
      exact Finset.mem_union_left _ hA
    · intro i j A hA
      rw [hFix]
      exact Finset.mem_union_right _ hA
  ext i j A
  constructor
  · suffices h : ∀ d : Nat, ∀ i j : Fin n, j.val - i.val = d →
        ∀ A, A ∈ X i j → A ∈ nonAssocClosure G M i j from
      h (j.val - i.val) i j rfl A
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
        intro i j hd A hA
        by_cases hij : i.val < j.val
        · rw [hFix, NTMat.union, Finset.mem_union] at hA
          rcases hA with hA | hA
          · exact subset_nonAssocClosure G hM i j hA
          · rw [mem_matMul] at hA
            obtain ⟨k, B, hB, C, hC, hbin⟩ := hA
            have hik : i.val < k.val := by
              by_contra hle
              rw [hX_up i k (by omega)] at hB
              exact Finset.notMem_empty _ hB
            have hkj : k.val < j.val := by
              by_contra hle
              rw [hX_up k j (by omega)] at hC
              exact Finset.notMem_empty _ hC
            have hBc := ih (k.val - i.val) (by omega) i k rfl B hB
            have hCc := ih (j.val - k.val) (by omega) k j rfl C hC
            apply nonAssocClosure_closed G hM i j
            rw [mem_matMul]
            exact ⟨k, B, hBc, C, hCc, hbin⟩
        · rw [hX_up i j (by omega)] at hA
          exact absurd hA (Finset.notMem_empty _)
  · exact fun h => hSub i j h

/-- Monotonicity of `nonAssocClosure` in the base matrix `M`. -/
theorem nonAssocClosure_mono {n : Nat} (G : CNFGrammar Alpha V) {M₁ M₂ : NTMat n V}
    (hM₂ : M₂.IsStrictlyUpper) (hSub : NTMat.Subset M₁ M₂) :
    NTMat.Subset (nonAssocClosure G M₁) (nonAssocClosure G M₂) :=
  nonAssocClosure_least G M₁ (nonAssocClosure G M₂)
    (fun i j => (hSub i j).trans (subset_nonAssocClosure G hM₂ i j))
    (nonAssocClosure_closed G hM₂)

/-- Idempotence of `nonAssocClosure`: `(M^+)^+ = M^+`. -/
theorem nonAssocClosure_idempotent {n : Nat} (G : CNFGrammar Alpha V) {M : NTMat n V}
    (hM : M.IsStrictlyUpper) :
    nonAssocClosure G (nonAssocClosure G M) = nonAssocClosure G M := by
  ext i j A
  constructor
  · exact fun h => nonAssocClosure_least G (nonAssocClosure G M) (nonAssocClosure G M)
      (fun _ _ _ hA => hA) (nonAssocClosure_closed G hM) i j h
  · exact fun h => subset_nonAssocClosure G (nonAssocClosure_strictUpper G M) i j h

/-- Contiguous slice `w[i..j)` of a list `w`. -/
def wordSlice (w : List Alpha) (i j : Nat) : List Alpha :=
  (w.drop i).take (j - i)

/-- Length of `wordSlice w i j` when `i ≤ j ≤ w.length`. -/
theorem wordSlice_length {w : List Alpha} {i j : Nat} (hij : i ≤ j) (hj : j ≤ w.length) :
    (wordSlice w i j).length = j - i := by
  simp only [wordSlice, List.length_take, List.length_drop]
  omega

/-- Concatenation law `wordSlice w i k ++ wordSlice w k j = wordSlice w i j` for `i ≤ k ≤ j`. -/
theorem wordSlice_append {w : List Alpha} {i k j : Nat} (hik : i ≤ k) (hkj : k ≤ j) :
    wordSlice w i k ++ wordSlice w k j = wordSlice w i j := by
  have hsub : j - i = (k - i) + (j - k) := by omega
  have htake : (w.drop i).take (j - i) =
      (w.drop i).take (k - i) ++ ((w.drop i).drop (k - i)).take (j - k) := by
    rw [hsub, List.take_add]
  have hdrop : (w.drop i).drop (k - i) = w.drop k := by
    rw [List.drop_drop]
    congr 1
    omega
  rw [wordSlice, wordSlice, wordSlice, htake, hdrop]

/-- Single-element slice `wordSlice w i (i + 1) = [w[i]]` when `i < w.length`. -/
theorem wordSlice_succ {w : List Alpha} {i : Nat} (hi : i < w.length) :
    wordSlice w i (i + 1) = [w[i]] := by
  simp only [wordSlice, Nat.add_sub_cancel_left]
  rw [← List.getElem_cons_drop hi, List.take_succ_cons, List.take_zero]

/-- Initial strictly upper-triangular `(n + 1) × (n + 1)` matrix `M_0(i, i + 1) = {A | A → w_i}`. -/
def initWordMat (G : CNFGrammar Alpha V) (w : List Alpha) : NTMat (w.length + 1) V :=
  fun i j =>
    if h : j.val = i.val + 1 then
      Finset.univ.filter fun A => G.terminal A (w[i.val]'(by omega)) = true
    else ∅

/-- `initWordMat G w` is strictly upper-triangular. -/
theorem initWordMat_strictUpper (G : CNFGrammar Alpha V) (w : List Alpha) :
    (initWordMat G w).IsStrictlyUpper := by
  intro i j hij
  have hne : j.val ≠ i.val + 1 := by omega
  simp [initWordMat, hne]

/-- Membership characterization for `initWordMat G w`. -/
theorem mem_initWordMat_iff (G : CNFGrammar Alpha V) (w : List Alpha)
    (i j : Fin (w.length + 1)) (A : V) :
    A ∈ initWordMat G w i j ↔
      ∃ h : j.val = i.val + 1, G.terminal A (w[i.val]'(by omega)) = true := by
  by_cases h : j.val = i.val + 1
  · simp [initWordMat, h]
  · simp [initWordMat, h]

/-- Single bottom-up CYK diagonal sweep filling spans of exact length `d`. -/
def cykFillSpan (G : CNFGrammar Alpha V) (w : List Alpha) (d : Nat)
    (T : NTMat (w.length + 1) V) : NTMat (w.length + 1) V :=
  fun i j =>
    if j.val - i.val = d ∧ i.val < j.val then
      T i j ∪ (Finset.univ.filter fun k : Fin (w.length + 1) =>
        i.val < k.val ∧ k.val < j.val).biUnion fun k => grammarProd G (T i k) (T k j)
    else T i j

/-- Bottom-up CYK table after filling all spans up to length `d`. -/
def cykBuild (G : CNFGrammar Alpha V) (w : List Alpha) : Nat → NTMat (w.length + 1) V
  | 0 => initWordMat G w
  | d + 1 => cykFillSpan G w (d + 1) (cykBuild G w d)

/-- Full bottom-up CYK dynamic programming table for word `w`. -/
def cykTable (G : CNFGrammar Alpha V) (w : List Alpha) : NTMat (w.length + 1) V :=
  cykBuild G w w.length

private theorem cykBuild_invariant (G : CNFGrammar Alpha V) (w : List Alpha) (d : Nat) :
    ∀ i j : Fin (w.length + 1),
      (j.val - i.val ≤ d → cykBuild G w d i j = nonAssocClosure G (initWordMat G w) i j) ∧
      (d < j.val - i.val → cykBuild G w d i j = initWordMat G w i j) := by
  induction d with
  | zero =>
      intro i j
      constructor
      · intro hle
        have hjle : j.val ≤ i.val := by omega
        rw [cykBuild, initWordMat_strictUpper G w i j hjle,
          nonAssocClosure_strictUpper G (initWordMat G w) i j hjle]
      · intro _
        rfl
  | succ d ih =>
      intro i j
      constructor
      · intro hle
        by_cases heq : j.val - i.val = d + 1
        · have hij : i.val < j.val := by omega
          simp only [cykBuild, cykFillSpan, heq, hij, and_self, ↓reduceIte]
          rw [(ih i j).2 (by omega)]
          rw [nonAssocClosure_apply_lt G (initWordMat G w) hij]
          congr 1
          refine Finset.biUnion_congr rfl fun k hk => ?_
          rw [Finset.mem_filter] at hk
          obtain ⟨_, hik, hkj⟩ := hk
          rw [(ih i k).1 (by omega), (ih k j).1 (by omega)]
        · have hlt : j.val - i.val ≤ d := by omega
          simp only [cykBuild, cykFillSpan, heq, false_and, ↓reduceIte]
          exact (ih i j).1 hlt
      · intro hgt
        have hne : j.val - i.val ≠ d + 1 := by omega
        simp only [cykBuild, cykFillSpan, hne, false_and, ↓reduceIte]
        exact (ih i j).2 (by omega)

/-- Exact CYK / non-associative transitive-closure identity:
bottom-up CYK dynamic programming equals `nonAssocClosure G (initWordMat G w)`. -/
theorem cykTable_eq_nonAssocClosure (G : CNFGrammar Alpha V) (w : List Alpha) :
    cykTable G w = nonAssocClosure G (initWordMat G w) := by
  ext i j A
  have hle : j.val - i.val ≤ w.length := by omega
  rw [cykTable, (cykBuild_invariant G w w.length i j).1 hle]

/-- Forward soundness: any nonterminal in `nonAssocClosure G (initWordMat G w) i j` derives
`wordSlice w i.val j.val`. -/
theorem derives_of_mem_nonAssocClosure (G : CNFGrammar Alpha V) (w : List Alpha) :
    ∀ (d : Nat) (i j : Fin (w.length + 1)), j.val - i.val = d → ∀ A : V,
      A ∈ nonAssocClosure G (initWordMat G w) i j →
      i.val < j.val ∧ Derives G A (wordSlice w i.val j.val) := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
      intro i j hd A hA
      by_cases hij : i.val < j.val
      · refine ⟨hij, ?_⟩
        rw [nonAssocClosure_apply_lt G (initWordMat G w) hij, Finset.mem_union] at hA
        rcases hA with hInit | hSplit
        · obtain ⟨hstep, hterm⟩ := (mem_initWordMat_iff G w i j A).mp hInit
          have hslice : wordSlice w i.val j.val = [w[i.val]'(by omega)] := by
            rw [hstep]
            exact wordSlice_succ (by omega)
          rw [hslice]
          exact Derives.term hterm
        · rw [Finset.mem_biUnion] at hSplit
          obtain ⟨k, hk, hprod⟩ := hSplit
          rw [Finset.mem_filter] at hk
          obtain ⟨_, hik, hkj⟩ := hk
          rw [mem_grammarProd] at hprod
          obtain ⟨B, hB, C, hC, hbin⟩ := hprod
          have hdB := (ih (k.val - i.val) (by omega) i k rfl B hB).2
          have hdC := (ih (j.val - k.val) (by omega) k j rfl C hC).2
          rw [← wordSlice_append (Nat.le_of_lt hik) (Nat.le_of_lt hkj)]
          exact Derives.bin hbin hdB hdC
      · rw [nonAssocClosure_strictUpper G (initWordMat G w) i j (by omega)] at hA
        exact absurd hA (Finset.notMem_empty _)

/-- Backward completeness: any derivation `Derives G A (wordSlice w i.val j.val)` appears in
`nonAssocClosure G (initWordMat G w) i j`. -/
theorem mem_nonAssocClosure_of_derives (G : CNFGrammar Alpha V) (w : List Alpha)
    {A : V} {u : List Alpha} (hder : Derives G A u) :
    ∀ i j : Fin (w.length + 1), i.val ≤ j.val → wordSlice w i.val j.val = u →
      A ∈ nonAssocClosure G (initWordMat G w) i j := by
  induction hder with
  | @term A a hterm =>
      intro i j hij hslice
      have hlen : (wordSlice w i.val j.val).length = 1 := by rw [hslice]; rfl
      rw [wordSlice_length hij (by omega)] at hlen
      have hj : j.val = i.val + 1 := by omega
      have hws : wordSlice w i.val j.val = [w[i.val]'(by omega)] := by
        rw [hj]
        exact wordSlice_succ (by omega)
      rw [hws, List.singleton_inj] at hslice
      apply subset_nonAssocClosure G (initWordMat_strictUpper G w) i j
      rw [mem_initWordMat_iff]
      exact ⟨hj, hslice ▸ hterm⟩
  | @bin A B C u v hbin hu hv ihu ihv =>
      intro i j hij hslice
      have hu_pos : 0 < u.length := hu.length_pos
      have hv_pos : 0 < v.length := hv.length_pos
      have hj_le : j.val ≤ w.length := Nat.le_of_lt_succ j.isLt
      have hlen : j.val - i.val = u.length + v.length := by
        rw [← wordSlice_length hij hj_le, hslice, List.length_append]
      have hk_lt : i.val + u.length < w.length + 1 := by omega
      let k : Fin (w.length + 1) := ⟨i.val + u.length, hk_lt⟩
      have hik : i.val ≤ k.val := Nat.le_add_right _ _
      have hkj : k.val ≤ j.val := by simp [k]; omega
      have hjoin : wordSlice w i.val k.val ++ wordSlice w k.val j.val = u ++ v := by
        rw [wordSlice_append hik hkj, hslice]
      have hlen_l : (wordSlice w i.val k.val).length = u.length := by
        rw [wordSlice_length hik (by omega)]
        simp [k]
      have hleft : wordSlice w i.val k.val = u := by
        have h := congrArg (List.take u.length) hjoin
        simpa [hlen_l, List.take_left] using h
      have hright : wordSlice w k.val j.val = v := by
        have h := congrArg (List.drop u.length) hjoin
        simpa [hlen_l, List.drop_left] using h
      have hBk := ihu i k hik hleft
      have hCk := ihv k j hkj hright
      apply nonAssocClosure_closed G (initWordMat_strictUpper G w) i j
      rw [mem_matMul]
      exact ⟨k, B, hBk, C, hCk, hbin⟩

/-- Unconditional equivalence between `nonAssocClosure G (initWordMat G w)` and `Derives` on
every span `w[i..j)`. -/
theorem mem_nonAssocClosure_initWordMat_iff (G : CNFGrammar Alpha V) (w : List Alpha)
    (i j : Fin (w.length + 1)) (A : V) :
    A ∈ nonAssocClosure G (initWordMat G w) i j ↔
      i.val < j.val ∧ Derives G A (wordSlice w i.val j.val) := by
  constructor
  · exact fun h => derives_of_mem_nonAssocClosure G w (j.val - i.val) i j rfl A h
  · rintro ⟨hij, hder⟩
    exact mem_nonAssocClosure_of_derives G w hder i j (Nat.le_of_lt hij) rfl

/-- Acceptance of a word `w` by `G` is equivalent to `0 < w.length` and
`G.start ∈ nonAssocClosure G (initWordMat G w) 0 |w|`. -/
theorem accepts_iff_mem_nonAssocClosure (G : CNFGrammar Alpha V) (w : List Alpha) :
    Accepts G w ↔
      0 < w.length ∧
      G.start ∈ nonAssocClosure G (initWordMat G w) ⟨0, Nat.zero_lt_succ _⟩ ⟨w.length, Nat.lt_succ_self _⟩ := by
  rw [Accepts, mem_nonAssocClosure_initWordMat_iff]
  have hslice : wordSlice w 0 w.length = w := by simp [wordSlice]
  rw [hslice]
  constructor
  · intro h
    exact ⟨h.length_pos, h.length_pos, h⟩
  · rintro ⟨_, _, h⟩
    exact h

/-! ## Section 4: Exact Compilation of `matMul` to Boolean Matrix Multiplication -/

/-- `n × n` Boolean matrix. -/
abbrev BoolMat (n : Nat) := Fin n → Fin n → Bool

/-- Standard `n × n` Boolean matrix multiplication `(A ·_{BMM} B)_{i, j} = ⋁_k (A_{i, k} ∧ B_{k, j})`. -/
def bmmMul {n : Nat} (A B : BoolMat n) : BoolMat n :=
  fun i j => (List.finRange n).any fun k => A i k && B k j

/-- Semantic characterization of `bmmMul`. -/
theorem bmmMul_eq_true_iff {n : Nat} (A B : BoolMat n) (i j : Fin n) :
    bmmMul A B i j = true ↔ ∃ k : Fin n, A i k = true ∧ B k j = true := by
  simp [bmmMul, List.any_eq_true]

/-- Indicator Boolean matrix `I_X` extracting positions where nonterminal `X` is present. -/
def indicatorMat {n : Nat} (M : NTMat n V) (X : V) : BoolMat n :=
  fun i j => decide (X ∈ M i j)

/-- Exact compilation of `matMul G A B` using a Boolean matrix multiplication subroutine
`mul : BoolMat n → BoolMat n → BoolMat n` queried only on pairs `(B, C) ∈ G.rhsPairs`. -/
def matMulWithBMMOracle {n : Nat} (G : CNFGrammar Alpha V)
    (mul : BoolMat n → BoolMat n → BoolMat n) (A B : NTMat n V) : NTMat n V :=
  fun i j =>
    (G.rhsPairs.filter fun p => mul (indicatorMat A p.1) (indicatorMat B p.2) i j = true).biUnion
      fun p => Finset.univ.filter fun X => G.binary X p.1 p.2 = true

/-- Canonical compilation of `matMul G A B` using standard `bmmMul`. -/
def bmmCompiledMatMul {n : Nat} (G : CNFGrammar Alpha V) (A B : NTMat n V) : NTMat n V :=
  matMulWithBMMOracle G bmmMul A B

/-- Any `mul` computing `bmmMul` makes `matMulWithBMMOracle G mul A B` equal `matMul G A B`. -/
theorem matMulWithBMMOracle_eq_matMul {n : Nat} (G : CNFGrammar Alpha V)
    (mul : BoolMat n → BoolMat n → BoolMat n)
    (hmul : ∀ X Y : BoolMat n, mul X Y = bmmMul X Y)
    (A B : NTMat n V) :
    matMulWithBMMOracle G mul A B = matMul G A B := by
  ext i j X
  simp only [matMulWithBMMOracle, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
    true_and, CNFGrammar.mem_rhsPairs, hmul, bmmMul_eq_true_iff, indicatorMat, decide_eq_true_eq,
    mem_matMul, Prod.exists]
  constructor
  · rintro ⟨Y, Z, ⟨⟨_, hbin0⟩, k, hY, hZ⟩, hbin⟩
    exact ⟨k, Y, hY, Z, hZ, hbin⟩
  · rintro ⟨k, Y, hY, Z, hZ, hbin⟩
    exact ⟨Y, Z, ⟨⟨X, hbin⟩, k, hY, hZ⟩, hbin⟩

/-- Exact semantic preservation for `bmmCompiledMatMul`. -/
theorem bmmCompiledMatMul_eq_matMul {n : Nat} (G : CNFGrammar Alpha V) (A B : NTMat n V) :
    bmmCompiledMatMul G A B = matMul G A B :=
  matMulWithBMMOracle_eq_matMul G bmmMul (fun _ _ => rfl) A B

/-- Number of `n × n` `BMM` calls performed per `bmmCompiledMatMul` (`|G.rhsPairs|`). -/
def bmmQueriesPerMatMul (G : CNFGrammar Alpha V) : Nat :=
  G.rhsPairs.card

/-- Each `matMul` compiles to at most `|V|²` Boolean matrix multiplications. -/
theorem bmmQueriesPerMatMul_le_sq (G : CNFGrammar Alpha V) :
    bmmQueriesPerMatMul G ≤ Fintype.card V ^ 2 :=
  G.rhsPairs_card_le_sq

/-- Each `matMul` compiles to at most `|G|` (`G.binaryRules.card ≤ G.ruleCount`) Boolean matrix
multiplications. -/
theorem bmmQueriesPerMatMul_le_ruleCount [Fintype Alpha] [DecidableEq Alpha] (G : CNFGrammar Alpha V) :
    bmmQueriesPerMatMul G ≤ G.ruleCount :=
  G.rhsPairs_card_le_ruleCount

end MatAlgebra

end PNP.Val75CNFNonAssocClosureCore

