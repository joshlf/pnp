/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Linarith
import PNP.Bryant86OBDDCore
import PNP.Bryant86CanonicityAndApplyCore
import PNP.Colnet24TopDownDecisionDNNFCore

/-!
# Itsykson–Ovcharov (SAT 2024) Symbolic SAT Model, `1-NBP`, and Unordered `BPHP` Core

This module establishes the foundational definitions and Section 2 preliminaries for the
formalization of Sections 2–4 of Dmitry Itsykson and Sergei Ovcharov, *"On Limits of Symbolic
Approach to SAT Solving"*, *27th International Conference on Theory and Applications of
Satisfiability Testing (SAT 2024)*, LIPIcs Vol. 305, Art. 19, pp. 19:1–19:22,
`doi:10.4230/LIPIcs.SAT.2024.19`.

## Main Components

1. **Existential Quantifiers & `∃`-CNF Formulas (Section 2.4):**
   - `existVar`, `existSet`, `ExistsCNF`, and `lemma5_existsCNF_sat_extend` (`Lemma 5`).
2. **Nondeterministic Read-Once Branching Programs (`1-NBP`, Section 2.1):**
   - `NBPNode`, `NBP`, `NBPStep`, `NBPPath`, `ValidNBP`, `IsReadOnce`, `ValidOneNBP`, and
     exact accepting-trace semantics (`AcceptsFrom`, `evalNBP`).
   - `obddToNBP` (exact-size `OBDD → 1-NBP` embedding), `restrictNBP` (`B|_ρ`), `projectNBP`,
     and `lemma2_oneNBP_project` (`Lemma 2`).
3. **Symbolic SAT Execution Tracks & `Lemma 4` (Section 2.3):**
   - `OneNBPExec`, `OneNBPTrack`, `OBDDExec`, `OBDDTrack`, track invariants, and
     `lemma4_obddTrack_to_oneNBPTrack` (`Lemma 4`).
4. **Fooling-Set & Cofactor OBDD Lower-Bound Bridge (Section 2.6, `Lemmas 8–9`):**
   - Anchors on `PNP.Bryant86CanonicityAndApplyCore.obdd_size_ge_fooling_set`.
5. **Unordered Binary Pigeonhole Principle `BPHP_n^{n+1}` (Section 4):**
   - Unordered-pair `bphpCNF l` (`i < j`), `nodup_bphpCNF`, `bphpCNF_unsat`, and
     `bphpCNF_strict_subset_sat`.
-/

set_option autoImplicit false

namespace PNP.ItsyksonO24SymbolicSATModelCore

open PNP.Bryant86OBDDCore
open PNP.Bryant86CanonicityAndApplyCore
open PNP.DM02KnowledgeCompilationMapCore
open PNP.Colnet24TopDownDecisionDNNFCore

/-! ## Section 1: Existential Projection and `∃`-CNF Formulas (Section 2.4) -/

/-- Existential projection of a Boolean function `f` over a single variable `v`. -/
def existVar {n : Nat} (v : Fin n) (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) : Bool :=
  f (Function.update x v false) || f (Function.update x v true)

/-- Exact characterization of `existVar v f x = true`. -/
theorem existVar_eq_true_iff {n : Nat} (v : Fin n) (f : (Fin n → Bool) → Bool)
    (x : Fin n → Bool) :
    existVar v f x = true ↔ ∃ b : Bool, f (Function.update x v b) = true := by
  unfold existVar; rw [Bool.or_eq_true]
  constructor
  · rintro (h | h)
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  · rintro ⟨b, hb⟩; cases b <;> [exact Or.inl hb; exact Or.inr hb]

/-- Existential projection of a Boolean function `f` over a finite set of variables `Z`. -/
noncomputable def existSet {n : Nat} (Z : Finset (Fin n)) (f : (Fin n → Bool) → Bool)
    (x : Fin n → Bool) : Bool := by
  classical
  exact decide (∃ y : Fin n → Bool, (∀ v : Fin n, v ∉ Z → y v = x v) ∧ f y = true)

/-- Exact semantic characterization of `existSet Z f x = true`. -/
theorem existSet_eq_true_iff {n : Nat} (Z : Finset (Fin n)) (f : (Fin n → Bool) → Bool)
    (x : Fin n → Bool) :
    existSet Z f x = true ↔
      ∃ y : Fin n → Bool, (∀ v : Fin n, v ∉ Z → y v = x v) ∧ f y = true := by
  classical
  unfold existSet; simp

/-- Projecting over the empty set of variables leaves `f` unchanged. -/
@[simp] theorem existSet_empty {n : Nat} (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) :
    existSet ∅ f x = f x := by
  apply Bool.eq_iff_iff.mpr; rw [existSet_eq_true_iff]
  constructor
  · rintro ⟨y, h, hy⟩; have : y = x := funext fun v => h v (Finset.notMem_empty v); rwa [← this]
  · intro hx; exact ⟨x, fun _ _ => rfl, hx⟩

/-- Projecting over `insert v Z` equals `existVar v` applied to `existSet Z f`. -/
theorem existSet_insert {n : Nat} (v : Fin n) (Z : Finset (Fin n))
    (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) :
    existSet (insert v Z) f x = existVar v (existSet Z f) x := by
  apply Bool.eq_iff_iff.mpr; rw [existSet_eq_true_iff, existVar_eq_true_iff]
  constructor
  · rintro ⟨y, hagree, hy⟩
    refine ⟨y v, (existSet_eq_true_iff Z f _).mpr ⟨y, fun w hw => ?_, hy⟩⟩
    by_cases hwv : w = v
    · subst hwv; simp
    · rw [Function.update_of_ne hwv]; exact hagree w (by simp [hwv, hw])
  · rintro ⟨b, hb⟩; rw [existSet_eq_true_iff] at hb; rcases hb with ⟨y, hagree, hy⟩
    refine ⟨y, fun w hw => ?_, hy⟩
    have hwv : w ≠ v := fun h => hw (h ▸ Finset.mem_insert_self v Z)
    have hwZ : w ∉ Z := fun h => hw (Finset.mem_insert_of_mem h)
    simpa [Function.update_of_ne hwv] using hagree w hwZ

/-- Existential projection over `Z₁ ∪ Z₂` decomposes sequentially. -/
theorem existSet_union {n : Nat} (Z₁ Z₂ : Finset (Fin n))
    (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) :
    existSet (Z₁ ∪ Z₂) f x = existSet Z₁ (existSet Z₂ f) x := by
  apply Bool.eq_iff_iff.mpr; rw [existSet_eq_true_iff, existSet_eq_true_iff]
  constructor
  · rintro ⟨y, hagree, hy⟩
    refine ⟨fun w => if w ∈ Z₁ then y w else x w, fun w hw => by simp [hw], ?_⟩
    refine (existSet_eq_true_iff Z₂ f _).mpr ⟨y, fun w hw => ?_, hy⟩
    by_cases h1 : w ∈ Z₁
    · simp [h1]
    · simp [h1]; exact hagree w (by simp [Finset.mem_union, h1, hw])
  · rintro ⟨u, hu, h2⟩; rw [existSet_eq_true_iff] at h2; rcases h2 with ⟨y, hy, hfy⟩
    refine ⟨y, fun w hw => ?_, hfy⟩
    rw [Finset.mem_union, not_or] at hw; exact (hy w hw.2).trans (hu w hw.1)

/-- Existential projection over `Z` is idempotent. -/
theorem existSet_idem {n : Nat} (Z : Finset (Fin n)) (f : (Fin n → Bool) → Bool)
    (x : Fin n → Bool) : existSet Z (existSet Z f) x = existSet Z f x := by
  rw [← existSet_union, Finset.union_idempotent]

/-- Existential projection is monotone: `f x = true → existSet Z f x = true`. -/
theorem existSet_of_true {n : Nat} (Z : Finset (Fin n)) (f : (Fin n → Bool) → Bool)
    (x : Fin n → Bool) (hx : f x = true) : existSet Z f x = true :=
  (existSet_eq_true_iff Z f x).mpr ⟨x, fun _ _ => rfl, hx⟩

/-- `existVar v` is monotone: `f x = true → existVar v f x = true`. -/
theorem existVar_of_true {n : Nat} (v : Fin n) (f : (Fin n → Bool) → Bool)
    (x : Fin n → Bool) (hx : f x = true) : existVar v f x = true :=
  (existVar_eq_true_iff v f x).mpr ⟨x v, by simpa using hx⟩

/-- If `f` does not depend on `v`, then `existVar v f = f`. -/
theorem existVar_of_indep {n : Nat} (v : Fin n) (f : (Fin n → Bool) → Bool)
    (hind : ∀ x b, f (Function.update x v b) = f x) (x : Fin n → Bool) :
    existVar v f x = f x := by
  unfold existVar; rw [hind x false, hind x true, Bool.or_self]

/-- A conjunction factor independent of `Z` pulls outside `existSet Z`. -/
theorem existSet_and_left {n : Nat} (Z : Finset (Fin n)) (g f : (Fin n → Bool) → Bool)
    (hind : ∀ x y, (∀ v, v ∉ Z → y v = x v) → g y = g x) (x : Fin n → Bool) :
    existSet Z (fun y => g y && f y) x = (g x && existSet Z f x) := by
  apply Bool.eq_iff_iff.mpr
  rw [existSet_eq_true_iff, Bool.and_eq_true, existSet_eq_true_iff]
  constructor
  · rintro ⟨y, hagree, hgf⟩; rw [Bool.and_eq_true] at hgf
    exact ⟨(hind x y hagree) ▸ hgf.1, ⟨y, hagree, hgf.2⟩⟩
  · rintro ⟨hgx, y, hagree, hfy⟩
    exact ⟨y, hagree, by rw [Bool.and_eq_true]; exact ⟨(hind x y hagree).trans hgx, hfy⟩⟩

/-- `existSet Z` depends only on coordinates outside `Z`. -/
theorem existSet_eq_of_agree_outside {n : Nat} (Z : Finset (Fin n)) (f : (Fin n → Bool) → Bool)
    (x₁ x₂ : Fin n → Bool) (h : ∀ v, v ∉ Z → x₁ v = x₂ v) :
    existSet Z f x₁ = existSet Z f x₂ := by
  apply Bool.eq_iff_iff.mpr; rw [existSet_eq_true_iff, existSet_eq_true_iff]
  constructor <;> rintro ⟨y, hy, hfy⟩
  · exact ⟨y, fun v hv => (hy v hv).trans (h v hv), hfy⟩
  · exact ⟨y, fun v hv => (hy v hv).trans (h v hv).symm, hfy⟩

/-- Existential projection respects pointwise semantic equivalence. -/
theorem existSet_congr {n : Nat} (Z : Finset (Fin n)) {f g : (Fin n → Bool) → Bool}
    (h : ∀ x, f x = g x) (x : Fin n → Bool) : existSet Z f x = existSet Z g x := by
  apply Bool.eq_iff_iff.mpr; rw [existSet_eq_true_iff, existSet_eq_true_iff]
  constructor <;> rintro ⟨y, hy, hf⟩
  · exact ⟨y, hy, h y ▸ hf⟩
  · exact ⟨y, hy, (h y).symm ▸ hf⟩

/-- An `∃`-CNF formula `∃Z φ` with quantified variable set `Z` and CNF matrix `φ` (Section 2.4). -/
structure ExistsCNF (n : Nat) where
  -- Existentially quantified variable set.
  quantified : Finset (Fin n)
  -- Underlying CNF matrix.
  matrix : CNF n

/-- Boolean evaluation semantics of an `∃`-CNF formula. -/
noncomputable def evalExistsCNF {n : Nat} (φ : ExistsCNF n) (x : Fin n → Bool) : Bool :=
  existSet φ.quantified (evalCNF φ.matrix) x

/-- A partial assignment `ρ` satisfies an `∃`-CNF formula `φ` iff every completion satisfies `φ`. -/
def PartialSatExistsCNF {n : Nat} (ρ : PartialAssign n) (φ : ExistsCNF n) : Prop :=
  ∀ x : Fin n → Bool, evalExistsCNF φ (ρ.apply x) = true

/-- **Lemma 5 (Itsykson–Ovcharov 2024, Section 2.4):** If a partial assignment `ρ` satisfies an
`∃`-CNF formula `φ`, then `ρ` also satisfies `∃v φ` for every variable `v`. -/
theorem lemma5_existsCNF_sat_extend {n : Nat} (ρ : PartialAssign n) (φ : ExistsCNF n)
    (v : Fin n) (hsat : PartialSatExistsCNF ρ φ) :
    PartialSatExistsCNF ρ ⟨insert v φ.quantified, φ.matrix⟩ := by
  intro x; unfold evalExistsCNF; rw [existSet_insert]
  exact existVar_of_true v (evalExistsCNF φ) (ρ.apply x) (hsat x)

/-- Generalized `Lemma 5`: if `ρ` satisfies a CNF matrix `C`, then `ρ` satisfies `∃Z C`. -/
theorem lemma5_existsCNF_of_matrix_sat {n : Nat} (ρ : PartialAssign n) (C : CNF n)
    (Z : Finset (Fin n)) (hsat : ∀ x : Fin n → Bool, evalCNF C (ρ.apply x) = true) :
    PartialSatExistsCNF ρ ⟨Z, C⟩ :=
  fun x => existSet_of_true Z (evalCNF C) (ρ.apply x) (hsat x)

/-! ## Section 2: Concrete Nondeterministic Read-Once Branching Programs (`1-NBP`, Section 2.1) -/

/-- A single vertex in a nondeterministic branching program over `n` Boolean variables. -/
inductive NBPNode (n : Nat) where
  | sink (b : Bool)
  | common (var : Fin n) (lo hi : Nat)
  | guess (left right : Nat)
  deriving DecidableEq, Repr

/-- A concrete nondeterministic branching program over `n` variables. -/
structure NBP (n : Nat) where
  -- Table of terminal, common, and guessing vertices.
  nodes : List (NBPNode n)
  -- Index of the unique source vertex in `nodes`.
  root : Nat
  deriving DecidableEq, Repr

/-- Vertex count (size) of a concrete `NBP n`. -/
def NBP.size {n : Nat} (D : NBP n) : Nat := D.nodes.length

/-- Canonical 1-node constant `NBP n` evaluating to `b`. -/
def NBP.const (n : Nat) (b : Bool) : NBP n := ⟨[.sink b], 0⟩

/-- Size of `NBP.const n b` is `1`. -/
@[simp] theorem NBP.size_const (n : Nat) (b : Bool) : (NBP.const n b).size = 1 := rfl

/-- Labeled single step in an `NBP`: a `common` edge carries `some (var, branchBit)` and a `guess`
edge carries `none`. -/
def NBPStep {n : Nat} (D : NBP n) (u : Nat) (q : Option (Fin n × Bool)) (w : Nat) : Prop :=
  match D.nodes[u]? with
  | some (.common v lo hi) => (q = some (v, false) ∧ w = lo) ∨ (q = some (v, true) ∧ w = hi)
  | some (.guess l r) => q = none ∧ (w = l ∨ w = r)
  | _ => False

/-- Unlabeled directed edge relation in an `NBP n`. -/
def NBPEdge {n : Nat} (D : NBP n) (u w : Nat) : Prop := ∃ q, NBPStep D u q w

/-- Acyclicity and in-bounds validity of an `NBP n`. -/
structure ValidNBP {n : Nat} (D : NBP n) : Prop where
  -- Root index lies inside the vertex table.
  root_lt : D.root < D.nodes.length
  -- Every outgoing edge target lies inside the vertex table.
  edges_lt : ∀ u w, NBPEdge D u w → w < D.nodes.length
  -- Acyclicity witness: some rank function strictly decreases along every directed edge.
  acyclic : ∃ rank : Nat → Nat, ∀ u w, NBPEdge D u w → rank w < rank u

/-- Any valid `NBP` has positive size (`1 ≤ D.size`). -/
theorem ValidNBP.size_pos {n : Nat} {D : NBP n} (h : ValidNBP D) : 0 < D.size :=
  Nat.lt_of_le_of_lt (Nat.zero_le D.root) h.root_lt

/-- Helper prepending an optional query to a trace. -/
def consOpt {α : Type} : Option α → List α → List α
  | none, xs => xs
  | some a, xs => a :: xs

/-- Directed path in `D` from `u` to `w` accumulating the list of `(var, val)` queries. -/
inductive NBPPath {n : Nat} (D : NBP n) : Nat → List (Fin n × Bool) → Nat → Prop where
  | refl (u : Nat) : NBPPath D u [] u
  | step {u v w : Nat} {q : Option (Fin n × Bool)} {tr : List (Fin n × Bool)}
      (hs : NBPStep D u q v) (hrest : NBPPath D v tr w) :
      NBPPath D u (consOpt q tr) w

/-- Concatenation of two directed paths in an `NBP`. -/
theorem NBPPath.trans {n : Nat} {D : NBP n} {u v w : Nat} {tr₁ tr₂ : List (Fin n × Bool)}
    (h₁ : NBPPath D u tr₁ v) (h₂ : NBPPath D v tr₂ w) : NBPPath D u (tr₁ ++ tr₂) w := by
  induction h₁ with
  | refl _ => simpa using h₂
  | @step u' v' w' q tr hs _ ih =>
    cases q <;> [exact NBPPath.step hs (ih h₂); exact NBPPath.step hs (ih h₂)]

/-- An `NBP` is read-once (`1-NBP`) iff every directed path queries each variable at most once. -/
def IsReadOnce {n : Nat} (D : NBP n) : Prop :=
  ∀ u tr w, NBPPath D u tr w → (tr.map Prod.fst).Nodup

/-- A valid read-once nondeterministic branching program (`1-NBP`). -/
def ValidOneNBP {n : Nat} (D : NBP n) : Prop := ValidNBP D ∧ IsReadOnce D

/-- `NBP.const n b` has no outgoing steps. -/
theorem nbpStep_const_false (n : Nat) (b : Bool) (u : Nat) (q : Option (Fin n × Bool)) (w : Nat) :
    ¬ NBPStep (NBP.const n b) u q w := by
  unfold NBPStep NBP.const; cases u <;> simp

/-- `NBP.const n b` is a valid `1-NBP`. -/
theorem validOneNBP_const (n : Nat) (b : Bool) : ValidOneNBP (NBP.const n b) := by
  refine ⟨⟨Nat.zero_lt_one, fun u w ⟨q, h⟩ => False.elim (nbpStep_const_false n b u q w h),
    ⟨fun _ => 0, fun u w ⟨q, h⟩ => False.elim (nbpStep_const_false n b u q w h)⟩⟩, ?_⟩
  intro u tr w hp; cases hp with
  | refl => exact List.nodup_nil
  | step hs => exact False.elim (nbpStep_const_false n b u _ _ hs)

/-- Consistency of a query trace `tr` with a total assignment `x`. -/
def TraceConsistent {n : Nat} (tr : List (Fin n × Bool)) (x : Fin n → Bool) : Prop :=
  ∀ p ∈ tr, x p.1 = p.2

/-- An accepting path from `u` is a directed path to a `sink true` vertex. -/
def AcceptTrace {n : Nat} (D : NBP n) (u : Nat) (tr : List (Fin n × Bool)) : Prop :=
  ∃ w : Nat, D.nodes[w]? = some (.sink true) ∧ NBPPath D u tr w

/-- Nondeterministic acceptance predicate from vertex `u` on assignment `x`. -/
def AcceptsFrom {n : Nat} (D : NBP n) (u : Nat) (x : Fin n → Bool) : Prop :=
  ∃ tr, AcceptTrace D u tr ∧ TraceConsistent tr x

/-- Total Boolean function computed by an `NBP n` from its source `D.root`. -/
noncomputable def evalNBP {n : Nat} (D : NBP n) (x : Fin n → Bool) : Bool := by
  classical
  exact decide (AcceptsFrom D D.root x)

/-- Exact characterization of `evalNBP D x = true`. -/
theorem evalNBP_eq_true_iff {n : Nat} (D : NBP n) (x : Fin n → Bool) :
    evalNBP D x = true ↔ AcceptsFrom D D.root x := by
  classical
  unfold evalNBP; simp

/-- Acceptance at a `sink b` vertex equals `b = true`. -/
theorem acceptsFrom_sink {n : Nat} (D : NBP n) (u : Nat) (b : Bool) (x : Fin n → Bool)
    (hnd : D.nodes[u]? = some (.sink b)) : AcceptsFrom D u x ↔ b = true := by
  constructor
  · rintro ⟨tr, ⟨w, hw, hp⟩, _⟩
    cases hp with
    | refl => rw [hnd] at hw; cases hw; rfl
    | step hs => unfold NBPStep at hs; rw [hnd] at hs; exact False.elim hs
  · rintro rfl; exact ⟨[], ⟨u, hnd, NBPPath.refl u⟩, fun _ h => by cases h⟩

/-- Acceptance at a `common v lo hi` vertex follows the edge selected by `x v`. -/
theorem acceptsFrom_common {n : Nat} (D : NBP n) (u lo hi : Nat) (v : Fin n) (x : Fin n → Bool)
    (hnd : D.nodes[u]? = some (.common v lo hi)) :
    AcceptsFrom D u x ↔ AcceptsFrom D (if x v then hi else lo) x := by
  constructor
  · rintro ⟨tr, ⟨w, hw, hp⟩, hcon⟩
    cases hp with
    | refl => rw [hnd] at hw; cases hw
    | step hs hrest =>
      unfold NBPStep at hs; rw [hnd] at hs
      rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hxv : x v = false := hcon (v, false) (List.mem_cons_self ..)
        simp only [hxv, Bool.false_eq_true, ↓reduceIte]
        exact ⟨_, ⟨w, hw, hrest⟩, fun p hp => hcon p (List.mem_cons_of_mem _ hp)⟩
      · have hxv : x v = true := hcon (v, true) (List.mem_cons_self ..)
        simp only [hxv, ↓reduceIte]
        exact ⟨_, ⟨w, hw, hrest⟩, fun p hp => hcon p (List.mem_cons_of_mem _ hp)⟩
  · rintro ⟨tr, ⟨w, hw, hp⟩, hcon⟩
    cases hxv : x v
    · simp only [hxv, Bool.false_eq_true, ↓reduceIte] at hp
      have hs : NBPStep D u (some (v, false)) lo := by unfold NBPStep; rw [hnd]; exact Or.inl ⟨rfl, rfl⟩
      exact ⟨(v, false) :: tr, ⟨w, hw, NBPPath.step hs hp⟩,
        fun p hp' => (List.mem_cons.mp hp').elim (fun h => h ▸ hxv) (hcon p)⟩
    · simp only [hxv, ↓reduceIte] at hp
      have hs : NBPStep D u (some (v, true)) hi := by unfold NBPStep; rw [hnd]; exact Or.inr ⟨rfl, rfl⟩
      exact ⟨(v, true) :: tr, ⟨w, hw, NBPPath.step hs hp⟩,
        fun p hp' => (List.mem_cons.mp hp').elim (fun h => h ▸ hxv) (hcon p)⟩

/-- Acceptance at a `guess l r` vertex is the disjunction of acceptance at `l` and `r`. -/
theorem acceptsFrom_guess {n : Nat} (D : NBP n) (u l r : Nat) (x : Fin n → Bool)
    (hnd : D.nodes[u]? = some (.guess l r)) :
    AcceptsFrom D u x ↔ AcceptsFrom D l x ∨ AcceptsFrom D r x := by
  constructor
  · rintro ⟨tr, ⟨w, hw, hp⟩, hcon⟩
    cases hp with
    | refl => rw [hnd] at hw; cases hw
    | step hs hrest =>
      unfold NBPStep at hs; rw [hnd] at hs; rcases hs with ⟨rfl, rfl | rfl⟩
      · exact Or.inl ⟨_, ⟨w, hw, hrest⟩, hcon⟩
      · exact Or.inr ⟨_, ⟨w, hw, hrest⟩, hcon⟩
  · rintro (⟨tr, ⟨w, hw, hp⟩, hcon⟩ | ⟨tr, ⟨w, hw, hp⟩, hcon⟩)
    · exact ⟨tr, ⟨w, hw, NBPPath.step (by unfold NBPStep; rw [hnd]; exact ⟨rfl, Or.inl rfl⟩) hp⟩, hcon⟩
    · exact ⟨tr, ⟨w, hw, NBPPath.step (by unfold NBPStep; rw [hnd]; exact ⟨rfl, Or.inr rfl⟩) hp⟩, hcon⟩

/-- Evaluation of `NBP.const n b` is identically `b`. -/
@[simp] theorem evalNBP_const (n : Nat) (b : Bool) (x : Fin n → Bool) :
    evalNBP (NBP.const n b) x = b := by
  apply Bool.eq_iff_iff.mpr; rw [evalNBP_eq_true_iff]
  exact acceptsFrom_sink (NBP.const n b) 0 b x rfl

/-! ### Embedding `OBDD` into `1-NBP` -/

/-- Translates a single `BDDNode` into an `NBPNode`. -/
def bddNodeToNBPNode {n : Nat} : BDDNode n → NBPNode n
  | .sink b => .sink b
  | .branch v lo hi => .common v lo hi

/-- Embeds a concrete `OBDD n` into an `NBP n` of identical vertex count. -/
def obddToNBP {n : Nat} (G : OBDD n) : NBP n := ⟨G.nodes.map bddNodeToNBPNode, G.root⟩

/-- Embedding an `OBDD` into an `NBP` preserves exact vertex count. -/
@[simp] theorem obddToNBP_size {n : Nat} (G : OBDD n) : (obddToNBP G).size = G.size := by
  simp [obddToNBP, NBP.size, OBDD.size]

/-- Step invariant for `obddToNBP G`: every step queries `idxRank π G.nodes u` and strictly
increases `idxRank` to an in-bounds child. -/
theorem obddToNBP_step_spec {n : Nat} {π : Equiv.Perm (Fin n)} {G : OBDD n}
    (hwo : WellOrderedNodes π G.nodes) {u w : Nat} {q : Option (Fin n × Bool)}
    (hs : NBPStep (obddToNBP G) u q w) :
    w < G.nodes.length ∧ idxRank π G.nodes u < idxRank π G.nodes w ∧
    (∀ p, q = some p → (π.symm p.1).val = idxRank π G.nodes u) := by
  unfold NBPStep obddToNBP at hs; simp only [List.getElem?_map] at hs
  cases hget : G.nodes[u]? with
  | none => rw [hget] at hs; exact False.elim hs
  | some nd =>
    rw [hget] at hs
    cases nd with
    | sink _ => exact False.elim hs
    | branch v lo hi =>
      simp only [Option.map_some, bddNodeToNBPNode] at hs
      have hu : u < G.nodes.length := by
        by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget; cases hget
      have hget' : G.nodes[u] = .branch v lo hi := by
        rw [List.getElem?_eq_getElem hu] at hget; exact Option.some.inj hget
      have hstep := hwo u hu v lo hi hget'
      have hr : idxRank π G.nodes u = (π.symm v).val := by
        rw [idxRank_getElem π G.nodes u hu, hget']; rfl
      rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hstep.1, hr ▸ hstep.2.2.1, fun p hp => by cases hp; exact hr.symm⟩
      · exact ⟨hstep.2.1, hr ▸ hstep.2.2.2, fun p hp => by cases hp; exact hr.symm⟩

/-- Every query along a path from `u` in `obddToNBP G` has `π`-rank at least `idxRank π G.nodes u`. -/
theorem obddToNBP_path_rank_ge {n : Nat} {π : Equiv.Perm (Fin n)} {G : OBDD n}
    (hwo : WellOrderedNodes π G.nodes) {u w : Nat} {tr : List (Fin n × Bool)}
    (hp : NBPPath (obddToNBP G) u tr w) :
    ∀ p ∈ tr, idxRank π G.nodes u ≤ (π.symm p.1).val := by
  induction hp with
  | refl => intro _ h; cases h
  | @step u v w q tr hs _ ih =>
    rcases obddToNBP_step_spec hwo hs with ⟨_, hlt, hq⟩
    intro p hp'
    cases q with
    | none => exact Nat.le_of_lt (Nat.lt_of_lt_of_le hlt (ih p hp'))
    | some p₀ =>
      rcases List.mem_cons.mp hp' with rfl | hp''
      · rw [hq p rfl]
      · exact Nat.le_of_lt (Nat.lt_of_lt_of_le hlt (ih p hp''))

/-- Any `WellOrdered π G` OBDD embeds as a `ValidOneNBP`. -/
theorem obddToNBP_validOneNBP {n : Nat} {π : Equiv.Perm (Fin n)} {G : OBDD n}
    (hwo : WellOrdered π G) : ValidOneNBP (obddToNBP G) := by
  refine ⟨⟨by simpa [obddToNBP] using hwo.root_lt,
    fun u w ⟨q, hs⟩ => by simpa [obddToNBP] using (obddToNBP_step_spec hwo.nodes_wo hs).1,
    ⟨fun u => n - idxRank π G.nodes u, fun u w ⟨q, hs⟩ => by
      have h1 := (obddToNBP_step_spec hwo.nodes_wo hs).2.1
      have h2 := idxRank_le π G.nodes w
      dsimp only; omega⟩⟩, ?_⟩
  intro u tr w hp
  induction hp with
  | refl => exact List.nodup_nil
  | @step u v w q tr hs hrest ih =>
    cases q with
    | none => exact ih
    | some p₀ =>
      rcases obddToNBP_step_spec hwo.nodes_wo hs with ⟨_, hlt, hq⟩
      simp only [consOpt, List.map_cons, List.nodup_cons]
      refine ⟨fun hm => ?_, ih⟩
      rw [List.mem_map] at hm; rcases hm with ⟨p, hp', hpv⟩
      have hge := obddToNBP_path_rank_ge hwo.nodes_wo hrest p hp'
      have hp0 := hq p₀ rfl
      rw [hpv] at hge; omega

/-- Exact semantic agreement between `obddToNBP G` and `evalOBDD G`. -/
theorem obddToNBP_eval {n : Nat} {π : Equiv.Perm (Fin n)} {G : OBDD n}
    (hwo : WellOrdered π G) (x : Fin n → Bool) : evalNBP (obddToNBP G) x = evalOBDD G x := by
  have haux : ∀ (k u : Nat), u < G.nodes.length → n - idxRank π G.nodes u ≤ k →
      (AcceptsFrom (obddToNBP G) u x ↔ evalNode G.nodes u x = true) := by
    intro k; induction k with
    | zero =>
      intro u hu hk
      have hrank : idxRank π G.nodes u = n := by have := idxRank_le π G.nodes u; omega
      rw [idxRank_getElem π G.nodes u hu] at hrank
      cases hgu : G.nodes[u] with
      | sink b =>
        have hget : G.nodes[u]? = some (.sink b) := by rw [List.getElem?_eq_getElem hu, hgu]
        have hnd : (obddToNBP G).nodes[u]? = some (.sink b) := by simp [obddToNBP, hget, bddNodeToNBPNode]
        rw [acceptsFrom_sink _ u b x hnd, evalNode_sink G.nodes u b hget x]
      | branch v lo hi =>
        rw [hgu] at hrank; simp [nodeRank] at hrank; have := (π.symm v).isLt; omega
    | succ k ih =>
      intro u hu hk
      cases hgu : G.nodes[u] with
      | sink b =>
        have hget : G.nodes[u]? = some (.sink b) := by rw [List.getElem?_eq_getElem hu, hgu]
        have hnd : (obddToNBP G).nodes[u]? = some (.sink b) := by simp [obddToNBP, hget, bddNodeToNBPNode]
        rw [acceptsFrom_sink _ u b x hnd, evalNode_sink G.nodes u b hget x]
      | branch v lo hi =>
        have hget : G.nodes[u]? = some (.branch v lo hi) := by rw [List.getElem?_eq_getElem hu, hgu]
        have hnd : (obddToNBP G).nodes[u]? = some (.common v lo hi) := by
          simp [obddToNBP, hget, bddNodeToNBPNode]
        have hstep := hwo.nodes_wo u hu v lo hi hgu
        rw [acceptsFrom_common _ u lo hi v x hnd, evalNode_branch hwo.nodes_wo hget x]
        rw [idxRank_getElem π G.nodes u hu, hgu] at hk; simp only [nodeRank] at hk
        cases hxv : x v
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih lo hstep.1 (by omega)
        · simp only [↓reduceIte]; exact ih hi hstep.2.1 (by omega)
  apply Bool.eq_iff_iff.mpr; rw [evalNBP_eq_true_iff]
  exact haux n G.root hwo.root_lt (Nat.sub_le n _)

/-! ### Syntactic Restriction `B|_ρ` and `Lemma 2` (`1-NBP` Existential Projection) -/

/-- Node-level syntactic restriction under partial assignment `ρ`. -/
def restrictNBPNode {n : Nat} (ρ : PartialAssign n) : NBPNode n → NBPNode n
  | .sink b => .sink b
  | .common v lo hi =>
    match ρ v with
    | some true => .guess hi hi
    | some false => .guess lo lo
    | none => .common v lo hi
  | .guess l r => .guess l r

/-- Syntactic restriction `D|_ρ` of an `NBP n` by a partial assignment `ρ` (Section 2.1). -/
def restrictNBP {n : Nat} (D : NBP n) (ρ : PartialAssign n) : NBP n :=
  ⟨D.nodes.map (restrictNBPNode ρ), D.root⟩

/-- Restriction `D|_ρ` preserves exact vertex count (`|D|_ρ| = |D|`). -/
@[simp] theorem restrictNBP_size {n : Nat} (D : NBP n) (ρ : PartialAssign n) :
    (restrictNBP D ρ).size = D.size := by simp [restrictNBP, NBP.size]

/-- Single-step lift from `restrictNBP D ρ` to `D`. -/
theorem restrictNBP_step_lift {n : Nat} (D : NBP n) (ρ : PartialAssign n)
    {u w : Nat} {q : Option (Fin n × Bool)} (hs : NBPStep (restrictNBP D ρ) u q w) :
    ∃ q', NBPStep D u q' w ∧
      (match q' with
       | none => q = none
       | some p => (ρ p.1 = none ∧ q = some p) ∨ (ρ p.1 = some p.2 ∧ q = none)) := by
  unfold NBPStep restrictNBP at hs; simp only [List.getElem?_map] at hs
  cases hget : D.nodes[u]? with
  | none => rw [hget] at hs; exact False.elim hs
  | some nd =>
    rw [hget] at hs
    cases nd with
    | sink _ => exact False.elim hs
    | guess l r =>
      simp only [Option.map_some, restrictNBPNode] at hs
      exact ⟨none, by unfold NBPStep; rw [hget]; exact ⟨rfl, hs.2⟩, hs.1⟩
    | common v lo hi =>
      simp only [Option.map_some, restrictNBPNode] at hs
      cases hρ : ρ v with
      | none =>
        simp only [hρ] at hs
        rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨some (v, false), by unfold NBPStep; rw [hget]; exact Or.inl ⟨rfl, rfl⟩,
            Or.inl ⟨hρ, rfl⟩⟩
        · exact ⟨some (v, true), by unfold NBPStep; rw [hget]; exact Or.inr ⟨rfl, rfl⟩,
            Or.inl ⟨hρ, rfl⟩⟩
      | some b =>
        cases b
        · simp only [hρ] at hs; rcases hs with ⟨rfl, rfl | rfl⟩ <;>
            exact ⟨some (v, false), by unfold NBPStep; rw [hget]; exact Or.inl ⟨rfl, rfl⟩,
              Or.inr ⟨hρ, rfl⟩⟩
        · simp only [hρ] at hs; rcases hs with ⟨rfl, rfl | rfl⟩ <;>
            exact ⟨some (v, true), by unfold NBPStep; rw [hget]; exact Or.inr ⟨rfl, rfl⟩,
              Or.inr ⟨hρ, rfl⟩⟩

/-- Path lift from `restrictNBP D ρ` to `D`. -/
theorem restrictNBP_path_lift {n : Nat} (D : NBP n) (ρ : PartialAssign n)
    {u w : Nat} {tr : List (Fin n × Bool)} (hp : NBPPath (restrictNBP D ρ) u tr w) :
    ∃ tr', NBPPath D u tr' w ∧ List.Sublist tr tr' ∧
      ∀ p ∈ tr', (ρ p.1 = none ∧ p ∈ tr) ∨ ρ p.1 = some p.2 := by
  induction hp with
  | refl u => exact ⟨[], NBPPath.refl u, List.Sublist.slnil, fun _ h => by cases h⟩
  | @step u v w q tr hs _ ih =>
    rcases ih with ⟨tr', hp', hsub, hmem⟩
    rcases restrictNBP_step_lift D ρ hs with ⟨q', hs', hrel⟩
    cases q' with
    | none =>
      subst hrel; exact ⟨tr', NBPPath.step hs' hp', hsub, hmem⟩
    | some p₀ =>
      rcases hrel with ⟨hnone, rfl⟩ | ⟨hsome, rfl⟩
      · refine ⟨p₀ :: tr', NBPPath.step hs' hp', hsub.cons_cons p₀, fun p hp'' => ?_⟩
        rcases List.mem_cons.mp hp'' with rfl | hp''
        · exact Or.inl ⟨hnone, List.mem_cons_self ..⟩
        · exact (hmem p hp'').imp (fun h => ⟨h.1, List.mem_cons_of_mem _ h.2⟩) id
      · refine ⟨p₀ :: tr', NBPPath.step hs' hp', hsub.cons p₀, fun p hp'' => ?_⟩
        rcases List.mem_cons.mp hp'' with rfl | hp''
        · exact Or.inr hsome
        · exact hmem p hp''

/-- Syntactic restriction preserves `ValidOneNBP`. -/
theorem restrictNBP_validOneNBP {n : Nat} {D : NBP n} (hD : ValidOneNBP D)
    (ρ : PartialAssign n) : ValidOneNBP (restrictNBP D ρ) := by
  have hedge : ∀ u w, NBPEdge (restrictNBP D ρ) u w → NBPEdge D u w :=
    fun u w ⟨q, hs⟩ => let ⟨q', hs', _⟩ := restrictNBP_step_lift D ρ hs; ⟨q', hs'⟩
  refine ⟨⟨by simpa [restrictNBP] using hD.1.root_lt,
    fun u w he => by simpa [restrictNBP] using hD.1.edges_lt u w (hedge u w he),
    by rcases hD.1.acyclic with ⟨rank, hrank⟩; exact ⟨rank, fun u w he => hrank u w (hedge u w he)⟩⟩,
    fun u tr w hp => ?_⟩
  rcases restrictNBP_path_lift D ρ hp with ⟨tr', hp', hsub, _⟩
  exact (hD.2 u tr' w hp').sublist (hsub.map Prod.fst)

/-- Exact evaluation semantics of `restrictNBP D ρ`: `evalNBP (D|_ρ) x = evalNBP D (ρ.apply x)`. -/
theorem restrictNBP_eval {n : Nat} (D : NBP n) (ρ : PartialAssign n) (x : Fin n → Bool) :
    evalNBP (restrictNBP D ρ) x = evalNBP D (ρ.apply x) := by
  apply Bool.eq_iff_iff.mpr; rw [evalNBP_eq_true_iff, evalNBP_eq_true_iff]
  constructor
  · rintro ⟨tr, ⟨w, hw, hp⟩, hcon⟩
    rcases restrictNBP_path_lift D ρ hp with ⟨tr', hp', _, hmem⟩
    have hw' : D.nodes[w]? = some (.sink true) := by
      simp only [restrictNBP, List.getElem?_map] at hw
      cases hget : D.nodes[w]? with
      | none => rw [hget] at hw; simp at hw
      | some nd =>
        rw [hget] at hw; cases nd with
        | sink b => simpa [restrictNBPNode] using hw
        | guess _ _ => simp [restrictNBPNode] at hw
        | common v _ _ =>
          simp only [Option.map_some, restrictNBPNode] at hw
          cases hρ : ρ v with
          | none => simp [hρ] at hw
          | some b => cases b <;> simp [hρ] at hw
    refine ⟨tr', ⟨w, hw', hp'⟩, fun p hp'' => ?_⟩
    rcases hmem p hp'' with ⟨hnone, htr⟩ | hsome
    · simp [PartialAssign.apply, hnone, hcon p htr]
    · simp [PartialAssign.apply, hsome]
  · rintro ⟨tr', ⟨w, hw, hp⟩, hcon⟩
    have hproj : ∀ {u w tr}, NBPPath D u tr w → TraceConsistent tr (ρ.apply x) →
        ∃ trR, NBPPath (restrictNBP D ρ) u trR w ∧ TraceConsistent trR x := by
      intro u w tr hp; induction hp with
      | refl u => intro _; exact ⟨[], NBPPath.refl u, fun _ h => by cases h⟩
      | @step u v w q tr hs _ ih =>
        intro hc
        unfold NBPStep at hs
        cases hget : D.nodes[u]? with
        | none => rw [hget] at hs; exact False.elim hs
        | some nd =>
          rw [hget] at hs; cases nd with
          | sink _ => exact False.elim hs
          | guess l r =>
            rcases hs with ⟨rfl, hlr⟩
            rcases ih hc with ⟨trR, hpR, hcR⟩
            refine ⟨trR, NBPPath.step (q := none) ?_ hpR, hcR⟩
            unfold NBPStep restrictNBP; simp [hget, restrictNBPNode, hlr]
          | common var lo hi =>
            rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · have hv : ρ.apply x var = false := hc (var, false) (List.mem_cons_self ..)
              rcases ih (fun p hp => hc p (List.mem_cons_of_mem _ hp)) with ⟨trR, hpR, hcR⟩
              cases hρ : ρ var with
              | none =>
                have hxv : x var = false := by simpa [PartialAssign.apply, hρ] using hv
                refine ⟨(var, false) :: trR, NBPPath.step (q := some (var, false)) ?_ hpR,
                  fun p hp => (List.mem_cons.mp hp).elim (fun h => h ▸ hxv) (hcR p)⟩
                unfold NBPStep restrictNBP; simp [hget, restrictNBPNode, hρ]
              | some b =>
                have hb : b = false := by simpa [PartialAssign.apply, hρ] using hv
                subst hb
                refine ⟨trR, NBPPath.step (q := none) ?_ hpR, hcR⟩
                unfold NBPStep restrictNBP; simp [hget, restrictNBPNode, hρ]
            · have hv : ρ.apply x var = true := hc (var, true) (List.mem_cons_self ..)
              rcases ih (fun p hp => hc p (List.mem_cons_of_mem _ hp)) with ⟨trR, hpR, hcR⟩
              cases hρ : ρ var with
              | none =>
                have hxv : x var = true := by simpa [PartialAssign.apply, hρ] using hv
                refine ⟨(var, true) :: trR, NBPPath.step (q := some (var, true)) ?_ hpR,
                  fun p hp => (List.mem_cons.mp hp).elim (fun h => h ▸ hxv) (hcR p)⟩
                unfold NBPStep restrictNBP; simp [hget, restrictNBPNode, hρ]
              | some b =>
                have hb : b = true := by simpa [PartialAssign.apply, hρ] using hv
                subst hb
                refine ⟨trR, NBPPath.step (q := none) ?_ hpR, hcR⟩
                unfold NBPStep restrictNBP; simp [hget, restrictNBPNode, hρ]
    rcases hproj hp hcon with ⟨trR, hpR, hcR⟩
    exact ⟨trR, ⟨w, by simp [restrictNBP, hw, restrictNBPNode], hpR⟩, hcR⟩

/-- Node-level existential projection for `Lemma 2`: replaces `common v lo hi` by `guess lo hi`. -/
def projectNBPNode {n : Nat} (v : Fin n) : NBPNode n → NBPNode n
  | .sink b => .sink b
  | .common w lo hi => if w = v then .guess lo hi else .common w lo hi
  | .guess l r => .guess l r

/-- Syntactic single-variable existential projection on a `1-NBP` (Section 2.1, `Lemma 2`). -/
def projectNBP {n : Nat} (D : NBP n) (v : Fin n) : NBP n :=
  ⟨D.nodes.map (projectNBPNode v), D.root⟩

/-- `projectNBP D v` preserves exact vertex count. -/
@[simp] theorem projectNBP_size {n : Nat} (D : NBP n) (v : Fin n) :
    (projectNBP D v).size = D.size := by simp [projectNBP, NBP.size]

/-- Single-step lift from `projectNBP D v` to `D`. -/
theorem projectNBP_step_lift {n : Nat} (D : NBP n) (v : Fin n)
    {u w : Nat} {q : Option (Fin n × Bool)} (hs : NBPStep (projectNBP D v) u q w) :
    ∃ q', NBPStep D u q' w ∧
      (match q' with
       | none => q = none
       | some p => (p.1 ≠ v ∧ q = some p) ∨ (p.1 = v ∧ q = none)) := by
  unfold NBPStep projectNBP at hs; simp only [List.getElem?_map] at hs
  cases hget : D.nodes[u]? with
  | none => rw [hget] at hs; exact False.elim hs
  | some nd =>
    rw [hget] at hs; cases nd with
    | sink _ => exact False.elim hs
    | guess l r =>
      simp only [Option.map_some, projectNBPNode] at hs
      exact ⟨none, by unfold NBPStep; rw [hget]; exact ⟨rfl, hs.2⟩, hs.1⟩
    | common w' lo hi =>
      simp only [Option.map_some, projectNBPNode] at hs
      split_ifs at hs with hEq
      · subst hEq; rcases hs with ⟨rfl, rfl | rfl⟩
        · exact ⟨some (w', false), by unfold NBPStep; rw [hget]; exact Or.inl ⟨rfl, rfl⟩,
            Or.inr ⟨rfl, rfl⟩⟩
        · exact ⟨some (w', true), by unfold NBPStep; rw [hget]; exact Or.inr ⟨rfl, rfl⟩,
            Or.inr ⟨rfl, rfl⟩⟩
      · rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨some (w', false), by unfold NBPStep; rw [hget]; exact Or.inl ⟨rfl, rfl⟩,
            Or.inl ⟨hEq, rfl⟩⟩
        · exact ⟨some (w', true), by unfold NBPStep; rw [hget]; exact Or.inr ⟨rfl, rfl⟩,
            Or.inl ⟨hEq, rfl⟩⟩

/-- Path lift from `projectNBP D v` to `D`. -/
theorem projectNBP_path_lift {n : Nat} (D : NBP n) (v : Fin n)
    {u w : Nat} {tr : List (Fin n × Bool)} (hp : NBPPath (projectNBP D v) u tr w) :
    ∃ tr', NBPPath D u tr' w ∧ tr = tr'.filter (fun p => decide (p.1 ≠ v)) := by
  induction hp with
  | refl u => exact ⟨[], NBPPath.refl u, rfl⟩
  | @step u u' w q tr hs _ ih =>
    rcases ih with ⟨tr', hp', hfilt⟩
    rcases projectNBP_step_lift D v hs with ⟨q', hs', hrel⟩
    cases q' with
    | none => subst hrel; exact ⟨tr', NBPPath.step hs' hp', hfilt⟩
    | some p₀ =>
      rcases hrel with ⟨hne, rfl⟩ | ⟨hEq, rfl⟩
      · exact ⟨p₀ :: tr', NBPPath.step hs' hp', by simp [consOpt, hne, hfilt]⟩
      · exact ⟨p₀ :: tr', NBPPath.step hs' hp', by simp [consOpt, hEq, hfilt]⟩

/-- Path projection from `D` to `projectNBP D v`. -/
theorem projectNBP_path_drop {n : Nat} (D : NBP n) (v : Fin n)
    {u w : Nat} {tr : List (Fin n × Bool)} (hp : NBPPath D u tr w) :
    NBPPath (projectNBP D v) u (tr.filter (fun p => decide (p.1 ≠ v))) w := by
  induction hp with
  | refl u => exact NBPPath.refl u
  | @step u u' w q tr hs _ ih =>
    unfold NBPStep at hs
    cases hget : D.nodes[u]? with
    | none => rw [hget] at hs; exact False.elim hs
    | some nd =>
      rw [hget] at hs; cases nd with
      | sink _ => exact False.elim hs
      | guess l r =>
        rcases hs with ⟨rfl, hlr⟩
        exact NBPPath.step (q := none)
          (by unfold NBPStep projectNBP; simp [hget, projectNBPNode, hlr]) ih
      | common w' lo hi =>
        by_cases hEq : w' = v
        · subst hEq
          rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · simpa [consOpt] using
              NBPPath.step (q := none) (by unfold NBPStep projectNBP; simp [hget, projectNBPNode]) ih
          · simpa [consOpt] using
              NBPPath.step (q := none) (by unfold NBPStep projectNBP; simp [hget, projectNBPNode]) ih
        · rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · simpa [consOpt, hEq] using NBPPath.step (q := some (w', false))
              (by unfold NBPStep projectNBP; simp [hget, projectNBPNode, hEq]) ih
          · simpa [consOpt, hEq] using NBPPath.step (q := some (w', true))
              (by unfold NBPStep projectNBP; simp [hget, projectNBPNode, hEq]) ih

/-- `projectNBP D v` never queries `v` on any directed path. -/
theorem projectNBP_no_var_on_path {n : Nat} (D : NBP n) (v : Fin n)
    {u w : Nat} {tr : List (Fin n × Bool)} (hp : NBPPath (projectNBP D v) u tr w) :
    ∀ p ∈ tr, p.1 ≠ v := by
  rcases projectNBP_path_lift D v hp with ⟨tr', _, hfilt⟩
  intro p hp'; rw [hfilt, List.mem_filter] at hp'; exact of_decide_eq_true hp'.2

/-- **Lemma 2 (Itsykson–Ovcharov 2024, Section 2.1):** Replacing every `v`-branching node of a
valid `1-NBP` `D` by a guessing node yields a valid `1-NBP` of identical size computing `∃v D`. -/
theorem lemma2_oneNBP_project {n : Nat} {D : NBP n} (hD : ValidOneNBP D) (v : Fin n) :
    ValidOneNBP (projectNBP D v) ∧
    (projectNBP D v).size = D.size ∧
    (∀ x : Fin n → Bool, evalNBP (projectNBP D v) x = existVar v (evalNBP D) x) := by
  have hedge : ∀ u w, NBPEdge (projectNBP D v) u w → NBPEdge D u w :=
    fun u w ⟨q, hs⟩ => let ⟨q', hs', _⟩ := projectNBP_step_lift D v hs; ⟨q', hs'⟩
  have hvalid : ValidOneNBP (projectNBP D v) := by
    refine ⟨⟨by simpa [projectNBP] using hD.1.root_lt,
      fun u w he => by simpa [projectNBP] using hD.1.edges_lt u w (hedge u w he),
      by rcases hD.1.acyclic with ⟨rank, hrank⟩; exact ⟨rank, fun u w he => hrank u w (hedge u w he)⟩⟩,
      fun u tr w hp => ?_⟩
    rcases projectNBP_path_lift D v hp with ⟨tr', hp', hfilt⟩
    rw [hfilt]; exact (hD.2 u tr' w hp').sublist (List.filter_sublist.map Prod.fst)
  refine ⟨hvalid, projectNBP_size D v, fun x => ?_⟩
  apply Bool.eq_iff_iff.mpr; rw [evalNBP_eq_true_iff, existVar_eq_true_iff]
  constructor
  · rintro ⟨tr, ⟨w, hw, hp⟩, hcon⟩
    rcases projectNBP_path_lift D v hp with ⟨tr', hp', hfilt⟩
    have hwD : D.nodes[w]? = some (.sink true) := by
      simp only [projectNBP, List.getElem?_map] at hw
      cases hget : D.nodes[w]? with
      | none => rw [hget] at hw; simp at hw
      | some nd =>
        rw [hget] at hw; cases nd with
        | sink b => simpa [projectNBPNode] using hw
        | guess _ _ => simp [projectNBPNode] at hw
        | common w' _ _ => simp only [Option.map_some, projectNBPNode] at hw; split_ifs at hw <;> cases hw
    have hnodup : (tr'.map Prod.fst).Nodup := hD.2 D.root tr' w hp'
    have huniq : ∀ b₁ b₂ : Bool, (v, b₁) ∈ tr' → (v, b₂) ∈ tr' → b₁ = b₂ := by
      intro b₁ b₂ h₁ h₂; clear hcon hfilt hwD hw hp hp' hvalid hD hedge
      induction tr' with
      | nil => cases h₁
      | cons a rest ih =>
        simp only [List.map_cons, List.nodup_cons] at hnodup
        rcases List.mem_cons.mp h₁ with rfl | h₁' <;> rcases List.mem_cons.mp h₂ with hEq | h₂'
        · exact (Prod.mk.inj hEq).2.symm
        · exact False.elim (hnodup.1 (List.mem_map.mpr ⟨(v, b₂), h₂', rfl⟩))
        · exact False.elim (hnodup.1 (List.mem_map.mpr ⟨(v, b₁), h₁', hEq ▸ rfl⟩))
        · exact ih hnodup.2 h₁' h₂'
    by_cases hhas : ∃ b : Bool, (v, b) ∈ tr'
    · rcases hhas with ⟨b, hb⟩
      refine ⟨b, (evalNBP_eq_true_iff D _).mpr ⟨tr', ⟨w, hwD, hp'⟩, fun p hp'' => ?_⟩⟩
      by_cases hpv : p.1 = v
      · rcases p with ⟨pv, pb⟩; dsimp only at hpv; subst hpv
        simp only [Function.update_self]; exact huniq b pb hb hp''
      · rw [Function.update_of_ne hpv]
        exact hcon p (by rw [hfilt, List.mem_filter]; exact ⟨hp'', decide_eq_true hpv⟩)
    · refine ⟨false, (evalNBP_eq_true_iff D _).mpr ⟨tr', ⟨w, hwD, hp'⟩, fun p hp'' => ?_⟩⟩
      have hpv : p.1 ≠ v := fun hEq =>
        hhas ⟨p.2, by rcases p with ⟨pv, pb⟩; dsimp only at hEq; subst hEq; exact hp''⟩
      rw [Function.update_of_ne hpv]
      exact hcon p (by rw [hfilt, List.mem_filter]; exact ⟨hp'', decide_eq_true hpv⟩)
  · rintro ⟨b, hb⟩; rw [evalNBP_eq_true_iff] at hb; rcases hb with ⟨tr', ⟨w, hw, hp⟩, hcon⟩
    refine ⟨tr'.filter (fun p => decide (p.1 ≠ v)),
      ⟨w, by simp [projectNBP, hw, projectNBPNode], projectNBP_path_drop D v hp⟩, fun p hp' => ?_⟩
    rw [List.mem_filter] at hp'
    simpa [Function.update_of_ne (of_decide_eq_true hp'.2)] using hcon p hp'.1

/-- Iterated existential projection of a `1-NBP` over a list of variables `vs`. -/
def projectNBPList {n : Nat} (D : NBP n) : List (Fin n) → NBP n
  | [] => D
  | v :: vs => projectNBP (projectNBPList D vs) v

/-- Iterated projection preserves `ValidOneNBP`, exact size, eliminates all variables in `vs` from
every path, and computes `existSet vs.toFinset (evalNBP D)`. -/
theorem projectNBPList_spec {n : Nat} {D : NBP n} (hD : ValidOneNBP D) (vs : List (Fin n)) :
    ValidOneNBP (projectNBPList D vs) ∧
    (projectNBPList D vs).size = D.size ∧
    (∀ x, evalNBP (projectNBPList D vs) x = existSet vs.toFinset (evalNBP D) x) ∧
    (∀ u tr w, NBPPath (projectNBPList D vs) u tr w → ∀ p ∈ tr, p.1 ∉ vs) := by
  induction vs with
  | nil => exact ⟨hD, rfl, fun x => by simp [projectNBPList], fun _ _ _ _ _ _ h => by cases h⟩
  | cons v vs ih =>
    rcases ih with ⟨hvalid, hsz, heval, hnovar⟩
    have hstep := lemma2_oneNBP_project hvalid v
    refine ⟨hstep.1, hstep.2.1.trans hsz, fun x => ?_, fun u tr w hp p hp' hm => ?_⟩
    · rw [projectNBPList, hstep.2.2 x, List.toFinset_cons, existSet_insert]
      unfold existVar; rw [heval, heval]
    · rcases List.mem_cons.mp hm with hEq | hm'
      · exact projectNBP_no_var_on_path (projectNBPList D vs) v hp p hp' hEq
      · rcases projectNBP_path_lift (projectNBPList D vs) v hp with ⟨tr', hpath', hfilt⟩
        rw [hfilt, List.mem_filter] at hp'
        exact hnovar u tr' w hpath' p hp'.1 hm'

/-! ## Section 3: Symbolic SAT Execution Tracks & `Lemma 4` (Section 2.3) -/

/-- Maximum vertex count across a list of `NBP`s. -/
def maxNBPSize {n : Nat} (ds : List (NBP n)) : Nat := ds.foldr (fun D acc => max D.size acc) 0

/-- Total vertex count (sum of sizes) across a list of `NBP`s. -/
def totalNBPSize {n : Nat} (ds : List (NBP n)) : Nat := (ds.map NBP.size).sum

/-- Maximum vertex count across a list of `OBDDWithOrder`s. -/
def maxOBDDSize {n : Nat} (gs : List (OBDDWithOrder n)) : Nat :=
  gs.foldr (fun G acc => max G.bdd.size acc) 0

/-- Total vertex count (sum of sizes) across a list of `OBDDWithOrder`s. -/
def totalOBDDSize {n : Nat} (gs : List (OBDDWithOrder n)) : Nat :=
  (gs.map (fun G => G.bdd.size)).sum

/-- Helper: folding `max` over `l ++ [a]`. -/
theorem foldr_max_append {α : Type} (f : α → Nat) (l : List α) (a : α) :
    (l ++ [a]).foldr (fun x acc => max (f x) acc) 0 =
      max (l.foldr (fun x acc => max (f x) acc) 0) (f a) := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.cons_append, List.foldr_cons, ih, Nat.max_assoc]

/-- Every diagram in `ds` has size at most `maxNBPSize ds`. -/
theorem size_le_maxNBPSize {n : Nat} {ds : List (NBP n)} {D : NBP n} (h : D ∈ ds) :
    D.size ≤ maxNBPSize ds := by
  induction ds with
  | nil => cases h
  | cons a rest ih =>
    simp only [maxNBPSize, List.foldr_cons]
    exact (List.mem_cons.mp h).elim (fun hEq => hEq ▸ Nat.le_max_left _ _)
      (fun h' => Nat.le_trans (ih h') (Nat.le_max_right _ _))

/-- Existence of a diagram of size at least `M` in nonempty `ds` from `M ≤ maxNBPSize ds`. -/
theorem exists_mem_size_ge_of_max {n : Nat} {ds : List (NBP n)} {M : Nat}
    (hne : ds ≠ []) (hM : M ≤ maxNBPSize ds) : ∃ D ∈ ds, M ≤ D.size := by
  induction ds with
  | nil => exact False.elim (hne rfl)
  | cons a rest ih =>
    simp only [maxNBPSize, List.foldr_cons] at hM
    cases rest with
    | nil => exact ⟨a, List.mem_cons_self .., by simpa using hM⟩
    | cons b rest' =>
      by_cases h1 : M ≤ a.size
      · exact ⟨a, List.mem_cons_self .., h1⟩
      · rcases ih (by simp) (by unfold maxNBPSize; omega) with ⟨D, hD, hDs⟩
        exact ⟨D, List.mem_cons_of_mem _ hD, hDs⟩

/-- Inductive execution trace of a `1-NBP(∧, ∃)` algorithm tracking joined clauses `C` and projected
variables `Z` at every state (Section 2.3). -/
inductive OneNBPExec {n : Nat} (φ : CNF n) :
    List (NBP n × CNF n × CNF n × Finset (Fin n)) → Prop where
  | init : OneNBPExec φ [(NBP.const n true, φ, [], ∅)]
  | join {tr : List (NBP n × CNF n × CNF n × Finset (Fin n))}
      {D D' : NBP n} {S₁ S₂ C : CNF n} {c : Clause n} {Z : Finset (Fin n)}
      (hprev : OneNBPExec φ (tr ++ [(D, S₁ ++ c :: S₂, C, Z)]))
      (hD' : ValidOneNBP D')
      (heval : ∀ x, evalNBP D' x = (evalNBP D x && evalClause c x)) :
      OneNBPExec φ ((tr ++ [(D, S₁ ++ c :: S₂, C, Z)]) ++ [(D', S₁ ++ S₂, c :: C, Z)])
  | project {tr : List (NBP n × CNF n × CNF n × Finset (Fin n))}
      {D D' : NBP n} {S C : CNF n} {Z : Finset (Fin n)} {v : Fin n}
      (hprev : OneNBPExec φ (tr ++ [(D, S, C, Z)]))
      (hne : S ≠ []) (hfree : v ∉ varsCNF S) (hD' : ValidOneNBP D')
      (heval : ∀ x, evalNBP D' x = existVar v (evalNBP D) x) :
      OneNBPExec φ ((tr ++ [(D, S, C, Z)]) ++ [(D', S, C, insert v Z)])

/-- A complete `1-NBP(∧, ∃)` execution track on CNF formula `φ`. -/
structure OneNBPTrack {n : Nat} (φ : CNF n) where
  -- Sequence of `(diagram, remainingClauses, joinedClauses, projectedVars)` states.
  states : List (NBP n × CNF n × CNF n × Finset (Fin n))
  -- Inductive validity of all steps.
  exec : OneNBPExec φ states
  -- Terminal state has empty remaining clause list `S = []`.
  finished : ∃ D C Z, states.getLast? = some (D, [], C, Z)

/-- The list of `1-NBP` diagrams occurring in a `OneNBPTrack`. -/
def OneNBPTrack.diagrams {n : Nat} {φ : CNF n} (T : OneNBPTrack φ) : List (NBP n) :=
  T.states.map Prod.fst

/-- Inductive execution trace of an `OBDD(∧, ∃, reordering)` algorithm (Section 2.3). -/
inductive OBDDExec {n : Nat} (φ : CNF n) :
    List (OBDDWithOrder n × CNF n × CNF n × Finset (Fin n)) → Prop where
  | init (π₀ : Equiv.Perm (Fin n)) :
      OBDDExec φ [(⟨π₀, OBDD.const n true⟩, φ, [], ∅)]
  | join {tr : List (OBDDWithOrder n × CNF n × CNF n × Finset (Fin n))}
      {G G' : OBDDWithOrder n} {S₁ S₂ C : CNF n} {c : Clause n} {Z : Finset (Fin n)}
      (hprev : OBDDExec φ (tr ++ [(G, S₁ ++ c :: S₂, C, Z)]))
      (hord : G'.order = G.order) (hwo : WellOrdered G'.order G'.bdd)
      (heval : ∀ x, evalOBDD G'.bdd x = (evalOBDD G.bdd x && evalClause c x)) :
      OBDDExec φ ((tr ++ [(G, S₁ ++ c :: S₂, C, Z)]) ++ [(G', S₁ ++ S₂, c :: C, Z)])
  | project {tr : List (OBDDWithOrder n × CNF n × CNF n × Finset (Fin n))}
      {G G' : OBDDWithOrder n} {S C : CNF n} {Z : Finset (Fin n)} {v : Fin n}
      (hprev : OBDDExec φ (tr ++ [(G, S, C, Z)]))
      (hne : S ≠ []) (hfree : v ∉ varsCNF S)
      (hord : G'.order = G.order) (hwo : WellOrdered G'.order G'.bdd)
      (heval : ∀ x, evalOBDD G'.bdd x = existVar v (evalOBDD G.bdd) x) :
      OBDDExec φ ((tr ++ [(G, S, C, Z)]) ++ [(G', S, C, insert v Z)])
  | reorder {tr : List (OBDDWithOrder n × CNF n × CNF n × Finset (Fin n))}
      {G G' : OBDDWithOrder n} {S C : CNF n} {Z : Finset (Fin n)}
      (hprev : OBDDExec φ (tr ++ [(G, S, C, Z)]))
      (hne : S ≠ []) (hwo : WellOrdered G'.order G'.bdd)
      (heval : ∀ x, evalOBDD G'.bdd x = evalOBDD G.bdd x) :
      OBDDExec φ ((tr ++ [(G, S, C, Z)]) ++ [(G', S, C, Z)])

/-- A complete `OBDD(∧, ∃, reordering)` execution track on CNF formula `φ`. -/
structure OBDDTrack {n : Nat} (φ : CNF n) where
  -- Sequence of `(obdd, remainingClauses, joinedClauses, projectedVars)` states.
  states : List (OBDDWithOrder n × CNF n × CNF n × Finset (Fin n))
  -- Inductive validity of all steps.
  exec : OBDDExec φ states
  -- Terminal state has empty remaining clause list `S = []`.
  finished : ∃ G C Z, states.getLast? = some (G, [], C, Z)

/-- The list of `OBDDWithOrder` diagrams occurring in an `OBDDTrack`. -/
def OBDDTrack.diagrams {n : Nat} {φ : CNF n} (T : OBDDTrack φ) : List (OBDDWithOrder n) :=
  T.states.map Prod.fst

/-- Helper permutation for moving a middle clause from `S₁ ++ c :: S₂` to `c :: C`. -/
theorem perm_move_clause {n : Nat} (S₁ S₂ C : CNF n) (c : Clause n) :
    List.Perm ((S₁ ++ S₂) ++ c :: C) ((S₁ ++ c :: S₂) ++ C) := by
  have h1 : List.Perm ((S₁ ++ S₂) ++ c :: C) (c :: ((S₁ ++ S₂) ++ C)) := List.perm_middle
  have h2 : List.Perm (c :: ((S₁ ++ S₂) ++ C)) ((S₁ ++ c :: S₂) ++ C) :=
    (List.perm_middle (l₁ := S₁) (l₂ := S₂) (a := c)).symm.append_right C
  exact h1.trans h2

/-- Helper: removing a clause from `S₁ ++ c :: S₂` preserves absence of `v` in `varsCNF`. -/
theorem not_mem_varsCNF_drop_clause {n : Nat} {S₁ S₂ : CNF n} {c : Clause n} {v : Fin n}
    (h : v ∉ varsCNF (S₁ ++ c :: S₂)) : v ∉ varsCNF (S₁ ++ S₂) := by
  intro hm; apply h; rw [mem_varsCNF] at hm ⊢; rcases hm with ⟨d, hd, hvd⟩
  rw [List.mem_append] at hd
  exact ⟨d, hd.elim (List.mem_append_left _) (fun h' => List.mem_append_right _ (List.mem_cons_of_mem _ h')),
    hvd⟩

/-- Helper: pulling a `Z`-free clause `c` inside `existSet Z (evalCNF C)`. -/
theorem existSet_evalCNF_cons {n : Nat} {Z : Finset (Fin n)} {c : Clause n} {C : CNF n}
    (hfree : ∀ v ∈ Z, v ∉ varsClause c) (x : Fin n → Bool) :
    (existSet Z (evalCNF C) x && evalClause c x) = existSet Z (evalCNF (c :: C)) x := by
  have hind : ∀ y₁ y₂ : Fin n → Bool, (∀ v, v ∉ Z → y₂ v = y₁ v) →
      evalClause c y₂ = evalClause c y₁ := fun y₁ y₂ h =>
    evalClause_eq_of_agree_on_vars c y₂ y₁ fun v hv => h v fun hvZ => hfree v hvZ hv
  have hceq : evalCNF (c :: C) = fun y => evalClause c y && evalCNF C y :=
    funext fun y => by simp [evalCNF]
  rw [hceq, existSet_and_left Z (evalClause c) (evalCNF C) hind x, Bool.and_comm]

/-- Fundamental invariant of `OneNBPExec`. -/
theorem oneNBPExec_invariant {n : Nat} {φ : CNF n}
    {states : List (NBP n × CNF n × CNF n × Finset (Fin n))} (h : OneNBPExec φ states) :
    ∀ st ∈ states, ValidOneNBP st.1 ∧ List.Perm (st.2.1 ++ st.2.2.1) φ ∧
      (∀ v ∈ st.2.2.2, v ∉ varsCNF st.2.1) ∧
      (∀ x, evalNBP st.1 x = existSet st.2.2.2 (evalCNF st.2.2.1) x) := by
  induction h with
  | init =>
    intro st hst; simp only [List.mem_singleton] at hst; subst hst
    exact ⟨validOneNBP_const n true, by simp, fun _ hv => False.elim (Finset.notMem_empty _ hv),
      fun x => by simp [evalCNF]⟩
  | @join tr D D' S₁ S₂ C c Z hprev hD' heval ih =>
    intro st hst; rw [List.mem_append, List.mem_singleton] at hst
    rcases hst with hst | rfl
    · exact ih st hst
    · rcases ih (D, S₁ ++ c :: S₂, C, Z) (by simp) with ⟨_, hperm, hfree, hDeval⟩
      refine ⟨hD', (perm_move_clause S₁ S₂ C c).trans hperm,
        fun v hv => not_mem_varsCNF_drop_clause (hfree v hv), fun x => ?_⟩
      rw [heval x, hDeval x]
      exact existSet_evalCNF_cons (fun v hv hvc => hfree v hv
        ((mem_varsCNF _ v).mpr ⟨c, List.mem_append_right _ (List.mem_cons_self ..), hvc⟩)) x
  | @project tr D D' S C Z v hprev hne hfreeV hD' heval ih =>
    intro st hst; rw [List.mem_append, List.mem_singleton] at hst
    rcases hst with hst | rfl
    · exact ih st hst
    · rcases ih (D, S, C, Z) (by simp) with ⟨_, hperm, hfree, hDeval⟩
      refine ⟨hD', hperm, fun w hw => (Finset.mem_insert.mp hw).elim (fun h => h ▸ hfreeV) (hfree w),
        fun x => ?_⟩
      rw [heval x, existSet_insert]; unfold existVar; rw [hDeval, hDeval]

/-- Fundamental invariant of `OBDDExec`. -/
theorem obddExec_invariant {n : Nat} {φ : CNF n}
    {states : List (OBDDWithOrder n × CNF n × CNF n × Finset (Fin n))} (h : OBDDExec φ states) :
    ∀ st ∈ states, WellOrdered st.1.order st.1.bdd ∧ List.Perm (st.2.1 ++ st.2.2.1) φ ∧
      (∀ v ∈ st.2.2.2, v ∉ varsCNF st.2.1) ∧
      (∀ x, evalOBDD st.1.bdd x = existSet st.2.2.2 (evalCNF st.2.2.1) x) := by
  induction h with
  | init π₀ =>
    intro st hst; simp only [List.mem_singleton] at hst; subst hst
    exact ⟨wellOrdered_const π₀ true, by simp, fun _ hv => False.elim (Finset.notMem_empty _ hv),
      fun x => by simp [evalCNF, evalOBDD, evalNode, OBDD.const, evalNodeFuel]⟩
  | @join tr G G' S₁ S₂ C c Z hprev _ hwo heval ih =>
    intro st hst; rw [List.mem_append, List.mem_singleton] at hst
    rcases hst with hst | rfl
    · exact ih st hst
    · rcases ih (G, S₁ ++ c :: S₂, C, Z) (by simp) with ⟨_, hperm, hfree, hGeval⟩
      refine ⟨hwo, (perm_move_clause S₁ S₂ C c).trans hperm,
        fun v hv => not_mem_varsCNF_drop_clause (hfree v hv), fun x => ?_⟩
      rw [heval x, hGeval x]
      exact existSet_evalCNF_cons (fun v hv hvc => hfree v hv
        ((mem_varsCNF _ v).mpr ⟨c, List.mem_append_right _ (List.mem_cons_self ..), hvc⟩)) x
  | @project tr G G' S C Z v hprev hne hfreeV _ hwo heval ih =>
    intro st hst; rw [List.mem_append, List.mem_singleton] at hst
    rcases hst with hst | rfl
    · exact ih st hst
    · rcases ih (G, S, C, Z) (by simp) with ⟨_, hperm, hfree, hGeval⟩
      refine ⟨hwo, hperm, fun w hw => (Finset.mem_insert.mp hw).elim (fun h => h ▸ hfreeV) (hfree w),
        fun x => ?_⟩
      rw [heval x, existSet_insert]; unfold existVar; rw [hGeval, hGeval]
  | @reorder tr G G' S C Z hprev _ hwo heval ih =>
    intro st hst; rw [List.mem_append, List.mem_singleton] at hst
    rcases hst with hst | rfl
    · exact ih st hst
    · rcases ih (G, S, C, Z) (by simp) with ⟨_, hperm, hfree, hGeval⟩
      exact ⟨hwo, hperm, hfree, fun x => (heval x).trans (hGeval x)⟩

/-- Helper for `Lemma 4`: converts any `OBDDExec` trace into a `OneNBPExec` trace by dropping
reordering steps and embedding each remaining `OBDD` via `obddToNBP`. -/
theorem obddExec_to_oneNBPExec {n : Nat} {φ : CNF n}
    {states : List (OBDDWithOrder n × CNF n × CNF n × Finset (Fin n))} (h : OBDDExec φ states) :
    ∃ states' : List (NBP n × CNF n × CNF n × Finset (Fin n)),
      OneNBPExec φ states' ∧
      (∀ G S C Z, states.getLast? = some (G, S, C, Z) →
        ∃ D, states'.getLast? = some (D, S, C, Z) ∧ ∀ x, evalNBP D x = evalOBDD G.bdd x) ∧
      maxNBPSize (states'.map Prod.fst) ≤ maxOBDDSize (states.map Prod.fst) ∧
      totalNBPSize (states'.map Prod.fst) ≤ totalOBDDSize (states.map Prod.fst) := by
  induction h with
  | init π₀ =>
    refine ⟨[(NBP.const n true, φ, [], ∅)], OneNBPExec.init, ?_,
      by simp [maxNBPSize, maxOBDDSize], by simp [totalNBPSize, totalOBDDSize]⟩
    intro G S C Z hlast
    simp only [List.getLast?_singleton, Option.some.injEq, Prod.mk.injEq] at hlast
    rcases hlast with ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨NBP.const n true, rfl, fun x => by simp [evalOBDD, evalNode, OBDD.const, evalNodeFuel]⟩
  | @join tr G G' S₁ S₂ C c Z hprev _ hwo heval ih =>
    rcases ih with ⟨states', hexec', hlast', hmax, htot⟩
    rcases hlast' G (S₁ ++ c :: S₂) C Z (by simp) with ⟨D, hDlast, hDeval⟩
    have hne : states' ≠ [] := fun hnil => by simp [hnil] at hDlast
    have hsplit : states' = states'.dropLast ++ [(D, S₁ ++ c :: S₂, C, Z)] := by
      have h2 : states'.getLast hne = (D, S₁ ++ c :: S₂, C, Z) := by
        rw [List.getLast?_eq_some_getLast hne] at hDlast; exact Option.some.inj hDlast
      exact h2 ▸ (List.dropLast_append_getLast hne).symm
    let D' := obddToNBP G'.bdd
    have hexec'' : OneNBPExec φ (states' ++ [(D', S₁ ++ S₂, c :: C, Z)]) := by
      rw [hsplit] at hexec' ⊢
      exact OneNBPExec.join hexec' (obddToNBP_validOneNBP hwo) (fun x => by
        rw [obddToNBP_eval hwo x, heval x, hDeval x])
    refine ⟨states' ++ [(D', S₁ ++ S₂, c :: C, Z)], hexec'', ?_, ?_, ?_⟩
    · intro G₂ S₂' C₂ Z₂ hl
      simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
        List.getLast?_singleton, Option.some.injEq, Prod.mk.injEq] at hl
      rcases hl with ⟨rfl, rfl, rfl, rfl⟩
      exact ⟨D', by simp, fun x => obddToNBP_eval hwo x⟩
    · simp only [maxNBPSize, maxOBDDSize, List.map_append, List.map_singleton] at hmax ⊢
      rw [foldr_max_append NBP.size _ D', foldr_max_append (fun g : OBDDWithOrder n => g.bdd.size) _ G']
      have hsz : D'.size = G'.bdd.size := obddToNBP_size G'.bdd
      rw [hsz]; omega
    · simp only [totalNBPSize, totalOBDDSize, List.map_append, List.map_singleton,
        List.sum_append, List.sum_singleton] at htot ⊢
      have hsz : D'.size = G'.bdd.size := obddToNBP_size G'.bdd
      rw [hsz]; omega
  | @project tr G G' S C Z v hprev hneS hfreeV _ hwo heval ih =>
    rcases ih with ⟨states', hexec', hlast', hmax, htot⟩
    rcases hlast' G S C Z (by simp) with ⟨D, hDlast, hDeval⟩
    have hne : states' ≠ [] := fun hnil => by simp [hnil] at hDlast
    have hsplit : states' = states'.dropLast ++ [(D, S, C, Z)] := by
      have h2 : states'.getLast hne = (D, S, C, Z) := by
        rw [List.getLast?_eq_some_getLast hne] at hDlast; exact Option.some.inj hDlast
      exact h2 ▸ (List.dropLast_append_getLast hne).symm
    let D' := obddToNBP G'.bdd
    have hexec'' : OneNBPExec φ (states' ++ [(D', S, C, insert v Z)]) := by
      rw [hsplit] at hexec' ⊢
      exact OneNBPExec.project hexec' hneS hfreeV (obddToNBP_validOneNBP hwo) (fun x => by
        rw [obddToNBP_eval hwo x, heval x]; unfold existVar; rw [hDeval, hDeval])
    refine ⟨states' ++ [(D', S, C, insert v Z)], hexec'', ?_, ?_, ?_⟩
    · intro G₂ S₂' C₂ Z₂ hl
      simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
        List.getLast?_singleton, Option.some.injEq, Prod.mk.injEq] at hl
      rcases hl with ⟨rfl, rfl, rfl, rfl⟩
      exact ⟨D', by simp, fun x => obddToNBP_eval hwo x⟩
    · simp only [maxNBPSize, maxOBDDSize, List.map_append, List.map_singleton] at hmax ⊢
      rw [foldr_max_append NBP.size _ D', foldr_max_append (fun g : OBDDWithOrder n => g.bdd.size) _ G']
      have hsz : D'.size = G'.bdd.size := obddToNBP_size G'.bdd
      rw [hsz]; omega
    · simp only [totalNBPSize, totalOBDDSize, List.map_append, List.map_singleton,
        List.sum_append, List.sum_singleton] at htot ⊢
      have hsz : D'.size = G'.bdd.size := obddToNBP_size G'.bdd
      rw [hsz]; omega
  | @reorder tr G G' S C Z hprev _ hwo heval ih =>
    rcases ih with ⟨states', hexec', hlast', hmax, htot⟩
    refine ⟨states', hexec', ?_, ?_, ?_⟩
    · intro G₂ S₂' C₂ Z₂ hl
      simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
        List.getLast?_singleton, Option.some.injEq, Prod.mk.injEq] at hl
      rcases hl with ⟨rfl, rfl, rfl, rfl⟩
      rcases hlast' G S C Z (by simp) with ⟨D, hDlast, hDeval⟩
      exact ⟨D, hDlast, fun x => (hDeval x).trans (heval x).symm⟩
    · simp only [maxOBDDSize, List.map_append, List.map_singleton] at hmax ⊢
      rw [foldr_max_append (fun g : OBDDWithOrder n => g.bdd.size) _ G']; omega
    · simp only [totalOBDDSize, List.map_append, List.map_singleton,
        List.sum_append, List.sum_singleton] at htot ⊢; omega

/-- **Lemma 4 (Itsykson–Ovcharov 2024, Section 2.3):** Every `OBDD(∧, ∃, reordering)` execution
track on `φ` yields a valid `1-NBP(∧, ∃)` execution track on `φ` of no greater maximum or total
diagram size. -/
theorem lemma4_obddTrack_to_oneNBPTrack {n : Nat} {φ : CNF n} (T : OBDDTrack φ) :
    ∃ T' : OneNBPTrack φ,
      maxNBPSize T'.diagrams ≤ maxOBDDSize T.diagrams ∧
      totalNBPSize T'.diagrams ≤ totalOBDDSize T.diagrams := by
  rcases obddExec_to_oneNBPExec T.exec with ⟨states', hexec', hlast', hmax, htot⟩
  rcases T.finished with ⟨G, C, Z, hGlast⟩
  rcases hlast' G [] C Z hGlast with ⟨D, hDlast, _⟩
  exact ⟨⟨states', hexec', ⟨D, C, Z, hDlast⟩⟩, hmax, htot⟩

/-! ## Section 4: Fooling-Set & Cofactor OBDD Lower-Bound Bridge (Section 2.6, `Lemmas 8–9`) -/

/-- A fooling set for `f` across cut `k ≤ n` under variable ordering `π` (Section 2.6). -/
structure OBDDPrefixFoolingSet {n : Nat} (π : Equiv.Perm (Fin n)) (k : Nat)
    (f : (Fin n → Bool) → Bool) where
  -- Set of prefix assignments on the first `k` variables under `π`.
  prefixes : Finset (Fin k → Bool)
  -- Companion suffix completions for each prefix.
  companion : (Fin k → Bool) → (Fin n → Bool)
  -- Constant target output `z ∈ {false, true}`.
  target : Bool
  -- Diagonal values all equal `target`.
  diag_eq : ∀ α ∈ prefixes, cofactor π f k α (companion α) = target
  -- Cross-pairs fail to both equal `target`.
  cross_ne : ∀ α₁ ∈ prefixes, ∀ α₂ ∈ prefixes, α₁ ≠ α₂ →
    cofactor π f k α₁ (companion α₂) ≠ target ∨
    cofactor π f k α₂ (companion α₁) ≠ target

/-- **Lemmas 8–9 Bridge (`Bryant86CanonicityAndApplyCore.obdd_size_ge_fooling_set`):** Any
`WellOrdered π G` OBDD computing `f` has size at least the size of any `OBDDPrefixFoolingSet`. -/
theorem obdd_size_ge_of_prefix_fooling_set {n : Nat} {π : Equiv.Perm (Fin n)} {G : OBDD n}
    (hwo : WellOrdered π G) {k : Nat} (hk : k ≤ n) (F : OBDDPrefixFoolingSet π k (evalOBDD G)) :
    F.prefixes.card ≤ G.size := by
  refine obdd_size_ge_fooling_set hwo hk F.prefixes fun α₁ h₁ α₂ h₂ hne heq => ?_
  rcases F.cross_ne α₁ h₁ α₂ h₂ hne with hc | hc
  · exact hc ((congrFun heq (F.companion α₂)).trans (F.diag_eq α₂ h₂))
  · exact hc ((congrFun heq.symm (F.companion α₁)).trans (F.diag_eq α₁ h₁))

/-- **Direct Cofactor-Separation OBDD Lower Bound:** Any indexed family of `Fintype.card ι` prefix
assignments with pairwise distinct cofactors of `evalOBDD G` yields `Fintype.card ι ≤ G.size`. -/
theorem obdd_size_ge_of_separating_family {n : Nat} {π : Equiv.Perm (Fin n)} {G : OBDD n}
    (hwo : WellOrdered π G) {k : Nat} (hk : k ≤ n)
    {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : ι → (Fin k → Bool))
    (hsep : ∀ a b : ι, a ≠ b →
      ∃ x : Fin n → Bool,
        evalOBDD G (patchPrefix π k (ρ a) x) ≠ evalOBDD G (patchPrefix π k (ρ b) x)) :
    Fintype.card ι ≤ G.size := by
  classical
  have hinj : Function.Injective ρ := fun a b hab => by
    by_contra hne; rcases hsep a b hne with ⟨x, hx⟩; exact hx (by rw [hab])
  rw [← Finset.card_univ, ← Finset.card_image_of_injective Finset.univ hinj]
  refine obdd_size_ge_fooling_set hwo hk (Finset.univ.image ρ) fun α hα β hβ hne heq => ?_
  rw [Finset.mem_image] at hα hβ; rcases hα with ⟨a, _, rfl⟩; rcases hβ with ⟨b, _, rfl⟩
  rcases hsep a b (fun h => hne (h ▸ rfl)) with ⟨x, hx⟩
  exact hx (congrFun heq x)

/-- Lifting a cofactor-separation lower bound through a partial assignment `σ` without modifying `G`. -/
theorem obdd_size_ge_of_restricted_separating_family {n : Nat} {π : Equiv.Perm (Fin n)}
    {G : OBDD n} (hwo : WellOrdered π G) {k : Nat} (hk : k ≤ n) (σ : PartialAssign n)
    {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : ι → (Fin k → Bool))
    (hsep : ∀ a b : ι, a ≠ b →
      ∃ x : Fin n → Bool,
        evalOBDD G (σ.apply (patchPrefix π k (ρ a) x)) ≠
        evalOBDD G (σ.apply (patchPrefix π k (ρ b) x))) :
    Fintype.card ι ≤ G.size := by
  let ρ' : ι → (Fin k → Bool) := fun a i =>
    (σ (π ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩)).getD (ρ a i)
  refine obdd_size_ge_of_separating_family hwo hk ρ' fun a b hab => ?_
  rcases hsep a b hab with ⟨x, hx⟩
  refine ⟨σ.apply x, ?_⟩
  have hpatch : ∀ c : ι, patchPrefix π k (ρ' c) (σ.apply x) = σ.apply (patchPrefix π k (ρ c) x) := by
    intro c; funext v; unfold patchPrefix PartialAssign.apply
    by_cases hlt : (π.symm v).val < k
    · simp only [hlt, ↓reduceDIte, ρ']
      have hv : π ⟨(π.symm v).val, Nat.lt_of_lt_of_le hlt hk⟩ = v := by
        have h1 : (⟨(π.symm v).val, Nat.lt_of_lt_of_le hlt hk⟩ : Fin n) = π.symm v := Fin.ext rfl
        rw [h1, Equiv.apply_symm_apply]
      rw [hv]
    · simp only [hlt, ↓reduceDIte]
  rw [hpatch a, hpatch b]; exact hx

/-! ## Section 5: Unordered Binary Pigeonhole Principle `BPHP_n^{n+1}` (Section 4) -/

/-- Total number of propositional variables in `BPHP_{2^l}^{2^l + 1}`: `(2^l + 1) * l`. -/
abbrev bphpNumVars (l : Nat) : Nat := (2 ^ l + 1) * l

/-- Variable index for row `i : Fin (2^l + 1)` and bit column `j : Fin l` in `BPHP`. -/
def bphpVar (l : Nat) (i : Fin (2 ^ l + 1)) (j : Fin l) : Fin (bphpNumVars l) :=
  ⟨i.val * l + j.val, by
    have hi : i.val + 1 ≤ 2 ^ l + 1 := i.isLt
    have hmul : (i.val + 1) * l ≤ (2 ^ l + 1) * l := Nat.mul_le_mul_right l hi
    rw [Nat.add_mul, Nat.one_mul] at hmul; have := j.isLt; unfold bphpNumVars; omega⟩

/-- `bphpVar l` is injective in `(i, j)`. -/
theorem bphpVar_injective (l : Nat) {i₁ i₂ : Fin (2 ^ l + 1)} {j₁ j₂ : Fin l}
    (h : bphpVar l i₁ j₁ = bphpVar l i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  have hv : l * i₁.val + j₁.val = l * i₂.val + j₂.val := by
    have := congrArg Fin.val h; dsimp [bphpVar] at this; linarith
  have hl : 0 < l := Nat.lt_of_le_of_lt (Nat.zero_le _) j₁.isLt
  have hdiv := congrArg (· / l) hv; have hmod := congrArg (· % l) hv
  rw [Nat.mul_add_div hl, Nat.mul_add_div hl,
    Nat.div_eq_of_lt j₁.isLt, Nat.div_eq_of_lt j₂.isLt] at hdiv
  rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt j₁.isLt, Nat.mod_eq_of_lt j₂.isLt] at hmod
  exact ⟨Fin.ext (by omega), Fin.ext hmod⟩

/-- Row index of a `BPHP` variable `v` (for `l ≥ 1`). -/
def bphpRow (l : Nat) (hl : 0 < l) (v : Fin (bphpNumVars l)) : Fin (2 ^ l + 1) :=
  ⟨v.val / l, (Nat.div_lt_iff_lt_mul hl).mpr v.isLt⟩

/-- Column index of a `BPHP` variable `v` (for `l ≥ 1`). -/
def bphpCol (l : Nat) (hl : 0 < l) (v : Fin (bphpNumVars l)) : Fin l :=
  ⟨v.val % l, Nat.mod_lt v.val hl⟩

/-- `bphpVar l (bphpRow l hl v) (bphpCol l hl v) = v`. -/
@[simp] theorem bphpVar_row_col (l : Nat) (hl : 0 < l) (v : Fin (bphpNumVars l)) :
    bphpVar l (bphpRow l hl v) (bphpCol l hl v) = v := by
  apply Fin.ext; change (v.val / l) * l + v.val % l = v.val
  rw [Nat.mul_comm]; exact Nat.div_add_mod v.val l

/-- `bphpRow l hl (bphpVar l i j) = i`. -/
@[simp] theorem bphpRow_bphpVar (l : Nat) (hl : 0 < l) (i : Fin (2 ^ l + 1)) (j : Fin l) :
    bphpRow l hl (bphpVar l i j) = i := by
  apply Fin.ext; change (i.val * l + j.val) / l = i.val
  rw [Nat.mul_comm, Nat.mul_add_div hl, Nat.div_eq_of_lt j.isLt, Nat.add_zero]

/-- `bphpCol l hl (bphpVar l i j) = j`. -/
@[simp] theorem bphpCol_bphpVar (l : Nat) (hl : 0 < l) (i : Fin (2 ^ l + 1)) (j : Fin l) :
    bphpCol l hl (bphpVar l i j) = j := by
  apply Fin.ext; change (i.val * l + j.val) % l = j.val
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]

/-- Extracts the `l`-bit row vector `X_i` from a total Boolean assignment `x` to `BPHP`. -/
def rowVec {l : Nat} (x : Fin (bphpNumVars l) → Bool) (i : Fin (2 ^ l + 1)) : Fin l → Bool :=
  fun j => x (bphpVar l i j)

/-- Builds a total Boolean assignment to `BPHP` from a row-indexed family of `l`-bit strings. -/
def assignOfRows {l : Nat} (hl : 0 < l) (rows : Fin (2 ^ l + 1) → Fin l → Bool) :
    Fin (bphpNumVars l) → Bool := fun v => rows (bphpRow l hl v) (bphpCol l hl v)

/-- `rowVec (assignOfRows hl rows) i = rows i`. -/
@[simp] theorem rowVec_assignOfRows {l : Nat} (hl : 0 < l)
    (rows : Fin (2 ^ l + 1) → Fin l → Bool) (i : Fin (2 ^ l + 1)) :
    rowVec (assignOfRows hl rows) i = rows i := funext fun j => by simp [rowVec, assignOfRows]

/-- The single clause `C_{i,j}^a` encoding `X_i ≠ a ∨ X_j ≠ a`. -/
def bphpClause (l : Nat) (i j : Fin (2 ^ l + 1)) (a : Fin l → Bool) : Clause (bphpNumVars l) :=
  (List.finRange l).flatMap fun m => [(bphpVar l i m, !(a m)), (bphpVar l j m, !(a m))]

/-- Exact evaluation of `bphpClause l i j a`: satisfied iff `X_i ≠ a ∨ X_j ≠ a`. -/
theorem evalClause_bphpClause (l : Nat) (i j : Fin (2 ^ l + 1)) (a : Fin l → Bool)
    (x : Fin (bphpNumVars l) → Bool) :
    evalClause (bphpClause l i j a) x = true ↔ rowVec x i ≠ a ∨ rowVec x j ≠ a := by
  unfold evalClause bphpClause; rw [List.any_eq_true]
  constructor
  · rintro ⟨lit, hmem, hlit⟩; rw [List.mem_flatMap] at hmem; rcases hmem with ⟨m, _, hlitm⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlitm
    rcases hlitm with rfl | rfl
    · left; intro heq; have hm := congrFun heq m; simp only [rowVec] at hm
      simp only [evalLit, hm] at hlit; cases a m <;> simp at hlit
    · right; intro heq; have hm := congrFun heq m; simp only [rowVec] at hm
      simp only [evalLit, hm] at hlit; cases a m <;> simp at hlit
  · rintro (hi | hj)
    · have ⟨m, hm⟩ : ∃ m, rowVec x i m ≠ a m := by by_contra h; push Not at h; exact hi (funext h)
      refine ⟨(bphpVar l i m, !(a m)),
        List.mem_flatMap.mpr ⟨m, List.mem_finRange m, List.mem_cons_self ..⟩, ?_⟩
      simp only [evalLit]; simp only [rowVec] at hm
      cases hx : x (bphpVar l i m) <;> cases ha : a m <;> simp_all
    · have ⟨m, hm⟩ : ∃ m, rowVec x j m ≠ a m := by by_contra h; push Not at h; exact hj (funext h)
      refine ⟨(bphpVar l j m, !(a m)),
        List.mem_flatMap.mpr ⟨m, List.mem_finRange m, List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩, ?_⟩
      simp only [evalLit]; simp only [rowVec] at hm
      cases hx : x (bphpVar l j m) <;> cases ha : a m <;> simp_all

/-- Variables appearing in `bphpClause l i j a` are exactly rows `i` and `j`. -/
theorem mem_varsClause_bphpClause (l : Nat) (i j : Fin (2 ^ l + 1)) (a : Fin l → Bool)
    (v : Fin (bphpNumVars l)) :
    v ∈ varsClause (bphpClause l i j a) ↔ ∃ m : Fin l, v = bphpVar l i m ∨ v = bphpVar l j m := by
  rw [mem_varsClause]; unfold bphpClause; constructor
  · rintro ⟨b, hb⟩; rw [List.mem_flatMap] at hb; rcases hb with ⟨m, _, hmem⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    exact ⟨m, hmem.imp And.left And.left⟩
  · rintro ⟨m, rfl | rfl⟩
    · exact ⟨!(a m), List.mem_flatMap.mpr ⟨m, List.mem_finRange m, List.mem_cons_self ..⟩⟩
    · exact ⟨!(a m), List.mem_flatMap.mpr
        ⟨m, List.mem_finRange m, List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩⟩

/-- Canonical duplicate-free enumeration of all binary strings `Fin l → Bool`. -/
def allBitStrings : (l : Nat) → List (Fin l → Bool)
  | 0 => [fun i => i.elim0]
  | l + 1 => (allBitStrings l).flatMap fun s => [Fin.cons false s, Fin.cons true s]

/-- Every `a : Fin l → Bool` appears in `allBitStrings l`. -/
theorem mem_allBitStrings {l : Nat} (a : Fin l → Bool) : a ∈ allBitStrings l := by
  induction l with
  | zero => simp only [allBitStrings, List.mem_singleton]; funext i; exact i.elim0
  | succ l ih =>
    simp only [allBitStrings, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨Fin.tail a, ih (Fin.tail a), ?_⟩
    cases ha0 : a 0
    · left; funext i; exact Fin.cases (by simpa using ha0.symm) (fun _ => rfl) i
    · right; funext i; exact Fin.cases (by simpa using ha0.symm) (fun _ => rfl) i

/-- `allBitStrings l` is duplicate-free. -/
theorem nodup_allBitStrings (l : Nat) : (allBitStrings l).Nodup := by
  induction l with
  | zero => exact List.nodup_singleton _
  | succ l ih =>
    unfold allBitStrings; rw [List.nodup_flatMap]
    refine ⟨fun s _ => List.nodup_cons.mpr ⟨fun h => by
        simp only [List.mem_singleton] at h; have := congrFun h 0; simp at this,
      List.nodup_singleton _⟩, List.Pairwise.imp (fun {s₁ s₂} hne => ?_) ih⟩
    intro x hx₁ hx₂
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx₁ hx₂
    have ht1 : Fin.tail x = s₁ := by rcases hx₁ with rfl | rfl <;> funext j <;> rfl
    have ht2 : Fin.tail x = s₂ := by rcases hx₂ with rfl | rfl <;> funext j <;> rfl
    exact hne (ht1.symm.trans ht2)

/-- Ordered-pair list `{(i, j) | i < j}` over `Fin m`. -/
def orderedPairs (m : Nat) : List (Fin m × Fin m) :=
  (List.finRange m).flatMap fun i =>
    ((List.finRange m).filter (fun j => decide (i.val < j.val))).map fun j => (i, j)

/-- Membership in `orderedPairs m` characterizes strict pairs `i.val < j.val`. -/
theorem mem_orderedPairs {m : Nat} (p : Fin m × Fin m) : p ∈ orderedPairs m ↔ p.1.val < p.2.val := by
  rcases p with ⟨i, j⟩
  unfold orderedPairs
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
    decide_eq_true_eq, Prod.mk.injEq]
  exact ⟨fun ⟨i', j', hlt, h1, h2⟩ => h1 ▸ h2 ▸ hlt, fun hlt => ⟨i, j, hlt, rfl, rfl⟩⟩

/-- **Unordered Binary Pigeonhole Principle `BPHP_{2^l}^{2^l + 1}`:** clauses `C_{i,j}^a` indexed
strictly over unordered pairs `i < j` and all `a ∈ {0, 1}^l`. -/
def bphpCNF (l : Nat) : CNF (bphpNumVars l) :=
  (orderedPairs (2 ^ l + 1)).flatMap fun p => (allBitStrings l).map fun a => bphpClause l p.1 p.2 a

/-- Membership characterization of `bphpCNF l`. -/
theorem mem_bphpCNF {l : Nat} (c : Clause (bphpNumVars l)) :
    c ∈ bphpCNF l ↔ ∃ (i j : Fin (2 ^ l + 1)) (a : Fin l → Bool),
      i.val < j.val ∧ c = bphpClause l i j a := by
  unfold bphpCNF; rw [List.mem_flatMap]; constructor
  · rintro ⟨⟨i, j⟩, hp, hm⟩; rw [mem_orderedPairs] at hp; rw [List.mem_map] at hm
    rcases hm with ⟨a, _, rfl⟩; exact ⟨i, j, a, hp, rfl⟩
  · rintro ⟨i, j, a, hij, rfl⟩
    exact ⟨(i, j), (mem_orderedPairs (i, j)).mpr hij, List.mem_map.mpr ⟨a, mem_allBitStrings a, rfl⟩⟩

/-- For `l ≥ 1`, `bphpClause l i j a` uniquely determines `(i, j, a)`. -/
theorem bphpClause_injective {l : Nat} (hl : 0 < l)
    {i₁ j₁ i₂ j₂ : Fin (2 ^ l + 1)} {a₁ a₂ : Fin l → Bool}
    (heq : bphpClause l i₁ j₁ a₁ = bphpClause l i₂ j₂ a₂) :
    i₁ = i₂ ∧ j₁ = j₂ ∧ a₁ = a₂ := by
  have hflat : ∀ (xs : List (Fin l)),
      xs.flatMap (fun m => [(bphpVar l i₁ m, !(a₁ m)), (bphpVar l j₁ m, !(a₁ m))]) =
      xs.flatMap (fun m => [(bphpVar l i₂ m, !(a₂ m)), (bphpVar l j₂ m, !(a₂ m))]) →
      ∀ m ∈ xs, (bphpVar l i₁ m, !(a₁ m)) = (bphpVar l i₂ m, !(a₂ m)) ∧
        (bphpVar l j₁ m, !(a₁ m)) = (bphpVar l j₂ m, !(a₂ m)) := by
    intro xs hxs; induction xs with
    | nil => intro _ h; cases h
    | cons m rest ih =>
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.cons.injEq] at hxs
      intro m' hm'; exact (List.mem_cons.mp hm').elim (fun h => h ▸ ⟨hxs.1, hxs.2.1⟩) (ih hxs.2.2 m')
  have hmem := fun m => hflat (List.finRange l) heq m (List.mem_finRange m)
  refine ⟨(bphpVar_injective l (Prod.mk.inj (hmem ⟨0, hl⟩).1).1).1,
    (bphpVar_injective l (Prod.mk.inj (hmem ⟨0, hl⟩).2).1).1, funext fun m => ?_⟩
  have hm := (Prod.mk.inj (hmem m).1).2; cases h1 : a₁ m <;> cases h2 : a₂ m <;> simp_all

/-- For `l ≥ 1`, `bphpCNF l` contains no duplicate clauses. -/
theorem nodup_bphpCNF {l : Nat} (hl : 0 < l) : (bphpCNF l).Nodup := by
  unfold bphpCNF
  have hnp : (orderedPairs (2 ^ l + 1)).Nodup := by
    unfold orderedPairs; rw [List.nodup_flatMap]
    refine ⟨fun i _ => ((List.nodup_finRange _).filter _).map (fun _ _ h => (Prod.mk.inj h).2),
      List.Pairwise.imp (fun {i₁ i₂} hne p hp₁ hp₂ => ?_) (List.nodup_finRange _)⟩
    rw [List.mem_map] at hp₁ hp₂; rcases hp₁ with ⟨_, _, rfl⟩; rcases hp₂ with ⟨_, _, hEq⟩
    exact hne (Prod.mk.inj hEq).1.symm
  rw [List.nodup_flatMap]
  refine ⟨fun p _ => (nodup_allBitStrings l).map (fun _ _ h => (bphpClause_injective hl h).2.2),
    List.Pairwise.imp (fun {p₁ p₂} hne c hc₁ hc₂ => ?_) hnp⟩
  rw [List.mem_map] at hc₁ hc₂; rcases hc₁ with ⟨_, _, rfl⟩; rcases hc₂ with ⟨_, _, hEq⟩
  have hinj := bphpClause_injective hl hEq; exact hne (Prod.ext hinj.1.symm hinj.2.1.symm)

/-- Unsatisfiability of `bphpCNF l` for every `l`. -/
theorem bphpCNF_unsat (l : Nat) : ¬ IsSat (bphpCNF l) := by
  rintro ⟨x, hx⟩; simp only [evalCNF, List.all_eq_true] at hx
  have hinj : Function.Injective (rowVec x) := by
    intro i j hij; by_contra hne
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · rcases (evalClause_bphpClause l i j (rowVec x i) x).mp
        (hx _ ((mem_bphpCNF _).mpr ⟨i, j, rowVec x i, hlt, rfl⟩)) with h | h
      · exact h rfl
      · exact h hij.symm
    · rcases (evalClause_bphpClause l j i (rowVec x i) x).mp
        (hx _ ((mem_bphpCNF _).mpr ⟨j, i, rowVec x i, hgt, rfl⟩)) with h | h
      · exact h hij.symm
      · exact h rfl
  have hcard := Fintype.card_le_of_injective (rowVec x) hinj
  simp [Fintype.card_fin, Fintype.card_pi] at hcard

/-- Existence of an explicit bijection between two finsets of equal cardinality. -/
theorem exists_bij_of_card_eq {α β : Type} [DecidableEq α] [DecidableEq β] [Inhabited β]
    (s : Finset α) (t : Finset β) (hcard : s.card = t.card) :
    ∃ f : α → β, (∀ a ∈ s, f a ∈ t) ∧ Set.InjOn f s ∧ ∀ b ∈ t, ∃ a ∈ s, f a = b := by
  classical
  rcases Fintype.card_eq.mp (by simp [hcard] : Fintype.card s = Fintype.card t) with ⟨e⟩
  refine ⟨fun a => if h : a ∈ s then (e ⟨a, h⟩).val else default,
    fun a ha => by simp only [ha, ↓reduceDIte]; exact (e ⟨a, ha⟩).property,
    fun a₁ ha₁ a₂ ha₂ heq' => by
      have ha₁' : a₁ ∈ s := Finset.mem_coe.mp ha₁
      have ha₂' : a₂ ∈ s := Finset.mem_coe.mp ha₂
      dsimp only at heq'
      simp only [ha₁', ha₂', ↓reduceDIte] at heq'
      exact congrArg Subtype.val (e.injective (Subtype.ext heq')),
    fun b hb => ⟨(e.symm ⟨b, hb⟩).val, (e.symm ⟨b, hb⟩).property, by
      simp only [(e.symm ⟨b, hb⟩).property, ↓reduceDIte]
      exact congrArg Subtype.val (e.apply_symm_apply ⟨b, hb⟩)⟩⟩

/-- **Strict-Subset Satisfiability of Unordered `BPHP`:** Every subset `C` of `bphpCNF l` (`l ≥ 1`)
missing a single clause `bphpClause l i₀ j₀ a₀` (`i₀ < j₀`) is satisfiable. -/
theorem bphpCNF_strict_subset_sat {l : Nat} (hl : 0 < l) {C : CNF (bphpNumVars l)}
    (hsub : ∀ c ∈ C, c ∈ bphpCNF l) {i₀ j₀ : Fin (2 ^ l + 1)} {a₀ : Fin l → Bool}
    (hij : i₀.val < j₀.val) (hmiss : bphpClause l i₀ j₀ a₀ ∉ C) : IsSat C := by
  classical
  let remRows : Finset (Fin (2 ^ l + 1)) := (Finset.univ.erase i₀).erase j₀
  let remStrs : Finset (Fin l → Bool) := Finset.univ.erase a₀
  have hne_ij : j₀ ≠ i₀ := fun h => by subst h; omega
  have hcard : remRows.card = remStrs.card := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne_ij, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_pi]; simp
  rcases exists_bij_of_card_eq remRows remStrs hcard with ⟨f, hmem, hinj, _⟩
  let rows : Fin (2 ^ l + 1) → Fin l → Bool := fun r => if r ∈ remRows then f r else a₀
  refine ⟨assignOfRows hl rows, ?_⟩
  simp only [evalCNF, List.all_eq_true]; intro c hc
  rcases (mem_bphpCNF c).mp (hsub c hc) with ⟨i, j, a, hij', rfl⟩
  rw [evalClause_bphpClause, rowVec_assignOfRows, rowVec_assignOfRows]
  have hne_of_rows : rows i ≠ rows j → rows i ≠ a ∨ rows j ≠ a := fun h =>
    if hia : rows i = a then Or.inr (fun hja => h (hia.trans hja.symm)) else Or.inl hia
  by_cases hi : i ∈ remRows <;> by_cases hj : j ∈ remRows
  · exact hne_of_rows (by simp only [rows, hi, hj, ↓reduceIte]; intro h; have := hinj hi hj h; subst this; omega)
  · exact hne_of_rows (by simp only [rows, hi, hj, ↓reduceIte]; exact (Finset.mem_erase.mp (hmem i hi)).1)
  · exact hne_of_rows (by simp only [rows, hi, hj, ↓reduceIte]; exact Ne.symm (Finset.mem_erase.mp (hmem j hj)).1)
  · have hpair : i = i₀ ∧ j = j₀ := by
      have hi' : i = i₀ ∨ i = j₀ := by
        by_contra h; push Not at h
        exact hi (Finset.mem_erase.mpr ⟨h.2, Finset.mem_erase.mpr ⟨h.1, Finset.mem_univ _⟩⟩)
      have hj' : j = i₀ ∨ j = j₀ := by
        by_contra h; push Not at h
        exact hj (Finset.mem_erase.mpr ⟨h.2, Finset.mem_erase.mpr ⟨h.1, Finset.mem_univ _⟩⟩)
      rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl <;> first | exact ⟨rfl, rfl⟩ | omega
    rcases hpair with ⟨rfl, rfl⟩
    exact Or.inl (by simp only [rows, hi, ↓reduceIte]; intro h; subst h; exact hmiss hc)

/-- Any `Finset` of cardinality `≤ |t|` admits an injection into `t`. -/
theorem exists_inj_of_card_le {α β : Type} [DecidableEq α] [DecidableEq β] [Inhabited β]
    (s : Finset α) (t : Finset β) (hle : s.card ≤ t.card) :
    ∃ f : α → β, (∀ a ∈ s, f a ∈ t) ∧ Set.InjOn f s := by
  rcases Finset.exists_subset_card_eq hle with ⟨t', ht'sub, ht'card⟩
  rcases exists_bij_of_card_eq s t' ht'card.symm with ⟨f, hmem, hinj, _⟩
  exact ⟨f, fun a ha => ht'sub (hmem a ha), hinj⟩

/-- Enumerates any finite set `S` in strictly increasing order of an injective rank `rk : α → Nat`. -/
theorem exists_strictMono_enum {α : Type} [DecidableEq α] (S : Finset α) (rk : α → Nat)
    (hinj : Set.InjOn rk S) :
    ∃ f : Fin S.card → α, (∀ i, f i ∈ S) ∧ (∀ a ∈ S, ∃ i, f i = a) ∧
      (∀ i j : Fin S.card, i.val < j.val → rk (f i) < rk (f j)) := by
  classical
  induction hcard : S.card generalizing S with
  | zero =>
    have hem : S = ∅ := Finset.card_eq_zero.mp hcard
    exact ⟨Fin.elim0, fun i => i.elim0, (fun a ha => by rw [hem] at ha; cases ha), fun i _ _ => i.elim0⟩
  | succ k ih =>
    rcases Finset.exists_min_image S rk (Finset.card_pos.mp (by omega)) with ⟨a₀, ha₀S, hmin⟩
    have her : (S.erase a₀).card = k := by rw [Finset.card_erase_of_mem ha₀S, hcard]; simp
    rcases ih (S.erase a₀) (hinj.mono (Finset.erase_subset a₀ S)) her with ⟨g, hgm, hgs, hgm'⟩
    refine ⟨Fin.cases a₀ g, fun i => Fin.cases ha₀S (fun j => Finset.erase_subset _ _ (hgm j)) i, fun a ha => ?_,
      fun i j hij => ?_⟩
    · by_cases h : a = a₀
      · exact ⟨0, h.symm⟩
      · rcases hgs a (Finset.mem_erase.mpr ⟨h, ha⟩) with ⟨j, hj⟩; exact ⟨j.succ, hj⟩
    · refine Fin.cases (fun j hij => Fin.cases (fun h => by simp at h) (fun j' _ => by
        have hm := hgm j'; have := hmin (g j') (Finset.erase_subset _ _ hm)
        have hne : rk a₀ ≠ rk (g j') := fun h =>
          (Finset.mem_erase.mp hm).1 (hinj ha₀S (Finset.erase_subset _ _ hm) h).symm
        simp only [Fin.cases_zero, Fin.cases_succ]; omega) j hij)
        (fun i' j hij => Fin.cases (fun h => by simp at h) (fun j' h => hgm' i' j' (by simpa using h)) j hij) i j hij

/-- Set of columns `j : Fin l` in row `i` whose `BPHP` variable belongs to `Z`. -/
def rowZCols {l : Nat} (Z : Finset (Fin (bphpNumVars l))) (i : Fin (2 ^ l + 1)) : Finset (Fin l) :=
  Finset.univ.filter fun j => bphpVar l i j ∈ Z

/-- Set of rows containing at least one variable from `Z`. -/
def zRows {l : Nat} (Z : Finset (Fin (bphpNumVars l))) : Finset (Fin (2 ^ l + 1)) :=
  Finset.univ.filter fun i => (rowZCols Z i).Nonempty

/-- Set of rows containing no variables from `Z`. -/
def nonZRows {l : Nat} (Z : Finset (Fin (bphpNumVars l))) : Finset (Fin (2 ^ l + 1)) :=
  Finset.univ \ zRows Z

/-- Membership characterization of `nonZRows Z`. -/
theorem mem_nonZRows {l : Nat} {Z : Finset (Fin (bphpNumVars l))} {i : Fin (2 ^ l + 1)} :
    i ∈ nonZRows Z ↔ ∀ j : Fin l, bphpVar l i j ∉ Z := by
  simp [nonZRows, zRows, rowZCols, Finset.Nonempty]

/-- Symmetric predicate asserting that `C` contains the unordered `BPHP` clause forbidding `X_i = X_j = a`. -/
def hasBPHPClause {l : Nat} (C : CNF (bphpNumVars l)) (i j : Fin (2 ^ l + 1)) (a : Fin l → Bool) : Prop :=
  (i.val < j.val ∧ bphpClause l i j a ∈ C) ∨ (j.val < i.val ∧ bphpClause l j i a ∈ C)

/-- Symmetry of `hasBPHPClause`. -/
theorem hasBPHPClause_symm {l : Nat} {C : CNF (bphpNumVars l)} {i j : Fin (2 ^ l + 1)} {a : Fin l → Bool} :
    hasBPHPClause C i j a ↔ hasBPHPClause C j i a := Or.comm

/-- Any assignment setting rows `i` and `j` both to `a` falsifies `C` when `hasBPHPClause C i j a`. -/
theorem evalCNF_false_of_hasBPHPClause {l : Nat} {C : CNF (bphpNumVars l)} {i j : Fin (2 ^ l + 1)}
    {a : Fin l → Bool} (hC : hasBPHPClause C i j a) {x : Fin (bphpNumVars l) → Bool}
    (hi : rowVec x i = a) (hj : rowVec x j = a) : evalCNF C x = false := by
  cases he : evalCNF C x with
  | false => rfl
  | true =>
    simp only [evalCNF, List.all_eq_true] at he
    rcases hC with ⟨_, hm⟩ | ⟨_, hm⟩
    · rcases (evalClause_bphpClause l i j a x).mp (he _ hm) with h | h <;> exact False.elim (h (by assumption))
    · rcases (evalClause_bphpClause l j i a x).mp (he _ hm) with h | h <;> exact False.elim (h (by assumption))

/-- If both rows `i, j` are outside `zRows Z`, `hasBPHPClause C i j a` falsifies `existSet Z (evalCNF C)`. -/
theorem existSet_bphp_false_of_nonZ {l : Nat} {Z : Finset (Fin (bphpNumVars l))}
    {C : CNF (bphpNumVars l)} {i j : Fin (2 ^ l + 1)} {a : Fin l → Bool}
    (hC : hasBPHPClause C i j a) (hiZ : i ∈ nonZRows Z) (hjZ : j ∈ nonZRows Z)
    {x : Fin (bphpNumVars l) → Bool} (hi : rowVec x i = a) (hj : rowVec x j = a) :
    existSet Z (evalCNF C) x = false := by
  cases he : existSet Z (evalCNF C) x with
  | false => rfl
  | true =>
    rcases (existSet_eq_true_iff Z (evalCNF C) x).mp he with ⟨w, hag, hw⟩
    have hwi : rowVec w i = a := funext fun m => (hag _ (mem_nonZRows.mp hiZ m)).trans (congrFun hi m)
    have hwj : rowVec w j = a := funext fun m => (hag _ (mem_nonZRows.mp hjZ m)).trans (congrFun hj m)
    have hfl := evalCNF_false_of_hasBPHPClause hC hwi hwj; rw [hw] at hfl; cases hfl

/-- If every pair of distinct rows mapped to the same string `a` is omitted from `C ⊆ bphpCNF l`,
then `assignOfRows hl rows` satisfies `C`. -/
theorem evalCNF_true_of_row_collisions_omitted {l : Nat} (hl : 0 < l) {C : CNF (bphpNumVars l)}
    (hsub : ∀ c ∈ C, c ∈ bphpCNF l) (rows : Fin (2 ^ l + 1) → Fin l → Bool)
    (hcol : ∀ p q : Fin (2 ^ l + 1), p ≠ q → rows p = rows q → ¬ hasBPHPClause C p q (rows p)) :
    evalCNF C (assignOfRows hl rows) = true := by
  simp only [evalCNF, List.all_eq_true]; intro c hc
  rcases (mem_bphpCNF c).mp (hsub c hc) with ⟨i, j, a, hij, rfl⟩
  rw [evalClause_bphpClause, rowVec_assignOfRows, rowVec_assignOfRows]
  by_cases hi : rows i = a
  · right; intro hj; exact hcol i j (fun h => by subst h; omega) (hi.trans hj.symm) (Or.inl ⟨hij, hi.symm ▸ hc⟩)
  · exact Or.inl hi

/-- Any partial row map on `Assigned` containing `i₀ ≠ j₀` with `f i₀ = f j₀` whose collisions
inside `Assigned` are all omitted from `C ⊆ bphpCNF l` extends to a satisfying assignment of `C`. -/
theorem extend_rows_sat_of_dup_pair {l : Nat} (hl : 0 < l) {C : CNF (bphpNumVars l)}
    (hsub : ∀ c ∈ C, c ∈ bphpCNF l) (Assigned : Finset (Fin (2 ^ l + 1)))
    {i₀ j₀ : Fin (2 ^ l + 1)} (hi₀ : i₀ ∈ Assigned) (hj₀ : j₀ ∈ Assigned) (hne_ij : i₀ ≠ j₀)
    (f : Fin (2 ^ l + 1) → Fin l → Bool) (hf_ij : f i₀ = f j₀)
    (hcol : ∀ p ∈ Assigned, ∀ q ∈ Assigned, p ≠ q → f p = f q → ¬ hasBPHPClause C p q (f p)) :
    ∃ rows : Fin (2 ^ l + 1) → Fin l → Bool,
      (∀ r ∈ Assigned, rows r = f r) ∧ evalCNF C (assignOfRows hl rows) = true := by
  classical
  have himg_eq : Assigned.image f = (Assigned.erase j₀).image f := by
    ext s; simp only [Finset.mem_image, Finset.mem_erase]; constructor
    · rintro ⟨r, hr, rfl⟩; by_cases hrj : r = j₀
      · exact ⟨i₀, ⟨hne_ij, hi₀⟩, hrj ▸ hf_ij⟩
      · exact ⟨r, ⟨hrj, hr⟩, rfl⟩
    · rintro ⟨r, ⟨_, hr⟩, rfl⟩; exact ⟨r, hr, rfl⟩
  have himg_le : (Assigned.image f).card ≤ Assigned.card - 1 :=
    himg_eq ▸ Nat.le_trans Finset.card_image_le (by rw [Finset.card_erase_of_mem hj₀])
  have hAss_ge : 1 ≤ Assigned.card := Finset.card_pos.mpr ⟨i₀, hi₀⟩
  have hcard : (Finset.univ \ Assigned).card ≤ (Finset.univ \ Assigned.image f).card := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Assigned)
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (Assigned.image f))
    have : (Finset.univ : Finset (Fin (2 ^ l + 1))).card = 2 ^ l + 1 := by simp
    have : (Finset.univ : Finset (Fin l → Bool)).card = 2 ^ l := by rw [Finset.card_univ, Fintype.card_pi]; simp
    omega
  rcases exists_inj_of_card_le (Finset.univ \ Assigned) (Finset.univ \ Assigned.image f) hcard with ⟨g, hmem, hinj⟩
  have hdisj : ∀ u ∈ Assigned, ∀ v ∉ Assigned, f u ≠ g v := fun u hu v hv h =>
    (Finset.mem_sdiff.mp (hmem v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩))).2
      (Finset.mem_image.mpr ⟨u, hu, h⟩)
  refine ⟨fun r => if r ∈ Assigned then f r else g r, fun r hr => by simp [hr],
    evalCNF_true_of_row_collisions_omitted hl hsub _ fun p q hne heq => ?_⟩
  by_cases hp : p ∈ Assigned <;> by_cases hq : q ∈ Assigned <;> simp only [hp, hq, ↓reduceIte] at heq ⊢
  · exact hcol p hp q hq hne heq
  · exact False.elim (hdisj p hp q hq heq)
  · exact False.elim (hdisj q hq p hp heq.symm)
  · exact False.elim (hne (hinj (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hp⟩)
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hq⟩) heq))

end PNP.ItsyksonO24SymbolicSATModelCore
