/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Vector.Basic
import PNP.INW94SpectralExpanderCore

/-!
# The recursive INW generator and its one-step composition lemma

This module sets up the combinatorial objects of Impagliazzo, Nisan, and Wigderson,
*Pseudorandomness for network algorithms* (STOC 1994, `doi:10.1145/195058.195190`).

## Objects

* `Word Sym k`: strings of `2 ^ k` symbols, stored as balanced binary trees. `Word.toVector` is a
  bijection onto `List.Vector Sym (2 ^ k)` (`Word.toVector_bijective`), so the uniform
  distribution on `Word Sym k` is the uniform distribution on strings of length `2 ^ k`.
* `Prog w Sym k`: layered read-once branching programs of width `w` and length `2 ^ k`. Layer `t`
  is an arbitrary transition function `Fin w → Sym → Fin w`. `run` evaluates a program and agrees
  with the usual left-to-right evaluation `runList` of the layer list (`run_eq_runList`). Every
  list of `2 ^ k` layers is the layer list of some program (`Word.exists_of_list`).
* `transMat P x`: the `0/1` transition matrix of `P` on input `x`. Matrices multiply under
  concatenation (`transMat_succ`).
* `INWTower Sym Lab`: a sequence of graphs, where the level-`k` graph lives on the level-`k` seed
  set `Seed Sym Lab k` with labels `Lab k`, together with mixing parameters `lam k`.
* `inwGen`: the INW generator
  `inwGen 0 x = x` and `inwGen (k + 1) (z, e) = (inwGen k z, inwGen k (Γ_k z e))`.
* `Protocol X Y n`: deterministic two-party protocols that exchange at most `n` bits.

## Main results

* `inw_one_step_error`: the INW composition lemma. Let `A, B : X → Matrix (Fin w) (Fin w) ℝ` be
  families of stochastic matrices and let `Γ` be a graph on `X` with the `lam`-mixing property.
  Then, in the max-row `L₁` norm,
  `‖𝔼_{x,e} A(x) B(Γ(x, e)) - (𝔼 A)(𝔼 B)‖ ≤ lam * w`.
  The proof applies the Expander Mixing Lemma entrywise and then Cauchy–Schwarz over the `w²`
  pairs (middle state, end state); no other matrix-norm facts are used.
* `inw_two_party_protocol`: INW's two-party lemma. A random edge `(x, Γ(x, e))` of a
  `lam`-mixing graph fools every `n`-bit deterministic two-party protocol within `lam * √(2 ^ n)`.
-/

namespace PNP.INW94RecursiveGeneratorCore

open Finset PNP.INW94SpectralExpanderCore

section Words

variable (Sym : Type)

/-- Strings of `2 ^ k` symbols, stored as balanced binary trees: a level-`k + 1` word is a pair
of level-`k` words (left half, right half). -/
def Word : ℕ → Type
  | 0 => Sym
  | k + 1 => Word k × Word k

/-- Words over a finite alphabet form a finite type. -/
instance Word.instFintype [Fintype Sym] : (k : ℕ) → Fintype (Word Sym k)
  | 0 => inferInstanceAs (Fintype Sym)
  | k + 1 =>
    haveI := Word.instFintype k
    inferInstanceAs (Fintype (Word Sym k × Word Sym k))

/-- Words over an inhabited alphabet are inhabited. -/
instance Word.instNonempty [Nonempty Sym] : (k : ℕ) → Nonempty (Word Sym k)
  | 0 => inferInstanceAs (Nonempty Sym)
  | k + 1 =>
    haveI := Word.instNonempty k
    inferInstanceAs (Nonempty (Word Sym k × Word Sym k))

/-- Words over an alphabet with decidable equality have decidable equality. -/
instance Word.instDecEq [DecidableEq Sym] : (k : ℕ) → DecidableEq (Word Sym k)
  | 0 => inferInstanceAs (DecidableEq Sym)
  | k + 1 =>
    haveI := Word.instDecEq k
    inferInstanceAs (DecidableEq (Word Sym k × Word Sym k))

variable {Sym}

/-- The flat left-to-right symbol list of a word. -/
def Word.toList : {k : ℕ} → Word Sym k → List Sym
  | 0, x => [x]
  | k + 1, x => Word.toList (k := k) (x : Word Sym k × Word Sym k).1 ++
      Word.toList (k := k) (x : Word Sym k × Word Sym k).2

/-- A level-`k` word has exactly `2 ^ k` symbols. -/
theorem Word.toList_length : {k : ℕ} → (x : Word Sym k) → (Word.toList x).length = 2 ^ k
  | 0, _ => rfl
  | k + 1, x => by
    simp only [Word.toList, List.length_append, Word.toList_length, pow_succ]
    ring

/-- Flattening is injective. -/
theorem Word.toList_injective : {k : ℕ} → Function.Injective (Word.toList (Sym := Sym) (k := k))
  | 0, _, _, h => List.singleton_inj.mp h
  | k + 1, x, y, h => by
    obtain ⟨x1, x2⟩ := (x : Word Sym k × Word Sym k)
    obtain ⟨y1, y2⟩ := (y : Word Sym k × Word Sym k)
    simp only [Word.toList] at h
    have hl : (Word.toList x1).length = (Word.toList y1).length := by
      rw [Word.toList_length, Word.toList_length]
    obtain ⟨h1, h2⟩ := List.append_inj h hl
    rw [Word.toList_injective h1, Word.toList_injective h2]

/-- Every list of `2 ^ k` symbols is the flattening of a level-`k` word. -/
theorem Word.exists_of_list : (k : ℕ) → (l : List Sym) → l.length = 2 ^ k →
    ∃ x : Word Sym k, Word.toList x = l
  | 0, l, h => by
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp h
    exact ⟨a, rfl⟩
  | k + 1, l, h => by
    have h1 : (l.take (2 ^ k)).length = 2 ^ k := by
      rw [List.length_take, h, pow_succ]
      omega
    have h2 : (l.drop (2 ^ k)).length = 2 ^ k := by
      rw [List.length_drop, h, pow_succ]
      omega
    obtain ⟨x1, hx1⟩ := Word.exists_of_list k _ h1
    obtain ⟨x2, hx2⟩ := Word.exists_of_list k _ h2
    refine ⟨((x1, x2) : Word Sym k × Word Sym k), ?_⟩
    show Word.toList x1 ++ Word.toList x2 = l
    rw [hx1, hx2, List.take_append_drop]

/-- A word as a vector of `2 ^ k` symbols. -/
def Word.toVector {k : ℕ} (x : Word Sym k) : List.Vector Sym (2 ^ k) :=
  ⟨Word.toList x, Word.toList_length x⟩

/-- `Word.toVector` is a bijection between level-`k` words and strings of length `2 ^ k`. -/
theorem Word.toVector_bijective (k : ℕ) : Function.Bijective (Word.toVector (Sym := Sym) (k := k)) := by
  refine ⟨fun x y h => Word.toList_injective (congrArg Subtype.val h), fun v => ?_⟩
  obtain ⟨x, hx⟩ := Word.exists_of_list k v.1 v.2
  exact ⟨x, Subtype.ext hx⟩

/-- There are `|Sym| ^ (2 ^ k)` words of level `k`. -/
theorem Word.card [Fintype Sym] (k : ℕ) :
    Fintype.card (Word Sym k) = Fintype.card Sym ^ (2 ^ k) := by
  rw [Fintype.card_of_bijective (Word.toVector_bijective k), card_vector]

/-- The uniform average over words equals the uniform average over strings of length `2 ^ k`:
the word model has exactly the uniform input distribution. -/
theorem avg_word_eq_avg_vector [Fintype Sym] (k : ℕ) (f : List.Vector Sym (2 ^ k) → ℝ) :
    avg (fun x : Word Sym k => f (Word.toVector x)) = avg f := by
  unfold avg
  rw [Fintype.card_of_bijective (Word.toVector_bijective k)]
  congr 1
  exact Function.Bijective.sum_comp (Word.toVector_bijective k) f

end Words

section Programs

variable {Sym : Type}

/-- One layer of a width-`w` branching program: the next state as a function of the current
state and the symbol read. -/
abbrev Layer (w : ℕ) (Sym : Type) : Type := Fin w → Sym → Fin w

/-- A layered read-once branching program of width `w` and length `2 ^ k`: a balanced tree of
`2 ^ k` layers. Layer `t` reads input symbol `t`. -/
abbrev Prog (w : ℕ) (Sym : Type) (k : ℕ) : Type := Word (Layer w Sym) k

/-- The final state reached by running program `P` from state `s` on input `x`. -/
def run {w : ℕ} : {k : ℕ} → Prog w Sym k → Fin w → Word Sym k → Fin w
  | 0, P, s, x => (P : Layer w Sym) s (x : Sym)
  | k + 1, P, s, x =>
    run (k := k) (P : Prog w Sym k × Prog w Sym k).2
      (run (k := k) (P : Prog w Sym k × Prog w Sym k).1 s (x : Word Sym k × Word Sym k).1)
      (x : Word Sym k × Word Sym k).2

/-- Left-to-right evaluation of a list of layers on a list of symbols. -/
def runList {w : ℕ} : List (Layer w Sym) → Fin w → List Sym → Fin w
  | δ :: ds, s, a :: as => runList ds (δ s a) as
  | [], s, _ => s
  | _ :: _, s, [] => s

/-- Running a concatenation of layers on a concatenation of inputs of matching length. -/
theorem runList_append {w : ℕ} :
    (l₁ : List (Layer w Sym)) → (l₂ : List (Layer w Sym)) → (s : Fin w) →
      (x₁ x₂ : List Sym) → l₁.length = x₁.length →
      runList (l₁ ++ l₂) s (x₁ ++ x₂) = runList l₂ (runList l₁ s x₁) x₂
  | [], _, _, [], _, _ => rfl
  | [], _, _, _ :: _, _, h => by simp at h
  | _ :: _, _, _, [], _, h => by simp at h
  | δ :: ds, l₂, s, a :: as, x₂, h => by
    simp only [List.cons_append, runList]
    exact runList_append ds l₂ (δ s a) as x₂ (by simpa using h)

/-- The tree evaluation `run` agrees with the usual left-to-right evaluation of the layer list:
`Prog` is exactly the class of width-`w`, length-`2 ^ k` layered read-once branching programs. -/
theorem run_eq_runList {w : ℕ} : {k : ℕ} → (P : Prog w Sym k) → (s : Fin w) → (x : Word Sym k) →
    run P s x = runList (Word.toList P) s (Word.toList x)
  | 0, _, _, _ => rfl
  | k + 1, P, s, x => by
    obtain ⟨P1, P2⟩ := (P : Prog w Sym k × Prog w Sym k)
    obtain ⟨x1, x2⟩ := (x : Word Sym k × Word Sym k)
    show run P2 (run P1 s x1) x2 = runList (Word.toList P1 ++ Word.toList P2) s
      (Word.toList x1 ++ Word.toList x2)
    rw [runList_append _ _ _ _ _ (by rw [Word.toList_length, Word.toList_length]),
      run_eq_runList P1, run_eq_runList P2]

/-- The `0/1` transition matrix of a program on a fixed input: entry `(s, t)` is `1` iff `P`
moves from `s` to `t` on `x`. -/
def transMat {w k : ℕ} (P : Prog w Sym k) (x : Word Sym k) : Matrix (Fin w) (Fin w) ℝ :=
  fun s t => if run P s x = t then 1 else 0

/-- Transition matrices multiply under concatenation of programs and inputs. -/
theorem transMat_succ {w k : ℕ} (P1 P2 : Prog w Sym k) (x1 x2 : Word Sym k) :
    transMat (k := k + 1) ((P1, P2) : Prog w Sym k × Prog w Sym k)
        ((x1, x2) : Word Sym k × Word Sym k) = transMat P1 x1 * transMat P2 x2 := by
  ext s t
  simp only [transMat, Matrix.mul_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  rfl

end Programs

section MatrixNorms

variable {w : ℕ}

/-- The max-row `L₁` bound `‖M‖_{∞→∞} ≤ ε`: every row of `M` has absolute sum at most `ε`. For a
difference of two stochastic matrices this bounds the total variation between the end-state
distributions from every start state. -/
def RowL1Le (M : Matrix (Fin w) (Fin w) ℝ) (ε : ℝ) : Prop :=
  ∀ s, ∑ t, |M s t| ≤ ε

/-- A row-stochastic matrix: nonnegative entries and unit row sums. -/
def IsStochastic (M : Matrix (Fin w) (Fin w) ℝ) : Prop :=
  (∀ s t, 0 ≤ M s t) ∧ ∀ s, ∑ t, M s t = 1

/-- Entries of a stochastic matrix are at most `1`. -/
theorem IsStochastic.le_one {M : Matrix (Fin w) (Fin w) ℝ} (hM : IsStochastic M) (s t : Fin w) :
    M s t ≤ 1 := by
  rw [← hM.2 s]
  exact Finset.single_le_sum (fun t _ => hM.1 s t) (Finset.mem_univ t)

/-- A stochastic matrix has max-row `L₁` norm `1`. -/
theorem IsStochastic.rowL1 {M : Matrix (Fin w) (Fin w) ℝ} (hM : IsStochastic M) : RowL1Le M 1 := by
  intro s
  rw [← hM.2 s]
  exact le_of_eq (Finset.sum_congr rfl fun t _ => abs_of_nonneg (hM.1 s t))

/-- The max-row `L₁` norm is submultiplicative. -/
theorem RowL1Le.mul {X Y : Matrix (Fin w) (Fin w) ℝ} {a b : ℝ} (hX : RowL1Le X a)
    (hY : RowL1Le Y b) (hb : 0 ≤ b) : RowL1Le (X * Y) (a * b) := by
  intro s
  calc ∑ t, |(X * Y) s t| ≤ ∑ t, ∑ m, |X s m| * |Y m t| := by
        refine Finset.sum_le_sum fun t _ => ?_
        rw [Matrix.mul_apply]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        exact Finset.sum_congr rfl fun m _ => abs_mul _ _
    _ = ∑ m, |X s m| * ∑ t, |Y m t| := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun m _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ m, |X s m| * b :=
        Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (hY m) (abs_nonneg _)
    _ = (∑ m, |X s m|) * b := (Finset.sum_mul _ _ _).symm
    _ ≤ a * b := mul_le_mul_of_nonneg_right (hX s) hb

/-- The max-row `L₁` norm is subadditive. -/
theorem RowL1Le.add {X Y : Matrix (Fin w) (Fin w) ℝ} {a b : ℝ} (hX : RowL1Le X a)
    (hY : RowL1Le Y b) : RowL1Le (X + Y) (a + b) := by
  intro s
  calc ∑ t, |(X + Y) s t| ≤ ∑ t, (|X s t| + |Y s t|) :=
        Finset.sum_le_sum fun t _ => abs_add_le _ _
    _ = ∑ t, |X s t| + ∑ t, |Y s t| := Finset.sum_add_distrib
    _ ≤ a + b := add_le_add (hX s) (hY s)

/-- The max-row `L₁` bound is monotone in the bound. -/
theorem RowL1Le.mono {X : Matrix (Fin w) (Fin w) ℝ} {a b : ℝ} (hX : RowL1Le X a) (hab : a ≤ b) :
    RowL1Le X b := fun s => (hX s).trans hab

/-- The entrywise average of a family of matrices indexed by a finite type. -/
noncomputable def avgMat {X : Type} [Fintype X] (A : X → Matrix (Fin w) (Fin w) ℝ) :
    Matrix (Fin w) (Fin w) ℝ :=
  fun s t => avg (fun x => A x s t)

/-- Averages of stochastic matrices are stochastic. -/
theorem avgMat_stochastic {X : Type} [Fintype X] [Nonempty X]
    {A : X → Matrix (Fin w) (Fin w) ℝ} (hA : ∀ x, IsStochastic (A x)) :
    IsStochastic (avgMat A) := by
  refine ⟨fun s t => avg_nonneg fun x => (hA x).1 s t, fun s => ?_⟩
  simp only [avgMat]
  rw [← avg_sum]
  simp only [(hA _).2 s]
  exact avg_const 1

/-- The average over a product of a product of independent matrix families factors:
`𝔼_{(x, y)} A(x) B(y) = (𝔼 A)(𝔼 B)`. -/
theorem avgMat_prod_mul {X Y : Type} [Fintype X] [Fintype Y]
    (A : X → Matrix (Fin w) (Fin w) ℝ) (B : Y → Matrix (Fin w) (Fin w) ℝ) :
    avgMat (fun p : X × Y => A p.1 * B p.2) = avgMat A * avgMat B := by
  ext s t
  simp only [avgMat, Matrix.mul_apply]
  rw [avg_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [avg_prod]
  simp only [avg_const_mul]
  rw [avg_mul_const]

/-- Transition matrices are stochastic. -/
theorem transMat_stochastic {Sym : Type} {k : ℕ} (P : Prog w Sym k) (x : Word Sym k) :
    IsStochastic (transMat P x) := by
  refine ⟨fun s t => by unfold transMat; split_ifs <;> norm_num, fun s => ?_⟩
  simp [transMat]

end MatrixNorms

section OneStep

variable {w : ℕ}

/-- The expected product `𝔼_{x, e} A(x) B(Γ(x, e))` over a uniformly random edge of `G`. -/
noncomputable def edgeMat {X L : Type} [Fintype X] [Fintype L] (G : LabelledGraph X L)
    (A B : X → Matrix (Fin w) (Fin w) ℝ) : Matrix (Fin w) (Fin w) ℝ :=
  fun s t => avg (fun x => avg (fun e => (A x * B (G.nbr x e)) s t))

/-- For a function with values in `[0, 1]`, the second moment is at most the first. -/
theorem avg_sq_le_avg_of_unit {X : Type} [Fintype X] {f : X → ℝ} (h0 : ∀ x, 0 ≤ f x)
    (h1 : ∀ x, f x ≤ 1) : avg (fun x => f x ^ 2) ≤ avg f :=
  avg_mono fun x => by nlinarith [h0 x, h1 x]

/-- **INW composition lemma** (`inw_one_step_error`). Let `A, B` be families of stochastic
`w × w` matrices indexed by the vertices of a graph `G` with the `lam`-mixing property. Replacing
an independent pair of vertices by a uniformly random edge changes the expected product by at
most `lam * w` in the max-row `L₁` norm:
`‖𝔼_{x, e} A(x) B(Γ(x, e)) - (𝔼 A)(𝔼 B)‖_{∞→∞} ≤ lam * w`. -/
theorem inw_one_step_error {X L : Type} [Fintype X] [Fintype L] [Nonempty X]
    {G : LabelledGraph X L} {lam : ℝ} (hG : HasMixing G lam) (hlam : 0 ≤ lam)
    (A B : X → Matrix (Fin w) (Fin w) ℝ) (hA : ∀ x, IsStochastic (A x))
    (hB : ∀ x, IsStochastic (B x)) :
    RowL1Le (edgeMat G A B - avgMat A * avgMat B) (lam * w) := by
  intro s
  set q : Fin w → ℝ := fun m => avg (fun x => A x s m) with hq
  set p : Fin w → Fin w → ℝ := fun m t => avg (fun y => B y m t) with hp
  have hq0 : ∀ m, 0 ≤ q m := fun m => avg_nonneg fun x => (hA x).1 s m
  have hp0 : ∀ m t, 0 ≤ p m t := fun m t => avg_nonneg fun y => (hB y).1 m t
  have hqsum : ∑ m, q m = 1 := (avgMat_stochastic hA).2 s
  have hpsum : ∀ m, ∑ t, p m t = 1 := fun m => (avgMat_stochastic hB).2 m
  have hterm : ∀ t, |(edgeMat G A B - avgMat A * avgMat B) s t|
      ≤ lam * ∑ m, √(q m) * √(p m t) := by
    intro t
    have e : (edgeMat G A B - avgMat A * avgMat B) s t
        = ∑ m, (avg (fun x => avg (fun e => A x s m * B (G.nbr x e) m t)) - q m * p m t) := by
      simp only [Matrix.sub_apply, edgeMat, avgMat, Matrix.mul_apply, Finset.sum_sub_distrib,
        avg_sum, hq, hp]
    rw [e, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => ?_)
    refine (hG (fun x => A x s m) (fun y => B y m t)).trans ?_
    rw [mul_assoc]
    gcongr
    · exact avg_sq_le_avg_of_unit (fun x => (hA x).1 s m) (fun x => (hA x).le_one s m)
    · exact avg_sq_le_avg_of_unit (fun y => (hB y).1 m t) (fun y => (hB y).le_one m t)
  have h1 : ∑ x : Fin w × Fin w, q x.2 = w := by
    rw [Fintype.sum_prod_type]
    simp [hqsum]
  have h2 : ∑ x : Fin w × Fin w, p x.2 x.1 = w := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp [hpsum]
  calc ∑ t, |(edgeMat G A B - avgMat A * avgMat B) s t|
      ≤ ∑ t, lam * ∑ m, √(q m) * √(p m t) := Finset.sum_le_sum fun t _ => hterm t
    _ = lam * ∑ x : Fin w × Fin w, √(q x.2) * √(p x.2 x.1) := by
        rw [← Finset.mul_sum, Fintype.sum_prod_type]
    _ ≤ lam * (√(∑ x : Fin w × Fin w, q x.2) * √(∑ x : Fin w × Fin w, p x.2 x.1)) := by
        gcongr
        exact Real.sum_sqrt_mul_sqrt_le _ (fun x => hq0 _) (fun x => hp0 _ _)
    _ = lam * w := by
        rw [h1, h2, Real.mul_self_sqrt (Nat.cast_nonneg _)]

end OneStep

section Tower

variable (Sym : Type) (Lab : ℕ → Type)

/-- Seeds of the level-`k` INW generator: an initial block in `Sym` followed by one edge label
of `Lab j` for each level `j < k`. -/
def Seed : ℕ → Type
  | 0 => Sym
  | k + 1 => Seed k × Lab k

/-- Seeds over finite alphabets form a finite type. -/
instance Seed.instFintype [Fintype Sym] [∀ k, Fintype (Lab k)] :
    (k : ℕ) → Fintype (Seed Sym Lab k)
  | 0 => inferInstanceAs (Fintype Sym)
  | k + 1 =>
    haveI := Seed.instFintype k
    inferInstanceAs (Fintype (Seed Sym Lab k × Lab k))

/-- Seeds over inhabited alphabets are inhabited. -/
instance Seed.instNonempty [Nonempty Sym] [∀ k, Nonempty (Lab k)] :
    (k : ℕ) → Nonempty (Seed Sym Lab k)
  | 0 => inferInstanceAs (Nonempty Sym)
  | k + 1 =>
    haveI := Seed.instNonempty k
    inferInstanceAs (Nonempty (Seed Sym Lab k × Lab k))

/-- Level-zero seeds are single blocks. -/
theorem Seed.card_zero [Fintype Sym] [∀ k, Fintype (Lab k)] :
    Fintype.card (Seed Sym Lab 0) = Fintype.card Sym := rfl

/-- Each level multiplies the number of seeds by the number of edge labels. -/
theorem Seed.card_succ [Fintype Sym] [∀ k, Fintype (Lab k)] (k : ℕ) :
    Fintype.card (Seed Sym Lab (k + 1)) = Fintype.card (Seed Sym Lab k) * Fintype.card (Lab k) :=
  Fintype.card_prod _ _

/-- The data driving the INW generator: for each level `k`, a graph on the level-`k` seeds with
label set `Lab k`, together with a mixing parameter `lam k ≥ 0` that the graph satisfies. -/
structure INWTower [Fintype Sym] [∀ k, Fintype (Lab k)] where
  -- The level-`k` graph `Γ_k` on level-`k` seeds.
  graph : ∀ k, LabelledGraph (Seed Sym Lab k) (Lab k)
  -- The mixing parameter of `Γ_k`.
  lam : ℕ → ℝ
  -- Mixing parameters are nonnegative.
  lam_nonneg : ∀ k, 0 ≤ lam k
  -- `Γ_k` has the `lam k`-mixing property.
  mixing : ∀ k, HasMixing (graph k) (lam k)

variable {Sym Lab} [Fintype Sym] [∀ k, Fintype (Lab k)]

/-- **The Impagliazzo–Nisan–Wigderson generator.** `inwGen T 0 x = x`, and on a level-`k + 1`
seed `(z, e)` the output is `inwGen T k z` followed by `inwGen T k (Γ_k(z, e))`. The output has
`2 ^ k` blocks. -/
def inwGen (T : INWTower Sym Lab) : (k : ℕ) → Seed Sym Lab k → Word Sym k
  | 0, x => x
  | k + 1, z =>
    ((inwGen T k (z : Seed Sym Lab k × Lab k).1,
      inwGen T k ((T.graph k).nbr (z : Seed Sym Lab k × Lab k).1
        (z : Seed Sym Lab k × Lab k).2)) : Word Sym k × Word Sym k)

/-- The recursive equation of the generator on a level-`k + 1` seed `(z, e)`. -/
theorem inwGen_succ (T : INWTower Sym Lab) (k : ℕ) (z : Seed Sym Lab k) (e : Lab k) :
    inwGen T (k + 1) ((z, e) : Seed Sym Lab k × Lab k)
      = ((inwGen T k z, inwGen T k ((T.graph k).nbr z e)) : Word Sym k × Word Sym k) := rfl

end Tower

section TwoParty

/-- Deterministic two-party protocols with at most `n` bits of communication. At an `alice`
node, Alice sends the bit `f x` computed from her input `x`; at a `bob` node, Bob sends `g y`.
The protocol continues according to the bit, and `out b` halts with output `b`. -/
inductive Protocol (X Y : Type) : ℕ → Type
  | out {n : ℕ} (b : Bool) : Protocol X Y n
  | alice {n : ℕ} (f : X → Bool) (next : Bool → Protocol X Y n) : Protocol X Y (n + 1)
  | bob {n : ℕ} (g : Y → Bool) (next : Bool → Protocol X Y n) : Protocol X Y (n + 1)

/-- The output of a protocol on inputs `x` (Alice) and `y` (Bob). -/
def Protocol.eval {X Y : Type} : {n : ℕ} → Protocol X Y n → X → Y → Bool
  | _, .out b, _, _ => b
  | _, .alice f next, x, y => (next (f x)).eval x y
  | _, .bob g next, x, y => (next (g y)).eval x y

/-- Pull a protocol back along maps of the two inputs (each party preprocesses its input). -/
def Protocol.comap {X Y X' Y' : Type} (fx : X' → X) (fy : Y' → Y) :
    {n : ℕ} → Protocol X Y n → Protocol X' Y' n
  | _, .out b => .out b
  | _, .alice f next => .alice (fun x => f (fx x)) (fun b => (next b).comap fx fy)
  | _, .bob g next => .bob (fun y => g (fy y)) (fun b => (next b).comap fx fy)

/-- Evaluating a pulled-back protocol. -/
theorem Protocol.eval_comap {X Y X' Y' : Type} (fx : X' → X) (fy : Y' → Y) :
    {n : ℕ} → (p : Protocol X Y n) → (x : X') → (y : Y') →
      (p.comap fx fy).eval x y = p.eval (fx x) (fy y)
  | _, .out _, _, _ => rfl
  | _, .alice f next, x, y => by
    simp only [Protocol.comap, Protocol.eval]
    exact Protocol.eval_comap fx fy (next (f (fx x))) x y
  | _, .bob g next, x, y => by
    simp only [Protocol.comap, Protocol.eval]
    exact Protocol.eval_comap fx fy (next (g (fy y))) x y

/-- The one-way protocol in which Alice sends the `n`-bit message `msg x` bit by bit and Bob then
announces `R (msg x) y`. It uses `n + 1` bits of communication. -/
def Protocol.oneWay {X Y : Type} : (n : ℕ) → ((Fin n → Bool) → Y → Bool) → (X → Fin n → Bool) →
    Protocol X Y (n + 1)
  | 0, R, _ => .bob (fun y => R Fin.elim0 y) (fun b => .out b)
  | n + 1, R, msg =>
    .alice (fun x => msg x 0)
      (fun b => Protocol.oneWay n (fun bits y => R (Fin.cons b bits) y) (fun x => Fin.tail (msg x)))

/-- The one-way protocol computes `R (msg x) y`. -/
theorem Protocol.eval_oneWay {X Y : Type} : (n : ℕ) → (R : (Fin n → Bool) → Y → Bool) →
    (msg : X → Fin n → Bool) → (x : X) → (y : Y) → (Protocol.oneWay n R msg).eval x y = R (msg x) y
  | 0, R, msg, x, y => by
    simp only [Protocol.oneWay, Protocol.eval]
    congr 1
    funext i
    exact i.elim0
  | n + 1, R, msg, x, y => by
    simp only [Protocol.oneWay, Protocol.eval]
    rw [Protocol.eval_oneWay n]
    simp only [Fin.cons_self_tail]

/-- The `0/1` real value of a Boolean. -/
def boolReal (b : Bool) : ℝ := if b then 1 else 0

/-- `boolReal` takes values in `[0, 1]`. -/
theorem boolReal_mem (b : Bool) : 0 ≤ boolReal b ∧ boolReal b ≤ 1 := by
  cases b <;> simp [boolReal]

variable {X L : Type} [Fintype X] [Fintype L]

/-- The discrepancy of a two-variable test `h` between a random edge `(x, Γ(x, e))` and an
independent uniform pair `(x, y)`. -/
noncomputable def pairGap (G : LabelledGraph X L) (h : X → X → ℝ) : ℝ :=
  avg (fun x => avg (fun e => h x (G.nbr x e))) - avg (fun x => avg (fun y => h x y))

/-- The discrepancy is additive in the test. -/
theorem pairGap_add (G : LabelledGraph X L) (h₁ h₂ : X → X → ℝ) :
    pairGap G (fun x y => h₁ x y + h₂ x y) = pairGap G h₁ + pairGap G h₂ := by
  unfold pairGap
  simp only [avg_add]
  ring

/-- `√x + √y ≤ √2 * √(x + y)` for `x, y ≥ 0`. -/
theorem sqrt_add_sqrt_le (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    √x + √y ≤ √2 * √(x + y) := by
  rw [← Real.sqrt_mul (by norm_num)]
  apply Real.le_sqrt_of_sq_le
  nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy, sq_nonneg (√x - √y)]

/-- The core estimate behind `inw_two_party_protocol`, for a rectangle `a × b` of weights in
`[0, 1]`: the edge-vs-independent discrepancy of `a(x) b(y) [p(x, y)]` is at most
`lam * √(2 ^ n) * √(𝔼 a) * √(𝔼 b)`. -/
theorem protocol_gap_core [Nonempty X] [Nonempty L] {G : LabelledGraph X L} {lam : ℝ}
    (hG : HasMixing G lam) (hlam : 0 ≤ lam) :
    {n : ℕ} → (p : Protocol X X n) → (a b : X → ℝ) → (∀ x, 0 ≤ a x ∧ a x ≤ 1) →
      (∀ x, 0 ≤ b x ∧ b x ≤ 1) →
      |pairGap G (fun x y => a x * b y * boolReal (p.eval x y))|
        ≤ lam * √(2 ^ n) * √(avg a) * √(avg b)
  | n, .out o, a, b, ha, hb => by
    have hval : pairGap G (fun x y => a x * b y * boolReal ((Protocol.out o : Protocol X X n).eval x y))
        = boolReal o * (avg (fun x => avg (fun e => a x * b (G.nbr x e))) - avg a * avg b) := by
      simp only [pairGap, Protocol.eval, avg_mul_const, avg_const_mul]
      ring
    have hmix := hG a b
    have hsa : avg (fun x => a x ^ 2) ≤ avg a :=
      avg_mono fun x => by nlinarith [(ha x).1, (ha x).2]
    have hsb : avg (fun x => b x ^ 2) ≤ avg b :=
      avg_mono fun x => by nlinarith [(hb x).1, (hb x).2]
    have h1 : (1 : ℝ) ≤ √(2 ^ n) := Real.one_le_sqrt.mpr (one_le_pow₀ (by norm_num))
    rw [hval, abs_mul]
    obtain ⟨hb0, hb1⟩ := boolReal_mem o
    rw [abs_of_nonneg hb0]
    calc boolReal o * |avg (fun x => avg (fun e => a x * b (G.nbr x e))) - avg a * avg b|
        ≤ 1 * (lam * √(avg (fun x => a x ^ 2)) * √(avg (fun x => b x ^ 2))) :=
          mul_le_mul hb1 hmix (abs_nonneg _) zero_le_one
      _ ≤ lam * 1 * √(avg a) * √(avg b) := by
          rw [one_mul, mul_one]
          gcongr
      _ ≤ lam * √(2 ^ n) * √(avg a) * √(avg b) := by gcongr
  | _, .alice (n := n) f next, a, b, ha, hb => by
    set a1 : X → ℝ := fun x => a x * boolReal (f x)
    set a0 : X → ℝ := fun x => a x * boolReal (!f x)
    have ha1 : ∀ x, 0 ≤ a1 x ∧ a1 x ≤ 1 := fun x => by
      obtain ⟨h0, h1⟩ := boolReal_mem (f x)
      exact ⟨mul_nonneg (ha x).1 h0, by nlinarith [(ha x).1, (ha x).2]⟩
    have ha0 : ∀ x, 0 ≤ a0 x ∧ a0 x ≤ 1 := fun x => by
      obtain ⟨h0, h1⟩ := boolReal_mem (!f x)
      exact ⟨mul_nonneg (ha x).1 h0, by nlinarith [(ha x).1, (ha x).2]⟩
    have hsplit : (fun x y => a x * b y * boolReal ((Protocol.alice f next).eval x y))
        = fun x y => a1 x * b y * boolReal ((next true).eval x y)
          + a0 x * b y * boolReal ((next false).eval x y) := by
      funext x y
      simp only [Protocol.eval, a1, a0]
      cases f x <;> simp [boolReal]
    have hsum : avg a1 + avg a0 = avg a := by
      rw [← avg_add]
      congr 1
      funext x
      simp only [a1, a0]
      cases f x <;> simp [boolReal]
    have ih1 := protocol_gap_core hG hlam (next true) a1 b ha1 hb
    have ih0 := protocol_gap_core hG hlam (next false) a0 b ha0 hb
    have hroot := sqrt_add_sqrt_le (avg a1) (avg a0) (avg_nonneg fun x => (ha1 x).1)
      (avg_nonneg fun x => (ha0 x).1)
    rw [hsplit, pairGap_add]
    have hs2 : √((2 : ℝ) ^ (n + 1)) = √(2 ^ n) * √2 := by
      rw [pow_succ, Real.sqrt_mul (by positivity)]
    rw [hs2, ← hsum]
    calc |pairGap G (fun x y => a1 x * b y * boolReal ((next true).eval x y))
          + pairGap G (fun x y => a0 x * b y * boolReal ((next false).eval x y))|
        ≤ lam * √(2 ^ n) * √(avg a1) * √(avg b) + lam * √(2 ^ n) * √(avg a0) * √(avg b) :=
          (abs_add_le _ _).trans (add_le_add ih1 ih0)
      _ = lam * √(2 ^ n) * (√(avg a1) + √(avg a0)) * √(avg b) := by ring
      _ ≤ lam * √(2 ^ n) * (√2 * √(avg a1 + avg a0)) * √(avg b) := by gcongr
      _ = lam * (√(2 ^ n) * √2) * √(avg a1 + avg a0) * √(avg b) := by ring
  | _, .bob (n := n) g next, a, b, ha, hb => by
    set b1 : X → ℝ := fun y => b y * boolReal (g y)
    set b0 : X → ℝ := fun y => b y * boolReal (!g y)
    have hb1 : ∀ y, 0 ≤ b1 y ∧ b1 y ≤ 1 := fun y => by
      obtain ⟨h0, h1⟩ := boolReal_mem (g y)
      exact ⟨mul_nonneg (hb y).1 h0, by nlinarith [(hb y).1, (hb y).2]⟩
    have hb0 : ∀ y, 0 ≤ b0 y ∧ b0 y ≤ 1 := fun y => by
      obtain ⟨h0, h1⟩ := boolReal_mem (!g y)
      exact ⟨mul_nonneg (hb y).1 h0, by nlinarith [(hb y).1, (hb y).2]⟩
    have hsplit : (fun x y => a x * b y * boolReal ((Protocol.bob g next).eval x y))
        = fun x y => a x * b1 y * boolReal ((next true).eval x y)
          + a x * b0 y * boolReal ((next false).eval x y) := by
      funext x y
      simp only [Protocol.eval, b1, b0]
      cases g y <;> simp [boolReal]
    have hsum : avg b1 + avg b0 = avg b := by
      rw [← avg_add]
      congr 1
      funext y
      simp only [b1, b0]
      cases g y <;> simp [boolReal]
    have ih1 := protocol_gap_core hG hlam (next true) a b1 ha hb1
    have ih0 := protocol_gap_core hG hlam (next false) a b0 ha hb0
    have hroot := sqrt_add_sqrt_le (avg b1) (avg b0) (avg_nonneg fun y => (hb1 y).1)
      (avg_nonneg fun y => (hb0 y).1)
    rw [hsplit, pairGap_add]
    have hs2 : √((2 : ℝ) ^ (n + 1)) = √(2 ^ n) * √2 := by
      rw [pow_succ, Real.sqrt_mul (by positivity)]
    rw [hs2, ← hsum]
    have ha0 : 0 ≤ √(avg a) := Real.sqrt_nonneg _
    calc |pairGap G (fun x y => a x * b1 y * boolReal ((next true).eval x y))
          + pairGap G (fun x y => a x * b0 y * boolReal ((next false).eval x y))|
        ≤ lam * √(2 ^ n) * √(avg a) * √(avg b1) + lam * √(2 ^ n) * √(avg a) * √(avg b0) :=
          (abs_add_le _ _).trans (add_le_add ih1 ih0)
      _ = lam * √(2 ^ n) * √(avg a) * (√(avg b1) + √(avg b0)) := by ring
      _ ≤ lam * √(2 ^ n) * √(avg a) * (√2 * √(avg b1 + avg b0)) := by gcongr
      _ = lam * (√(2 ^ n) * √2) * √(avg a) * √(avg b1 + avg b0) := by ring

/-- **INW two-party lemma.** Let `G` be a graph on `X` with the `lam`-mixing property. A uniformly
random edge `(x, Γ(x, e))` fools every deterministic two-party protocol with at most `n` bits of
communication within `lam * √(2 ^ n)`: the acceptance probabilities under the edge distribution
and under an independent uniform pair differ by at most `lam * √(2 ^ n)`. -/
theorem inw_two_party_protocol [Nonempty X] [Nonempty L] {G : LabelledGraph X L} {lam : ℝ}
    (hG : HasMixing G lam) (hlam : 0 ≤ lam) {n : ℕ} (p : Protocol X X n) :
    |avg (fun x => avg (fun e => boolReal (p.eval x (G.nbr x e))))
        - avg (fun x => avg (fun y => boolReal (p.eval x y)))| ≤ lam * √(2 ^ n) := by
  have h := protocol_gap_core hG hlam p (fun _ => 1) (fun _ => 1)
    (fun _ => ⟨zero_le_one, le_rfl⟩) (fun _ => ⟨zero_le_one, le_rfl⟩)
  simp only [one_mul, avg_const, Real.sqrt_one, mul_one] at h
  exact h

end TwoParty

end PNP.INW94RecursiveGeneratorCore
