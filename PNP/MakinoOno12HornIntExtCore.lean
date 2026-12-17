/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BussK14StoneAndResSystemsCore

/-!
# Horn Theories, Interiors, Exteriors, and Structural Deduction Core

This module lays the zero-Mathlib (`ml = 0`) foundation for Kazuhisa Makino and Hirotaka Ono,
*"Deductive Inference for the Interiors and Exteriors of Horn Theories"*, *ACM Transactions on
Computational Logic* **13**(3), Article 23, pp. 1–16 (Aug 2012, `doi:10.1145/2287718.2287723`;
`arXiv:0903.0422v1`; extended abstract in *ISAAC 2008*, LNCS 5369, pp. 390–401,
`doi:10.1007/978-3-540-92182-0_36`), anchored cleanly over `PNP.BussK14StoneAndResSystemsCore`.

## Main Components

1. **Boolean Vectors, Hamming Geometry, Meet-Closure, Characteristic Sets, and Horn Envelope
   (`Section 1`):**
   - `BoolVec n`, decidable equality and finite quantification via `allBoolVecs n`, Hamming
     distance `hammingDist`, and midpoint decomposition (`exists_hamming_midpoint`).
   - Nonempty componentwise intersection closure `clAnd`, constructive `≤ max 1 n` Carathéodory
     representation (`clAnd_caratheodory`), minimal characteristic (extreme) sets `isExtreme`,
     uniqueness and representation (`clAnd_isExtreme_eq`), and the Horn envelope `hornEnvelope`
     characterized as the least Horn upper bound under model inclusion `mod(Σ_e) ⊇ mod(Σ)`.
2. **Clauses, Horn CNFs, `BussK14` Bridge, and Interior/Exterior Operators (`Section 2`):**
   - Clauses `HClause n` with explicit well-formedness / non-tautology predicate `HClause.WF`,
     Horn CNFs `CNF n`, literal-wise bridge to `PNP.BussK14.Clause` (`HClause.toBussClause`)
     and single-step resolution bridge (`bussK14_res_step_bridge`).
   - Interior `σ_{-α}` (`interior`) and exterior `σ_α` (`exterior`) operators, composition laws,
     Equations `(3)`–`(5)`, Horn closure of interiors, downward closure and envelope invariance
     of negative-theory exteriors, and the Galois adjunction **Lemma 9**.
3. **Repaired `Lemma 3` and `Lemmas 4–6` (`Section 3`):**
   - Exact Hamming distance to falsifying a non-tautological clause (`countTrueLits`) and
     repaired **Lemma 3** (DNF and CNF dualities under `c.WF`).
   - Subtraction-free **Lemma 4** (`|N(d) \ N(c)| < α`), **Lemma 5**, and **Lemma 6**
     (including the `BussK14` resolution equivalence `σ_{-α}(Σ) ⊨ c ↔ σ_{-α}(Σ) ⊨ c ∨ ¬x_j`).
-/

namespace PNP.MakinoOno12

open PNP.BussK14

/-! ## Section 1: Boolean Vectors, Hamming Geometry, Meet-Closure, and Characteristic Sets -/

/-- A Boolean assignment (model) on `n` variables `x_0, ..., x_{n-1}`. -/
abbrev BoolVec (n : Nat) := Fin n → Bool

/-- Decidable Boolean equality test on `BoolVec n`. -/
def vecEqb {n : Nat} (v w : BoolVec n) : Bool :=
  (List.finRange n).all (fun i => v i == w i)

/-- Soundness and completeness of `vecEqb`. -/
theorem vecEqb_eq_true_iff {n : Nat} {v w : BoolVec n} :
    vecEqb v w = true ↔ v = w := by
  dsimp only [vecEqb]; rw [List.all_eq_true]
  exact ⟨fun h => funext fun i => by simpa using h i (List.mem_finRange i),
    fun h i _ => by subst h; simp⟩

/-- Decidable equality instance on `BoolVec n`. -/
instance instDecidableEqBoolVec {n : Nat} : DecidableEq (BoolVec n) := fun v w =>
  if h : vecEqb v w = true then isTrue (vecEqb_eq_true_iff.mp h)
  else isFalse (fun heq => h (vecEqb_eq_true_iff.mpr heq))

/-- Complete enumeration of all `2^n` Boolean vectors in `{0, 1}^n`. -/
def allBoolVecs : (n : Nat) → List (BoolVec n)
  | 0 => [fun i => Fin.elim0 i]
  | n + 1 =>
    (allBoolVecs n).map (fun v => Fin.cases false v) ++
    (allBoolVecs n).map (fun v => Fin.cases true v)

/-- Every Boolean vector appears in `allBoolVecs n`. -/
theorem mem_allBoolVecs : ∀ {n : Nat} (v : BoolVec n), v ∈ allBoolVecs n
  | 0, v => by
    simp only [allBoolVecs, List.mem_singleton]
    exact funext fun i => Fin.elim0 i
  | n + 1, v => by
    let tail : BoolVec n := fun j => v j.succ
    have heq : v = Fin.cases (v 0) tail :=
      funext fun i => Fin.cases rfl (fun _ => rfl) i
    rw [heq]
    cases v 0
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨tail, mem_allBoolVecs tail, rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨tail, mem_allBoolVecs tail, rfl⟩)

/-- `allBoolVecs n` has length `2^n`. -/
theorem allBoolVecs_length : ∀ n : Nat, (allBoolVecs n).length = 2 ^ n
  | 0 => rfl
  | n + 1 => by
    simp only [allBoolVecs, List.length_append, List.length_map, allBoolVecs_length n, Nat.pow_succ]
    omega

/-- Decidable universal quantification over `BoolVec n`. -/
instance instDecidableForallBoolVec {n : Nat} (P : BoolVec n → Prop) [DecidablePred P] :
    Decidable (∀ v : BoolVec n, P v) :=
  if h : (allBoolVecs n).all (fun v => decide (P v)) = true then
    isTrue fun v => of_decide_eq_true (List.all_eq_true.mp h v (mem_allBoolVecs v))
  else
    isFalse fun hall =>
      h (List.all_eq_true.mpr fun v _ => decide_eq_true (hall v))

/-- Decidable existential quantification over `BoolVec n`. -/
instance instDecidableExistsBoolVec {n : Nat} (P : BoolVec n → Prop) [DecidablePred P] :
    Decidable (∃ v : BoolVec n, P v) :=
  if h : (allBoolVecs n).any (fun v => decide (P v)) = true then
    isTrue (by
      obtain ⟨v, _, hv⟩ := List.any_eq_true.mp h
      exact ⟨v, of_decide_eq_true hv⟩)
  else
    isFalse fun ⟨v, hv⟩ =>
      h (List.any_eq_true.mpr ⟨v, mem_allBoolVecs v, decide_eq_true hv⟩)

/-- Monotonicity of `List.countP` under pointwise predicate implication. -/
theorem countP_mono {α : Type _} {p q : α → Bool} (h : ∀ x, p x = true → q x = true)
    (l : List α) : l.countP p ≤ l.countP q := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.countP_cons]
    cases hp : p a
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      cases q a <;> simp <;> omega
    · rw [h a hp]; simp only [↓reduceIte]; omega

/-- Exact complement partition `countP p + countP (!p) = length`. -/
theorem countP_add_compl {α : Type _} (p : α → Bool) (l : List α) :
    l.countP p + l.countP (fun x => !p x) = l.length := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.countP_cons, List.length_cons]
    cases p a <;> simp <;> omega

/-- Congruence of `List.countP` on elements of `l`. -/
theorem countP_congr {α : Type _} {p q : α → Bool} {l : List α}
    (h : ∀ x ∈ l, p x = q x) : l.countP p = l.countP q := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.countP_cons, h a (List.mem_cons_self ..)]
    rw [ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

/-- Sublist cardinality bound for duplicate-free lists (`l₁ ⊆ l₂ → l₁.length ≤ l₂.length`). -/
theorem nodup_length_le_of_subset {α : Type _} [DecidableEq α] {l₁ l₂ : List α}
    (h1 : l₁.Nodup) (hsub : ∀ x ∈ l₁, x ∈ l₂) : l₁.length ≤ l₂.length := by
  induction l₁ generalizing l₂ with
  | nil => simp
  | cons a as ih =>
    obtain ⟨ha, has⟩ := List.nodup_cons.mp h1
    have ham : a ∈ l₂ := hsub a (List.mem_cons_self ..)
    have hle := ih has (l₂ := l₂.erase a) fun x hx =>
      (List.mem_erase_of_ne (fun heq => ha (by subst heq; exact hx))).mpr
        (hsub x (List.mem_cons_of_mem _ hx))
    have hlen := List.length_erase_of_mem ham
    have hpos : 0 < l₂.length := List.length_pos_of_mem ham
    simp only [List.length_cons]; omega

/-- Strict cardinality bound when a duplicate-free subset omits an element of the superset. -/
theorem nodup_length_lt_of_ssubset {α : Type _} [DecidableEq α] {l₁ l₂ : List α}
    (h1 : l₁.Nodup) (hsub : ∀ x ∈ l₁, x ∈ l₂) {y : α} (hy2 : y ∈ l₂) (hy1 : y ∉ l₁) :
    l₁.length < l₂.length := by
  have hle := nodup_length_le_of_subset (List.nodup_cons.mpr ⟨hy1, h1⟩)
    (fun x hx => by rcases List.mem_cons.mp hx with rfl | hx'; exact hy2; exact hsub x hx')
  simp only [List.length_cons] at hle; omega

/-- Number of coordinates in `Fin n` satisfying Boolean predicate `p`. -/
def countFin {n : Nat} (p : Fin n → Bool) : Nat :=
  (List.finRange n).countP p

/-- `countFin p` is bounded above by `n`. -/
theorem countFin_le {n : Nat} (p : Fin n → Bool) : countFin p ≤ n :=
  Nat.le_trans List.countP_le_length (by simp)

/-- Monotonicity of `countFin`. -/
theorem countFin_mono {n : Nat} {p q : Fin n → Bool}
    (h : ∀ i, p i = true → q i = true) : countFin p ≤ countFin q :=
  countP_mono h (List.finRange n)

/-- Complement partition for `countFin`. -/
theorem countFin_add_compl {n : Nat} (p : Fin n → Bool) :
    countFin p + countFin (fun i => !p i) = n := by
  dsimp only [countFin]; rw [countP_add_compl, List.length_finRange]

/-- Congruence of `countFin`. -/
theorem countFin_congr {n : Nat} {p q : Fin n → Bool}
    (h : ∀ i, p i = q i) : countFin p = countFin q :=
  countP_congr (fun i _ => h i)

/-- `countFin p = 0` iff `p` is constantly `false`. -/
theorem countFin_eq_zero_iff {n : Nat} {p : Fin n → Bool} :
    countFin p = 0 ↔ ∀ i, p i = false := by
  dsimp only [countFin]; rw [List.countP_eq_zero]
  exact ⟨fun h i => by cases hp : p i; rfl; exact absurd hp (h i (List.mem_finRange i)),
    fun h i _ => by rw [h i]; decide⟩

/-- `countFin` of the indicator of a duplicate-free list equals its length. -/
theorem countFin_contains_nodup {n : Nat} {l : List (Fin n)} (hn : l.Nodup) :
    countFin (fun i => l.contains i) = l.length := by
  dsimp only [countFin]; rw [List.countP_eq_length_filter]
  have h1 := nodup_length_le_of_subset ((List.nodup_finRange n).filter _) (l₂ := l)
    (fun x hx => contains_true_iff_mem.mp (List.mem_filter.mp hx).2)
  have h2 := nodup_length_le_of_subset hn
    (l₂ := (List.finRange n).filter (fun i => l.contains i))
    (fun x hx => List.mem_filter.mpr ⟨List.mem_finRange x, contains_true_iff_mem.mpr hx⟩)
  omega

/-- All-ones vector `1^n`. -/
def allOnes (n : Nat) : BoolVec n := fun _ => true

/-- All-zeros vector `0^n`. -/
def allZeros (n : Nat) : BoolVec n := fun _ => false

/-- Componentwise AND `v ∧ w` of two Boolean vectors. -/
def vecAnd {n : Nat} (v w : BoolVec n) : BoolVec n := fun i => v i && w i

/-- Componentwise OR `v ∨ w` of two Boolean vectors. -/
def vecOr {n : Nat} (v w : BoolVec n) : BoolVec n := fun i => v i || w i

/-- Set coordinate `j` of `v` to `b`. -/
def vecSet {n : Nat} (v : BoolVec n) (j : Fin n) (b : Bool) : BoolVec n :=
  fun i => if i = j then b else v i

/-- Flip every coordinate belonging to `S` in `v`. -/
def flipSet {n : Nat} (v : BoolVec n) (S : List (Fin n)) : BoolVec n :=
  fun i => if S.contains i then !v i else v i

/-- Componentwise ordering `v ≤ w` (`∀ i, v_i = 1 → w_i = 1`). -/
def vecLe {n : Nat} (v w : BoolVec n) : Prop :=
  ∀ i : Fin n, v i = true → w i = true

/-- Decidable Boolean check for `vecLe v w`. -/
def vecLeb {n : Nat} (v w : BoolVec n) : Bool :=
  (List.finRange n).all (fun i => !v i || w i)

/-- Soundness and completeness of `vecLeb`. -/
theorem vecLeb_eq_true_iff {n : Nat} {v w : BoolVec n} :
    vecLeb v w = true ↔ vecLe v w := by
  dsimp only [vecLeb, vecLe]; rw [List.all_eq_true]
  constructor
  · intro h i hvi
    have hi := h i (List.mem_finRange i); rw [hvi] at hi; simpa using hi
  · intro h i _; cases hvi : v i; rfl; simp [h i hvi]

/-- Decidable instance for `vecLe`. -/
instance instDecidableVecLe {n : Nat} (v w : BoolVec n) : Decidable (vecLe v w) :=
  if h : vecLeb v w = true then isTrue (vecLeb_eq_true_iff.mp h)
  else isFalse (fun hle => h (vecLeb_eq_true_iff.mpr hle))

/-- Reflexivity of `vecLe`. -/
theorem vecLe_refl {n : Nat} (v : BoolVec n) : vecLe v v := fun _ h => h

/-- Transitivity of `vecLe`. -/
theorem vecLe_trans {n : Nat} {u v w : BoolVec n}
    (h1 : vecLe u v) (h2 : vecLe v w) : vecLe u w := fun i hu => h2 i (h1 i hu)

/-- Antisymmetry of `vecLe`. -/
theorem vecLe_antisymm {n : Nat} {v w : BoolVec n}
    (h1 : vecLe v w) (h2 : vecLe w v) : v = w := by
  funext i
  cases hvi : v i <;> cases hwi : w i
  · rfl
  · have := h2 i hwi; rw [hvi] at this; contradiction
  · have := h1 i hvi; rw [hwi] at this; contradiction
  · rfl

/-- `allZeros n` is the bottom element under `vecLe`. -/
theorem allZeros_vecLe {n : Nat} (v : BoolVec n) : vecLe (allZeros n) v :=
  fun _ h => by simp [allZeros] at h

/-- `allOnes n` is the top element under `vecLe`. -/
theorem vecLe_allOnes {n : Nat} (v : BoolVec n) : vecLe v (allOnes n) := fun _ _ => rfl

/-- Componentwise meet `⋀_{w ∈ L} w` of a list of Boolean vectors (using `1^n` for `[]`). -/
def vecAndList {n : Nat} (L : List (BoolVec n)) : BoolVec n :=
  L.foldr vecAnd (allOnes n)

/-- Component `i` of `vecAndList L` is `true` iff every vector in `L` is `true` at `i`. -/
theorem vecAndList_eval_true_iff {n : Nat} {L : List (BoolVec n)} {i : Fin n} :
    vecAndList L i = true ↔ ∀ w ∈ L, w i = true := by
  induction L with
  | nil => simp [vecAndList, allOnes]
  | cons a as ih =>
    simp only [vecAndList, List.foldr_cons, vecAnd, Bool.and_eq_true, List.mem_cons,
      forall_eq_or_imp]
    exact ⟨fun ⟨ha, has⟩ => ⟨ha, ih.mp has⟩, fun ⟨ha, has⟩ => ⟨ha, ih.mpr has⟩⟩

/-- Component `i` of `vecAndList L` is `false` iff some vector in `L` is `false` at `i`. -/
theorem vecAndList_eval_false_iff {n : Nat} {L : List (BoolVec n)} {i : Fin n} :
    vecAndList L i = false ↔ ∃ w ∈ L, w i = false := by
  constructor
  · intro hf
    by_cases hex : ∃ w ∈ L, w i = false
    · exact hex
    · exfalso
      have hall : ∀ w ∈ L, w i = true := fun w hw => by
        cases hwi : w i; exact absurd ⟨w, hw, hwi⟩ hex; rfl
      have ht := vecAndList_eval_true_iff.mpr hall; rw [hf] at ht; contradiction
  · rintro ⟨w, hw, hwf⟩
    cases hv : vecAndList L i
    · rfl
    · have := vecAndList_eval_true_iff.mp hv w hw; rw [hwf] at this; contradiction

/-- `vecAndList L ≤ w` for every `w ∈ L`. -/
theorem vecAndList_le_of_mem {n : Nat} {L : List (BoolVec n)} {w : BoolVec n} (hw : w ∈ L) :
    vecLe (vecAndList L) w :=
  fun _ hi => vecAndList_eval_true_iff.mp hi w hw

/-- `v ≤ vecAndList L` iff `v ≤ w` for every `w ∈ L`. -/
theorem vecLe_vecAndList_iff {n : Nat} {v : BoolVec n} {L : List (BoolVec n)} :
    vecLe v (vecAndList L) ↔ ∀ w ∈ L, vecLe v w :=
  ⟨fun h w hw i hvi => vecAndList_eval_true_iff.mp (h i hvi) w hw,
   fun h i hvi => vecAndList_eval_true_iff.mpr (fun w hw => h w hw i hvi)⟩

/-- Meet of a singleton list `[v]` is `v`. -/
@[simp] theorem vecAndList_singleton {n : Nat} (v : BoolVec n) : vecAndList [v] = v :=
  funext fun i => by simp [vecAndList, vecAnd, allOnes]

/-- Meet distributes over list concatenation. -/
theorem vecAndList_append {n : Nat} (L₁ L₂ : List (BoolVec n)) :
    vecAndList (L₁ ++ L₂) = vecAnd (vecAndList L₁) (vecAndList L₂) := by
  funext i
  cases h : vecAndList (L₁ ++ L₂) i
  · obtain ⟨w, hw, hwf⟩ := vecAndList_eval_false_iff.mp h
    rcases List.mem_append.mp hw with h1 | h2
    · simp [vecAnd, vecAndList_eval_false_iff.mpr ⟨w, h1, hwf⟩]
    · simp [vecAnd, vecAndList_eval_false_iff.mpr ⟨w, h2, hwf⟩]
  · have hall := vecAndList_eval_true_iff.mp h
    simp [vecAnd,
      vecAndList_eval_true_iff.mpr (fun w hw => hall w (List.mem_append_left _ hw)),
      vecAndList_eval_true_iff.mpr (fun w hw => hall w (List.mem_append_right _ hw))]

/-- Hamming distance `‖v - w‖` between two Boolean vectors. -/
def hammingDist {n : Nat} (v w : BoolVec n) : Nat :=
  countFin (fun i => v i != w i)

/-- Distance from a vector to itself is `0`. -/
@[simp] theorem hammingDist_self {n : Nat} (v : BoolVec n) : hammingDist v v = 0 :=
  countFin_eq_zero_iff.mpr (fun i => by simp)

/-- Hamming distance is `0` iff the two vectors are equal. -/
theorem hammingDist_eq_zero_iff {n : Nat} {v w : BoolVec n} :
    hammingDist v w = 0 ↔ v = w := by
  dsimp only [hammingDist]; rw [countFin_eq_zero_iff]
  constructor
  · intro h; funext i; have hi := h i; cases h1 : v i <;> cases h2 : w i <;> simp [h1, h2] at hi ⊢
  · rintro rfl i; simp

/-- Symmetry of Hamming distance. -/
theorem hammingDist_comm {n : Nat} (v w : BoolVec n) :
    hammingDist v w = hammingDist w v :=
  countFin_congr fun i => by cases v i <;> cases w i <;> rfl

/-- Triangle inequality for Hamming distance. -/
theorem hammingDist_triangle {n : Nat} (u v w : BoolVec n) :
    hammingDist u w ≤ hammingDist u v + hammingDist v w := by
  dsimp only [hammingDist, countFin]
  induction (List.finRange n) with
  | nil => simp
  | cons a as ih =>
    simp only [List.countP_cons]
    cases u a <;> cases v a <;> cases w a <;> simp <;> omega

/-- Hamming distance is at most `n`. -/
theorem hammingDist_le {n : Nat} (v w : BoolVec n) : hammingDist v w ≤ n := countFin_le _

/-- Hamming distance between `v` and `flipSet v S` equals `S.length` when `S.Nodup`. -/
theorem hammingDist_flipSet {n : Nat} (v : BoolVec n) {S : List (Fin n)} (hn : S.Nodup) :
    hammingDist v (flipSet v S) = S.length := by
  have hcongr : countFin (fun i => v i != flipSet v S i) = countFin (fun i => S.contains i) :=
    countFin_congr fun i => by dsimp only [flipSet]; cases S.contains i <;> cases v i <;> rfl
  rw [hammingDist, hcongr, countFin_contains_nodup hn]

/-- Every vector `w` equals `flipSet v S` for `S = {i | v i ≠ w i}`. -/
theorem flipSet_diff_eq {n : Nat} (v w : BoolVec n) :
    flipSet v ((List.finRange n).filter (fun i => v i != w i)) = w := by
  funext i; dsimp only [flipSet]
  have hmem : ((List.finRange n).filter (fun j => v j != w j)).contains i = (v i != w i) := by
    cases h : (v i != w i)
    · cases hc : ((List.finRange n).filter (fun j => v j != w j)).contains i
      · rfl
      · have hm := (List.mem_filter.mp (contains_true_iff_mem.mp hc)).2; rw [h] at hm; contradiction
    · exact contains_true_iff_mem.mpr (List.mem_filter.mpr ⟨List.mem_finRange i, h⟩)
  rw [hmem]; cases v i <;> cases w i <;> rfl

/-- Intermediate-point lemma on the Hamming cube: if `d_H(v, w) ≤ α + β`, there exists `u`
with `d_H(v, u) ≤ α` and `d_H(u, w) ≤ β`. -/
theorem exists_hamming_midpoint {n : Nat} {v w : BoolVec n} {α β : Nat}
    (h : hammingDist v w ≤ α + β) :
    ∃ u : BoolVec n, hammingDist v u ≤ α ∧ hammingDist u w ≤ β := by
  let diff := (List.finRange n).filter (fun i => v i != w i)
  have hdiff_nd : diff.Nodup := (List.nodup_finRange n).filter _
  have hdiff_len : diff.length = hammingDist v w := by
    dsimp only [diff, hammingDist, countFin]; rw [List.countP_eq_length_filter]
  let S₁ := diff.take α
  let S₂ := diff.drop α
  have hsplit : S₁ ++ S₂ = diff := List.take_append_drop α diff
  have hdisj : ∀ i, !(S₁.contains i && S₂.contains i) = true := by
    intro i; cases h1 : S₁.contains i <;> cases h2 : S₂.contains i
    · rfl
    · rfl
    · rfl
    · exfalso
      have hnd : (S₁ ++ S₂).Nodup := hsplit ▸ hdiff_nd
      exact (List.nodup_append.mp hnd).2.2 i (contains_true_iff_mem.mp h1) i
        (contains_true_iff_mem.mp h2) rfl
  let u := flipSet v S₁
  have huw : flipSet u S₂ = w := by
    funext i; dsimp only [u, flipSet]
    have hmd : diff.contains i = (v i != w i) := by
      cases hne : (v i != w i)
      · cases hc : diff.contains i
        · rfl
        · have hm := (List.mem_filter.mp (contains_true_iff_mem.mp hc)).2
          rw [hne] at hm; contradiction
      · exact contains_true_iff_mem.mpr (List.mem_filter.mpr ⟨List.mem_finRange i, hne⟩)
    cases h1 : S₁.contains i <;> cases h2 : S₂.contains i
    · have hc : diff.contains i = false := by
        cases hc' : diff.contains i
        · rfl
        · exfalso
          have hm := contains_true_iff_mem.mp hc'
          rw [← hsplit, List.mem_append] at hm
          rcases hm with hm1 | hm2
          · have := contains_true_iff_mem.mpr hm1; rw [h1] at this; contradiction
          · have := contains_true_iff_mem.mpr hm2; rw [h2] at this; contradiction
      rw [hc] at hmd; cases hvi : v i <;> cases hwi : w i <;> simp [hvi, hwi] at hmd ⊢
    · have hc : diff.contains i = true := contains_true_iff_mem.mpr
        (by rw [← hsplit]; exact List.mem_append_right _ (contains_true_iff_mem.mp h2))
      rw [hc] at hmd; cases hvi : v i <;> cases hwi : w i <;> simp [hvi, hwi] at hmd ⊢
    · have hc : diff.contains i = true := contains_true_iff_mem.mpr
        (by rw [← hsplit]; exact List.mem_append_left _ (contains_true_iff_mem.mp h1))
      rw [hc] at hmd; cases hvi : v i <;> cases hwi : w i <;> simp [hvi, hwi] at hmd ⊢
    · have := hdisj i; rw [h1, h2] at this; contradiction
  refine ⟨u, ?_, ?_⟩
  · rw [hammingDist_flipSet v (hdiff_nd.sublist (List.take_sublist α diff))]
    exact List.length_take_le α diff
  · rw [← huw, hammingDist_flipSet u (hdiff_nd.sublist (List.drop_sublist α diff)),
      List.length_drop, hdiff_len]
    omega

/-- Semantic theory represented as a set of models `M ⊆ {0, 1}^n`. -/
abbrev ModelSet (n : Nat) := BoolVec n → Prop

/-- Semantic entailment `M₁ ⊨ M₂` (`mod(M₁) ⊆ mod(M₂)`). -/
def entails {n : Nat} (M₁ M₂ : ModelSet n) : Prop :=
  ∀ v, M₁ v → M₂ v

/-- A model set `M` is Horn-closed iff it is closed under pairwise componentwise AND. -/
def IsHornClosed {n : Nat} (M : ModelSet n) : Prop :=
  ∀ v w, M v → M w → M (vecAnd v w)

/-- A model set `M` is downward-closed iff `w ∈ M ∧ v ≤ w → v ∈ M`. -/
def IsDownwardClosed {n : Nat} (M : ModelSet n) : Prop :=
  ∀ v w, M w → vecLe v w → M v

/-- Every downward-closed model set is Horn-closed. -/
theorem isHornClosed_of_isDownwardClosed {n : Nat} {M : ModelSet n}
    (hd : IsDownwardClosed M) : IsHornClosed M :=
  fun v w hv _ => hd (vecAnd v w) v hv (fun _ hi => (Bool.and_eq_true _ _).mp hi |>.1)

/-- Nonempty componentwise intersection closure `Cl_∧(M)`. -/
def clAnd {n : Nat} (M : ModelSet n) : ModelSet n :=
  fun v => ∃ L : List (BoolVec n), L ≠ [] ∧ (∀ w ∈ L, M w) ∧ vecAndList L = v

/-- Helper extracting witness vectors for a coordinate-wise superset family. -/
private theorem exists_list_for_off {n : Nat} {M : ModelSet n} {v : BoolVec n}
    (hall : ∀ i : Fin n, v i = false → ∃ w, M w ∧ vecLe v w ∧ w i = false)
    (idxs : List (Fin n)) (hidxs : ∀ i ∈ idxs, v i = false) :
    ∃ L : List (BoolVec n),
      L.length = idxs.length ∧
      (∀ w ∈ L, M w ∧ vecLe v w) ∧
      (∀ i ∈ idxs, ∃ w ∈ L, w i = false) := by
  induction idxs with
  | nil => exact ⟨[], rfl, fun _ h => absurd h (List.not_mem_nil),
      fun _ h => absurd h (List.not_mem_nil)⟩
  | cons i is ih =>
    obtain ⟨w, hMw, hle, hwf⟩ := hall i (hidxs i (List.mem_cons_self ..))
    obtain ⟨L, hlen, hL, hcov⟩ := ih (fun j hj => hidxs j (List.mem_cons_of_mem _ hj))
    refine ⟨w :: L, by simp [hlen], ?_, ?_⟩
    · intro u hu; rcases List.mem_cons.mp hu with rfl | hu'
      · exact ⟨hMw, hle⟩
      · exact hL u hu'
    · intro j hj; rcases List.mem_cons.mp hj with rfl | hj'
      · exact ⟨w, List.mem_cons_self .., hwf⟩
      · obtain ⟨u, hu, huf⟩ := hcov j hj'; exact ⟨u, List.mem_cons_of_mem _ hu, huf⟩

/-- Superset characterization of `clAnd M`: `v ∈ Cl_∧(M)` iff some `w₀ ∈ M` dominates `v`
and every `0`-coordinate of `v` is witnessed by some `w ≥ v` in `M`. -/
theorem clAnd_iff_exists_sup {n : Nat} {M : ModelSet n} {v : BoolVec n} :
    clAnd M v ↔
      (∃ w₀, M w₀ ∧ vecLe v w₀) ∧
      (∀ i : Fin n, v i = false → ∃ w, M w ∧ vecLe v w ∧ w i = false) := by
  constructor
  · rintro ⟨L, hne, hM, rfl⟩
    cases L with
    | nil => exact absurd rfl hne
    | cons a as =>
      refine ⟨⟨a, hM a (List.mem_cons_self ..),
        vecAndList_le_of_mem (List.mem_cons_self ..)⟩, fun i hf => ?_⟩
      obtain ⟨w, hw, hwf⟩ := vecAndList_eval_false_iff.mp hf
      exact ⟨w, hM w hw, vecAndList_le_of_mem hw, hwf⟩
  · rintro ⟨⟨w₀, hMw₀, hle₀⟩, hall⟩
    let offs := (List.finRange n).filter (fun i => !v i)
    have hoffs : ∀ i ∈ offs, v i = false := fun i hi => by
      have h := (List.mem_filter.mp hi).2; cases hvi : v i; rfl; rw [hvi] at h; contradiction
    obtain ⟨L, _, hL, hcov⟩ := exists_list_for_off hall offs hoffs
    refine ⟨w₀ :: L, by simp, ?_, ?_⟩
    · intro u hu; rcases List.mem_cons.mp hu with rfl | hu'
      · exact hMw₀
      · exact (hL u hu').1
    · funext i; cases hvi : v i
      · obtain ⟨u, hu, huf⟩ := hcov i (List.mem_filter.mpr ⟨List.mem_finRange i, by simp [hvi]⟩)
        exact vecAndList_eval_false_iff.mpr ⟨u, List.mem_cons_of_mem _ hu, huf⟩
      · exact vecAndList_eval_true_iff.mpr fun u hu => by
          rcases List.mem_cons.mp hu with rfl | hu'
          · exact hle₀ i hvi
          · exact (hL u hu').2 i hvi

/-- Constructive Carathéodory theorem for `Cl_∧(M)`: every `v ∈ Cl_∧(M)` is the meet of a
nonempty list of at most `max 1 n` elements of `M` (handling both `v = 1^n` and `n = 0`). -/
theorem clAnd_caratheodory {n : Nat} {M : ModelSet n} {v : BoolVec n} (hv : clAnd M v) :
    ∃ L : List (BoolVec n),
      1 ≤ L.length ∧ L.length ≤ max 1 n ∧ (∀ w ∈ L, M w) ∧ vecAndList L = v := by
  obtain ⟨⟨w₀, hMw₀, hle₀⟩, hall⟩ := clAnd_iff_exists_sup.mp hv
  let offs := (List.finRange n).filter (fun i => !v i)
  have hoffs_len : offs.length ≤ n :=
    Nat.le_trans (List.length_filter_le ..) (by simp)
  cases hoffs_eq : offs with
  | nil =>
    have hv_eq : w₀ = v := funext fun i => by
      cases hvi : v i
      · exfalso
        have hi : i ∈ offs := List.mem_filter.mpr ⟨List.mem_finRange i, by simp [hvi]⟩
        rw [hoffs_eq] at hi; exact List.not_mem_nil hi
      · exact hle₀ i hvi
    refine ⟨[w₀], by simp, by simp; omega,
      fun w hw => by simp only [List.mem_singleton] at hw; exact hw ▸ hMw₀,
      by rw [vecAndList_singleton, hv_eq]⟩
  | cons _ _ =>
    have hoffs : ∀ i ∈ offs, v i = false := fun i hi => by
      have h := (List.mem_filter.mp hi).2; cases hvi : v i; rfl; rw [hvi] at h; contradiction
    obtain ⟨L, hlen, hL, hcov⟩ := exists_list_for_off hall offs hoffs
    refine ⟨L, by rw [hlen, hoffs_eq]; simp, by rw [hlen]; omega,
      fun w hw => (hL w hw).1, funext fun i => ?_⟩
    cases hvi : v i
    · obtain ⟨u, hu, huf⟩ := hcov i (List.mem_filter.mpr ⟨List.mem_finRange i, by simp [hvi]⟩)
      exact vecAndList_eval_false_iff.mpr ⟨u, hu, huf⟩
    · exact vecAndList_eval_true_iff.mpr fun u hu => (hL u hu).2 i hvi

/-- `M ⊆ Cl_∧(M)`. -/
theorem subset_clAnd {n : Nat} {M : ModelSet n} {v : BoolVec n} (hv : M v) : clAnd M v :=
  ⟨[v], by simp, fun w hw => by simp only [List.mem_singleton] at hw; exact hw ▸ hv,
    vecAndList_singleton v⟩

/-- Monotonicity of `clAnd`. -/
theorem clAnd_mono {n : Nat} {M₁ M₂ : ModelSet n} (h : entails M₁ M₂) :
    entails (clAnd M₁) (clAnd M₂) :=
  fun _ ⟨L, hne, hM, heq⟩ => ⟨L, hne, fun w hw => h w (hM w hw), heq⟩

/-- `clAnd M` is always Horn-closed. -/
theorem clAnd_isHornClosed {n : Nat} (M : ModelSet n) : IsHornClosed (clAnd M) := by
  rintro v w ⟨L₁, h1, hM1, rfl⟩ ⟨L₂, _, hM2, rfl⟩
  refine ⟨L₁ ++ L₂, by cases L₁ with | nil => exact absurd rfl h1 | cons _ _ => simp, ?_,
    vecAndList_append L₁ L₂⟩
  intro u hu; rcases List.mem_append.mp hu with h | h; exact hM1 u h; exact hM2 u h

/-- A Horn-closed set equals its meet-closure. -/
theorem clAnd_eq_self_of_hornClosed {n : Nat} {M : ModelSet n} (hH : IsHornClosed M)
    {v : BoolVec n} : clAnd M v ↔ M v := by
  constructor
  · rintro ⟨L, hne, hM, rfl⟩
    induction L with
    | nil => exact absurd rfl hne
    | cons a as ih =>
      cases as with
      | nil => rw [vecAndList_singleton]; exact hM a (List.mem_cons_self ..)
      | cons b bs =>
        have hrest : M (vecAndList (b :: bs)) :=
          ih (by simp) (fun w hw => hM w (List.mem_cons_of_mem _ hw))
        exact hH a (vecAndList (b :: bs)) (hM a (List.mem_cons_self ..)) hrest
  · exact subset_clAnd

/-- Idempotence of `clAnd`. -/
theorem clAnd_idemp {n : Nat} {M : ModelSet n} {v : BoolVec n} :
    clAnd (clAnd M) v ↔ clAnd M v :=
  clAnd_eq_self_of_hornClosed (clAnd_isHornClosed M)

/-- Model set generated by a list `C` of characteristic (or generating) vectors. -/
def clAndList {n : Nat} (C : List (BoolVec n)) : ModelSet n :=
  clAnd (fun w => w ∈ C)

/-- Decidable check for `v ∈ clAndList C`: `S = {w ∈ C | v ≤ w}` is nonempty with meet `v`. -/
def memClAndListb {n : Nat} (C : List (BoolVec n)) (v : BoolVec n) : Bool :=
  let S := C.filter (fun w => vecLeb v w)
  !S.isEmpty && vecEqb (vecAndList S) v

/-- Soundness and completeness of `memClAndListb`. -/
theorem memClAndListb_eq_true_iff {n : Nat} {C : List (BoolVec n)} {v : BoolVec n} :
    memClAndListb C v = true ↔ clAndList C v := by
  dsimp only [memClAndListb, clAndList]
  let S := C.filter (fun w => vecLeb v w)
  rw [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, vecEqb_eq_true_iff]
  constructor
  · rintro ⟨hne, heq⟩; exact ⟨S, hne, fun w hw => (List.mem_filter.mp hw).1, heq⟩
  · rintro ⟨L, hne, hC, rfl⟩
    have hLsub : ∀ w ∈ L, w ∈ S := fun w hw =>
      List.mem_filter.mpr ⟨hC w hw, vecLeb_eq_true_iff.mpr (vecAndList_le_of_mem hw)⟩
    have hSne : S ≠ [] := by
      cases L with
      | nil => exact absurd rfl hne
      | cons a _ => intro he; have := hLsub a (List.mem_cons_self ..); rw [he] at this; exact List.not_mem_nil this
    refine ⟨hSne, vecLe_antisymm ?_ ?_⟩
    · exact fun i hi => vecAndList_eval_true_iff.mpr fun w hw =>
        vecAndList_eval_true_iff.mp hi w (hLsub w hw)
    · exact vecLe_vecAndList_iff.mpr fun w hw =>
        vecLeb_eq_true_iff.mp (List.mem_filter.mp hw).2

/-- Decidable predicate instance for `clAndList C`. -/
instance instDecidableClAndList {n : Nat} (C : List (BoolVec n)) :
    DecidablePred (clAndList C) := fun v =>
  if h : memClAndListb C v = true then isTrue (memClAndListb_eq_true_iff.mp h)
  else isFalse (fun hc => h (memClAndListb_eq_true_iff.mpr hc))

/-- Extreme (characteristic) model predicate `v ∈ char*(M)`: `v ∈ M` and `v ∉ Cl_∧(M \ {v})`. -/
def isExtreme {n : Nat} (M : ModelSet n) (v : BoolVec n) : Prop :=
  M v ∧ ¬ clAnd (fun w => M w ∧ w ≠ v) v

/-- Representation theorem for minimal characteristic sets: if `M` is Horn-closed, then
`Cl_∧(char*(M)) = M`. -/
theorem clAnd_isExtreme_eq {n : Nat} {M : ModelSet n} (hH : IsHornClosed M) :
    ∀ v : BoolVec n, clAnd (isExtreme M) v ↔ M v := by
  intro v
  constructor
  · intro hv; exact (clAnd_eq_self_of_hornClosed hH).mp (clAnd_mono (fun _ hw => hw.1) v hv)
  · suffices hmain : ∀ k : Nat, ∀ v : BoolVec n,
        countFin (fun i => !v i) = k → M v → clAnd (isExtreme M) v from
      hmain (countFin (fun i => !v i)) v rfl
    intro k
    refine nat_strong_ind (P := fun k => ∀ v : BoolVec n,
      countFin (fun i => !v i) = k → M v → clAnd (isExtreme M) v) (fun k ih => ?_) k
    intro v hk hMv
    by_cases hext : isExtreme M v
    · exact subset_clAnd hext
    · have hcl : clAnd (fun w => M w ∧ w ≠ v) v := by
        by_cases hc : clAnd (fun w => M w ∧ w ≠ v) v
        · exact hc
        · exact absurd ⟨hMv, hc⟩ hext
      obtain ⟨L, hne, hL, rfl⟩ := hcl
      refine clAnd_idemp.mp ⟨L, hne, fun w hw => ?_, rfl⟩
      obtain ⟨hMw, hne_v⟩ := hL w hw
      have hle : vecLe (vecAndList L) w := vecAndList_le_of_mem hw
      have hdiff : ∃ j : Fin n, vecAndList L j = false ∧ w j = true := by
        by_cases hex : ∃ j : Fin n, vecAndList L j = false ∧ w j = true
        · exact hex
        · exfalso; apply hne_v; apply vecLe_antisymm _ hle
          intro j hwj; cases hvj : vecAndList L j; exact absurd ⟨j, hvj, hwj⟩ hex; rfl
      obtain ⟨j, hvj, hwj⟩ := hdiff
      have hlt : countFin (fun i => !w i) < k := by
        rw [← hk]; dsimp only [countFin]
        rw [List.countP_eq_length_filter, List.countP_eq_length_filter]
        apply nodup_length_lt_of_ssubset ((List.nodup_finRange n).filter _) _
          (List.mem_filter.mpr ⟨List.mem_finRange j, by simp [hvj]⟩)
          (fun hm => by have := (List.mem_filter.mp hm).2; rw [hwj] at this; contradiction)
        intro i hi
        have hwi : w i = false := by
          have h := (List.mem_filter.mp hi).2; cases hw' : w i; rfl; rw [hw'] at h; contradiction
        have hvi : vecAndList L i = false := by
          cases hv' : vecAndList L i; rfl; have := hle i hv'; rw [hwi] at this; contradiction
        exact List.mem_filter.mpr ⟨List.mem_finRange i, by simp [hvi]⟩
      exact ih (countFin (fun i => !w i)) hlt w rfl hMw

/-- Uniqueness of `char*(M)`: every generating set `G ⊆ M` with `Cl_∧(G) = M` contains
all extreme models of `M`. -/
theorem isExtreme_subset_of_gen {n : Nat} {M G : ModelSet n}
    (hGM : entails G M) (hgen : entails M (clAnd G)) :
    entails (isExtreme M) G := by
  intro v ⟨hMv, hnot⟩
  by_cases hvG : G v
  · exact hvG
  · exfalso; apply hnot
    obtain ⟨L, hne, hL, rfl⟩ := hgen v hMv
    exact ⟨L, hne, fun w hw => ⟨hGM w (hL w hw), fun heq => hvG (heq ▸ hL w hw)⟩, rfl⟩

/-- Decidable check for whether `v ∈ C` is extreme in `clAndList C`. -/
def isExtremeInListb {n : Nat} (C : List (BoolVec n)) (v : BoolVec n) : Bool :=
  C.contains v && !memClAndListb (C.filter (fun w => w != v)) v

/-- Soundness and completeness of `isExtremeInListb` against `isExtreme (clAndList C)`. -/
theorem isExtremeInListb_eq_true_iff {n : Nat} {C : List (BoolVec n)} {v : BoolVec n} :
    isExtremeInListb C v = true ↔ isExtreme (clAndList C) v := by
  dsimp only [isExtremeInListb, isExtreme]
  rw [Bool.and_eq_true, contains_true_iff_mem, Bool.not_eq_true']
  constructor
  · rintro ⟨hvC, hnot⟩
    refine ⟨subset_clAnd hvC, fun hcl => ?_⟩
    have ht : memClAndListb (C.filter (fun w => w != v)) v = true := by
      apply memClAndListb_eq_true_iff.mpr
      obtain ⟨L, hne, hL, rfl⟩ := hcl
      refine clAnd_idemp.mp ⟨L, hne, fun w hw => ?_, rfl⟩
      obtain ⟨⟨Lw, hLw_ne, hLwC, rfl⟩, hne_v⟩ := hL w hw
      refine ⟨Lw, hLw_ne, fun u hu => List.mem_filter.mpr ⟨hLwC u hu, ?_⟩, rfl⟩
      simp only [bne_iff_ne, ne_eq]
      intro heq; apply hne_v
      exact vecLe_antisymm (heq ▸ vecAndList_le_of_mem hu) (vecAndList_le_of_mem hw)
    rw [hnot] at ht; contradiction
  · rintro ⟨hvM, hnot⟩
    have hvC : v ∈ C :=
      isExtreme_subset_of_gen (fun _ hw => subset_clAnd hw) (fun _ hw => hw) v ⟨hvM, hnot⟩
    refine ⟨hvC, ?_⟩
    cases h : memClAndListb (C.filter (fun w => w != v)) v
    · rfl
    · exfalso; apply hnot
      obtain ⟨L, hne, hL, rfl⟩ := memClAndListb_eq_true_iff.mp h
      exact ⟨L, hne, fun w hw => by
        obtain ⟨hwC, hne'⟩ := List.mem_filter.mp (hL w hw)
        exact ⟨subset_clAnd hwC, by simpa using hne'⟩, rfl⟩

/-- Horn envelope `Σ_e` of a theory `M`: `mod(Σ_e) = Cl_∧(mod(Σ))`. -/
def hornEnvelope {n : Nat} (M : ModelSet n) : ModelSet n := clAnd M

/-- Repaired characterization of the Horn envelope (Makino & Ono, Sec. 5): `hornEnvelope M` is
the least Horn-closed upper bound of `M` under model inclusion `mod(Σ_e) ⊇ mod(Σ)` (not
characteristic-set inclusion `char(Σ_e) ⊇ char(Σ)`, which fails in general). -/
theorem hornEnvelope_least_upper_bound {n : Nat} (M : ModelSet n) :
    entails M (hornEnvelope M) ∧
    IsHornClosed (hornEnvelope M) ∧
    ∀ H : ModelSet n, IsHornClosed H → entails M H → entails (hornEnvelope M) H :=
  ⟨fun _ hv => subset_clAnd hv, clAnd_isHornClosed M,
   fun _ hH hMH v hv => (clAnd_eq_self_of_hornClosed hH).mp (clAnd_mono hMH v hv)⟩

/-! ## Section 2: Clauses, Horn CNFs, `BussK14` Bridge, and Interior/Exterior Operators -/

/-- A propositional clause over `n` variables, separated into positive (`P(c)`) and negative
(`N(c)`) variable index lists. -/
structure HClause (n : Nat) where
  pos : List (Fin n)
  neg : List (Fin n)
  deriving DecidableEq, Repr

/-- Number of literal occurrences `|c| = |P(c)| + |N(c)|`. -/
def HClause.size {n : Nat} (c : HClause n) : Nat := c.pos.length + c.neg.length

/-- Non-tautology condition `P(c) ∩ N(c) = ∅`. -/
def HClause.NonTaut {n : Nat} (c : HClause n) : Prop :=
  ∀ i : Fin n, i ∈ c.pos → i ∉ c.neg

/-- Well-formedness of a clause: duplicate-free `P(c)` and `N(c)` and non-tautological. -/
def HClause.WF {n : Nat} (c : HClause n) : Prop :=
  c.pos.Nodup ∧ c.neg.Nodup ∧ c.NonTaut

/-- A clause is Horn iff it has at most one positive literal (`|P(c)| ≤ 1`). -/
def HClause.IsHorn {n : Nat} (c : HClause n) : Prop := c.pos.length ≤ 1

/-- A clause is purely negative iff it has no positive literals (`P(c) = ∅`). -/
def HClause.IsNegative {n : Nat} (c : HClause n) : Prop := c.pos = []

/-- Boolean evaluation of a clause `c` under model `v`. -/
def HClause.eval {n : Nat} (c : HClause n) (v : BoolVec n) : Bool :=
  c.pos.any (fun i => v i) || c.neg.any (fun i => !v i)

/-- `c.eval v = true` iff some positive literal is `true` or some negative literal is `false`. -/
theorem HClause.eval_eq_true_iff {n : Nat} {c : HClause n} {v : BoolVec n} :
    c.eval v = true ↔ (∃ i ∈ c.pos, v i = true) ∨ (∃ i ∈ c.neg, v i = false) := by
  dsimp only [HClause.eval]
  rw [Bool.or_eq_true, List.any_eq_true, List.any_eq_true]
  constructor
  · rintro (⟨i, hi, hv⟩ | ⟨i, hi, hv⟩)
    · exact Or.inl ⟨i, hi, hv⟩
    · exact Or.inr ⟨i, hi, by cases h : v i <;> simp [h] at hv ⊢⟩
  · rintro (⟨i, hi, hv⟩ | ⟨i, hi, hv⟩)
    · exact Or.inl ⟨i, hi, hv⟩
    · exact Or.inr ⟨i, hi, by simp [hv]⟩

/-- `c.eval v = false` iff every positive literal is `false` and every negative literal is `true`. -/
theorem HClause.eval_eq_false_iff {n : Nat} {c : HClause n} {v : BoolVec n} :
    c.eval v = false ↔ (∀ i ∈ c.pos, v i = false) ∧ (∀ i ∈ c.neg, v i = true) := by
  constructor
  · intro hf
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · cases h : v i; rfl
      have ht := HClause.eval_eq_true_iff.mpr (Or.inl ⟨i, hi, h⟩); rw [hf] at ht; contradiction
    · cases h : v i
      · have ht := HClause.eval_eq_true_iff.mpr (Or.inr ⟨i, hi, h⟩); rw [hf] at ht; contradiction
      · rfl
  · rintro ⟨hp, hn⟩
    cases he : c.eval v
    · rfl
    · rcases HClause.eval_eq_true_iff.mp he with ⟨i, hi, hv⟩ | ⟨i, hi, hv⟩
      · rw [hp i hi] at hv; contradiction
      · rw [hn i hi] at hv; contradiction

/-- Unique minimal model `v^*` falsifying a non-tautological clause `c` (`ON(v^*) = N(c)`). -/
def HClause.minFalsifying {n : Nat} (c : HClause n) : BoolVec n :=
  fun i => c.neg.contains i

/-- `minFalsifying c` falsifies `c` whenever `c` is non-tautological. -/
theorem HClause.eval_minFalsifying {n : Nat} {c : HClause n} (hnt : c.NonTaut) :
    c.eval c.minFalsifying = false := by
  rw [HClause.eval_eq_false_iff]
  refine ⟨fun i hi => ?_, fun i hi => contains_true_iff_mem.mpr hi⟩
  dsimp only [HClause.minFalsifying]
  cases hc : c.neg.contains i; rfl; exact absurd (contains_true_iff_mem.mp hc) (hnt i hi)

/-- `minFalsifying c ≤ v` for every model `v` falsifying `c`. -/
theorem HClause.minFalsifying_le_of_eval_false {n : Nat} {c : HClause n} {v : BoolVec n}
    (hf : c.eval v = false) : vecLe c.minFalsifying v :=
  fun i hi => (HClause.eval_eq_false_iff.mp hf).2 i (contains_true_iff_mem.mp hi)

/-- A CNF theory over `n` variables as a list of clauses. -/
abbrev CNF (n : Nat) := List (HClause n)

/-- Well-formedness of a CNF theory. -/
def CNF.WF {n : Nat} (Γ : CNF n) : Prop := ∀ d ∈ Γ, d.WF

/-- A CNF theory is Horn iff every clause in it is Horn. -/
def CNF.IsHorn {n : Nat} (Γ : CNF n) : Prop := ∀ d ∈ Γ, d.IsHorn

/-- A CNF theory is purely negative iff every clause in it has no positive literals. -/
def CNF.IsNegative {n : Nat} (Γ : CNF n) : Prop := ∀ d ∈ Γ, d.IsNegative

/-- Boolean evaluation of a CNF theory `Γ` under model `v`. -/
def CNF.eval {n : Nat} (Γ : CNF n) (v : BoolVec n) : Bool := Γ.all (fun d => d.eval v)

/-- Formula length `‖Γ‖ = ∑_{d ∈ Γ} |d|`. -/
def CNF.normSize {n : Nat} (Γ : CNF n) : Nat := (Γ.map HClause.size).sum

/-- Model set `mod(c)` of a single clause. -/
def modOfClause {n : Nat} (c : HClause n) : ModelSet n := fun v => c.eval v = true

/-- Model set `mod(Γ)` of a CNF theory. -/
def modOf {n : Nat} (Γ : CNF n) : ModelSet n := fun v => Γ.eval v = true

/-- Clause entailment `M ⊨ c`. -/
def entailsClause {n : Nat} (M : ModelSet n) (c : HClause n) : Prop :=
  entails M (modOfClause c)

/-- Every Horn clause's model set is closed under componentwise AND. -/
theorem modOfClause_isHornClosed {n : Nat} {d : HClause n} (hH : d.IsHorn) :
    IsHornClosed (modOfClause d) := by
  intro v w hv hw
  dsimp only [modOfClause] at hv hw ⊢
  rw [HClause.eval_eq_true_iff] at hv hw ⊢
  rcases hv with ⟨i, hip, hvi⟩ | ⟨i, hin, hvi⟩
  · rcases hw with ⟨j, hjp, hwj⟩ | ⟨j, hjn, hwj⟩
    · have hij : i = j := by
        cases hp : d.pos with
        | nil => rw [hp] at hip; exact absurd hip List.not_mem_nil
        | cons a as =>
          dsimp only [HClause.IsHorn] at hH; rw [hp] at hH hip hjp
          cases as with
          | nil => simp only [List.mem_singleton] at hip hjp; rw [hip, hjp]
          | cons _ _ => simp at hH
      subst hij; exact Or.inl ⟨i, hip, by simp [vecAnd, hvi, hwj]⟩
    · exact Or.inr ⟨j, hjn, by simp [vecAnd, hwj]⟩
  · exact Or.inr ⟨i, hin, by simp [vecAnd, hvi]⟩

/-- Every Horn CNF theory has a Horn-closed model set. -/
theorem modOf_isHornClosed {n : Nat} {Γ : CNF n} (hH : Γ.IsHorn) :
    IsHornClosed (modOf Γ) := fun v w hv hw =>
  List.all_eq_true.mpr fun d hd =>
    modOfClause_isHornClosed (hH d hd) v w
      (List.all_eq_true.mp hv d hd) (List.all_eq_true.mp hw d hd)

/-- Every negative CNF theory has a downward-closed model set. -/
theorem modOf_isDownwardClosed {n : Nat} {Γ : CNF n} (hN : Γ.IsNegative) :
    IsDownwardClosed (modOf Γ) := by
  intro v w hw hle
  refine List.all_eq_true.mpr fun d hd => ?_
  rcases HClause.eval_eq_true_iff.mp (List.all_eq_true.mp hw d hd) with ⟨i, hip, _⟩ | ⟨i, hin, hwi⟩
  · rw [hN d hd] at hip; exact absurd hip List.not_mem_nil
  · exact HClause.eval_eq_true_iff.mpr (Or.inr ⟨i, hin, by
      cases hvi : v i; rfl; have := hle i hvi; rw [hwi] at this; contradiction⟩)

/-- Embed a `BoolVec n` as a `Nat → Bool` assignment for `PNP.BussK14`. -/
def BoolVec.toAssign {n : Nat} (v : BoolVec n) : Nat → Bool :=
  fun k => if h : k < n then v ⟨k, h⟩ else false

/-- Embed an `HClause n` as a `PNP.BussK14.Clause` (`List BussK14.Lit`). -/
def HClause.toBussClause {n : Nat} (c : HClause n) : BussK14.Clause :=
  c.pos.map (fun i => ⟨i.val, true⟩) ++ c.neg.map (fun i => ⟨i.val, false⟩)

/-- Exact semantic agreement between `HClause.eval` and `PNP.BussK14.Clause.eval`. -/
theorem HClause.eval_eq_buss {n : Nat} (c : HClause n) (v : BoolVec n) :
    c.eval v = c.toBussClause.eval v.toAssign := by
  cases h1 : c.eval v <;> cases h2 : c.toBussClause.eval v.toAssign
  · rfl
  · exfalso
    obtain ⟨l, hl, hlt⟩ := BussK14.Clause.eval_eq_true_iff.mp h2
    rcases List.mem_append.mp hl with hp | hn
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
      simp only [BussK14.Lit.eval, BoolVec.toAssign, ↓reduceIte, i.isLt, ↓reduceDIte] at hlt
      have ht := HClause.eval_eq_true_iff.mpr (Or.inl ⟨i, hi, hlt⟩); rw [h1] at ht; contradiction
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hn
      simp only [BussK14.Lit.eval, BoolVec.toAssign, Bool.false_eq_true, ↓reduceIte,
        i.isLt, ↓reduceDIte, Bool.not_eq_true'] at hlt
      have ht := HClause.eval_eq_true_iff.mpr (Or.inr ⟨i, hi, hlt⟩); rw [h1] at ht; contradiction
  · exfalso
    have hbt : c.toBussClause.eval v.toAssign = true := by
      apply BussK14.Clause.eval_eq_true_iff.mpr
      rcases HClause.eval_eq_true_iff.mp h1 with ⟨i, hi, hvi⟩ | ⟨i, hi, hvi⟩
      · exact ⟨⟨i.val, true⟩, List.mem_append_left _ (List.mem_map.mpr ⟨i, hi, rfl⟩),
          by simp [BussK14.Lit.eval, BoolVec.toAssign, i.isLt, hvi]⟩
      · exact ⟨⟨i.val, false⟩, List.mem_append_right _ (List.mem_map.mpr ⟨i, hi, rfl⟩),
          by simp [BussK14.Lit.eval, BoolVec.toAssign, i.isLt, hvi]⟩
    rw [h2] at hbt; contradiction
  · rfl

/-- Exact semantic agreement between `CNF.eval` and `PNP.BussK14` CNF evaluation. -/
theorem CNF.eval_eq_buss {n : Nat} (Γ : CNF n) (v : BoolVec n) :
    Γ.eval v = (Γ.map HClause.toBussClause).all (BussK14.Clause.eval v.toAssign) := by
  induction Γ with
  | nil => rfl
  | cons d ds ih =>
    dsimp only [CNF.eval]
    rw [List.all_cons, List.map_cons, List.all_cons, HClause.eval_eq_buss]
    exact congrArg _ ih

/-- `PNP.BussK14` resolution-step bridge (used in **Lemma 6**): resolving `c ∨ x_j` and
`c ∨ ¬x_j` on literal `⟨j.val, true⟩` and its complement `Lit.neg` derives `c`. -/
theorem bussK14_res_step_bridge {n : Nat} (c : HClause n) (j : Fin n) (v : BoolVec n)
    (hp : ({ pos := j :: c.pos, neg := c.neg } : HClause n).toBussClause.eval v.toAssign = true)
    (hn : ({ pos := c.pos, neg := j :: c.neg } : HClause n).toBussClause.eval v.toAssign = true) :
    c.toBussClause.eval v.toAssign = true := by
  let piv : BussK14.Lit := ⟨j.val, true⟩
  obtain ⟨l₁, hl₁, hv₁⟩ := BussK14.Clause.eval_eq_true_iff.mp hp
  obtain ⟨l₂, hl₂, hv₂⟩ := BussK14.Clause.eval_eq_true_iff.mp hn
  by_cases h1 : l₁ = piv
  · subst h1
    by_cases h2 : l₂ = piv.neg
    · subst h2; rw [BussK14.Lit.eval_neg, hv₁] at hv₂; contradiction
    · refine BussK14.Clause.eval_eq_true_iff.mpr ⟨l₂, ?_, hv₂⟩
      rcases List.mem_append.mp hl₂ with ha | hb
      · exact List.mem_append_left _ ha
      · simp only [List.map_cons, List.mem_cons] at hb
        exact List.mem_append_right _ (hb.resolve_left h2)
  · refine BussK14.Clause.eval_eq_true_iff.mpr ⟨l₁, ?_, hv₁⟩
    rcases List.mem_append.mp hl₁ with ha | hb
    · simp only [List.map_cons, List.mem_cons] at ha
      exact List.mem_append_left _ (ha.resolve_left h1)
    · exact List.mem_append_right _ hb

/-- The `α`-interior `σ_{-α}(M)`: models `v` whose entire `α`-ball lies inside `M` (Eq. 1). -/
def interior {n : Nat} (α : Nat) (M : ModelSet n) : ModelSet n :=
  fun v => ∀ w : BoolVec n, hammingDist v w ≤ α → M w

/-- The `α`-exterior `σ_α(M)`: models `v` whose `α`-ball intersects `M` (Eq. 2). -/
def exterior {n : Nat} (α : Nat) (M : ModelSet n) : ModelSet n :=
  fun v => ∃ w : BoolVec n, hammingDist v w ≤ α ∧ M w

/-- Decidable predicate instance for `interior α M`. -/
instance instDecidableInterior {n : Nat} (α : Nat) (M : ModelSet n) [DecidablePred M] :
    DecidablePred (interior α M) := fun v =>
  instDecidableForallBoolVec (fun w => hammingDist v w ≤ α → M w)

/-- Decidable predicate instance for `exterior α M`. -/
instance instDecidableExterior {n : Nat} (α : Nat) (M : ModelSet n) [DecidablePred M] :
    DecidablePred (exterior α M) := fun v =>
  instDecidableExistsBoolVec (fun w => hammingDist v w ≤ α ∧ M w)

/-- `σ_0(M) = M` for the interior operator. -/
theorem interior_zero {n : Nat} (M : ModelSet n) (v : BoolVec n) :
    interior 0 M v ↔ M v :=
  ⟨fun h => h v (by simp),
   fun h _ hd => hammingDist_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hd) ▸ h⟩

/-- `σ_0(M) = M` for the exterior operator. -/
theorem exterior_zero {n : Nat} (M : ModelSet n) (v : BoolVec n) :
    exterior 0 M v ↔ M v :=
  ⟨fun ⟨_, hd, hw⟩ => hammingDist_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hd) ▸ hw,
   fun hv => ⟨v, by simp, hv⟩⟩

/-- Monotonicity of `interior` in `M`. -/
theorem interior_mono {n : Nat} {α : Nat} {M₁ M₂ : ModelSet n} (h : entails M₁ M₂) :
    entails (interior α M₁) (interior α M₂) := fun _ hv w hd => h w (hv w hd)

/-- Monotonicity of `exterior` in `M`. -/
theorem exterior_mono {n : Nat} {α : Nat} {M₁ M₂ : ModelSet n} (h : entails M₁ M₂) :
    entails (exterior α M₁) (exterior α M₂) := fun _ ⟨w, hd, hw⟩ => ⟨w, hd, h w hw⟩

/-- Antitonicity of `interior` in `α`: `β ≤ α → σ_{-α}(M) ⊨ σ_{-β}(M)`. -/
theorem interior_anti_alpha {n : Nat} {α β : Nat} (h : β ≤ α) (M : ModelSet n) :
    entails (interior α M) (interior β M) := fun _ hv w hd => hv w (Nat.le_trans hd h)

/-- Monotonicity of `exterior` in `α`: `α ≤ β → σ_α(M) ⊨ σ_β(M)`. -/
theorem exterior_mono_alpha {n : Nat} {α β : Nat} (h : α ≤ β) (M : ModelSet n) :
    entails (exterior α M) (exterior β M) := fun _ ⟨w, hd, hw⟩ => ⟨w, Nat.le_trans hd h, hw⟩

/-- Composition law for interiors: `σ_{-α}(σ_{-β}(M)) = σ_{-(α+β)}(M)`. -/
theorem interior_interior {n : Nat} (α β : Nat) (M : ModelSet n) (v : BoolVec n) :
    interior α (interior β M) v ↔ interior (α + β) M v :=
  ⟨fun hv _ hdw => let ⟨u, hvu, huw⟩ := exists_hamming_midpoint hdw; hv u hvu _ huw,
   fun hv u hvu w huw => hv w (Nat.le_trans (hammingDist_triangle v u w) (Nat.add_le_add hvu huw))⟩

/-- Composition law for exteriors: `σ_α(σ_β(M)) = σ_{α+β}(M)`. -/
theorem exterior_exterior {n : Nat} (α β : Nat) (M : ModelSet n) (v : BoolVec n) :
    exterior α (exterior β M) v ↔ exterior (α + β) M v :=
  ⟨fun ⟨u, hvu, w, huw, hMw⟩ =>
     ⟨w, Nat.le_trans (hammingDist_triangle v u w) (Nat.add_le_add hvu huw), hMw⟩,
   fun ⟨w, hvw, hMw⟩ =>
     let ⟨u, hvu, huw⟩ := exists_hamming_midpoint hvw; ⟨u, hvu, w, huw, hMw⟩⟩

/-- Equation `(3)` when `β ≤ α`: `σ_α(σ_{-β}(M)) ⊨ σ_{α - β}(M) ⊨ σ_{-β}(σ_α(M))`. -/
theorem eq3_ge {n : Nat} {α β : Nat} (h : β ≤ α) (M : ModelSet n) :
    entails (exterior α (interior β M)) (exterior (α - β) M) ∧
    entails (exterior (α - β) M) (interior β (exterior α M)) := by
  refine ⟨fun v ⟨u, hvu, hu⟩ => ?_, fun v ⟨w, hvw, hMw⟩ u hvu => ?_⟩
  · obtain ⟨w, hvw, hwu⟩ := exists_hamming_midpoint (v := v) (w := u) (α := α - β) (β := β) (by omega)
    exact ⟨w, hvw, hu w (by rw [hammingDist_comm]; exact hwu)⟩
  · have ht := hammingDist_triangle u v w; rw [hammingDist_comm u v] at ht
    exact ⟨w, by omega, hMw⟩

/-- Equation `(3)` when `α ≤ β`: `σ_α(σ_{-β}(M)) ⊨ σ_{-(β - α)}(M) ⊨ σ_{-β}(σ_α(M))`. -/
theorem eq3_le {n : Nat} {α β : Nat} (h : α ≤ β) (M : ModelSet n) :
    entails (exterior α (interior β M)) (interior (β - α) M) ∧
    entails (interior (β - α) M) (interior β (exterior α M)) := by
  refine ⟨fun v ⟨u, hvu, hu⟩ w hvw => ?_, fun v hv u hvu => ?_⟩
  · have ht := hammingDist_triangle u v w; rw [hammingDist_comm u v] at ht
    exact hu w (by omega)
  · obtain ⟨w, huw, hwv⟩ := exists_hamming_midpoint (v := u) (w := v) (α := α) (β := β - α)
      (by rw [hammingDist_comm]; omega)
    exact ⟨w, huw, hv w (by rw [hammingDist_comm]; exact hwv)⟩

/-- Equation `(4)`: `σ_{-α}` distributes over theory union (model intersection). -/
theorem interior_inter {n : Nat} (α : Nat) (M₁ M₂ : ModelSet n) (v : BoolVec n) :
    interior α (fun w => M₁ w ∧ M₂ w) v ↔ interior α M₁ v ∧ interior α M₂ v :=
  ⟨fun h => ⟨fun w hd => (h w hd).1, fun w hd => (h w hd).2⟩,
   fun ⟨h1, h2⟩ w hd => ⟨h1 w hd, h2 w hd⟩⟩

/-- Equation `(4)` iterated over a CNF theory `Γ`: `v ∈ σ_{-α}(Γ)` iff `v ∈ σ_{-α}(d)` for
every clause `d ∈ Γ`. -/
theorem interior_modOf_iff_all {n : Nat} (α : Nat) (Γ : CNF n) (v : BoolVec n) :
    interior α (modOf Γ) v ↔ ∀ d ∈ Γ, interior α (modOfClause d) v :=
  ⟨fun hv d hd w hdw => List.all_eq_true.mp (hv w hdw) d hd,
   fun hall w hdw => List.all_eq_true.mpr fun d hd => hall d hd w hdw⟩

/-- Equation `(5)`: `σ_α(Σ₁ ∪ Σ₂) ⊨ σ_α(Σ₁) ∪ σ_α(Σ₂)` (one-way entailment). -/
theorem exterior_inter_subset {n : Nat} (α : Nat) (M₁ M₂ : ModelSet n) :
    entails (exterior α (fun w => M₁ w ∧ M₂ w))
      (fun v => exterior α M₁ v ∧ exterior α M₂ v) :=
  fun _ ⟨w, hd, h1, h2⟩ => ⟨⟨w, hd, h1⟩, ⟨w, hd, h2⟩⟩

/-- The `α`-interior of any Horn-closed theory is Horn-closed (Makino & Ono, Sec. 2). -/
theorem interior_isHornClosed {n : Nat} (α : Nat) {M : ModelSet n} (hH : IsHornClosed M) :
    IsHornClosed (interior α M) := by
  intro v₁ v₂ hv₁ hv₂ w hdw
  let w₁ : BoolVec n := fun i => if w i == (vecAnd v₁ v₂) i then v₁ i else w i
  let w₂ : BoolVec n := fun i => if w i == (vecAnd v₁ v₂) i then v₂ i else w i
  have hw_eq : vecAnd w₁ w₂ = w := funext fun i => by
    have hb : ∀ a b c : Bool,
        ((if (c == (a && b)) then a else c) && (if (c == (a && b)) then b else c)) = c := by
      decide
    exact hb (v₁ i) (v₂ i) (w i)
  have hd1 : hammingDist v₁ w₁ ≤ hammingDist (vecAnd v₁ v₂) w := countFin_mono fun i hi => by
    dsimp only [w₁] at hi
    cases h1 : v₁ i <;> cases h2 : v₂ i <;> cases hw : w i <;> simp [vecAnd, h1, h2, hw] at hi ⊢
  have hd2 : hammingDist v₂ w₂ ≤ hammingDist (vecAnd v₁ v₂) w := countFin_mono fun i hi => by
    dsimp only [w₂] at hi
    cases h1 : v₁ i <;> cases h2 : v₂ i <;> cases hw : w i <;> simp [vecAnd, h1, h2, hw] at hi ⊢
  rw [← hw_eq]; exact hH w₁ w₂ (hv₁ w₁ (Nat.le_trans hd1 hdw)) (hv₂ w₂ (Nat.le_trans hd2 hdw))

/-- The `α`-exterior of a downward-closed theory is downward-closed. -/
theorem exterior_isDownwardClosed {n : Nat} (α : Nat) {M : ModelSet n}
    (hd : IsDownwardClosed M) : IsDownwardClosed (exterior α M) := by
  rintro v' v ⟨w, hvw, hMw⟩ hle
  refine ⟨vecAnd v' w, Nat.le_trans ?_ hvw,
    hd (vecAnd v' w) w hMw (fun _ hi => (Bool.and_eq_true _ _).mp hi |>.2)⟩
  exact countFin_mono fun i hi => by
    dsimp only [vecAnd] at hi
    cases hv' : v' i <;> cases hw : w i <;> simp [hv', hw] at hi
    simp [hle i hv']

/-- The `α`-interior of a downward-closed theory is consistent iff `0^n` belongs to it. -/
theorem interior_consistent_iff_allZeros {n : Nat} (α : Nat) {M : ModelSet n}
    (hd : IsDownwardClosed M) :
    (∃ v : BoolVec n, interior α M v) ↔ interior α M (allZeros n) := by
  refine ⟨fun ⟨v, hv⟩ u hu => ?_, fun h0 => ⟨allZeros n, h0⟩⟩
  have hvw : hammingDist v (vecOr v u) ≤ hammingDist (allZeros n) u := countFin_mono fun i hi => by
    dsimp only [vecOr] at hi
    cases hv' : v i <;> cases hu' : u i <;> simp [allZeros, hv', hu'] at hi ⊢
  exact hd u (vecOr v u) (hv (vecOr v u) (Nat.le_trans hvw hu))
    (fun _ hi => by simp [vecOr, hi])

/-- For any negative CNF theory `Γ`, `σ_α(Γ)_e = σ_α(Γ)` (Makino & Ono, Sec. 5.2). -/
theorem hornEnvelope_exterior_of_negative {n : Nat} (α : Nat) {Γ : CNF n}
    (hN : Γ.IsNegative) (v : BoolVec n) :
    hornEnvelope (exterior α (modOf Γ)) v ↔ exterior α (modOf Γ) v :=
  clAnd_eq_self_of_hornClosed
    (isHornClosed_of_isDownwardClosed (exterior_isDownwardClosed α (modOf_isDownwardClosed hN)))

/-- **Lemma 9** (Galois adjunction): `σ_α(M₁) ⊨ M₂ ↔ M₁ ⊨ σ_{-α}(M₂)`. -/
theorem lemma9_galois {n : Nat} (α : Nat) (M₁ M₂ : ModelSet n) :
    entails (exterior α M₁) M₂ ↔ entails M₁ (interior α M₂) :=
  ⟨fun h v hv w hvw => h w ⟨v, by rw [hammingDist_comm]; exact hvw, hv⟩,
   fun h v ⟨w, hvw, hw⟩ => h w hw v (by rw [hammingDist_comm]; exact hvw)⟩

/-! ## Section 3: Repaired Lemma 3 and Lemmas 4–6 -/

/-- Number of literals in clause `c` satisfied by model `v`
(`|ON(v) ∩ P(c)| + |OFF(v) ∩ N(c)|`). -/
def countTrueLits {n : Nat} (c : HClause n) (v : BoolVec n) : Nat :=
  c.pos.countP (fun i => v i) + c.neg.countP (fun i => !v i)

/-- Every model `w` falsifying a well-formed clause `c` has `d_H(v, w) ≥ countTrueLits c v`. -/
theorem countTrueLits_le_dist_of_eval_false {n : Nat} {c : HClause n} (hwf : c.WF)
    {v w : BoolVec n} (hf : c.eval w = false) :
    countTrueLits c v ≤ hammingDist v w := by
  obtain ⟨hpos_nd, hneg_nd, hnt⟩ := hwf
  obtain ⟨hwp, hwn⟩ := HClause.eval_eq_false_iff.mp hf
  let S₁ := c.pos.filter (fun i => v i)
  let S₂ := c.neg.filter (fun i => !v i)
  have h12_nd : (S₁ ++ S₂).Nodup :=
    List.nodup_append.mpr ⟨hpos_nd.filter _, hneg_nd.filter _,
      fun a ha b hb heq => hnt a (List.mem_filter.mp ha).1 (List.mem_filter.mp (heq ▸ hb)).1⟩
  have hle := nodup_length_le_of_subset h12_nd
    (l₂ := (List.finRange n).filter (fun i => v i != w i)) fun i hi => by
    refine List.mem_filter.mpr ⟨List.mem_finRange i, ?_⟩
    rcases List.mem_append.mp hi with h1 | h2
    · obtain ⟨hip, hvi⟩ := List.mem_filter.mp h1; rw [hvi, hwp i hip]; rfl
    · obtain ⟨hin, hvi⟩ := List.mem_filter.mp h2
      have hvif : v i = false := by cases h : v i <;> simp [h] at hvi ⊢
      rw [hvif, hwn i hin]; rfl
  dsimp only [countTrueLits, hammingDist, countFin]
  rw [List.countP_eq_length_filter, List.countP_eq_length_filter, List.countP_eq_length_filter]
  simpa [S₁, S₂, List.length_append] using hle

/-- For a well-formed clause `c` and any model `v`, there exists a model `w` falsifying `c`
at exact Hamming distance `countTrueLits c v`. -/
theorem exists_falsifying_dist_eq {n : Nat} {c : HClause n} (hwf : c.WF) (v : BoolVec n) :
    ∃ w : BoolVec n, c.eval w = false ∧ hammingDist v w = countTrueLits c v := by
  obtain ⟨hpos_nd, hneg_nd, hnt⟩ := hwf
  let S₁ := c.pos.filter (fun i => v i)
  let S₂ := c.neg.filter (fun i => !v i)
  have h12_nd : (S₁ ++ S₂).Nodup :=
    List.nodup_append.mpr ⟨hpos_nd.filter _, hneg_nd.filter _,
      fun a ha b hb heq => hnt a (List.mem_filter.mp ha).1 (List.mem_filter.mp (heq ▸ hb)).1⟩
  refine ⟨flipSet v (S₁ ++ S₂), ?_, ?_⟩
  · rw [HClause.eval_eq_false_iff]
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · dsimp only [flipSet]
      cases hvi : v i
      · have hc : (S₁ ++ S₂).contains i = false := by
          cases hc' : (S₁ ++ S₂).contains i
          · rfl
          · exfalso; rcases List.mem_append.mp (contains_true_iff_mem.mp hc') with h1 | h2
            · have := (List.mem_filter.mp h1).2; rw [hvi] at this; contradiction
            · exact hnt i hi (List.mem_filter.mp h2).1
        rw [hc]; simp
      · rw [contains_true_iff_mem.mpr (List.mem_append_left _ (List.mem_filter.mpr ⟨hi, hvi⟩))]
        simp
    · dsimp only [flipSet]
      cases hvi : v i
      · rw [contains_true_iff_mem.mpr
          (List.mem_append_right _ (List.mem_filter.mpr ⟨hi, by simp [hvi]⟩))]
        simp
      · have hc : (S₁ ++ S₂).contains i = false := by
          cases hc' : (S₁ ++ S₂).contains i
          · rfl
          · exfalso; rcases List.mem_append.mp (contains_true_iff_mem.mp hc') with h1 | h2
            · exact hnt i (List.mem_filter.mp h1).1 hi
            · have := (List.mem_filter.mp h2).2; rw [hvi] at this; contradiction
        rw [hc]; simp
  · rw [hammingDist_flipSet v h12_nd, List.length_append]
    dsimp only [countTrueLits, S₁, S₂]
    rw [List.countP_eq_length_filter, List.countP_eq_length_filter]

/-- Core threshold characterization of clause interior: `v ∈ σ_{-α}(c) ↔ α < countTrueLits c v`. -/
theorem interior_clause_iff_countTrueLits {n : Nat} {c : HClause n} (hwf : c.WF)
    (α : Nat) (v : BoolVec n) :
    interior α (modOfClause c) v ↔ α < countTrueLits c v := by
  constructor
  · intro hv
    obtain ⟨w, hwf_c, hdist⟩ := exists_falsifying_dist_eq hwf v
    by_cases hle : countTrueLits c v ≤ α
    · have ht : c.eval w = true := hv w (hdist ▸ hle); rw [hwf_c] at ht; contradiction
    · omega
  · intro hlt w hdw
    dsimp only [modOfClause]
    cases hc : c.eval w
    · have hle := countTrueLits_le_dist_of_eval_false hwf (v := v) hc; omega
    · rfl

/-- Core threshold characterization of exterior clause entailment:
`σ_α(M) ⊨ c ↔ ∀ w ∈ M, α < countTrueLits c w`. -/
theorem exterior_entailsClause_iff {n : Nat} {M : ModelSet n} {c : HClause n} (hwf : c.WF)
    (α : Nat) :
    entailsClause (exterior α M) c ↔ ∀ w, M w → α < countTrueLits c w := by
  dsimp only [entailsClause]; rw [lemma9_galois]
  exact ⟨fun h w hw => (interior_clause_iff_countTrueLits hwf α w).mp (h w hw),
    fun h w hw => (interior_clause_iff_countTrueLits hwf α w).mpr (h w hw)⟩

/-- List of literals of `c` as `(Fin n × Bool)` pairs (`(i, true)` for `x_i`, `(i, false)`
for `¬x_i`). -/
def HClause.lits {n : Nat} (c : HClause n) : List (Fin n × Bool) :=
  c.pos.map (fun i => (i, true)) ++ c.neg.map (fun i => (i, false))

/-- Evaluate a single `(Fin n × Bool)` literal on `v`. -/
def evalLitPair {n : Nat} (v : BoolVec n) (l : Fin n × Bool) : Bool :=
  if l.2 then v l.1 else !v l.1

/-- `c.lits.countP (evalLitPair v) = countTrueLits c v`. -/
theorem HClause.lits_countP_eq {n : Nat} (c : HClause n) (v : BoolVec n) :
    c.lits.countP (evalLitPair v) = countTrueLits c v := by
  dsimp only [HClause.lits, countTrueLits]
  rw [List.countP_append, List.countP_map, List.countP_map]; rfl

/-- `c.lits.length = c.size`. -/
theorem HClause.lits_length {n : Nat} (c : HClause n) : c.lits.length = c.size := by
  simp [HClause.lits, HClause.size]

/-- **Repaired Lemma 3 (DNF & CNF duality under `c.WF`):** for any non-tautological clause `c`
and `α : Nat`, `v ∈ σ_{-α}(c)` iff (DNF) some `(α + 1)`-sublist of `c.lits` is all true on `v`,
iff (CNF) every `(|c| - α)`-sublist of `c.lits` has at least one true literal on `v`. -/
theorem lemma3_interior_dnf_cnf {n : Nat} {c : HClause n} (hwf : c.WF)
    (α : Nat) (v : BoolVec n) :
    (interior α (modOfClause c) v ↔
      ∃ S : List (Fin n × Bool), S.Sublist c.lits ∧ S.length = α + 1 ∧
        S.all (evalLitPair v) = true) ∧
    (interior α (modOfClause c) v ↔
      ∀ S : List (Fin n × Bool), S.Sublist c.lits → S.length = c.size - α →
        S.any (evalLitPair v) = true) := by
  rw [interior_clause_iff_countTrueLits hwf, ← HClause.lits_countP_eq]
  have hlen : c.lits.length = c.size := c.lits_length
  constructor
  · constructor
    · intro hlt
      let T := c.lits.filter (evalLitPair v)
      have hTlen : α + 1 ≤ T.length := by
        dsimp only [T]; rw [← List.countP_eq_length_filter]; omega
      refine ⟨T.take (α + 1), (List.take_sublist (α + 1) T).trans List.filter_sublist,
        by rw [List.length_take]; omega,
        List.all_eq_true.mpr fun l hl => (List.mem_filter.mp (List.mem_of_mem_take hl)).2⟩
    · rintro ⟨S, hsub, hslen, hall⟩
      have hsubf : S.Sublist (c.lits.filter (evalLitPair v)) := by
        rw [(List.filter_eq_self.mpr (List.all_eq_true.mp hall)).symm]; exact hsub.filter _
      have hle := hsubf.length_le; rw [← List.countP_eq_length_filter] at hle; omega
  · constructor
    · intro hlt S hsub hslen
      have hcompl := countP_add_compl (evalLitPair v) c.lits
      have hfalse_lt : (c.lits.filter (fun l => !evalLitPair v l)).length < c.size - α := by
        rw [← List.countP_eq_length_filter]; omega
      cases hany : S.any (evalLitPair v)
      · exfalso
        have hallf : ∀ l ∈ S, (!evalLitPair v l) = true := fun l hl => by
          cases he : evalLitPair v l; rfl
          have ht := List.any_eq_true.mpr ⟨l, hl, he⟩; rw [hany] at ht; contradiction
        have hsubf : S.Sublist (c.lits.filter (fun l => !evalLitPair v l)) := by
          rw [(List.filter_eq_self.mpr hallf).symm]; exact hsub.filter _
        have hle := hsubf.length_le; omega
      · rfl
    · intro hall
      by_cases hlt : α < c.lits.countP (evalLitPair v)
      · exact hlt
      · exfalso
        have hcompl := countP_add_compl (evalLitPair v) c.lits
        let F := c.lits.filter (fun l => !evalLitPair v l)
        have hFlen : c.size - α ≤ F.length := by
          dsimp only [F]; rw [← List.countP_eq_length_filter]; omega
        obtain ⟨l, hl, hlt'⟩ := List.any_eq_true.mp
          (hall (F.take (c.size - α)) ((List.take_sublist _ F).trans List.filter_sublist)
            (by rw [List.length_take]; omega))
        have hlf := (List.mem_filter.mp (List.mem_of_mem_take hl)).2
        rw [hlt'] at hlf; contradiction

/-- Number of elements of `l` not belonging to `N`. -/
def countNotIn {n : Nat} (l N : List (Fin n)) : Nat :=
  l.countP (fun i => !N.contains i)

/-- **Repaired Lemma 4** (subtraction-free `< α`): if `Γ` contains a Horn clause `d` with
`|N(d) \ N(c)| < α` or (`|N(d) \ N(c)| = α ∧ P(d) ⊆ P(c)`), then `σ_{-α}(Γ) ⊨ c`. -/
theorem lemma4_interior_entails {n : Nat} {Γ : CNF n} (hΓwf : Γ.WF) (hΓH : Γ.IsHorn)
    {c : HClause n} {α : Nat} {d : HClause n} (hd : d ∈ Γ)
    (hcond : countNotIn d.neg c.neg < α ∨
      (countNotIn d.neg c.neg = α ∧ ∀ j ∈ d.pos, j ∈ c.pos)) :
    entailsClause (interior α (modOf Γ)) c := by
  intro v hv
  have hdv : α < countTrueLits d v :=
    (interior_clause_iff_countTrueLits (hΓwf d hd) α v).mp
      ((interior_modOf_iff_all α Γ v).mp hv d hd)
  dsimp only [modOfClause]
  cases hc : c.eval v
  · exfalso
    obtain ⟨hvp, hvn⟩ := HClause.eval_eq_false_iff.mp hc
    have hneg_le : d.neg.countP (fun i => !v i) ≤ countNotIn d.neg c.neg :=
      countP_mono (fun i hvi => by
        cases hinc : c.neg.contains i; rfl
        rw [hvn i (contains_true_iff_mem.mp hinc)] at hvi; contradiction) d.neg
    have hpos_le : d.pos.countP (fun i => v i) ≤ 1 :=
      Nat.le_trans List.countP_le_length (hΓH d hd)
    dsimp only [countTrueLits] at hdv
    rcases hcond with hlt | ⟨heq, hsub⟩
    · omega
    · have hpos0 : d.pos.countP (fun i => v i) = 0 :=
        List.countP_eq_zero.mpr fun j hj => by rw [hvp j (hsub j hj)]; decide
      omega
  · rfl

/-- **Lemma 5**: if every `d ∈ Γ` satisfies `α ≤ |N(d) \ N(c)|` and every `d ∈ Γ` with
`|N(d) \ N(c)| = α` has `d.pos ≠ []` and `P(d) ⊆ N(c)`, then `σ_{-α}(Γ) ⊭ c`. -/
theorem lemma5_interior_not_entails {n : Nat} {Γ : CNF n} (hΓwf : Γ.WF)
    {c : HClause n} (hcwf : c.WF) {α : Nat}
    (h1 : ∀ d ∈ Γ, α ≤ countNotIn d.neg c.neg)
    (h2 : ∀ d ∈ Γ, countNotIn d.neg c.neg = α → d.pos ≠ [] ∧ ∀ j ∈ d.pos, j ∈ c.neg) :
    ¬ entailsClause (interior α (modOf Γ)) c := by
  intro hent
  let v := c.minFalsifying
  have hv_int : interior α (modOf Γ) v := (interior_modOf_iff_all α Γ v).mpr fun d hd => by
    rw [interior_clause_iff_countTrueLits (hΓwf d hd)]
    have hneg_eq : d.neg.countP (fun i => !v i) = countNotIn d.neg c.neg := rfl
    dsimp only [countTrueLits]; rw [hneg_eq]
    have hge := h1 d hd
    by_cases heq : countNotIn d.neg c.neg = α
    · obtain ⟨hne, hsub⟩ := h2 d hd heq
      cases hp : d.pos with
      | nil => exact absurd hp hne
      | cons j js =>
        have hvj : v j = true := contains_true_iff_mem.mpr (hsub j (hp ▸ List.mem_cons_self ..))
        have hpos_ge : 1 ≤ (j :: js).countP (fun i => v i) := by rw [List.countP_cons, hvj]; simp
        rw [heq]; omega
    · omega
  have htrue : c.eval v = true := hent v hv_int
  rw [HClause.eval_minFalsifying hcwf.2.2] at htrue; contradiction

/-- **Lemma 6** (propagation & resolution equivalence): if `d ∈ Γ` has `|N(d) \ N(c)| = α` and
`P(d) = [j]`, then `σ_{-α}(Γ) ⊨ c ∨ x_j`, and consequently `σ_{-α}(Γ) ⊨ c ↔ σ_{-α}(Γ) ⊨ c ∨ ¬x_j`. -/
theorem lemma6_interior_add_pos {n : Nat} {Γ : CNF n} (hΓwf : Γ.WF) (hΓH : Γ.IsHorn)
    {c : HClause n} {α : Nat} {d : HClause n} {j : Fin n} (hd : d ∈ Γ)
    (hcnt : countNotIn d.neg c.neg = α) (hpos : d.pos = [j]) :
    entailsClause (interior α (modOf Γ)) ⟨j :: c.pos, c.neg⟩ ∧
    (entailsClause (interior α (modOf Γ)) c ↔
      entailsClause (interior α (modOf Γ)) ⟨c.pos, j :: c.neg⟩) := by
  have h1 : entailsClause (interior α (modOf Γ)) ⟨j :: c.pos, c.neg⟩ :=
    lemma4_interior_entails hΓwf hΓH hd (Or.inr ⟨hcnt, fun x hx => by
      rw [hpos, List.mem_singleton] at hx; subst hx; exact List.mem_cons_self ..⟩)
  refine ⟨h1, ⟨fun hc v hv => ?_, fun hcj v hv => ?_⟩⟩
  · rcases HClause.eval_eq_true_iff.mp (hc v hv) with ⟨i, hi, hvi⟩ | ⟨i, hi, hvi⟩
    · exact HClause.eval_eq_true_iff.mpr (Or.inl ⟨i, hi, hvi⟩)
    · exact HClause.eval_eq_true_iff.mpr (Or.inr ⟨i, List.mem_cons_of_mem _ hi, hvi⟩)
  · dsimp only [modOfClause]; rw [HClause.eval_eq_buss]
    exact bussK14_res_step_bridge c j v
      (by rw [← HClause.eval_eq_buss]; exact h1 v hv)
      (by rw [← HClause.eval_eq_buss]; exact hcj v hv)

end PNP.MakinoOno12
