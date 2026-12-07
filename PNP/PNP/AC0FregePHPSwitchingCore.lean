/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PigeonholeTreeResolution

/-!
# PHP Partial Matchings, Decision Trees, and the Razborov–KPW PHP-Switching Lemma

This module formalizes the combinatorial core of the Pitassi–Beame–Impagliazzo (`1993`),
Beame (`1994`), Krajíček–Pudlák–Woods (`1995`), and Urquhart–Fu (`1996`) PHP-Switching Lemma
for constant-depth Frege proofs of the relational Pigeonhole Principle `PHP(n + 1, n)`.
All definitions and theorems are proved constructively without `Classical.choice`
(axiom footprint strictly within `[propext, Quot.sound]`).

## Main Components

1. **Partial Matchings (`PMatch n`):**
   - Canonical representation of partial injections from `n + 1` pigeons (`Fin (n + 1)`) to
     `n` holes (`Fin n`), avoiding permutation quotients while supporting decidable equality,
     extension (`extend`), pigeon erasure (`erasePigeon`), compatibility (`compat`), and
     ordered pair lists (`pairs`).
   - Exact size conservation (`freePigeons_length_add_size`, `freeHoles_length_add_size`)
     and the bound `size ≤ n`.

2. **Exact Enumeration and Step Ratio for `M(n, ℓ)` (`allMatchings`):**
   - Duplicate-free computable enumeration `allMatchings n ℓ` of all partial matchings
     leaving `ℓ` free holes and `ℓ + 1` free pigeons (`size = n - ℓ`).
   - Exact division-free cardinality step identity
     `|M(n, ℓ - 1)| * (n - ℓ + 1) = |M(n, ℓ)| * (ℓ + 1) * ℓ` and its `s`-step power bound
     `|M(n, ℓ - s)| * (n - ℓ + 1) ^ s ≤ |M(n, ℓ)| * ((ℓ + 1) * ℓ) ^ s`.

3. **PHP Matching Decision Trees (`PHPTree n`):**
   - Decision trees querying either a pigeon (`queryPigeon`) or a hole (`queryHole`),
     with structural `height`, negation `neg`, monotone partial evaluation `eval`,
     branch-leaf enumeration `branchLeaves`, delta-term extraction `trueDiffs`, and the
     extension lemma `exists_ext_eval`.

4. **Canonical PHP Decision Tree (`canonPHPTree`) and Razborov-Style Injective Encoding:**
   - Constructs `canonPHPTree F σ` for any disjunction `F` of partial matchings of size `≤ t`,
     proving exact soundness (`canonPHPTree_eval_true`, `canonPHPTree_eval_false`).
   - Constructs an explicit computable injection from bad matchings `ρ ∈ M(n, ℓ)` with
     `2 * s ≤ (canonPHPTree F ρ).height` into `M(n, ℓ - s)` paired with length-`s` auxiliary
     codes of cardinality `(2 * t * ℓ * (ℓ + 1)) ^ s`, proving the pure natural-number
     PHP-Switching Lemma (`php_switching_lemma`), the multi-formula union-bound existence
     corollary (`exists_good_matching_for_family`), and its residual-graph lifting
     (`exists_good_extension_for_family`).

## Modeling Boundaries

- All counting bounds are stated as exact natural-number inequalities without real numbers
  or probability spaces.
- Iterated depth collapse, `k`-evaluations, and soundness over `AC0FregeDerivation` are
  formalized in `PNP.AC0FregePHPKEval`, which imports this module.
-/

namespace PNP.AC0FregePHPSwitching

open PNP.PigeonholeTreeResolution

/-! ## Section 1: Partial Matchings (`PMatch n`) & Basic Algebra -/

/-- A partial matching between `n + 1` pigeons (`Fin (n + 1)`) and `n` holes (`Fin n`),
represented canonically as a partial injection `toFun : Fin (n + 1) → Option (Fin n)`. -/
structure PMatch (n : Nat) where
  toFun : Fin (n + 1) → Option (Fin n)
  inj : ∀ i₁ i₂ j, toFun i₁ = some j → toFun i₂ = some j → i₁ = i₂

/-- Extensionality for `PMatch n`: two matchings are equal iff their `toFun` maps agree. -/
theorem PMatch.ext {n : Nat} {ρ₁ ρ₂ : PMatch n} (h : ∀ i, ρ₁.toFun i = ρ₂.toFun i) :
    ρ₁ = ρ₂ := by
  cases ρ₁ with
  | mk f₁ h₁ =>
    cases ρ₂ with
    | mk f₂ h₂ =>
      have hf : f₁ = f₂ := funext h
      subst hf
      rfl

/-- Computable `DecidableEq` instance for `PMatch n`. -/
instance instDecidableEqPMatch {n : Nat} : DecidableEq (PMatch n) := fun ρ₁ ρ₂ =>
  if h : (List.finRange (n + 1)).all (fun i => decide (ρ₁.toFun i = ρ₂.toFun i)) = true then
    isTrue (PMatch.ext fun i => of_decide_eq_true (List.all_eq_true.mp h i (List.mem_finRange i)))
  else
    isFalse fun heq => h (List.all_eq_true.mpr fun _ _ => decide_eq_true (heq ▸ rfl))

/-- The empty partial matching on `n + 1` pigeons and `n` holes. -/
def PMatch.empty (n : Nat) : PMatch n where
  toFun := fun _ => none
  inj := fun _ _ _ h _ => by cases h

/-- Canonical ordered list of matched `(pigeon, hole)` pairs in `ρ`, ordered by pigeon index. -/
def PMatch.pairs {n : Nat} (ρ : PMatch n) : List (Fin (n + 1) × Fin n) :=
  (List.finRange (n + 1)).filterMap fun i => (ρ.toFun i).map (i, ·)

/-- Membership in `ρ.pairs` characterizes `ρ.toFun i = some j`. -/
theorem PMatch.mem_pairs_iff {n : Nat} (ρ : PMatch n) (i : Fin (n + 1)) (j : Fin n) :
    (i, j) ∈ ρ.pairs ↔ ρ.toFun i = some j := by
  dsimp only [PMatch.pairs]
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨i', _, hi'⟩
    cases hf : ρ.toFun i' with
    | none => rw [hf] at hi'; cases hi'
    | some j' =>
      rw [hf] at hi'
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hi'
      rcases hi' with ⟨rfl, rfl⟩
      exact hf
  · intro h
    refine ⟨i, List.mem_finRange i, ?_⟩
    rw [h]; rfl

/-- Number of matched edges in `ρ`. -/
def PMatch.size {n : Nat} (ρ : PMatch n) : Nat :=
  ρ.pairs.length

/-- The empty matching has `pairs = []`. -/
@[simp] theorem PMatch.pairs_empty (n : Nat) : (PMatch.empty n).pairs = [] := by
  dsimp only [PMatch.pairs, PMatch.empty]
  have h : ∀ l : List (Fin (n + 1)), l.filterMap (fun _ => (none : Option (Fin (n + 1) × Fin n))) = [] := by
    intro l; induction l with | nil => rfl | cons _ _ ih => exact ih
  exact h _

/-- The empty matching has size `0`. -/
@[simp] theorem PMatch.size_empty (n : Nat) : (PMatch.empty n).size = 0 := by
  simp [PMatch.size]

private theorem nodup_filterMap_of_inj {α β : Type} (f : α → Option β) (l : List α)
    (hnd : l.Nodup) (hinj : ∀ a₁ a₂ b, f a₁ = some b → f a₂ = some b → a₁ = a₂) :
    (l.filterMap f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a xs ih =>
    obtain ⟨ha, hxs⟩ := List.nodup_cons.mp hnd
    dsimp only [List.filterMap]
    cases hf : f a with
    | none => exact ih hxs
    | some b =>
      refine List.nodup_cons.mpr ⟨?_, ih hxs⟩
      intro hb
      obtain ⟨a', ha', hfa'⟩ := List.mem_filterMap.mp hb
      have heq := hinj a a' b hf hfa'
      exact ha (heq ▸ ha')

/-- `ρ.pairs` contains no duplicate edges. -/
theorem PMatch.nodup_pairs {n : Nat} (ρ : PMatch n) : ρ.pairs.Nodup := by
  refine nodup_filterMap_of_inj _ _ (List.nodup_finRange (n + 1)) ?_
  intro i₁ i₂ p h1 h2
  cases hf1 : ρ.toFun i₁ <;> cases hf2 : ρ.toFun i₂
  · rw [hf1] at h1; cases h1
  · rw [hf1] at h1; cases h1
  · rw [hf2] at h2; cases h2
  · rw [hf1] at h1; rw [hf2] at h2
    simp only [Option.map_some, Option.some.injEq] at h1 h2
    have h12 := h1.trans h2.symm
    exact (Prod.mk.inj h12).1

/-- The list of holes matched by `ρ` has no duplicates. -/
theorem PMatch.nodup_pairs_snd {n : Nat} (ρ : PMatch n) : (ρ.pairs.map Prod.snd).Nodup := by
  have haux : ∀ l : List (Fin (n + 1) × Fin n), l.Nodup →
      (∀ p ∈ l, ρ.toFun p.1 = some p.2) → (l.map Prod.snd).Nodup := by
    intro l
    induction l with
    | nil => intro _ _; exact List.nodup_nil
    | cons p ps ih =>
      intro hnd hmem
      obtain ⟨hp_nin, hps_nd⟩ := List.nodup_cons.mp hnd
      refine List.nodup_cons.mpr ⟨?_, ih hps_nd fun q hq => hmem q (List.mem_cons_of_mem _ hq)⟩
      intro hjs
      obtain ⟨q, hq, hqeq⟩ := List.mem_map.mp hjs
      have hp_eq := hmem p List.mem_cons_self
      have hq_eq := hmem q (List.mem_cons_of_mem _ hq)
      rw [hqeq] at hq_eq
      have hfst : p.1 = q.1 := ρ.inj p.1 q.1 p.2 hp_eq hq_eq
      have hpq : p = q := Prod.ext hfst hqeq.symm
      exact hp_nin (hpq ▸ hq)
  exact haux ρ.pairs ρ.nodup_pairs fun p hp => (ρ.mem_pairs_iff p.1 p.2).mp hp

/-- Any duplicate-free list of pairs agreeing with `ρ.toFun` has duplicate-free first coordinates. -/
theorem PMatch.nodup_map_fst_of_sub {n : Nat} (ρ : PMatch n) (l : List (Fin (n + 1) × Fin n))
    (hnd : l.Nodup) (hsub : ∀ p ∈ l, ρ.toFun p.1 = some p.2) :
    (l.map Prod.fst).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons p ps ih =>
    obtain ⟨hpn, hps⟩ := List.nodup_cons.mp hnd
    refine List.nodup_cons.mpr ⟨?_, ih hps fun q hq => hsub q (List.mem_cons_of_mem _ hq)⟩
    intro hfst
    obtain ⟨q, hq, hqeq⟩ := List.mem_map.mp hfst
    have hp1 := hsub p List.mem_cons_self
    have hq1 := hsub q (List.mem_cons_of_mem _ hq)
    rw [hqeq] at hq1; rw [hp1] at hq1
    exact hpn (Prod.ext hqeq.symm (Option.some.inj hq1) ▸ hq)

/-- The list of pigeons matched by `ρ` has no duplicates. -/
theorem PMatch.nodup_pairs_fst {n : Nat} (ρ : PMatch n) : (ρ.pairs.map Prod.fst).Nodup :=
  ρ.nodup_map_fst_of_sub ρ.pairs ρ.nodup_pairs fun p hp => (ρ.mem_pairs_iff p.1 p.2).mp hp

/-- Every partial matching `ρ : PMatch n` matches at most `n` edges. -/
theorem PMatch.size_le {n : Nat} (ρ : PMatch n) : ρ.size ≤ n := by
  have hle := nodup_length_le_of_subset (ρ.pairs.map Prod.snd) (List.finRange n)
    ρ.nodup_pairs_snd (fun j _ => List.mem_finRange j)
  simpa only [PMatch.size, List.length_map, List.length_finRange] using hle

/-- Look up the unique pigeon matched to hole `j`, if any. -/
def PMatch.holeOwner {n : Nat} (ρ : PMatch n) (j : Fin n) : Option (Fin (n + 1)) :=
  (List.finRange (n + 1)).find? fun i => decide (ρ.toFun i = some j)

/-- `ρ.holeOwner j = some i` iff `ρ.toFun i = some j`. -/
theorem PMatch.holeOwner_eq_some_iff {n : Nat} (ρ : PMatch n) (i : Fin (n + 1)) (j : Fin n) :
    ρ.holeOwner j = some i ↔ ρ.toFun i = some j := by
  dsimp only [PMatch.holeOwner]
  constructor
  · intro h
    exact of_decide_eq_true (List.find?_some (p := fun i' => decide (ρ.toFun i' = some j)) h)
  · intro h
    cases hf : (List.finRange (n + 1)).find? (fun i' => decide (ρ.toFun i' = some j)) with
    | none =>
      have hno := List.find?_eq_none.mp hf i (List.mem_finRange i)
      rw [decide_eq_true h] at hno; exact absurd rfl hno
    | some i' =>
      have hi' : ρ.toFun i' = some j :=
        of_decide_eq_true (List.find?_some (p := fun x => decide (ρ.toFun x = some j)) hf)
      have heq : i' = i := ρ.inj i' i j hi' h
      exact congrArg some heq

/-- `ρ.holeOwner j = none` iff no pigeon maps to `j` under `ρ`. -/
theorem PMatch.holeOwner_eq_none_iff {n : Nat} (ρ : PMatch n) (j : Fin n) :
    ρ.holeOwner j = none ↔ ∀ i, ρ.toFun i ≠ some j := by
  constructor
  · intro h i hi
    have hs := (ρ.holeOwner_eq_some_iff i j).mpr hi
    rw [h] at hs; cases hs
  · intro h
    cases hf : ρ.holeOwner j with
    | none => rfl
    | some i => exact absurd ((ρ.holeOwner_eq_some_iff i j).mp hf) (h i)

/-- Boolean test for whether hole `j` is matched in `ρ`. -/
def PMatch.hasHole {n : Nat} (ρ : PMatch n) (j : Fin n) : Bool :=
  (ρ.holeOwner j).isSome

/-- `ρ.hasHole j = true` iff some pigeon maps to `j`. -/
theorem PMatch.hasHole_eq_true_iff {n : Nat} (ρ : PMatch n) (j : Fin n) :
    ρ.hasHole j = true ↔ ∃ i, ρ.toFun i = some j := by
  dsimp only [PMatch.hasHole]
  cases hf : ρ.holeOwner j with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_exists]
    exact (ρ.holeOwner_eq_none_iff j).mp hf
  | some i =>
    simp only [Option.isSome_some, true_iff]
    exact ⟨i, (ρ.holeOwner_eq_some_iff i j).mp hf⟩

/-- `ρ.hasHole j = false` iff `ρ.holeOwner j = none`. -/
theorem PMatch.hasHole_eq_false_iff {n : Nat} (ρ : PMatch n) (j : Fin n) :
    ρ.hasHole j = false ↔ ρ.holeOwner j = none := by
  dsimp only [PMatch.hasHole]
  cases ρ.holeOwner j <;> simp

/-- Ordered list of unmatched pigeons in `ρ`. -/
def PMatch.freePigeons {n : Nat} (ρ : PMatch n) : List (Fin (n + 1)) :=
  (List.finRange (n + 1)).filter fun i => (ρ.toFun i).isNone

/-- Ordered list of unmatched holes in `ρ`. -/
def PMatch.freeHoles {n : Nat} (ρ : PMatch n) : List (Fin n) :=
  (List.finRange n).filter fun j => !ρ.hasHole j

/-- Membership characterization for `ρ.freePigeons`. -/
theorem PMatch.mem_freePigeons_iff {n : Nat} (ρ : PMatch n) (i : Fin (n + 1)) :
    i ∈ ρ.freePigeons ↔ ρ.toFun i = none := by
  dsimp only [PMatch.freePigeons]
  rw [List.mem_filter]
  simp only [List.mem_finRange, true_and, Option.isNone_iff_eq_none]

/-- Membership characterization for `ρ.freeHoles`. -/
theorem PMatch.mem_freeHoles_iff {n : Nat} (ρ : PMatch n) (j : Fin n) :
    j ∈ ρ.freeHoles ↔ ρ.holeOwner j = none := by
  dsimp only [PMatch.freeHoles]
  rw [List.mem_filter]
  simp only [List.mem_finRange, true_and, Bool.not_eq_true', PMatch.hasHole_eq_false_iff]

/-- `ρ.freePigeons` has no duplicates. -/
theorem PMatch.nodup_freePigeons {n : Nat} (ρ : PMatch n) : ρ.freePigeons.Nodup :=
  (List.nodup_finRange (n + 1)).filter _

/-- `ρ.freeHoles` has no duplicates. -/
theorem PMatch.nodup_freeHoles {n : Nat} (ρ : PMatch n) : ρ.freeHoles.Nodup :=
  (List.nodup_finRange n).filter _

private theorem filter_length_add_not {α : Type} (p : α → Bool) (l : List α) :
    (l.filter p).length + (l.filter fun x => !p x).length = l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filter_cons, List.length_cons]
    cases p x <;>
      simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
        List.length_cons] <;> omega

private theorem filterMap_isSome_length {n : Nat} (ρ : PMatch n) (l : List (Fin (n + 1))) :
    (l.filterMap fun i => (ρ.toFun i).map (i, ·)).length =
      (l.filter fun i => (ρ.toFun i).isSome).length := by
  induction l with
  | nil => rfl
  | cons i xs ih =>
    simp only [List.filterMap_cons, List.filter_cons]
    cases hf : ρ.toFun i <;>
      simp only [Option.map_none, Option.map_some, Option.isSome_none, Option.isSome_some,
        Bool.false_eq_true, ↓reduceIte, List.length_cons, ih]

/-- Conservation of pigeons: `ρ.freePigeons.length + ρ.size = n + 1`. -/
theorem PMatch.freePigeons_length_add_size {n : Nat} (ρ : PMatch n) :
    ρ.freePigeons.length + ρ.size = n + 1 := by
  have h1 := filter_length_add_not (fun i => (ρ.toFun i).isSome) (List.finRange (n + 1))
  have h2 : ((List.finRange (n + 1)).filter fun i => !(ρ.toFun i).isSome) = ρ.freePigeons := by
    dsimp only [PMatch.freePigeons]
    congr 1; funext i; cases ρ.toFun i <;> rfl
  rw [h2, List.length_finRange] at h1
  dsimp only [PMatch.size, PMatch.pairs]
  rw [filterMap_isSome_length]
  omega

/-- Number of free pigeons equals `n + 1 - ρ.size`. -/
theorem PMatch.freePigeons_length {n : Nat} (ρ : PMatch n) :
    ρ.freePigeons.length = n + 1 - ρ.size := by
  have h := ρ.freePigeons_length_add_size; omega

/-- Conservation of holes: `ρ.freeHoles.length + ρ.size = n`. -/
theorem PMatch.freeHoles_length_add_size {n : Nat} (ρ : PMatch n) :
    ρ.freeHoles.length + ρ.size = n := by
  have hpart := filter_length_add_not ρ.hasHole (List.finRange n)
  rw [List.length_finRange] at hpart
  have hle1 : ((List.finRange n).filter ρ.hasHole).length ≤ ρ.size := by
    have hnd : ((List.finRange n).filter ρ.hasHole).Nodup := (List.nodup_finRange n).filter _
    have hsub : ∀ j ∈ (List.finRange n).filter ρ.hasHole, j ∈ ρ.pairs.map Prod.snd := by
      intro j hj
      have hh := (List.mem_filter.mp hj).2
      obtain ⟨i, hi⟩ := (ρ.hasHole_eq_true_iff j).mp hh
      exact List.mem_map.mpr ⟨(i, j), (ρ.mem_pairs_iff i j).mpr hi, rfl⟩
    have h := nodup_length_le_of_subset _ _ hnd hsub
    simpa only [List.length_map, PMatch.size] using h
  have hle2 : ρ.size ≤ ((List.finRange n).filter ρ.hasHole).length := by
    have hsub : ∀ j ∈ ρ.pairs.map Prod.snd, j ∈ (List.finRange n).filter ρ.hasHole := by
      intro j hj
      obtain ⟨⟨i, j'⟩, hp, rfl⟩ := List.mem_map.mp hj
      exact List.mem_filter.mpr ⟨List.mem_finRange j',
        (ρ.hasHole_eq_true_iff j').mpr ⟨i, (ρ.mem_pairs_iff i j').mp hp⟩⟩
    have h := nodup_length_le_of_subset _ _ ρ.nodup_pairs_snd hsub
    simpa only [List.length_map, PMatch.size] using h
  have heq : ((List.finRange n).filter ρ.hasHole).length = ρ.size := Nat.le_antisymm hle1 hle2
  dsimp only [PMatch.freeHoles]
  omega

/-- Number of free holes equals `n - ρ.size`. -/
theorem PMatch.freeHoles_length {n : Nat} (ρ : PMatch n) :
    ρ.freeHoles.length = n - ρ.size := by
  have h := ρ.freeHoles_length_add_size; omega

/-- Extension order `ρ ≤ σ`: every edge matched by `ρ` is matched identically by `σ`. -/
def PMatch.le {n : Nat} (ρ σ : PMatch n) : Prop :=
  ∀ i j, ρ.toFun i = some j → σ.toFun i = some j

/-- Reflexivity of `PMatch.le`. -/
theorem PMatch.le_refl {n : Nat} (ρ : PMatch n) : ρ.le ρ :=
  fun _ _ h => h

/-- Transitivity of `PMatch.le`. -/
theorem PMatch.le_trans {n : Nat} {ρ₁ ρ₂ ρ₃ : PMatch n}
    (h12 : ρ₁.le ρ₂) (h23 : ρ₂.le ρ₃) : ρ₁.le ρ₃ :=
  fun i j h => h23 i j (h12 i j h)

/-- Decidable Boolean check for `ρ.le σ`. -/
def PMatch.leBool {n : Nat} (ρ σ : PMatch n) : Bool :=
  (List.finRange (n + 1)).all fun i =>
    match ρ.toFun i with
    | none => true
    | some j => decide (σ.toFun i = some j)

/-- `ρ.leBool σ = true` iff `ρ.le σ`. -/
theorem PMatch.leBool_eq_true_iff {n : Nat} (ρ σ : PMatch n) :
    ρ.leBool σ = true ↔ ρ.le σ := by
  dsimp only [PMatch.leBool, PMatch.le]
  rw [List.all_eq_true]
  constructor
  · intro h i j hi
    have h1 := h i (List.mem_finRange i)
    rw [hi] at h1
    exact of_decide_eq_true h1
  · intro h i _
    cases hi : ρ.toFun i with
    | none => rfl
    | some j => exact decide_eq_true (h i j hi)

/-- `PMatch.le` preserves `holeOwner = some i`. -/
theorem PMatch.holeOwner_of_le {n : Nat} {ρ σ : PMatch n} (hle : ρ.le σ)
    {i : Fin (n + 1)} {j : Fin n} (h : ρ.holeOwner j = some i) :
    σ.holeOwner j = some i :=
  (σ.holeOwner_eq_some_iff i j).mpr (hle i j ((ρ.holeOwner_eq_some_iff i j).mp h))

/-- Monotonicity of `size` under `PMatch.le`. -/
theorem PMatch.size_le_of_le {n : Nat} {ρ σ : PMatch n} (hle : ρ.le σ) :
    ρ.size ≤ σ.size := by
  refine nodup_length_le_of_subset ρ.pairs σ.pairs ρ.nodup_pairs fun p hp => ?_
  exact (σ.mem_pairs_iff p.1 p.2).mpr (hle p.1 p.2 ((ρ.mem_pairs_iff p.1 p.2).mp hp))

/-- Compatibility check: `ρ.compat σ = true` iff `ρ` and `σ` have a common matching union. -/
def PMatch.compat {n : Nat} (ρ σ : PMatch n) : Bool :=
  ((List.finRange (n + 1)).all fun i =>
    match ρ.toFun i, σ.toFun i with
    | some j₁, some j₂ => decide (j₁ = j₂)
    | _, _ => true) &&
  ((List.finRange n).all fun j =>
    match ρ.holeOwner j, σ.holeOwner j with
    | some i₁, some i₂ => decide (i₁ = i₂)
    | _, _ => true)

/-- Specification of `PMatch.compat`. -/
theorem PMatch.compat_eq_true_iff {n : Nat} (ρ σ : PMatch n) :
    ρ.compat σ = true ↔
      (∀ i j₁ j₂, ρ.toFun i = some j₁ → σ.toFun i = some j₂ → j₁ = j₂) ∧
      (∀ i₁ i₂ j, ρ.toFun i₁ = some j → σ.toFun i₂ = some j → i₁ = i₂) := by
  dsimp only [PMatch.compat]
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i j₁ j₂ hr hs => ?_, fun i₁ i₂ j hr hs => ?_⟩
    · have hi := h1 i (List.mem_finRange i)
      rw [hr, hs] at hi; exact of_decide_eq_true hi
    · have hj := h2 j (List.mem_finRange j)
      rw [(ρ.holeOwner_eq_some_iff i₁ j).mpr hr, (σ.holeOwner_eq_some_iff i₂ j).mpr hs] at hj
      exact of_decide_eq_true hj
  · rintro ⟨h1, h2⟩
    refine ⟨fun i _ => ?_, fun j _ => ?_⟩
    · cases hr : ρ.toFun i <;> cases hs : σ.toFun i <;> simp only [decide_eq_true_eq]
      exact h1 i _ _ hr hs
    · cases hr : ρ.holeOwner j <;> cases hs : σ.holeOwner j <;> simp only [decide_eq_true_eq]
      exact h2 _ _ j ((ρ.holeOwner_eq_some_iff _ j).mp hr) ((σ.holeOwner_eq_some_iff _ j).mp hs)

/-- Compatibility is symmetric. -/
theorem PMatch.compat_symm {n : Nat} (ρ σ : PMatch n) : ρ.compat σ = σ.compat ρ := by
  cases h : ρ.compat σ with
  | true =>
    obtain ⟨h1, h2⟩ := (ρ.compat_eq_true_iff σ).mp h
    exact ((σ.compat_eq_true_iff ρ).mpr
      ⟨fun i j₁ j₂ hs hr => (h1 i j₂ j₁ hr hs).symm,
       fun i₁ i₂ j hs hr => (h2 i₂ i₁ j hr hs).symm⟩).symm
  | false =>
    cases h' : σ.compat ρ with
    | false => rfl
    | true =>
      obtain ⟨h1, h2⟩ := (σ.compat_eq_true_iff ρ).mp h'
      have ht := (ρ.compat_eq_true_iff σ).mpr
        ⟨fun i j₁ j₂ hr hs => (h1 i j₂ j₁ hs hr).symm,
         fun i₁ i₂ j hr hs => (h2 i₂ i₁ j hs hr).symm⟩
      rw [h] at ht; cases ht

/-- Compatibility is downward-monotone under extension: if `σ ≤ τ` and `τ.compat C`, then `σ.compat C`. -/
theorem PMatch.compat_of_le {n : Nat} {σ τ C : PMatch n} (hle : σ.le τ)
    (hc : τ.compat C = true) : σ.compat C = true := by
  obtain ⟨h1, h2⟩ := (τ.compat_eq_true_iff C).mp hc
  exact (σ.compat_eq_true_iff C).mpr
    ⟨fun i j₁ j₂ hs hC => h1 i j₁ j₂ (hle i j₁ hs) hC,
     fun i₁ i₂ j hs hC => h2 i₁ i₂ j (hle i₁ j hs) hC⟩

/-- Two submatchings of a common matching `γ` are automatically compatible. -/
theorem PMatch.compat_of_common_ext {n : Nat} {ρ σ γ : PMatch n}
    (h1 : ρ.le γ) (h2 : σ.le γ) : ρ.compat σ = true := by
  refine (ρ.compat_eq_true_iff σ).mpr ⟨fun i j₁ j₂ hr hs => ?_, fun i₁ i₂ j hr hs => ?_⟩
  · have e1 := h1 i j₁ hr
    have e2 := h2 i j₂ hs
    rw [e1] at e2; exact Option.some.inj e2
  · exact γ.inj i₁ i₂ j (h1 i₁ j hr) (h2 i₂ j hs)

/-- If a full matching (`σ.size = n`) is compatible with `C`, then `C ≤ σ`. -/
theorem PMatch.le_of_compat_of_size_eq {n : Nat} {σ C : PMatch n}
    (hfull : σ.size = n) (hc : σ.compat C = true) : C.le σ := by
  obtain ⟨_, h2⟩ := (σ.compat_eq_true_iff C).mp hc
  intro i j hC
  cases ho : σ.holeOwner j with
  | some i' =>
    have hi' : σ.toFun i' = some j := (σ.holeOwner_eq_some_iff i' j).mp ho
    have heq : i' = i := h2 i' i j hi' hC
    exact heq ▸ hi'
  | none =>
    have hmem : j ∈ σ.freeHoles := (σ.mem_freeHoles_iff j).mpr ho
    have hpos : 0 < σ.freeHoles.length := List.length_pos_of_mem hmem
    have hlen := σ.freeHoles_length
    omega

/-- Extend `ρ` by matching free pigeon `i` to free hole `j`. -/
def PMatch.extend {n : Nat} (ρ : PMatch n) (i : Fin (n + 1)) (j : Fin n)
    (hi : ρ.toFun i = none) (hj : ρ.holeOwner j = none) : PMatch n where
  toFun := fun x => if x = i then some j else ρ.toFun x
  inj := fun i₁ i₂ j' h1 h2 => by
    by_cases e1 : i₁ = i <;> by_cases e2 : i₂ = i
    · exact e1.trans e2.symm
    · subst e1
      simp only [↓reduceIte, Option.some.injEq] at h1
      simp only [e2, ↓reduceIte] at h2
      subst h1
      exact absurd h2 ((ρ.holeOwner_eq_none_iff j).mp hj i₂)
    · subst e2
      simp only [↓reduceIte, Option.some.injEq] at h2
      simp only [e1, ↓reduceIte] at h1
      subst h2
      exact absurd h1 ((ρ.holeOwner_eq_none_iff j).mp hj i₁)
    · simp only [e1, e2, ↓reduceIte] at h1 h2
      exact ρ.inj i₁ i₂ j' h1 h2

/-- `ρ.extend i j` maps `i` to `some j`. -/
@[simp] theorem PMatch.extend_toFun_self {n : Nat} (ρ : PMatch n) (i : Fin (n + 1)) (j : Fin n)
    (hi : ρ.toFun i = none) (hj : ρ.holeOwner j = none) :
    (ρ.extend i j hi hj).toFun i = some j := by
  simp [PMatch.extend]

/-- `ρ.extend i j` leaves all pigeons `x ≠ i` unchanged. -/
@[simp] theorem PMatch.extend_toFun_ne {n : Nat} (ρ : PMatch n) {x i : Fin (n + 1)} (j : Fin n)
    (hi : ρ.toFun i = none) (hj : ρ.holeOwner j = none) (hne : x ≠ i) :
    (ρ.extend i j hi hj).toFun x = ρ.toFun x := by
  simp [PMatch.extend, hne]

/-- `ρ` is extended by `ρ.extend i j`. -/
theorem PMatch.le_extend {n : Nat} (ρ : PMatch n) (i : Fin (n + 1)) (j : Fin n)
    (hi : ρ.toFun i = none) (hj : ρ.holeOwner j = none) :
    ρ.le (ρ.extend i j hi hj) := by
  intro x j' hx
  by_cases hxi : x = i
  · subst hxi; rw [hi] at hx; cases hx
  · rw [ρ.extend_toFun_ne j hi hj hxi]; exact hx

/-- `ρ.extend i j` increases `size` by `1`. -/
theorem PMatch.size_extend {n : Nat} (ρ : PMatch n) (i : Fin (n + 1)) (j : Fin n)
    (hi : ρ.toFun i = none) (hj : ρ.holeOwner j = none) :
    (ρ.extend i j hi hj).size = ρ.size + 1 := by
  have h1 : ∀ l : List (Fin (n + 1)), l.Nodup →
      (l.filter fun x => ((ρ.extend i j hi hj).toFun x).isSome).length =
      (l.filter fun x => (ρ.toFun x).isSome).length + (if i ∈ l then 1 else 0) := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons x xs ih =>
      intro hnd
      obtain ⟨hx_nin, hxs_nd⟩ := List.nodup_cons.mp hnd
      have ih' := ih hxs_nd
      simp only [List.filter_cons, List.mem_cons]
      by_cases hxi : x = i
      · subst hxi
        have hnin : ¬(x ∈ xs) := hx_nin
        simp only [extend_toFun_self, Option.isSome_some, ↓reduceIte, hi, Option.isSome_none,
          Bool.false_eq_true, List.length_cons, true_or, hnin] at ih' ⊢
        omega
      · have hne : i ≠ x := Ne.symm hxi
        simp only [extend_toFun_ne _ _ _ _ hxi, hne, false_or]
        cases (ρ.toFun x).isSome <;>
          simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
  dsimp only [PMatch.size, PMatch.pairs]
  rw [filterMap_isSome_length, filterMap_isSome_length, h1 _ (List.nodup_finRange (n + 1))]
  simp [List.mem_finRange]

/-- Erase pigeon `i` from `ρ`, leaving all other edges unchanged. -/
def PMatch.erasePigeon {n : Nat} (ρ : PMatch n) (i : Fin (n + 1)) : PMatch n where
  toFun := fun x => if x = i then none else ρ.toFun x
  inj := fun i₁ i₂ j h1 h2 => by
    by_cases e1 : i₁ = i
    · simp [e1] at h1
    · by_cases e2 : i₂ = i
      · simp [e2] at h2
      · simp only [e1, e2, ↓reduceIte] at h1 h2
        exact ρ.inj i₁ i₂ j h1 h2

/-- `erasePigeon` is a left inverse to `extend`. -/
theorem PMatch.erasePigeon_extend {n : Nat} (ρ : PMatch n) (i : Fin (n + 1)) (j : Fin n)
    (hi : ρ.toFun i = none) (hj : ρ.holeOwner j = none) :
    (ρ.extend i j hi hj).erasePigeon i = ρ := by
  apply PMatch.ext
  intro x
  by_cases hxi : x = i
  · subst hxi; simp [PMatch.erasePigeon, hi]
  · simp [PMatch.erasePigeon, PMatch.extend, hxi]

/-- Erasing a list of pigeons from `ρ`. -/
def PMatch.erasePigeons {n : Nat} (ρ : PMatch n) (ps : List (Fin (n + 1))) : PMatch n where
  toFun := fun x => if x ∈ ps then none else ρ.toFun x
  inj := fun i₁ i₂ j h1 h2 => by
    by_cases e1 : i₁ ∈ ps
    · simp [e1] at h1
    · by_cases e2 : i₂ ∈ ps
      · simp [e2] at h2
      · simp only [e1, e2, ↓reduceIte] at h1 h2
        exact ρ.inj i₁ i₂ j h1 h2

/-- `ρ.erasePigeons ps` maps `x` to `none` if `x ∈ ps` and `ρ.toFun x` otherwise. -/
theorem PMatch.erasePigeons_toFun {n : Nat} (ρ : PMatch n) (ps : List (Fin (n + 1)))
    (x : Fin (n + 1)) :
    (ρ.erasePigeons ps).toFun x = if x ∈ ps then none else ρ.toFun x := rfl

/-- Union of two compatible partial matchings `ρ` and `σ`. -/
def PMatch.union {n : Nat} (ρ σ : PMatch n) (hc : ρ.compat σ = true) : PMatch n where
  toFun := fun i => match ρ.toFun i with | some j => some j | none => σ.toFun i
  inj := fun i₁ i₂ j h1 h2 => by
    obtain ⟨_, h2c⟩ := (ρ.compat_eq_true_iff σ).mp hc
    cases hr1 : ρ.toFun i₁ with
    | none =>
      rw [hr1] at h1
      cases hr2 : ρ.toFun i₂ with
      | none => rw [hr2] at h2; exact σ.inj i₁ i₂ j h1 h2
      | some j₂ =>
        rw [hr2] at h2
        have heq : j₂ = j := Option.some.inj h2
        rw [heq] at hr2
        exact (h2c i₂ i₁ j hr2 h1).symm
    | some j₁ =>
      rw [hr1] at h1
      have heq1 : j₁ = j := Option.some.inj h1
      rw [heq1] at hr1
      cases hr2 : ρ.toFun i₂ with
      | none => rw [hr2] at h2; exact h2c i₁ i₂ j hr1 h2
      | some j₂ =>
        rw [hr2] at h2
        have heq2 : j₂ = j := Option.some.inj h2
        rw [heq2] at hr2
        exact ρ.inj i₁ i₂ j hr1 hr2

/-- Left inclusion into `PMatch.union`. -/
theorem PMatch.le_union_left {n : Nat} (ρ σ : PMatch n) (hc : ρ.compat σ = true) :
    ρ.le (ρ.union σ hc) := by
  intro i j hi; dsimp only [PMatch.union]; rw [hi]

/-- Right inclusion into `PMatch.union`. -/
theorem PMatch.le_union_right {n : Nat} (ρ σ : PMatch n) (hc : ρ.compat σ = true) :
    σ.le (ρ.union σ hc) := by
  obtain ⟨h1c, _⟩ := (ρ.compat_eq_true_iff σ).mp hc
  intro i j hi
  dsimp only [PMatch.union]
  cases hr : ρ.toFun i with
  | none => exact hi
  | some j' => exact congrArg some (h1c i j' j hr hi)

/-- `PMatch.union` is the least upper bound with respect to `PMatch.le`. -/
theorem PMatch.union_le {n : Nat} {ρ σ τ : PMatch n} (hc : ρ.compat σ = true)
    (h1 : ρ.le τ) (h2 : σ.le τ) : (ρ.union σ hc).le τ := by
  intro i j h
  dsimp only [PMatch.union] at h
  cases hr : ρ.toFun i with
  | none => rw [hr] at h; exact h2 i j h
  | some j' => rw [hr] at h; have heq := Option.some.inj h; subst heq; exact h1 i j' hr

/-- Pairs of `C` not yet present in `σ`. -/
def diffPairs {n : Nat} (C σ : PMatch n) : List (Fin (n + 1) × Fin n) :=
  C.pairs.filter fun p => !decide (σ.toFun p.1 = some p.2)

/-- Membership in `diffPairs C σ`. -/
theorem mem_diffPairs_iff {n : Nat} (C σ : PMatch n) (i : Fin (n + 1)) (j : Fin n) :
    (i, j) ∈ diffPairs C σ ↔ C.toFun i = some j ∧ σ.toFun i ≠ some j := by
  dsimp only [diffPairs]
  rw [List.mem_filter, C.mem_pairs_iff]
  simp only [Bool.not_eq_true', decide_eq_false_iff_not]

/-- If `σ.compat C = true` and `(i, j) ∈ diffPairs C σ`, then both `i` and `j` are free in `σ`. -/
theorem diffPairs_endpoints_free {n : Nat} {C σ : PMatch n} (hc : σ.compat C = true)
    {i : Fin (n + 1)} {j : Fin n} (hmem : (i, j) ∈ diffPairs C σ) :
    σ.toFun i = none ∧ σ.holeOwner j = none := by
  obtain ⟨hC, hne⟩ := (mem_diffPairs_iff C σ i j).mp hmem
  obtain ⟨h1, h2⟩ := (σ.compat_eq_true_iff C).mp hc
  constructor
  · cases hs : σ.toFun i with
    | none => rfl
    | some j' =>
      have heq := h1 i j' j hs hC
      subst heq; exact absurd hs hne
  · cases ho : σ.holeOwner j with
    | none => rfl
    | some i' =>
      have hi' := (σ.holeOwner_eq_some_iff i' j).mp ho
      have heq := h2 i' i j hi' hC
      subst heq; exact absurd hi' hne

/-- `diffPairs C σ` is empty iff `C.le σ`. -/
theorem diffPairs_eq_nil_iff {n : Nat} (C σ : PMatch n) :
    diffPairs C σ = [] ↔ C.le σ := by
  constructor
  · intro hnil i j hC
    by_cases hs : σ.toFun i = some j
    · exact hs
    · have hmem : (i, j) ∈ diffPairs C σ := (mem_diffPairs_iff C σ i j).mpr ⟨hC, hs⟩
      rw [hnil] at hmem; cases hmem
  · intro hle
    cases hd : diffPairs C σ with
    | nil => rfl
    | cons p ps =>
      have hmem : p ∈ diffPairs C σ := by rw [hd]; exact List.mem_cons_self
      obtain ⟨hC, hne⟩ := (mem_diffPairs_iff C σ p.1 p.2).mp hmem
      exact absurd (hle p.1 p.2 hC) hne

/-- Partial matching formed from a valid disjoint list of pairs. -/
def PMatch.addPairs {n : Nat} (ρ : PMatch n) (ps : List (Fin (n + 1) × Fin n))
    (hvalid : (∀ p ∈ ps, ρ.toFun p.1 = none ∧ ρ.holeOwner p.2 = none) ∧
      (∀ p ∈ ps, ∀ q ∈ ps, p.1 = q.1 → p.2 = q.2) ∧
      (∀ p ∈ ps, ∀ q ∈ ps, p.2 = q.2 → p.1 = q.1)) : PMatch n where
  toFun := fun i =>
    match ps.find? (fun p => decide (p.1 = i)) with
    | some p => some p.2
    | none => ρ.toFun i
  inj := fun i₁ i₂ j h1 h2 => by
    rcases hvalid with ⟨hfree, _, hinj2⟩
    cases hf1 : ps.find? (fun p => decide (p.1 = i₁)) with
    | some p₁ =>
      have hp1m : p₁ ∈ ps := List.mem_of_find?_eq_some hf1
      have hp1f : p₁.1 = i₁ :=
        of_decide_eq_true (List.find?_some (p := fun (p : Fin (n + 1) × Fin n) => decide (p.1 = i₁)) hf1)
      rw [hf1] at h1; have hp1s : p₁.2 = j := Option.some.inj h1
      cases hf2 : ps.find? (fun p => decide (p.1 = i₂)) with
      | some p₂ =>
        have hp2m : p₂ ∈ ps := List.mem_of_find?_eq_some hf2
        have hp2f : p₂.1 = i₂ :=
          of_decide_eq_true (List.find?_some (p := fun (p : Fin (n + 1) × Fin n) => decide (p.1 = i₂)) hf2)
        rw [hf2] at h2; have hp2s : p₂.2 = j := Option.some.inj h2
        rw [← hp1f, ← hp2f]
        exact hinj2 p₁ hp1m p₂ hp2m (hp1s.trans hp2s.symm)
      | none =>
        rw [hf2] at h2
        have hho := (hfree p₁ hp1m).2
        rw [hp1s] at hho
        exact absurd h2 ((ρ.holeOwner_eq_none_iff j).mp hho i₂)
    | none =>
      rw [hf1] at h1
      cases hf2 : ps.find? (fun p => decide (p.1 = i₂)) with
      | some p₂ =>
        have hp2m : p₂ ∈ ps := List.mem_of_find?_eq_some hf2
        rw [hf2] at h2; have hp2s : p₂.2 = j := Option.some.inj h2
        have hho := (hfree p₂ hp2m).2
        rw [hp2s] at hho
        exact absurd h1 ((ρ.holeOwner_eq_none_iff j).mp hho i₁)
      | none =>
        rw [hf2] at h2
        exact ρ.inj i₁ i₂ j h1 h2

/-- Lookup rule for `PMatch.addPairs`. -/
theorem PMatch.addPairs_toFun_mem {n : Nat} (ρ : PMatch n) (ps : List (Fin (n + 1) × Fin n))
    (hvalid : (∀ p ∈ ps, ρ.toFun p.1 = none ∧ ρ.holeOwner p.2 = none) ∧
      (∀ p ∈ ps, ∀ q ∈ ps, p.1 = q.1 → p.2 = q.2) ∧
      (∀ p ∈ ps, ∀ q ∈ ps, p.2 = q.2 → p.1 = q.1))
    {i : Fin (n + 1)} {j : Fin n} (hmem : (i, j) ∈ ps) :
    (ρ.addPairs ps hvalid).toFun i = some j := by
  dsimp only [PMatch.addPairs]
  cases hf : ps.find? (fun p => decide (p.1 = i)) with
  | none =>
    have hno := List.find?_eq_none.mp hf (i, j) hmem
    simp at hno
  | some p =>
    have hpm : p ∈ ps := List.mem_of_find?_eq_some hf
    have hpf : p.1 = i :=
      of_decide_eq_true (List.find?_some (p := fun (q : Fin (n + 1) × Fin n) => decide (q.1 = i)) hf)
    exact congrArg some (hvalid.2.1 p hpm (i, j) hmem hpf)

/-- Lookup rule for `PMatch.addPairs` outside `ps.map Prod.fst`. -/
theorem PMatch.addPairs_toFun_not_mem {n : Nat} (ρ : PMatch n) (ps : List (Fin (n + 1) × Fin n))
    (hvalid : (∀ p ∈ ps, ρ.toFun p.1 = none ∧ ρ.holeOwner p.2 = none) ∧
      (∀ p ∈ ps, ∀ q ∈ ps, p.1 = q.1 → p.2 = q.2) ∧
      (∀ p ∈ ps, ∀ q ∈ ps, p.2 = q.2 → p.1 = q.1))
    {i : Fin (n + 1)} (hnot : i ∉ ps.map Prod.fst) :
    (ρ.addPairs ps hvalid).toFun i = ρ.toFun i := by
  dsimp only [PMatch.addPairs]
  cases hf : ps.find? (fun p => decide (p.1 = i)) with
  | none => rfl
  | some p =>
    have hpm : p ∈ ps := List.mem_of_find?_eq_some hf
    have hpf : p.1 = i :=
      of_decide_eq_true (List.find?_some (p := fun (q : Fin (n + 1) × Fin n) => decide (q.1 = i)) hf)
    exact absurd (List.mem_map.mpr ⟨p, hpm, hpf⟩) hnot

/-- `PMatch.addPairs` extends `ρ`. -/
theorem PMatch.le_addPairs {n : Nat} (ρ : PMatch n) (ps : List (Fin (n + 1) × Fin n))
    (hvalid : (∀ p ∈ ps, ρ.toFun p.1 = none ∧ ρ.holeOwner p.2 = none) ∧
      (∀ p ∈ ps, ∀ q ∈ ps, p.1 = q.1 → p.2 = q.2) ∧
      (∀ p ∈ ps, ∀ q ∈ ps, p.2 = q.2 → p.1 = q.1)) :
    ρ.le (ρ.addPairs ps hvalid) := by
  intro i j hi
  by_cases hm : i ∈ ps.map Prod.fst
  · obtain ⟨p, hpm, hpf⟩ := List.mem_map.mp hm
    have hnone := (hvalid.1 p hpm).1
    rw [hpf] at hnone; rw [hnone] at hi; cases hi
  · rw [ρ.addPairs_toFun_not_mem ps hvalid hm]; exact hi

/-- Erasing `ps.map Prod.fst` from `ρ.addPairs ps` recovers `ρ`. -/
theorem PMatch.erasePigeons_addPairs {n : Nat} (ρ : PMatch n) (ps : List (Fin (n + 1) × Fin n))
    (hvalid : (∀ p ∈ ps, ρ.toFun p.1 = none ∧ ρ.holeOwner p.2 = none) ∧
      (∀ p ∈ ps, ∀ q ∈ ps, p.1 = q.1 → p.2 = q.2) ∧
      (∀ p ∈ ps, ∀ q ∈ ps, p.2 = q.2 → p.1 = q.1)) :
    (ρ.addPairs ps hvalid).erasePigeons (ps.map Prod.fst) = ρ := by
  apply PMatch.ext
  intro x
  rw [PMatch.erasePigeons_toFun]
  by_cases hm : x ∈ ps.map Prod.fst
  · simp only [hm, ↓reduceIte]
    obtain ⟨p, hpm, hpf⟩ := List.mem_map.mp hm
    exact (hpf ▸ (hvalid.1 p hpm).1).symm
  · simp only [hm, ↓reduceIte]
    exact ρ.addPairs_toFun_not_mem ps hvalid hm

/-- Size of `ρ.addPairs ps` equals `ρ.size + ps.length` when `ps.map Prod.fst` is duplicate-free. -/
theorem PMatch.size_addPairs {n : Nat} (ρ : PMatch n) (ps : List (Fin (n + 1) × Fin n))
    (hvalid : (∀ p ∈ ps, ρ.toFun p.1 = none ∧ ρ.holeOwner p.2 = none) ∧
      (∀ p ∈ ps, ∀ q ∈ ps, p.1 = q.1 → p.2 = q.2) ∧
      (∀ p ∈ ps, ∀ q ∈ ps, p.2 = q.2 → p.1 = q.1))
    (hnd : (ps.map Prod.fst).Nodup) :
    (ρ.addPairs ps hvalid).size = ρ.size + ps.length := by
  have h1 : ∀ l : List (Fin (n + 1)), l.Nodup →
      (l.filter fun x => ((ρ.addPairs ps hvalid).toFun x).isSome).length =
      (l.filter fun x => (ρ.toFun x).isSome).length +
      (l.filter fun x => decide (x ∈ ps.map Prod.fst)).length := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons x xs ih =>
      intro hl
      obtain ⟨_, hxs⟩ := List.nodup_cons.mp hl
      have ih' := ih hxs
      simp only [List.filter_cons]
      by_cases hm : x ∈ ps.map Prod.fst
      · obtain ⟨p, hpm, hpf⟩ := List.mem_map.mp hm
        have hadd : (ρ.addPairs ps hvalid).toFun x = some p.2 := by
          have := ρ.addPairs_toFun_mem ps hvalid (show (p.1, p.2) ∈ ps from hpm)
          rwa [hpf] at this
        have hnone : ρ.toFun x = none := hpf ▸ (hvalid.1 p hpm).1
        simp only [hadd, Option.isSome_some, hnone, Option.isSome_none,
          decide_eq_true hm, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        omega
      · rw [ρ.addPairs_toFun_not_mem ps hvalid hm]
        simp only [decide_eq_false hm, Bool.false_eq_true, ↓reduceIte]
        cases (ρ.toFun x).isSome <;>
          simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
  dsimp only [PMatch.size, PMatch.pairs]
  rw [filterMap_isSome_length, filterMap_isSome_length, h1 _ (List.nodup_finRange (n + 1))]
  have hlen : ((List.finRange (n + 1)).filter fun x => decide (x ∈ ps.map Prod.fst)).length =
      (ps.map Prod.fst).length := by
    have hnd1 := (List.nodup_finRange (n + 1)).filter (fun x => decide (x ∈ ps.map Prod.fst))
    have hle1 := nodup_length_le_of_subset _ _ hnd1 fun x hx =>
      of_decide_eq_true (List.mem_filter.mp hx).2
    have hle2 := nodup_length_le_of_subset _ _ hnd fun x hx =>
      List.mem_filter.mpr ⟨List.mem_finRange x, decide_eq_true hx⟩
    exact Nat.le_antisymm hle1 hle2
  rw [hlen, List.length_map]

/-! ## Section 2: Exact Enumeration & Counting of `M(n, ℓ)` -/

/-- General choice-free injective counting lemma on duplicate-free lists: if `f` maps `xs`
injectively into `ys`, then `xs.length ≤ ys.length`. -/
theorem nodup_length_le_of_inj {α β : Type} [DecidableEq β]
    (xs : List α) (ys : List β) (hnd : xs.Nodup) (f : α → β)
    (hmem : ∀ x ∈ xs, f x ∈ ys)
    (hinj : ∀ x₁ ∈ xs, ∀ x₂ ∈ xs, f x₁ = f x₂ → x₁ = x₂) :
    xs.length ≤ ys.length := by
  have hndMap : (xs.map f).Nodup := by
    clear hmem
    induction xs with
    | nil => exact List.nodup_nil
    | cons x rest ih =>
      obtain ⟨hx_nin, hrest⟩ := List.nodup_cons.mp hnd
      refine List.nodup_cons.mpr ⟨?_, ih hrest fun a ha b hb =>
        hinj a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)⟩
      intro hf
      obtain ⟨y, hy, hyf⟩ := List.mem_map.mp hf
      have heq := hinj y (List.mem_cons_of_mem _ hy) x List.mem_cons_self hyf
      exact hx_nin (heq ▸ hy)
  have hle := nodup_length_le_of_subset (xs.map f) ys hndMap fun b hb => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
    exact hmem a ha
  simpa only [List.length_map] using hle

/-- Helper enumerating all partial matchings supported on pigeons `< m` of exact size `k`,
with invariant proof that every member is supported on `< m` and has size `k`. -/
def enumMatchingsAux (n : Nat) :
    (m : Nat) → m ≤ n + 1 → (k : Nat) → List (PMatch n)
  | 0, _, 0 => [PMatch.empty n]
  | 0, _, _ + 1 => []
  | m + 1, hm, k =>
      let prevSame := enumMatchingsAux n m (Nat.le_of_succ_le hm) k
      let prevLess :=
        match k with
        | 0 => []
        | k' + 1 =>
            (enumMatchingsAux n m (Nat.le_of_succ_le hm) k').flatMap fun ρ =>
              if hi : ρ.toFun ⟨m, hm⟩ = none then
                ρ.freeHoles.attach.map fun ⟨j, hj⟩ =>
                  ρ.extend ⟨m, hm⟩ j hi ((ρ.mem_freeHoles_iff j).mp hj)
              else []
      prevSame ++ prevLess

/-- Membership characterization for `enumMatchingsAux n m hm k`. -/
theorem mem_enumMatchingsAux (n : Nat) :
    ∀ (m : Nat) (hm : m ≤ n + 1) (k : Nat) (ρ : PMatch n),
      ρ ∈ enumMatchingsAux n m hm k ↔
        ρ.size = k ∧ ∀ i : Fin (n + 1), m ≤ i.val → ρ.toFun i = none
  | 0, _, 0, ρ => by
    simp only [enumMatchingsAux, List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨PMatch.size_empty n, fun _ _ => rfl⟩
    · rintro ⟨_, hnone⟩
      exact PMatch.ext fun i => hnone i (Nat.zero_le _)
  | 0, _, k + 1, ρ => by
    simp only [enumMatchingsAux, List.not_mem_nil, false_iff]
    rintro ⟨hsz, hnone⟩
    have hemp : ρ = PMatch.empty n := PMatch.ext fun i => hnone i (Nat.zero_le _)
    rw [hemp, PMatch.size_empty] at hsz; cases hsz
  | m + 1, hm, k, ρ => by
    dsimp only [enumMatchingsAux]
    rw [List.mem_append]
    constructor
    · rintro (h1 | h2)
      · obtain ⟨hsz, hnone⟩ := (mem_enumMatchingsAux n m (Nat.le_of_succ_le hm) k ρ).mp h1
        exact ⟨hsz, fun i hi => hnone i (Nat.le_of_succ_le hi)⟩
      · cases k with
        | zero => cases h2
        | succ k' =>
          obtain ⟨σ, hσ, hmem⟩ := List.mem_flatMap.mp h2
          obtain ⟨hσsz, hσnone⟩ := (mem_enumMatchingsAux n m (Nat.le_of_succ_le hm) k' σ).mp hσ
          have hσm : σ.toFun ⟨m, hm⟩ = none := hσnone ⟨m, hm⟩ (Nat.le_refl m)
          simp only [hσm, ↓reduceDIte] at hmem
          obtain ⟨⟨j, hj⟩, _, rfl⟩ := List.mem_map.mp hmem
          refine ⟨by rw [σ.size_extend, hσsz], fun i hi => ?_⟩
          have hne : i ≠ ⟨m, hm⟩ := fun heq => by
            have hv : i.val = m := congrArg Fin.val heq
            omega
          rw [σ.extend_toFun_ne j hσm _ hne]
          exact hσnone i (Nat.le_of_succ_le hi)
    · rintro ⟨hsz, hnone⟩
      cases hm_val : ρ.toFun ⟨m, hm⟩ with
      | none =>
        left
        refine (mem_enumMatchingsAux n m (Nat.le_of_succ_le hm) k ρ).mpr ⟨hsz, fun i hi => ?_⟩
        by_cases hmi : m = i.val
        · have heq : i = ⟨m, hm⟩ := Fin.ext hmi.symm
          exact heq ▸ hm_val
        · exact hnone i (by omega)
      | some j =>
        right
        let σ := ρ.erasePigeon ⟨m, hm⟩
        have hσm : σ.toFun ⟨m, hm⟩ = none := by simp [σ, PMatch.erasePigeon]
        have hσj : σ.holeOwner j = none := by
          refine (σ.holeOwner_eq_none_iff j).mpr fun i hi => ?_
          dsimp only [σ, PMatch.erasePigeon] at hi
          by_cases hxi : i = ⟨m, hm⟩
          · simp [hxi] at hi
          · simp only [hxi, ↓reduceIte] at hi
            exact hxi (ρ.inj i ⟨m, hm⟩ j hi hm_val)
        have hρ_eq : ρ = σ.extend ⟨m, hm⟩ j hσm hσj := by
          apply PMatch.ext; intro x
          by_cases hxm : x = ⟨m, hm⟩
          · subst hxm; rw [hm_val, σ.extend_toFun_self]
          · rw [σ.extend_toFun_ne j hσm hσj hxm]; simp [σ, PMatch.erasePigeon, hxm]
        have hsz' : σ.size + 1 = k := by
          rw [← σ.size_extend ⟨m, hm⟩ j hσm hσj, ← hρ_eq]; exact hsz
        cases k with
        | zero => omega
        | succ k' =>
          have hσmem : σ ∈ enumMatchingsAux n m (Nat.le_of_succ_le hm) k' := by
            refine (mem_enumMatchingsAux n m (Nat.le_of_succ_le hm) k' σ).mpr ⟨by omega, fun i hi => ?_⟩
            by_cases hmi : i = ⟨m, hm⟩
            · rw [hmi]; exact hσm
            · dsimp only [σ, PMatch.erasePigeon]
              simp only [hmi, ↓reduceIte]
              have hlt : m + 1 ≤ i.val := by
                have : i.val ≠ m := fun he => hmi (Fin.ext he)
                omega
              exact hnone i hlt
          refine List.mem_flatMap.mpr ⟨σ, hσmem, ?_⟩
          simp only [hσm, ↓reduceDIte]
          have hjfree : j ∈ σ.freeHoles := (σ.mem_freeHoles_iff j).mpr hσj
          refine List.mem_map.mpr ⟨⟨j, hjfree⟩, List.mem_attach _ _, hρ_eq.symm⟩

private theorem nodup_flatMap_disjoint {α β : Type} (l : List α) (f : α → List β)
    (hnd : l.Nodup) (hinner : ∀ a ∈ l, (f a).Nodup)
    (hdisj : ∀ a₁ ∈ l, ∀ a₂ ∈ l, a₁ ≠ a₂ → ∀ b, b ∈ f a₁ → b ∉ f a₂) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a xs ih =>
    obtain ⟨ha, hxs⟩ := List.nodup_cons.mp hnd
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨hinner a List.mem_cons_self,
      ih hxs (fun x hx => hinner x (List.mem_cons_of_mem _ hx))
        (fun x₁ hx₁ x₂ hx₂ => hdisj x₁ (List.mem_cons_of_mem _ hx₁) x₂ (List.mem_cons_of_mem _ hx₂)),
      fun b hb1 c hb2 hbc => ?_⟩
    subst hbc
    obtain ⟨x, hx, hbx⟩ := List.mem_flatMap.mp hb2
    have hne : a ≠ x := fun heq => ha (heq ▸ hx)
    exact hdisj a List.mem_cons_self x (List.mem_cons_of_mem _ hx) hne b hb1 hbx

/-- `enumMatchingsAux n m hm k` contains no duplicate partial matchings. -/
theorem nodup_enumMatchingsAux (n : Nat) :
    ∀ (m : Nat) (hm : m ≤ n + 1) (k : Nat), (enumMatchingsAux n m hm k).Nodup
  | 0, _, 0 => List.nodup_singleton _
  | 0, _, _ + 1 => List.nodup_nil
  | m + 1, hm, k => by
    dsimp only [enumMatchingsAux]
    rw [List.nodup_append]
    refine ⟨nodup_enumMatchingsAux n m (Nat.le_of_succ_le hm) k, ?_, ?_⟩
    · cases k with
      | zero => exact List.nodup_nil
      | succ k' =>
        refine nodup_flatMap_disjoint _ _ (nodup_enumMatchingsAux n m (Nat.le_of_succ_le hm) k')
          (fun σ hσ => ?_) (fun σ₁ hσ₁ σ₂ hσ₂ hne ρ h1 h2 => ?_)
        · obtain ⟨_, hσnone⟩ := (mem_enumMatchingsAux n m (Nat.le_of_succ_le hm) k' σ).mp hσ
          have hσm : σ.toFun ⟨m, hm⟩ = none := hσnone ⟨m, hm⟩ (Nat.le_refl m)
          simp only [hσm, ↓reduceDIte]
          have hndA : σ.freeHoles.attach.Nodup := by
            have h := σ.nodup_freeHoles
            have hm1 : σ.freeHoles.attach.map Subtype.val = σ.freeHoles := by
              simpa only [id_eq, List.map_id] using (List.attach_map_val (l := σ.freeHoles) (f := id))
            exact List.Nodup.of_map Subtype.val (hm1.symm ▸ h)
          refine hndA.map fun ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩ heq => ?_
          have hval : (σ.extend ⟨m, hm⟩ j₁ hσm _).toFun ⟨m, hm⟩ =
              (σ.extend ⟨m, hm⟩ j₂ hσm _).toFun ⟨m, hm⟩ := congrArg (fun ρ => ρ.toFun ⟨m, hm⟩) heq
          simp only [PMatch.extend_toFun_self, Option.some.injEq] at hval
          exact Subtype.ext hval
        · obtain ⟨_, h1n⟩ := (mem_enumMatchingsAux n m (Nat.le_of_succ_le hm) k' σ₁).mp hσ₁
          obtain ⟨_, h2n⟩ := (mem_enumMatchingsAux n m (Nat.le_of_succ_le hm) k' σ₂).mp hσ₂
          have h1m := h1n ⟨m, hm⟩ (Nat.le_refl m)
          have h2m := h2n ⟨m, hm⟩ (Nat.le_refl m)
          simp only [h1m, ↓reduceDIte] at h1
          simp only [h2m, ↓reduceDIte] at h2
          obtain ⟨⟨j₁, hj₁⟩, _, rfl⟩ := List.mem_map.mp h1
          obtain ⟨⟨j₂, hj₂⟩, _, heq⟩ := List.mem_map.mp h2
          have her : σ₁ = σ₂ := by
            have h1e := σ₁.erasePigeon_extend ⟨m, hm⟩ j₁ h1m ((σ₁.mem_freeHoles_iff j₁).mp hj₁)
            have h2e := σ₂.erasePigeon_extend ⟨m, hm⟩ j₂ h2m ((σ₂.mem_freeHoles_iff j₂).mp hj₂)
            rw [← h1e, ← h2e, heq]
          exact hne her
    · intro ρ h1 ρ' h2 hEq
      subst hEq
      obtain ⟨_, h1none⟩ := (mem_enumMatchingsAux n m (Nat.le_of_succ_le hm) k ρ).mp h1
      have hm_none : ρ.toFun ⟨m, hm⟩ = none := h1none ⟨m, hm⟩ (Nat.le_refl m)
      cases k with
      | zero => cases h2
      | succ k' =>
        obtain ⟨σ, hσ, hmem⟩ := List.mem_flatMap.mp h2
        obtain ⟨_, hσnone⟩ := (mem_enumMatchingsAux n m (Nat.le_of_succ_le hm) k' σ).mp hσ
        have hσm : σ.toFun ⟨m, hm⟩ = none := hσnone ⟨m, hm⟩ (Nat.le_refl m)
        simp only [hσm, ↓reduceDIte] at hmem
        obtain ⟨⟨j, _⟩, _, rfl⟩ := List.mem_map.mp hmem
        rw [σ.extend_toFun_self] at hm_none
        cases hm_none

private theorem length_flatMap_const {α β : Type} (l : List α) (f : α → List β) (c : Nat)
    (hc : ∀ a ∈ l, (f a).length = c) :
    (l.flatMap f).length = l.length * c := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    rw [List.flatMap_cons, List.length_append, hc a List.mem_cons_self,
      ih (fun x hx => hc x (List.mem_cons_of_mem _ hx)), List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- Recurrence for the cardinality of `enumMatchingsAux n (m + 1) hm (k + 1)`. -/
theorem enumMatchingsAux_length_succ (n m k : Nat) (hm : m + 1 ≤ n + 1) :
    (enumMatchingsAux n (m + 1) hm (k + 1)).length =
      (enumMatchingsAux n m (Nat.le_of_succ_le hm) (k + 1)).length +
      (enumMatchingsAux n m (Nat.le_of_succ_le hm) k).length * (n - k) := by
  dsimp only [enumMatchingsAux]
  rw [List.length_append]
  congr 1
  refine length_flatMap_const _ _ (n - k) fun σ hσ => ?_
  obtain ⟨hsz, hnone⟩ := (mem_enumMatchingsAux n m (Nat.le_of_succ_le hm) k σ).mp hσ
  have hσm : σ.toFun ⟨m, hm⟩ = none := hnone ⟨m, hm⟩ (Nat.le_refl m)
  simp only [hσm, ↓reduceDIte, List.length_map, List.length_attach, σ.freeHoles_length, hsz]

/-- Base-size cardinality: there is exactly `1` partial matching of size `0`. -/
theorem enumMatchingsAux_length_zero (n : Nat) :
    ∀ (m : Nat) (hm : m ≤ n + 1), (enumMatchingsAux n m hm 0).length = 1
  | 0, _ => rfl
  | m + 1, hm => by
    dsimp only [enumMatchingsAux]
    rw [List.append_nil]
    exact enumMatchingsAux_length_zero n m (Nat.le_of_succ_le hm)

/-- Exact division-free step ratio for partial matching counts:
`L(m, k + 1) * (k + 1) = L(m, k) * (m - k) * (n - k)`. -/
theorem enumMatchingsAux_step_ratio (n : Nat) :
    ∀ (m : Nat) (hm : m ≤ n + 1) (k : Nat),
      (enumMatchingsAux n m hm (k + 1)).length * (k + 1) =
        (enumMatchingsAux n m hm k).length * (m - k) * (n - k)
  | 0, _, k => by
    simp only [enumMatchingsAux, List.length_nil, Nat.zero_mul, Nat.zero_sub, Nat.mul_zero]
  | m + 1, hm, k => by
    rw [enumMatchingsAux_length_succ n m k hm, Nat.add_mul,
      enumMatchingsAux_step_ratio n m (Nat.le_of_succ_le hm) k]
    have hL : (enumMatchingsAux n (m + 1) hm k).length * (m + 1 - k) =
        (enumMatchingsAux n m (Nat.le_of_succ_le hm) k).length * (m + 1) := by
      cases k with
      | zero =>
        rw [enumMatchingsAux_length_zero, enumMatchingsAux_length_zero, Nat.sub_zero]
      | succ k' =>
        rw [enumMatchingsAux_length_succ n m k' hm, Nat.add_mul]
        have hih := enumMatchingsAux_step_ratio n m (Nat.le_of_succ_le hm) k'
        have hsub : m + 1 - (k' + 1) = m - k' := by omega
        rw [hsub]
        by_cases hkm : k' ≤ m
        · have hterm : (enumMatchingsAux n m (Nat.le_of_succ_le hm) k').length * (n - k') * (m - k') =
              (enumMatchingsAux n m (Nat.le_of_succ_le hm) (k' + 1)).length * (k' + 1) := by
            rw [hih, Nat.mul_right_comm]
          rw [hterm, ← Nat.mul_add]
          congr 1; omega
        · have h0 : (enumMatchingsAux n m (Nat.le_of_succ_le hm) (k' + 1)).length = 0 := by
            cases hlist : enumMatchingsAux n m (Nat.le_of_succ_le hm) (k' + 1) with
            | nil => rfl
            | cons ρ _ =>
              have hmem : ρ ∈ enumMatchingsAux n m (Nat.le_of_succ_le hm) (k' + 1) := by
                rw [hlist]; exact List.mem_cons_self
              obtain ⟨hsz, hnone⟩ := (mem_enumMatchingsAux n m (Nat.le_of_succ_le hm) (k' + 1) ρ).mp hmem
              have hsub2 : ∀ p ∈ ρ.pairs, p.1.val < m := fun p hp => by
                by_contra hge
                have hno := hnone p.1 (by omega)
                rw [(ρ.mem_pairs_iff p.1 p.2).mp hp] at hno; cases hno
              have hle := nodup_length_le_of_subset (ρ.pairs.map (fun p => p.1.val)) (List.range m)
                (by
                  have h2 : ((ρ.pairs.map Prod.fst).map Fin.val).Nodup :=
                    ρ.nodup_pairs_fst.map (fun a b h => Fin.ext h)
                  rwa [List.map_map] at h2)
                (fun x hx => by
                  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
                  exact List.mem_range.mpr (hsub2 p hp))
              rw [List.length_map, List.length_range] at hle
              dsimp only [PMatch.size] at hsz; omega
          have hsub0 : m - k' = 0 := by omega
          rw [h0, hsub0, Nat.mul_zero, Nat.mul_zero, Nat.zero_add, Nat.zero_mul]
    rw [hL]
    by_cases hkm : k ≤ m
    · have h1 : (m - k) + (k + 1) = m + 1 := by omega
      calc (enumMatchingsAux n m (Nat.le_of_succ_le hm) k).length * (m - k) * (n - k) +
            (enumMatchingsAux n m (Nat.le_of_succ_le hm) k).length * (n - k) * (k + 1)
          = (enumMatchingsAux n m (Nat.le_of_succ_le hm) k).length * (n - k) * ((m - k) + (k + 1)) := by
              rw [Nat.mul_right_comm _ (m - k) (n - k), ← Nat.mul_add]
        _ = (enumMatchingsAux n m (Nat.le_of_succ_le hm) k).length * (m + 1) * (n - k) := by
              rw [h1, Nat.mul_right_comm]
    · have h0 : (enumMatchingsAux n m (Nat.le_of_succ_le hm) k).length = 0 := by
        cases hlist : enumMatchingsAux n m (Nat.le_of_succ_le hm) k with
        | nil => rfl
        | cons ρ _ =>
          have hmem : ρ ∈ enumMatchingsAux n m (Nat.le_of_succ_le hm) k := by
            rw [hlist]; exact List.mem_cons_self
          obtain ⟨hsz, hnone⟩ := (mem_enumMatchingsAux n m (Nat.le_of_succ_le hm) k ρ).mp hmem
          have hsub2 : ∀ p ∈ ρ.pairs, p.1.val < m := fun p hp => by
            by_contra hge
            have hno := hnone p.1 (by omega)
            rw [(ρ.mem_pairs_iff p.1 p.2).mp hp] at hno; cases hno
          have hle := nodup_length_le_of_subset (ρ.pairs.map (fun p => p.1.val)) (List.range m)
            (by
              have h2 : ((ρ.pairs.map Prod.fst).map Fin.val).Nodup :=
                ρ.nodup_pairs_fst.map (fun a b h => Fin.ext h)
              rwa [List.map_map] at h2)
            (fun x hx => by
              obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
              exact List.mem_range.mpr (hsub2 p hp))
          rw [List.length_map, List.length_range] at hle
          dsimp only [PMatch.size] at hsz; omega
      simp [h0]

/-- The finite set `M(n, ℓ)` of all partial matchings on `(n + 1, n)` leaving `ℓ` free holes
(`size = n - ℓ`). -/
def allMatchings (n ℓ : Nat) : List (PMatch n) :=
  enumMatchingsAux n (n + 1) (Nat.le_refl _) (n - ℓ)

/-- Membership in `allMatchings n ℓ` characterizes `ρ.size = n - ℓ`. -/
theorem mem_allMatchings_iff (n ℓ : Nat) (ρ : PMatch n) :
    ρ ∈ allMatchings n ℓ ↔ ρ.size = n - ℓ := by
  dsimp only [allMatchings]
  rw [mem_enumMatchingsAux]
  constructor
  · exact And.left
  · intro hsz; exact ⟨hsz, fun i hi => absurd i.isLt (by omega)⟩

/-- `allMatchings n ℓ` contains no duplicates. -/
theorem nodup_allMatchings (n ℓ : Nat) : (allMatchings n ℓ).Nodup :=
  nodup_enumMatchingsAux n (n + 1) (Nat.le_refl _) (n - ℓ)

/-- Exact 1-step cardinality identity between `M(n, ℓ - 1)` and `M(n, ℓ)` for `1 ≤ ℓ ≤ n`. -/
theorem allMatchings_card_step (n ℓ : Nat) (h1 : 1 ≤ ℓ) (hℓn : ℓ ≤ n) :
    (allMatchings n (ℓ - 1)).length * (n - ℓ + 1) =
      (allMatchings n ℓ).length * (ℓ + 1) * ℓ := by
  dsimp only [allMatchings]
  have hsub : n - (ℓ - 1) = n - ℓ + 1 := by omega
  have h1' : n + 1 - (n - ℓ) = ℓ + 1 := by omega
  have h2' : n - (n - ℓ) = ℓ := by omega
  rw [hsub, enumMatchingsAux_step_ratio n (n + 1) (Nat.le_refl _) (n - ℓ), h1', h2']

/-- Iterated `s`-step cardinality bound for `M(n, ℓ - s)` relative to `M(n, ℓ)`:
`|M(n, ℓ - s)| * (n - ℓ + 1) ^ s ≤ |M(n, ℓ)| * ((ℓ + 1) * ℓ) ^ s`. -/
theorem allMatchings_card_pow_le (n ℓ s : Nat) (hsℓ : s ≤ ℓ) (hℓn : ℓ ≤ n) :
    (allMatchings n (ℓ - s)).length * (n - ℓ + 1) ^ s ≤
      (allMatchings n ℓ).length * ((ℓ + 1) * ℓ) ^ s := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hstep := allMatchings_card_step n (ℓ - s) (by omega) (by omega)
    have hsub1 : ℓ - s - 1 = ℓ - (s + 1) := by omega
    rw [hsub1] at hstep
    have hle_den : n - ℓ + 1 ≤ n - (ℓ - s) + 1 := by omega
    have hle_num : (ℓ - s + 1) * (ℓ - s) ≤ (ℓ + 1) * ℓ :=
      Nat.mul_le_mul (by omega) (by omega)
    have hih := ih (Nat.le_of_succ_le hsℓ)
    calc (allMatchings n (ℓ - (s + 1))).length * (n - ℓ + 1) ^ (s + 1)
        = (allMatchings n (ℓ - (s + 1))).length * (n - ℓ + 1) * (n - ℓ + 1) ^ s := by
            rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_right_comm]
      _ ≤ (allMatchings n (ℓ - (s + 1))).length * (n - (ℓ - s) + 1) * (n - ℓ + 1) ^ s :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hle_den)
      _ = (allMatchings n (ℓ - s)).length * ((ℓ - s + 1) * (ℓ - s)) * (n - ℓ + 1) ^ s := by
            rw [hstep, Nat.mul_assoc ((allMatchings n (ℓ - s)).length)]
      _ = ((allMatchings n (ℓ - s)).length * (n - ℓ + 1) ^ s) * ((ℓ - s + 1) * (ℓ - s)) := by
            rw [Nat.mul_right_comm]
      _ ≤ ((allMatchings n ℓ).length * ((ℓ + 1) * ℓ) ^ s) * ((ℓ + 1) * ℓ) :=
            Nat.mul_le_mul hih hle_num
      _ = (allMatchings n ℓ).length * ((ℓ + 1) * ℓ) ^ (s + 1) := by
            rw [Nat.mul_assoc, ← Nat.pow_succ]

/-- `M(n, ℓ)` is nonempty for every `n` and `ℓ`. -/
theorem allMatchings_length_pos (n ℓ : Nat) :
    0 < (allMatchings n ℓ).length := by
  have haux : ∀ k ≤ n, 0 < (enumMatchingsAux n (n + 1) (Nat.le_refl _) k).length := by
    intro k
    induction k with
    | zero => intro _; rw [enumMatchingsAux_length_zero]; exact Nat.zero_lt_one
    | succ k ih =>
      intro hk
      have hpos := ih (Nat.le_of_succ_le hk)
      have hstep := enumMatchingsAux_step_ratio n (n + 1) (Nat.le_refl _) k
      have hrhs : 0 < (enumMatchingsAux n (n + 1) (Nat.le_refl _) k).length * (n + 1 - k) * (n - k) :=
        Nat.mul_pos (Nat.mul_pos hpos (by omega)) (by omega)
      rw [← hstep] at hrhs
      exact Nat.pos_of_mul_pos_right hrhs
  exact haux (n - ℓ) (Nat.sub_le n ℓ)

/-! ## Section 3: PHP Matching Decision Trees (`PHPTree n`) -/

/-- A matching decision tree over `n + 1` pigeons and `n` holes. Internal nodes either
query a pigeon (branching over holes) or query a hole (branching over pigeons). -/
inductive PHPTree (n : Nat) where
  | leaf (val : Bool)
  | queryPigeon (i : Fin (n + 1)) (children : Fin n → PHPTree n)
  | queryHole (j : Fin n) (children : Fin (n + 1) → PHPTree n)

/-- Structural height of a `PHPTree n` (maximum number of queries along any branch). -/
def PHPTree.height {n : Nat} : PHPTree n → Nat
  | .leaf _ => 0
  | .queryPigeon _ ch => 1 + (List.finRange n).foldl (fun acc j => max acc (ch j).height) 0
  | .queryHole _ ch => 1 + (List.finRange (n + 1)).foldl (fun acc i => max acc (ch i).height) 0

private theorem foldl_max_ge_init {α : Type} (f : α → Nat) (l : List α) (init : Nat) :
    init ≤ l.foldl (fun acc x => max acc (f x)) init := by
  induction l generalizing init with
  | nil => exact Nat.le_refl init
  | cons x xs ih =>
    rw [List.foldl_cons]
    exact Nat.le_trans (Nat.le_max_left _ _) (ih (max init (f x)))

private theorem foldl_max_le_of_mem {α : Type} (f : α → Nat) (l : List α) (init : Nat)
    {x : α} (hx : x ∈ l) :
    f x ≤ l.foldl (fun acc y => max acc (f y)) init := by
  induction l generalizing init with
  | nil => cases hx
  | cons y ys ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hrest
    · exact Nat.le_trans (Nat.le_max_right _ _) (foldl_max_ge_init f ys _)
    · exact ih (max init (f y)) hrest

private theorem foldl_max_exists_ge {α : Type} (f : α → Nat) (l : List α) (init k : Nat)
    (hk : k ≤ l.foldl (fun acc y => max acc (f y)) init) (hinit : init < k) :
    ∃ x ∈ l, k ≤ f x := by
  induction l generalizing init with
  | nil => simp at hk; omega
  | cons y ys ih =>
    rw [List.foldl_cons] at hk
    by_cases hy : k ≤ f y
    · exact ⟨y, List.mem_cons_self, hy⟩
    · have hmax : max init (f y) < k := by omega
      obtain ⟨x, hx, hfx⟩ := ih (max init (f y)) hk hmax
      exact ⟨x, List.mem_cons_of_mem _ hx, hfx⟩

/-- Every child of a `queryPigeon` node has strictly smaller height than the parent. -/
theorem PHPTree.height_child_queryPigeon {n : Nat} (i : Fin (n + 1)) (ch : Fin n → PHPTree n)
    (j : Fin n) :
    (ch j).height + 1 ≤ (PHPTree.queryPigeon i ch).height := by
  dsimp only [PHPTree.height]
  have h := foldl_max_le_of_mem (fun j' => (ch j').height) (List.finRange n) 0 (List.mem_finRange j)
  omega

/-- Every child of a `queryHole` node has strictly smaller height than the parent. -/
theorem PHPTree.height_child_queryHole {n : Nat} (j : Fin n) (ch : Fin (n + 1) → PHPTree n)
    (i : Fin (n + 1)) :
    (ch i).height + 1 ≤ (PHPTree.queryHole j ch).height := by
  dsimp only [PHPTree.height]
  have h := foldl_max_le_of_mem (fun i' => (ch i').height) (List.finRange (n + 1)) 0
    (List.mem_finRange i)
  omega

/-- Pointwise Boolean negation of all leaves in a `PHPTree n`. -/
def PHPTree.neg {n : Nat} : PHPTree n → PHPTree n
  | .leaf b => .leaf (!b)
  | .queryPigeon i ch => .queryPigeon i (fun j => (ch j).neg)
  | .queryHole j ch => .queryHole j (fun i => (ch i).neg)

/-- Negating a `PHPTree n` preserves its exact height. -/
@[simp] theorem PHPTree.height_neg {n : Nat} : ∀ T : PHPTree n, T.neg.height = T.height
  | .leaf _ => rfl
  | .queryPigeon i ch => by
    dsimp only [PHPTree.neg, PHPTree.height]
    congr 1
    have h : ∀ l : List (Fin n), ∀ init : Nat,
        l.foldl (fun acc j => max acc (ch j).neg.height) init =
          l.foldl (fun acc j => max acc (ch j).height) init := by
      intro l; induction l with
      | nil => intro _; rfl
      | cons j js ih => intro init; simp only [List.foldl_cons, PHPTree.height_neg (ch j), ih]
    exact h _ 0
  | .queryHole j ch => by
    dsimp only [PHPTree.neg, PHPTree.height]
    congr 1
    have h : ∀ l : List (Fin (n + 1)), ∀ init : Nat,
        l.foldl (fun acc i => max acc (ch i).neg.height) init =
          l.foldl (fun acc i => max acc (ch i).height) init := by
      intro l; induction l with
      | nil => intro _; rfl
      | cons i is ih => intro init; simp only [List.foldl_cons, PHPTree.height_neg (ch i), ih]
    exact h _ 0

/-- Partial evaluation of a `PHPTree n` on a matching `τ` (`none` if `τ` leaves a queried
pigeon or hole unmatched). -/
def PHPTree.eval {n : Nat} (τ : PMatch n) : PHPTree n → Option Bool
  | .leaf b => some b
  | .queryPigeon i ch =>
      match τ.toFun i with
      | some j => (ch j).eval τ
      | none => none
  | .queryHole j ch =>
      match τ.holeOwner j with
      | some i => (ch i).eval τ
      | none => none

/-- Monotonicity of `PHPTree.eval` under matching extension `σ ≤ τ`. -/
theorem PHPTree.eval_mono {n : Nat} {σ τ : PMatch n} (hle : σ.le τ) :
    ∀ (T : PHPTree n) {b : Bool}, T.eval σ = some b → T.eval τ = some b
  | .leaf _, _, h => h
  | .queryPigeon i ch, b, h => by
    rw [PHPTree.eval] at h ⊢
    cases hi : σ.toFun i with
    | none => rw [hi] at h; cases h
    | some j =>
      rw [hi] at h
      rw [hle i j hi]
      exact PHPTree.eval_mono hle (ch j) h
  | .queryHole j ch, b, h => by
    rw [PHPTree.eval] at h ⊢
    cases hj : σ.holeOwner j with
    | none => rw [hj] at h; cases h
    | some i =>
      rw [hj] at h
      rw [σ.holeOwner_of_le hle hj]
      exact PHPTree.eval_mono hle (ch i) h

/-- Evaluation of `T.neg` flips the output Boolean whenever `T` evaluates to a value. -/
theorem PHPTree.eval_neg {n : Nat} (τ : PMatch n) :
    ∀ T : PHPTree n, T.neg.eval τ = (T.eval τ).map (!·)
  | .leaf _ => rfl
  | .queryPigeon i ch => by
    simp only [PHPTree.neg, PHPTree.eval]
    cases τ.toFun i with
    | none => rfl
    | some j => exact PHPTree.eval_neg τ (ch j)
  | .queryHole j ch => by
    simp only [PHPTree.neg, PHPTree.eval]
    cases τ.holeOwner j with
    | none => rfl
    | some i => exact PHPTree.eval_neg τ (ch i)

/-- **Tree Extension Lemma:** Any matching `σ` with at least `T.height` free holes can be
extended by at most `T.height` new edges to a matching `τ` deciding `T`. -/
theorem PHPTree.exists_ext_eval {n : Nat} :
    ∀ (T : PHPTree n) (σ : PMatch n), T.height ≤ n - σ.size →
      ∃ τ : PMatch n, σ.le τ ∧ τ.size ≤ σ.size + T.height ∧ ∃ b : Bool, T.eval τ = some b
  | .leaf b, σ, _ => ⟨σ, σ.le_refl, Nat.le_refl _, b, rfl⟩
  | .queryPigeon i ch, σ, h => by
    cases hi : σ.toFun i with
    | some j =>
      have hjh : (ch j).height + 1 ≤ (PHPTree.queryPigeon i ch).height :=
        PHPTree.height_child_queryPigeon i ch j
      obtain ⟨τ, hle, hsz, b, hev⟩ := PHPTree.exists_ext_eval (ch j) σ (by omega)
      refine ⟨τ, hle, by omega, b, ?_⟩
      rw [PHPTree.eval, hle i j hi]; exact hev
    | none =>
      have hpos : 0 < σ.freeHoles.length := by
        rw [σ.freeHoles_length]
        rw [PHPTree.height] at h; omega
      cases hfh : σ.freeHoles with
      | nil => rw [hfh] at hpos; cases hpos
      | cons j _ =>
        have hjmem : j ∈ σ.freeHoles := by rw [hfh]; exact List.mem_cons_self
        have hjnone : σ.holeOwner j = none := (σ.mem_freeHoles_iff j).mp hjmem
        let σ1 := σ.extend i j hi hjnone
        have hsz1 : σ1.size = σ.size + 1 := σ.size_extend i j hi hjnone
        have hjh : (ch j).height + 1 ≤ (PHPTree.queryPigeon i ch).height :=
          PHPTree.height_child_queryPigeon i ch j
        obtain ⟨τ, hle1, hszτ, b, hev⟩ := PHPTree.exists_ext_eval (ch j) σ1 (by omega)
        refine ⟨τ, σ.le_trans (σ.le_extend i j hi hjnone) hle1, by omega, b, ?_⟩
        rw [PHPTree.eval, hle1 i j (σ.extend_toFun_self i j hi hjnone)]
        exact hev
  | .queryHole j ch, σ, h => by
    cases hj : σ.holeOwner j with
    | some i =>
      have hih : (ch i).height + 1 ≤ (PHPTree.queryHole j ch).height :=
        PHPTree.height_child_queryHole j ch i
      obtain ⟨τ, hle, hsz, b, hev⟩ := PHPTree.exists_ext_eval (ch i) σ (by omega)
      refine ⟨τ, hle, by omega, b, ?_⟩
      rw [PHPTree.eval, σ.holeOwner_of_le hle hj]; exact hev
    | none =>
      have hpos : 0 < σ.freePigeons.length := by
        rw [σ.freePigeons_length]
        have := σ.size_le; omega
      cases hfp : σ.freePigeons with
      | nil => rw [hfp] at hpos; cases hpos
      | cons i _ =>
        have himem : i ∈ σ.freePigeons := by rw [hfp]; exact List.mem_cons_self
        have hinone : σ.toFun i = none := (σ.mem_freePigeons_iff i).mp himem
        let σ1 := σ.extend i j hinone hj
        have hsz1 : σ1.size = σ.size + 1 := σ.size_extend i j hinone hj
        have hih : (ch i).height + 1 ≤ (PHPTree.queryHole j ch).height :=
          PHPTree.height_child_queryHole j ch i
        obtain ⟨τ, hle1, hszτ, b, hev⟩ := PHPTree.exists_ext_eval (ch i) σ1 (by omega)
        refine ⟨τ, σ.le_trans (σ.le_extend i j hinone hj) hle1, by omega, b, ?_⟩
        rw [PHPTree.eval]
        have hho1 : σ1.holeOwner j = some i :=
          (σ1.holeOwner_eq_some_iff i j).mpr (σ.extend_toFun_self i j hinone hj)
        rw [σ1.holeOwner_of_le hle1 hho1]
        exact hev

/-- Enumerate all `(delta, leafVal)` pairs along valid branches of `T` starting from base
matching `ρ`, where `δ` records only the edges added beyond `ρ` (with `σ = ρ ∪ δ`). -/
def PHPTree.branchDiffsAux {n : Nat} :
    PHPTree n → PMatch n → PMatch n → List (PMatch n × Bool)
  | .leaf b, _, δ => [(δ, b)]
  | .queryPigeon i ch, σ, δ =>
      match hiσ : σ.toFun i with
      | some j => (ch j).branchDiffsAux σ δ
      | none =>
          σ.freeHoles.attach.flatMap fun ⟨j, hj⟩ =>
            let hj0 := (σ.mem_freeHoles_iff j).mp hj
            if hiδ : δ.toFun i = none then
              if hjδ : δ.holeOwner j = none then
                (ch j).branchDiffsAux (σ.extend i j hiσ hj0) (δ.extend i j hiδ hjδ)
              else []
            else []
  | .queryHole j ch, σ, δ =>
      match hjσ : σ.holeOwner j with
      | some i => (ch i).branchDiffsAux σ δ
      | none =>
          σ.freePigeons.attach.flatMap fun ⟨i, hi⟩ =>
            let hi0 := (σ.mem_freePigeons_iff i).mp hi
            if hiδ : δ.toFun i = none then
              if hjδ : δ.holeOwner j = none then
                (ch i).branchDiffsAux (σ.extend i j hi0 hjσ) (δ.extend i j hiδ hjδ)
              else []
            else []

/-- Enumerate all `(δ, b)` branch leaves of `T` starting from base matching `ρ`. -/
def PHPTree.branchDiffs {n : Nat} (ρ : PMatch n) (T : PHPTree n) : List (PMatch n × Bool) :=
  T.branchDiffsAux ρ (PMatch.empty n)

/-- Predicate stating that `δ` uses only pigeons and holes that are free in `ρ`. -/
def PMatch.disjointFrom {n : Nat} (δ ρ : PMatch n) : Prop :=
  ∀ i j, δ.toFun i = some j → ρ.toFun i = none ∧ ρ.holeOwner j = none

/-- If `δ` is disjoint from `ρ`, then `ρ` and `δ` are compatible. -/
theorem PMatch.compat_of_disjointFrom {n : Nat} {δ ρ : PMatch n}
    (hd : δ.disjointFrom ρ) : ρ.compat δ = true := by
  refine (ρ.compat_eq_true_iff δ).mpr ⟨fun i j₁ j₂ hr hδ => ?_, fun i₁ i₂ j hr hδ => ?_⟩
  · have hno := (hd i j₂ hδ).1; rw [hno] at hr; cases hr
  · have hno := (hd i₂ j hδ).2
    exact absurd hr ((ρ.holeOwner_eq_none_iff j).mp hno i₁)

/-- `PMatch.empty n` is disjoint from every `ρ`. -/
theorem PMatch.empty_disjointFrom {n : Nat} (ρ : PMatch n) :
    (PMatch.empty n).disjointFrom ρ :=
  fun _ _ h => by cases h

private theorem union_empty_right {n : Nat} (ρ : PMatch n)
    (hc : ρ.compat (PMatch.empty n) = true) :
    ρ.union (PMatch.empty n) hc = ρ := by
  apply PMatch.ext; intro i
  dsimp only [PMatch.union, PMatch.empty]
  cases ρ.toFun i <;> rfl

private theorem disjointFrom_extend {n : Nat} {ρ δ : PMatch n} (hd : δ.disjointFrom ρ)
    {i : Fin (n + 1)} {j : Fin n}
    (hiρ : ρ.toFun i = none) (hjρ : ρ.holeOwner j = none)
    (hiδ : δ.toFun i = none) (hjδ : δ.holeOwner j = none) :
    (δ.extend i j hiδ hjδ).disjointFrom ρ := by
  intro x y hxy
  by_cases hxi : x = i
  · subst hxi
    rw [δ.extend_toFun_self] at hxy
    have heq := Option.some.inj hxy; subst heq
    exact ⟨hiρ, hjρ⟩
  · rw [δ.extend_toFun_ne j hiδ hjδ hxi] at hxy
    exact hd x y hxy

private theorem union_extend_eq {n : Nat} {ρ δ : PMatch n} (hd : δ.disjointFrom ρ)
    {i : Fin (n + 1)} {j : Fin n}
    (hiσ : (ρ.union δ (PMatch.compat_of_disjointFrom hd)).toFun i = none)
    (hjσ : (ρ.union δ (PMatch.compat_of_disjointFrom hd)).holeOwner j = none)
    (hiδ : δ.toFun i = none) (hjδ : δ.holeOwner j = none)
    (hd' : (δ.extend i j hiδ hjδ).disjointFrom ρ) :
    (ρ.union δ (PMatch.compat_of_disjointFrom hd)).extend i j hiσ hjσ =
      ρ.union (δ.extend i j hiδ hjδ) (PMatch.compat_of_disjointFrom hd') := by
  apply PMatch.ext; intro x
  by_cases hxi : x = i
  · subst hxi
    rw [PMatch.extend_toFun_self]
    dsimp only [PMatch.union]
    have hiρ : ρ.toFun x = none := by
      dsimp only [PMatch.union] at hiσ
      cases hr : ρ.toFun x with
      | none => rfl
      | some _ => rw [hr] at hiσ; cases hiσ
    rw [hiρ, δ.extend_toFun_self]
  · rw [PMatch.extend_toFun_ne _ _ _ _ hxi]
    dsimp only [PMatch.union]
    rw [δ.extend_toFun_ne j hiδ hjδ hxi]

private theorem union_toFun_none_iff {n : Nat} {ρ δ : PMatch n} (hc : ρ.compat δ = true)
    (i : Fin (n + 1)) :
    (ρ.union δ hc).toFun i = none ↔ ρ.toFun i = none ∧ δ.toFun i = none := by
  dsimp only [PMatch.union]
  cases ρ.toFun i <;> simp

private theorem union_holeOwner_none_iff {n : Nat} {ρ δ : PMatch n} (hc : ρ.compat δ = true)
    (j : Fin n) :
    (ρ.union δ hc).holeOwner j = none ↔ ρ.holeOwner j = none ∧ δ.holeOwner j = none := by
  rw [PMatch.holeOwner_eq_none_iff, PMatch.holeOwner_eq_none_iff, PMatch.holeOwner_eq_none_iff]
  constructor
  · intro h
    refine ⟨fun i hi => h i (ρ.le_union_left δ hc i j hi),
      fun i hi => h i (ρ.le_union_right δ hc i j hi)⟩
  · rintro ⟨h1, h2⟩ i hi
    dsimp only [PMatch.union] at hi
    cases hr : ρ.toFun i with
    | none => rw [hr] at hi; exact h2 i hi
    | some j' => rw [hr] at hi; have heq := Option.some.inj hi; subst heq; exact h1 i hr

private theorem branchDiffsAux_props {n : Nat} (ρ : PMatch n) :
    ∀ (T : PHPTree n) (δ : PMatch n) (hd : δ.disjointFrom ρ),
      ∀ p ∈ T.branchDiffsAux (ρ.union δ (PMatch.compat_of_disjointFrom hd)) δ,
        p.1.disjointFrom ρ ∧ δ.le p.1 ∧ p.1.size ≤ δ.size + T.height ∧
        ∀ hd' : p.1.disjointFrom ρ,
          T.eval (ρ.union p.1 (PMatch.compat_of_disjointFrom hd')) = some p.2
  | .leaf b, δ, hd => by
    intro p hp
    rw [PHPTree.branchDiffsAux.eq_def] at hp
    simp only [List.mem_singleton] at hp
    rcases hp with rfl
    exact ⟨hd, δ.le_refl, Nat.le_refl _, fun _ => rfl⟩
  | .queryPigeon i ch, δ, hd => by
    intro p hp
    let σ := ρ.union δ (PMatch.compat_of_disjointFrom hd)
    change p ∈ (PHPTree.queryPigeon i ch).branchDiffsAux σ δ at hp
    rw [PHPTree.branchDiffsAux.eq_def] at hp
    dsimp only at hp
    split at hp
    · rename_i j hiσ
      obtain ⟨hdp, hle, hsz, hev⟩ := branchDiffsAux_props ρ (ch j) δ hd p hp
      have hjh := PHPTree.height_child_queryPigeon i ch j
      refine ⟨hdp, hle, by omega, fun hd' => ?_⟩
      rw [PHPTree.eval]
      have hσle : σ.le (ρ.union p.1 (PMatch.compat_of_disjointFrom hd')) :=
        PMatch.union_le (PMatch.compat_of_disjointFrom hd)
          (ρ.le_union_left p.1 _) (PMatch.le_trans hle (ρ.le_union_right p.1 _))
      rw [hσle i j hiσ]
      exact hev hd'
    · rename_i hiσ
      obtain ⟨⟨j, hj⟩, _, hmem⟩ := List.mem_flatMap.mp hp
      have hjσ : σ.holeOwner j = none := (σ.mem_freeHoles_iff j).mp hj
      obtain ⟨hiρ, hiδ⟩ := (union_toFun_none_iff _ i).mp hiσ
      obtain ⟨hjρ, hjδ⟩ := (union_holeOwner_none_iff _ j).mp hjσ
      simp only [hiδ, hjδ, ↓reduceDIte] at hmem
      have hd1 : (δ.extend i j hiδ hjδ).disjointFrom ρ :=
        disjointFrom_extend hd hiρ hjρ hiδ hjδ
      have hσ1 : σ.extend i j hiσ hjσ =
          ρ.union (δ.extend i j hiδ hjδ) (PMatch.compat_of_disjointFrom hd1) :=
        union_extend_eq hd hiσ hjσ hiδ hjδ hd1
      rw [hσ1] at hmem
      obtain ⟨hdp, hle1, hsz1, hev1⟩ := branchDiffsAux_props ρ (ch j) (δ.extend i j hiδ hjδ) hd1 p hmem
      have hjh := PHPTree.height_child_queryPigeon i ch j
      have hszδ : (δ.extend i j hiδ hjδ).size = δ.size + 1 := δ.size_extend i j hiδ hjδ
      refine ⟨hdp, PMatch.le_trans (δ.le_extend i j hiδ hjδ) hle1, by omega, fun hd' => ?_⟩
      rw [PHPTree.eval]
      have hij : (ρ.union p.1 (PMatch.compat_of_disjointFrom hd')).toFun i = some j :=
        ρ.le_union_right p.1 _ i j (hle1 i j (δ.extend_toFun_self i j hiδ hjδ))
      rw [hij]
      exact hev1 hd'
  | .queryHole j ch, δ, hd => by
    intro p hp
    let σ := ρ.union δ (PMatch.compat_of_disjointFrom hd)
    change p ∈ (PHPTree.queryHole j ch).branchDiffsAux σ δ at hp
    rw [PHPTree.branchDiffsAux.eq_def] at hp
    dsimp only at hp
    split at hp
    · rename_i i hjσ
      obtain ⟨hdp, hle, hsz, hev⟩ := branchDiffsAux_props ρ (ch i) δ hd p hp
      have hih := PHPTree.height_child_queryHole j ch i
      refine ⟨hdp, hle, by omega, fun hd' => ?_⟩
      rw [PHPTree.eval]
      have hσle : σ.le (ρ.union p.1 (PMatch.compat_of_disjointFrom hd')) :=
        PMatch.union_le (PMatch.compat_of_disjointFrom hd)
          (ρ.le_union_left p.1 _) (PMatch.le_trans hle (ρ.le_union_right p.1 _))
      rw [σ.holeOwner_of_le hσle hjσ]
      exact hev hd'
    · rename_i hjσ
      obtain ⟨⟨i, hi⟩, _, hmem⟩ := List.mem_flatMap.mp hp
      have hiσ : σ.toFun i = none := (σ.mem_freePigeons_iff i).mp hi
      obtain ⟨hiρ, hiδ⟩ := (union_toFun_none_iff _ i).mp hiσ
      obtain ⟨hjρ, hjδ⟩ := (union_holeOwner_none_iff _ j).mp hjσ
      simp only [hiδ, hjδ, ↓reduceDIte] at hmem
      have hd1 : (δ.extend i j hiδ hjδ).disjointFrom ρ :=
        disjointFrom_extend hd hiρ hjρ hiδ hjδ
      have hσ1 : σ.extend i j hiσ hjσ =
          ρ.union (δ.extend i j hiδ hjδ) (PMatch.compat_of_disjointFrom hd1) :=
        union_extend_eq hd hiσ hjσ hiδ hjδ hd1
      rw [hσ1] at hmem
      obtain ⟨hdp, hle1, hsz1, hev1⟩ := branchDiffsAux_props ρ (ch i) (δ.extend i j hiδ hjδ) hd1 p hmem
      have hih := PHPTree.height_child_queryHole j ch i
      have hszδ : (δ.extend i j hiδ hjδ).size = δ.size + 1 := δ.size_extend i j hiδ hjδ
      refine ⟨hdp, PMatch.le_trans (δ.le_extend i j hiδ hjδ) hle1, by omega, fun hd' => ?_⟩
      rw [PHPTree.eval]
      have hij : (ρ.union p.1 (PMatch.compat_of_disjointFrom hd')).toFun i = some j :=
        ρ.le_union_right p.1 _ i j (hle1 i j (δ.extend_toFun_self i j hiδ hjδ))
      rw [PMatch.holeOwner_eq_some_iff _ i j |>.mpr hij]
      exact hev1 hd'

private theorem branchDiffsAux_complete {n : Nat} (ρ : PMatch n) :
    ∀ (T : PHPTree n) (δ : PMatch n) (hd : δ.disjointFrom ρ) (τ : PMatch n) (b : Bool),
      (ρ.union δ (PMatch.compat_of_disjointFrom hd)).le τ →
      T.eval τ = some b →
      ∃ δ' : PMatch n, (δ', b) ∈ T.branchDiffsAux (ρ.union δ (PMatch.compat_of_disjointFrom hd)) δ ∧
        δ'.le τ
  | .leaf b₀, δ, hd, τ, b, hle, hev => by
    rw [PHPTree.eval] at hev
    have heq := Option.some.inj hev; subst heq
    exact ⟨δ, List.mem_singleton.mpr rfl,
      PMatch.le_trans (ρ.le_union_right δ (PMatch.compat_of_disjointFrom hd)) hle⟩
  | .queryPigeon i ch, δ, hd, τ, b, hle, hev => by
    let σ := ρ.union δ (PMatch.compat_of_disjointFrom hd)
    change ∃ δ', (δ', b) ∈ (PHPTree.queryPigeon i ch).branchDiffsAux σ δ ∧ δ'.le τ
    rw [PHPTree.branchDiffsAux.eq_def]
    dsimp only
    split
    · rename_i j hiσ
      have hij : τ.toFun i = some j := hle i j hiσ
      rw [PHPTree.eval, hij] at hev
      exact branchDiffsAux_complete ρ (ch j) δ hd τ b hle hev
    · rename_i hiσ
      rw [PHPTree.eval] at hev
      cases hiτ : τ.toFun i with
      | none => rw [hiτ] at hev; cases hev
      | some j =>
        rw [hiτ] at hev
        have hjσ : σ.holeOwner j = none := by
          refine (σ.holeOwner_eq_none_iff j).mpr fun i' hi' => ?_
          have heqi := τ.inj i' i j (hle i' j hi') hiτ
          subst heqi; rw [hiσ] at hi'; cases hi'
        have hjfree : j ∈ σ.freeHoles := (σ.mem_freeHoles_iff j).mpr hjσ
        obtain ⟨hiρ, hiδ⟩ := (union_toFun_none_iff _ i).mp hiσ
        obtain ⟨hjρ, hjδ⟩ := (union_holeOwner_none_iff _ j).mp hjσ
        have hd1 : (δ.extend i j hiδ hjδ).disjointFrom ρ :=
          disjointFrom_extend hd hiρ hjρ hiδ hjδ
        have hσ1 : σ.extend i j hiσ hjσ =
            ρ.union (δ.extend i j hiδ hjδ) (PMatch.compat_of_disjointFrom hd1) :=
          union_extend_eq hd hiσ hjσ hiδ hjδ hd1
        have hle1 : (ρ.union (δ.extend i j hiδ hjδ) (PMatch.compat_of_disjointFrom hd1)).le τ := by
          rw [← hσ1]
          intro x y hxy
          by_cases hxi : x = i
          · subst hxi; rw [σ.extend_toFun_self] at hxy
            have := Option.some.inj hxy; subst this; exact hiτ
          · rw [σ.extend_toFun_ne j hiσ hjσ hxi] at hxy; exact hle x y hxy
        obtain ⟨δ', hmem', hle'⟩ :=
          branchDiffsAux_complete ρ (ch j) (δ.extend i j hiδ hjδ) hd1 τ b hle1 hev
        refine ⟨δ', List.mem_flatMap.mpr ⟨⟨j, hjfree⟩, List.mem_attach _ _, ?_⟩, hle'⟩
        simp only [hiδ, hjδ, ↓reduceDIte]
        rw [hσ1]
        exact hmem'
  | .queryHole j ch, δ, hd, τ, b, hle, hev => by
    let σ := ρ.union δ (PMatch.compat_of_disjointFrom hd)
    change ∃ δ', (δ', b) ∈ (PHPTree.queryHole j ch).branchDiffsAux σ δ ∧ δ'.le τ
    rw [PHPTree.branchDiffsAux.eq_def]
    dsimp only
    split
    · rename_i i hjσ
      have hij : τ.holeOwner j = some i := σ.holeOwner_of_le hle hjσ
      rw [PHPTree.eval, hij] at hev
      exact branchDiffsAux_complete ρ (ch i) δ hd τ b hle hev
    · rename_i hjσ
      rw [PHPTree.eval] at hev
      cases hjτ : τ.holeOwner j with
      | none => rw [hjτ] at hev; cases hev
      | some i =>
        rw [hjτ] at hev
        have hiτ : τ.toFun i = some j := (τ.holeOwner_eq_some_iff i j).mp hjτ
        have hiσ : σ.toFun i = none := by
          cases hf : σ.toFun i with
          | none => rfl
          | some j' =>
            have h1 := hle i j' hf
            rw [hiτ] at h1
            have heqj := Option.some.inj h1; subst heqj
            have ho := (σ.holeOwner_eq_some_iff i j).mpr hf
            rw [hjσ] at ho; cases ho
        have hifree : i ∈ σ.freePigeons := (σ.mem_freePigeons_iff i).mpr hiσ
        obtain ⟨hiρ, hiδ⟩ := (union_toFun_none_iff _ i).mp hiσ
        obtain ⟨hjρ, hjδ⟩ := (union_holeOwner_none_iff _ j).mp hjσ
        have hd1 : (δ.extend i j hiδ hjδ).disjointFrom ρ :=
          disjointFrom_extend hd hiρ hjρ hiδ hjδ
        have hσ1 : σ.extend i j hiσ hjσ =
            ρ.union (δ.extend i j hiδ hjδ) (PMatch.compat_of_disjointFrom hd1) :=
          union_extend_eq hd hiσ hjσ hiδ hjδ hd1
        have hle1 : (ρ.union (δ.extend i j hiδ hjδ) (PMatch.compat_of_disjointFrom hd1)).le τ := by
          rw [← hσ1]
          intro x y hxy
          by_cases hxi : x = i
          · subst hxi; rw [σ.extend_toFun_self] at hxy
            have := Option.some.inj hxy; subst this; exact hiτ
          · rw [σ.extend_toFun_ne j hiσ hjσ hxi] at hxy; exact hle x y hxy
        obtain ⟨δ', hmem', hle'⟩ :=
          branchDiffsAux_complete ρ (ch i) (δ.extend i j hiδ hjδ) hd1 τ b hle1 hev
        refine ⟨δ', List.mem_flatMap.mpr ⟨⟨i, hifree⟩, List.mem_attach _ _, ?_⟩, hle'⟩
        simp only [hiδ, hjδ, ↓reduceDIte]
        rw [hσ1]
        exact hmem'

/-- Soundness of `branchDiffs`: every `(δ, b) ∈ T.branchDiffs ρ` is disjoint from `ρ`,
has `δ.size ≤ T.height`, and evaluates `T` at `ρ ∪ δ` to `some b`. -/
theorem PHPTree.branchDiffs_sound {n : Nat} (ρ : PMatch n) (T : PHPTree n)
    {δ : PMatch n} {b : Bool} (hmem : (δ, b) ∈ T.branchDiffs ρ) :
    δ.disjointFrom ρ ∧ δ.size ≤ T.height ∧
      ∀ hd : δ.disjointFrom ρ, T.eval (ρ.union δ (PMatch.compat_of_disjointFrom hd)) = some b := by
  have h0 : ρ.union (PMatch.empty n) (PMatch.compat_of_disjointFrom (PMatch.empty_disjointFrom ρ)) = ρ :=
    union_empty_right ρ _
  dsimp only [PHPTree.branchDiffs] at hmem
  rw [← h0] at hmem
  obtain ⟨hd, _, hsz, hev⟩ := branchDiffsAux_props ρ T (PMatch.empty n) (PMatch.empty_disjointFrom ρ) (δ, b) hmem
  rw [PMatch.size_empty, Nat.zero_add] at hsz
  exact ⟨hd, hsz, hev⟩

/-- Completeness of `branchDiffs`: whenever `ρ ≤ τ` and `T.eval τ = some b`, some branch
`(δ, b) ∈ T.branchDiffs ρ` satisfies `δ ≤ τ`. -/
theorem PHPTree.branchDiffs_complete {n : Nat} (ρ : PMatch n) (T : PHPTree n)
    {τ : PMatch n} {b : Bool} (hle : ρ.le τ) (hev : T.eval τ = some b) :
    ∃ δ : PMatch n, (δ, b) ∈ T.branchDiffs ρ ∧ δ.le τ := by
  have h0 : ρ.union (PMatch.empty n) (PMatch.compat_of_disjointFrom (PMatch.empty_disjointFrom ρ)) = ρ :=
    union_empty_right ρ _
  have hle' : (ρ.union (PMatch.empty n)
      (PMatch.compat_of_disjointFrom (PMatch.empty_disjointFrom ρ))).le τ := by
    rwa [h0]
  obtain ⟨δ, hmem, hδle⟩ :=
    branchDiffsAux_complete ρ T (PMatch.empty n) (PMatch.empty_disjointFrom ρ) τ b hle' hev
  rw [h0] at hmem
  exact ⟨δ, hmem, hδle⟩

/-- List of `true`-branch delta matchings of `T` relative to base matching `ρ`. -/
def PHPTree.trueDiffs {n : Nat} (ρ : PMatch n) (T : PHPTree n) : List (PMatch n) :=
  (T.branchDiffs ρ).filterMap fun p => if p.2 then some p.1 else none

/-- Membership characterization for `T.trueDiffs ρ`. -/
theorem PHPTree.mem_trueDiffs_iff {n : Nat} (ρ : PMatch n) (T : PHPTree n) (δ : PMatch n) :
    δ ∈ T.trueDiffs ρ ↔ (δ, true) ∈ T.branchDiffs ρ := by
  dsimp only [PHPTree.trueDiffs]
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨δ', b⟩, hmem, hb⟩
    cases b
    · cases hb
    · simp only [↓reduceIte, Option.some.injEq] at hb
      subst hb; exact hmem
  · intro hmem
    exact ⟨(δ, true), hmem, rfl⟩

/-- Every `δ ∈ T.trueDiffs ρ` is disjoint from `ρ`, has `δ.size ≤ T.height`, and makes
`T.eval τ = some true` for every `τ` extending both `ρ` and `δ`. -/
theorem PHPTree.trueDiffs_sound {n : Nat} (ρ : PMatch n) (T : PHPTree n)
    {δ : PMatch n} (hmem : δ ∈ T.trueDiffs ρ) :
    δ.disjointFrom ρ ∧ δ.size ≤ T.height ∧
      ∀ τ : PMatch n, ρ.le τ → δ.le τ → T.eval τ = some true := by
  obtain ⟨hd, hsz, hev⟩ := T.branchDiffs_sound ρ ((T.mem_trueDiffs_iff ρ δ).mp hmem)
  refine ⟨hd, hsz, fun τ hρ hδ => ?_⟩
  exact T.eval_mono (PMatch.union_le (PMatch.compat_of_disjointFrom hd) hρ hδ) (hev hd)

/-- Completeness of `trueDiffs`: if `ρ ≤ τ` and `T.eval τ = some true`, then some
`δ ∈ T.trueDiffs ρ` satisfies `δ ≤ τ`. -/
theorem PHPTree.trueDiffs_complete {n : Nat} (ρ : PMatch n) (T : PHPTree n)
    {τ : PMatch n} (hle : ρ.le τ) (hev : T.eval τ = some true) :
    ∃ δ ∈ T.trueDiffs ρ, δ.le τ := by
  obtain ⟨δ, hmem, hδle⟩ := T.branchDiffs_complete ρ hle hev
  exact ⟨δ, (T.mem_trueDiffs_iff ρ δ).mpr hmem, hδle⟩

/-- A `PHPTree n` is valid (`allTrue`) over base matching `ρ` if every branch leaf from `ρ`
outputs `true`. -/
def PHPTree.allTrue {n : Nat} (ρ : PMatch n) (T : PHPTree n) : Prop :=
  ∀ δ b, (δ, b) ∈ T.branchDiffs ρ → b = true

/-- If `T.allTrue ρ` and `ρ ≤ τ` and `T.eval τ = some b`, then `b = true`. -/
theorem PHPTree.eval_eq_true_of_allTrue {n : Nat} {ρ τ : PMatch n} {T : PHPTree n} {b : Bool}
    (hall : T.allTrue ρ) (hle : ρ.le τ) (hev : T.eval τ = some b) : b = true := by
  obtain ⟨δ, hmem, _⟩ := T.branchDiffs_complete ρ hle hev
  exact hall δ b hmem

/-- `PHPTree.leaf false` is never `allTrue ρ`. -/
theorem PHPTree.not_allTrue_leaf_false {n : Nat} (ρ : PMatch n) :
    ¬ (PHPTree.leaf false).allTrue ρ := by
  intro h
  have hf := h (PMatch.empty n) false (List.mem_singleton.mpr rfl)
  cases hf

/-! ## Section 4: Canonical PHP Decision Tree (`canonPHPTree`) & Path Extraction -/

/-- Query all free pigeons and free holes appearing in `ps`, invoking `cont` on the resulting
matching (immediately invoking `cont σ` if all `n` holes are already matched). -/
def queryPairs {n : Nat} (cont : PMatch n → PHPTree n) :
    List (Fin (n + 1) × Fin n) → PMatch n → PHPTree n
  | [], σ => cont σ
  | (i, j) :: rest, σ =>
      if _hfull : σ.size = n then
        cont σ
      else
        match hi : σ.toFun i with
        | some _ =>
            match hj : σ.holeOwner j with
            | some _ => queryPairs cont rest σ
            | none =>
                .queryHole j fun i' =>
                  if hi' : σ.toFun i' = none then
                    queryPairs cont rest (σ.extend i' j hi' hj)
                  else .leaf false
        | none =>
            .queryPigeon i fun j' =>
              if hj' : σ.holeOwner j' = none then
                let σ1 := σ.extend i j' hi hj'
                match hj1 : σ1.holeOwner j with
                | some _ => queryPairs cont rest σ1
                | none =>
                    .queryHole j fun i' =>
                      if hi' : σ1.toFun i' = none then
                        queryPairs cont rest (σ1.extend i' j hi' hj1)
                      else .leaf false
              else .leaf false

private theorem extend_le_of_toFun {n : Nat} {σ τ : PMatch n} (hle : σ.le τ)
    {i : Fin (n + 1)} {j : Fin n} (hi : σ.toFun i = none) (hj : σ.holeOwner j = none)
    (hτ : τ.toFun i = some j) : (σ.extend i j hi hj).le τ := by
  intro x y hxy
  by_cases hxi : x = i
  · subst hxi; rw [σ.extend_toFun_self] at hxy
    have heq := Option.some.inj hxy; subst heq; exact hτ
  · rw [σ.extend_toFun_ne j hi hj hxi] at hxy; exact hle x y hxy

private theorem queryPairs_eval_exists {n : Nat} (cont : PMatch n → PHPTree n) :
    ∀ (ps : List (Fin (n + 1) × Fin n)) (σ τ : PMatch n) (b : Bool),
      σ.le τ → (queryPairs cont ps σ).eval τ = some b →
      ∃ σ' : PMatch n, σ.le σ' ∧ σ'.le τ ∧ (cont σ').eval τ = some b
  | [], σ, τ, b, hle, hev => ⟨σ, σ.le_refl, hle, hev⟩
  | (i, j) :: rest, σ, τ, b, hle, hev => by
    dsimp only [queryPairs] at hev
    split at hev
    · exact ⟨σ, σ.le_refl, hle, hev⟩
    · split at hev
      · split at hev
        · exact queryPairs_eval_exists cont rest σ τ b hle hev
        · rename_i _ _ hj
          rw [PHPTree.eval] at hev
          cases hτj : τ.holeOwner j with
          | none => rw [hτj] at hev; cases hev
          | some i' =>
            rw [hτj] at hev
            have hτi' : τ.toFun i' = some j := (τ.holeOwner_eq_some_iff i' j).mp hτj
            have hi' : σ.toFun i' = none := by
              cases hf : σ.toFun i' with
              | none => rfl
              | some j₀ =>
                have h1 := hle i' j₀ hf
                rw [hτi'] at h1
                have heq := Option.some.inj h1; subst heq
                have ho := (σ.holeOwner_eq_some_iff i' j).mpr hf
                rw [hj] at ho; cases ho
            simp only [hi', ↓reduceDIte] at hev
            have hle1 := extend_le_of_toFun hle hi' hj hτi'
            obtain ⟨σ', h1, h2, h3⟩ := queryPairs_eval_exists cont rest (σ.extend i' j hi' hj) τ b hle1 hev
            exact ⟨σ', PMatch.le_trans (σ.le_extend i' j hi' hj) h1, h2, h3⟩
      · rename_i _ hi
        rw [PHPTree.eval] at hev
        cases hτi : τ.toFun i with
        | none => rw [hτi] at hev; cases hev
        | some j' =>
          rw [hτi] at hev
          have hj' : σ.holeOwner j' = none := by
            refine (σ.holeOwner_eq_none_iff j').mpr fun i₀ hi₀ => ?_
            have heqi := τ.inj i₀ i j' (hle i₀ j' hi₀) hτi
            subst heqi; rw [hi] at hi₀; cases hi₀
          simp only [hj', ↓reduceDIte] at hev
          let σ1 := σ.extend i j' hi hj'
          have hle1 : σ1.le τ := extend_le_of_toFun hle hi hj' hτi
          split at hev
          · obtain ⟨σ', h1, h2, h3⟩ := queryPairs_eval_exists cont rest σ1 τ b hle1 hev
            exact ⟨σ', PMatch.le_trans (σ.le_extend i j' hi hj') h1, h2, h3⟩
          · rename_i hj1
            rw [PHPTree.eval] at hev
            cases hτj : τ.holeOwner j with
            | none => rw [hτj] at hev; cases hev
            | some i' =>
              rw [hτj] at hev
              have hτi' : τ.toFun i' = some j := (τ.holeOwner_eq_some_iff i' j).mp hτj
              have hi' : σ1.toFun i' = none := by
                cases hf : σ1.toFun i' with
                | none => rfl
                | some j₀ =>
                  have h1 := hle1 i' j₀ hf
                  rw [hτi'] at h1
                  have heq := Option.some.inj h1; subst heq
                  have ho := (σ1.holeOwner_eq_some_iff i' j).mpr hf
                  rw [hj1] at ho; cases ho
              have hi'0 : (σ.extend i j' hi hj').toFun i' = none := hi'
              simp only [hi'0, ↓reduceDIte] at hev
              have hle2 := extend_le_of_toFun hle1 hi' hj1 hτi'
              obtain ⟨σ', h1, h2, h3⟩ :=
                queryPairs_eval_exists cont rest (σ1.extend i' j hi' hj1) τ b hle2 hev
              exact ⟨σ', PMatch.le_trans (σ.le_extend i j' hi hj')
                (PMatch.le_trans (σ1.le_extend i' j hi' hj1) h1), h2, h3⟩

private theorem queryPairs_eval_size_inc {n : Nat} (cont : PMatch n → PHPTree n)
    {i : Fin (n + 1)} {j : Fin n} (rest : List (Fin (n + 1) × Fin n))
    {σ τ : PMatch n} {b : Bool} (hle : σ.le τ)
    (hi : σ.toFun i = none) (hj : σ.holeOwner j = none)
    (hev : (queryPairs cont ((i, j) :: rest) σ).eval τ = some b) :
    ∃ σ' : PMatch n, σ.le σ' ∧ σ'.le τ ∧ σ.size + 1 ≤ σ'.size ∧ (cont σ').eval τ = some b := by
  have hlt : σ.size < n := by
    have hmem : j ∈ σ.freeHoles := (σ.mem_freeHoles_iff j).mpr hj
    have hpos : 0 < σ.freeHoles.length := List.length_pos_of_mem hmem
    have hlen := σ.freeHoles_length
    omega
  have hne : σ.size ≠ n := Nat.ne_of_lt hlt
  dsimp only [queryPairs] at hev
  simp only [hne, ↓reduceDIte] at hev
  split at hev
  · rename_i j₀ hi₀; rw [hi] at hi₀; cases hi₀
  · rw [PHPTree.eval] at hev
    cases hτi : τ.toFun i with
    | none => rw [hτi] at hev; cases hev
    | some j' =>
      rw [hτi] at hev
      have hj' : σ.holeOwner j' = none := by
        refine (σ.holeOwner_eq_none_iff j').mpr fun i₀ hi₀ => ?_
        have heqi := τ.inj i₀ i j' (hle i₀ j' hi₀) hτi
        subst heqi; rw [hi] at hi₀; cases hi₀
      simp only [hj', ↓reduceDIte] at hev
      let σ1 := σ.extend i j' hi hj'
      have hle1 : σ1.le τ := extend_le_of_toFun hle hi hj' hτi
      have hsz1 : σ1.size = σ.size + 1 := σ.size_extend i j' hi hj'
      split at hev
      · obtain ⟨σ', h1, h2, h3⟩ := queryPairs_eval_exists cont rest σ1 τ b hle1 hev
        have hsz' := PMatch.size_le_of_le h1
        exact ⟨σ', PMatch.le_trans (σ.le_extend i j' hi hj') h1, h2, by omega, h3⟩
      · rename_i hj1
        rw [PHPTree.eval] at hev
        cases hτj : τ.holeOwner j with
        | none => rw [hτj] at hev; cases hev
        | some i' =>
          rw [hτj] at hev
          have hτi' : τ.toFun i' = some j := (τ.holeOwner_eq_some_iff i' j).mp hτj
          have hi' : σ1.toFun i' = none := by
            cases hf : σ1.toFun i' with
            | none => rfl
            | some j₀ =>
              have h1 := hle1 i' j₀ hf
              rw [hτi'] at h1
              have heq := Option.some.inj h1; subst heq
              have ho := (σ1.holeOwner_eq_some_iff i' j).mpr hf
              rw [hj1] at ho; cases ho
          have hi'0 : (σ.extend i j' hi hj').toFun i' = none := hi'
          simp only [hi'0, ↓reduceDIte] at hev
          have hle2 := extend_le_of_toFun hle1 hi' hj1 hτi'
          obtain ⟨σ', h1, h2, h3⟩ :=
            queryPairs_eval_exists cont rest (σ1.extend i' j hi' hj1) τ b hle2 hev
          have hsz' := PMatch.size_le_of_le (PMatch.le_trans (σ1.le_extend i' j hi' hj1) h1)
          exact ⟨σ', PMatch.le_trans (σ.le_extend i j' hi hj')
            (PMatch.le_trans (σ1.le_extend i' j hi' hj1) h1), h2, by omega, h3⟩

/-- Fuel-bounded recursive builder for the canonical PHP decision tree of a disjunction `F`
of partial matchings starting from matching `σ`. -/
def canonPHPTreeAux {n : Nat} : Nat → List (PMatch n) → PMatch n → PHPTree n
  | 0, F, σ =>
      match F.find? (fun C => σ.compat C) with
      | none => .leaf false
      | some C => if C.leBool σ then .leaf true else .leaf false
  | fuel + 1, F, σ =>
      match F.find? (fun C => σ.compat C) with
      | none => .leaf false
      | some C =>
          if C.leBool σ then .leaf true
          else queryPairs (fun σ' => canonPHPTreeAux fuel F σ') (diffPairs C σ) σ

/-- Canonical PHP decision tree for a disjunction `F` of partial matchings under restriction `ρ`. -/
def canonPHPTree {n : Nat} (F : List (PMatch n)) (ρ : PMatch n) : PHPTree n :=
  canonPHPTreeAux (n - ρ.size) F ρ

private theorem canonPHPTreeAux_height_zero_of_full {n : Nat} (fuel : Nat) (F : List (PMatch n))
    (σ : PMatch n) (hfull : σ.size = n) :
    (canonPHPTreeAux fuel F σ).height = 0 := by
  cases fuel with
  | zero =>
    dsimp only [canonPHPTreeAux]
    cases F.find? (fun C => σ.compat C) with
    | none => rfl
    | some C => dsimp only; cases C.leBool σ <;> rfl
  | succ fuel =>
    dsimp only [canonPHPTreeAux]
    cases hf : F.find? (fun C => σ.compat C) with
    | none => rfl
    | some C =>
      dsimp only
      have hc : σ.compat C = true := List.find?_some (p := fun C' => σ.compat C') hf
      have hle : C.le σ := PMatch.le_of_compat_of_size_eq hfull hc
      simp only [(C.leBool_eq_true_iff σ).mpr hle, ↓reduceIte]; rfl

private theorem canonPHPTreeAux_eval_sound {n : Nat} (F : List (PMatch n)) :
    ∀ (fuel : Nat) (σ τ : PMatch n) (b : Bool),
      n - σ.size ≤ fuel → σ.le τ → (canonPHPTreeAux fuel F σ).eval τ = some b →
      (b = true → ∃ C ∈ F, C.le τ) ∧
      (b = false → ∀ C ∈ F, τ.compat C = false)
  | 0, σ, τ, b, hfuel, hle, hev => by
    have hfull : σ.size = n := by have := σ.size_le; omega
    dsimp only [canonPHPTreeAux] at hev
    cases hf : F.find? (fun C => σ.compat C) with
    | none =>
      rw [hf] at hev; rw [PHPTree.eval] at hev
      have hb := Option.some.inj hev; subst hb
      refine ⟨(fun h => by cases h), fun _ C hC => ?_⟩
      cases htc : τ.compat C with
      | false => rfl
      | true =>
        have hsc := PMatch.compat_of_le hle htc
        have hno := List.find?_eq_none.mp hf C hC
        exact absurd hsc hno
    | some C =>
      have hc : σ.compat C = true := List.find?_some (p := fun C' => σ.compat C') hf
      have hCmem : C ∈ F := List.mem_of_find?_eq_some hf
      have hCle : C.le σ := PMatch.le_of_compat_of_size_eq hfull hc
      rw [hf] at hev; dsimp only at hev
      rw [(C.leBool_eq_true_iff σ).mpr hCle] at hev
      simp only [↓reduceIte] at hev; rw [PHPTree.eval] at hev
      have hb := Option.some.inj hev; subst hb
      exact ⟨fun _ => ⟨C, hCmem, PMatch.le_trans hCle hle⟩, (fun h => by cases h)⟩
  | fuel + 1, σ, τ, b, hfuel, hle, hev => by
    dsimp only [canonPHPTreeAux] at hev
    cases hf : F.find? (fun C => σ.compat C) with
    | none =>
      rw [hf] at hev; rw [PHPTree.eval] at hev
      have hb := Option.some.inj hev; subst hb
      refine ⟨(fun h => by cases h), fun _ C hC => ?_⟩
      cases htc : τ.compat C with
      | false => rfl
      | true =>
        have hsc := PMatch.compat_of_le hle htc
        have hno := List.find?_eq_none.mp hf C hC
        exact absurd hsc hno
    | some C =>
      have hc : σ.compat C = true := List.find?_some (p := fun C' => σ.compat C') hf
      have hCmem : C ∈ F := List.mem_of_find?_eq_some hf
      rw [hf] at hev
      cases hlb : C.leBool σ with
      | true =>
        simp only [hlb, ↓reduceIte] at hev; rw [PHPTree.eval] at hev
        have hb := Option.some.inj hev; subst hb
        exact ⟨fun _ => ⟨C, hCmem, PMatch.le_trans ((C.leBool_eq_true_iff σ).mp hlb) hle⟩,
          fun h => by cases h⟩
      | false =>
        simp only [hlb, Bool.false_eq_true, ↓reduceIte] at hev
        cases hd : diffPairs C σ with
        | nil =>
          have hCle := (diffPairs_eq_nil_iff C σ).mp hd
          rw [(C.leBool_eq_true_iff σ).mpr hCle] at hlb; cases hlb
        | cons p rest =>
          rw [hd] at hev
          have hpm : p ∈ diffPairs C σ := by rw [hd]; exact List.mem_cons_self
          obtain ⟨hp1, hp2⟩ := diffPairs_endpoints_free hc hpm
          obtain ⟨σ', _, hle', hsz', hev'⟩ :=
            queryPairs_eval_size_inc (fun σ' => canonPHPTreeAux fuel F σ') rest hle hp1 hp2 hev
          exact canonPHPTreeAux_eval_sound F fuel σ' τ b (by omega) hle' hev'

/-- Soundness of `true` evaluations of `canonPHPTree F ρ`: whenever `ρ ≤ τ` and
`(canonPHPTree F ρ).eval τ = some true`, some term `C ∈ F` satisfies `C ≤ τ`. -/
theorem canonPHPTree_eval_true {n : Nat} (F : List (PMatch n)) {ρ τ : PMatch n}
    (hle : ρ.le τ) (hev : (canonPHPTree F ρ).eval τ = some true) :
    ∃ C ∈ F, C.le τ :=
  (canonPHPTreeAux_eval_sound F (n - ρ.size) ρ τ true (Nat.le_refl _) hle hev).1 rfl

/-- Soundness of `false` evaluations of `canonPHPTree F ρ`: whenever `ρ ≤ τ` and
`(canonPHPTree F ρ).eval τ = some false`, every term `C ∈ F` is incompatible with `τ`. -/
theorem canonPHPTree_eval_false {n : Nat} (F : List (PMatch n)) {ρ τ : PMatch n}
    (hle : ρ.le τ) (hev : (canonPHPTree F ρ).eval τ = some false) :
    ∀ C ∈ F, τ.compat C = false :=
  (canonPHPTreeAux_eval_sound F (n - ρ.size) ρ τ false (Nat.le_refl _) hle hev).2 rfl

/-- Micro-step choices for one pair `(i, j)` during `queryPairs`: the hole chosen for `i` (if
`i` was free) and the pigeon chosen for `j` (if `j` was still free). -/
abbrev MicroChoice (n : Nat) := Option (Fin n) × Option (Fin (n + 1))

/-- Deterministically replay a list of `(pair, microChoice)` steps on a matching `σ`, returning
the updated matching and the list of newly added edges (in execution order). -/
def replayMicroSteps {n : Nat} :
    List ((Fin (n + 1) × Fin n) × MicroChoice n) → PMatch n →
      Option (PMatch n × List (Fin (n + 1) × Fin n))
  | [], σ => some (σ, [])
  | ((i, j), (oj', oi')) :: rest, σ =>
      let step1 : Option (PMatch n × List (Fin (n + 1) × Fin n)) :=
        if hi : σ.toFun i = none then
          match oj' with
          | some j' =>
              if hj' : σ.holeOwner j' = none then
                some (σ.extend i j' hi hj', [(i, j')])
              else none
          | none => none
        else
          match oj' with
          | none => some (σ, [])
          | some _ => none
      match step1 with
      | none => none
      | some (σ1, e1) =>
          let step2 : Option (PMatch n × List (Fin (n + 1) × Fin n)) :=
            if hj : σ1.holeOwner j = none then
              match oi' with
              | some i' =>
                  if hi' : σ1.toFun i' = none then
                    some (σ1.extend i' j hi' hj, [(i', j)])
                  else none
              | none => none
            else
              match oi' with
              | none => some (σ1, [])
              | some _ => none
          match step2 with
          | none => none
          | some (σ2, e2) =>
              match replayMicroSteps rest σ2 with
              | none => none
              | some (σ', eRest) => some (σ', e1 ++ e2 ++ eRest)

/-- Extract a canonical deep path through `queryPairs cont ps σ` whenever its height exceeds
`2 * ps.length` and `cont` has height `0` on full matchings. -/
private theorem queryPairs_height_extract {n : Nat} (cont : PMatch n → PHPTree n)
    (hzero : ∀ σ' : PMatch n, σ'.size = n → (cont σ').height = 0) :
    ∀ (ps : List (Fin (n + 1) × Fin n)) (σ : PMatch n) (h : Nat),
      2 * ps.length < h → h ≤ (queryPairs cont ps σ).height →
      ∃ (ms : List (MicroChoice n)) (σ' : PMatch n) (edges : List (Fin (n + 1) × Fin n)),
        ms.length = ps.length ∧
        replayMicroSteps (ps.zip ms) σ = some (σ', edges) ∧
        σ.le σ' ∧
        h - 2 * ps.length ≤ (cont σ').height ∧
        (∀ p ∈ ps, (σ'.toFun p.1).isSome = true ∧ (σ'.holeOwner p.2).isSome = true) ∧
        (∀ e ∈ edges, σ.toFun e.1 = none ∧ σ.holeOwner e.2 = none ∧ σ'.toFun e.1 = some e.2) ∧
        (∀ x : Fin (n + 1), σ.toFun x = none → x ∉ edges.map Prod.fst → σ'.toFun x = none)
  | [], σ, h, _, hh => by
    dsimp only [queryPairs] at hh
    exact ⟨[], σ, [], rfl, rfl, σ.le_refl, by simpa using hh,
      (fun _ hm => by cases hm), (fun _ hm => by cases hm), fun _ hx _ => hx⟩
  | (i, j) :: rest, σ, h, hgt, hh => by
    dsimp only [queryPairs] at hh
    by_cases hfull : σ.size = n
    · simp only [hfull, ↓reduceDIte] at hh
      rw [hzero σ hfull] at hh
      simp only [List.length_cons] at hgt; omega
    · simp only [hfull, ↓reduceDIte] at hh
      split at hh
      · rename_i j₀ hi
        have hi_ne : σ.toFun i ≠ none := by rw [hi]; exact Option.some_ne_none j₀
        split at hh
        · rename_i i₀ hj
          have hj_ne : σ.holeOwner j ≠ none := by rw [hj]; exact Option.some_ne_none i₀
          simp only [List.length_cons] at hgt
          obtain ⟨ms, σ', edges, hlen, hrep, hle, hch, hall, hedge, hunch⟩ :=
            queryPairs_height_extract cont hzero rest σ h (by omega) hh
          refine ⟨(none, none) :: ms, σ', edges, by simp [hlen], ?_, hle,
            by simp only [List.length_cons]; omega, ?_, hedge, hunch⟩
          · dsimp only [List.zip_cons_cons, replayMicroSteps]
            simp only [hi_ne, hj_ne, ↓reduceDIte, hrep, List.nil_append]
          · intro p hp
            rcases List.mem_cons.mp hp with rfl | hrest
            · exact ⟨by rw [hle i j₀ hi]; rfl, by rw [σ.holeOwner_of_le hle hj]; rfl⟩
            · exact hall p hrest
        · rename_i hj
          rw [PHPTree.height] at hh
          simp only [List.length_cons] at hgt
          obtain ⟨i', _, hi'h⟩ := foldl_max_exists_ge
            (fun x => (if hi' : σ.toFun x = none then
              queryPairs cont rest (σ.extend x j hi' hj) else .leaf false).height)
            (List.finRange (n + 1)) 0 (h - 1) (by omega) (by omega)
          have hi' : σ.toFun i' = none := by
            by_contra hne
            simp only [hne, ↓reduceDIte, PHPTree.height] at hi'h; omega
          simp only [hi', ↓reduceDIte] at hi'h
          let σ1 := σ.extend i' j hi' hj
          obtain ⟨ms, σ', edges, hlen, hrep, hle1, hch, hall, hedge, hunch⟩ :=
            queryPairs_height_extract cont hzero rest σ1 (h - 1) (by omega) hi'h
          have hle : σ.le σ' := PMatch.le_trans (σ.le_extend i' j hi' hj) hle1
          refine ⟨(none, some i') :: ms, σ', (i', j) :: edges, by simp [hlen], ?_, hle,
            by simp only [List.length_cons]; omega, ?_, ?_, ?_⟩
          · dsimp only [List.zip_cons_cons, replayMicroSteps]
            dsimp only [σ1] at hrep
            simp only [hi_ne, hj, hi', ↓reduceDIte, hrep, List.nil_append, List.cons_append]
          · intro p hp
            rcases List.mem_cons.mp hp with rfl | hrest
            · have hj1 : σ1.holeOwner j = some i' :=
                (σ1.holeOwner_eq_some_iff i' j).mpr (σ.extend_toFun_self i' j hi' hj)
              exact ⟨by rw [hle i j₀ hi]; rfl, by rw [σ1.holeOwner_of_le hle1 hj1]; rfl⟩
            · exact hall p hrest
          · intro e he
            rcases List.mem_cons.mp he with rfl | herest
            · exact ⟨hi', hj, hle1 i' j (σ.extend_toFun_self i' j hi' hj)⟩
            · obtain ⟨h1, h2, h3⟩ := hedge e herest
              refine ⟨?_, ?_, h3⟩
              · by_cases hx : e.1 = i'
                · subst hx; rw [σ.extend_toFun_self] at h1; cases h1
                · rwa [σ.extend_toFun_ne j hi' hj hx] at h1
              · refine (σ.holeOwner_eq_none_iff e.2).mpr fun x hx => ?_
                have h1x := (σ.le_extend i' j hi' hj) x e.2 hx
                exact absurd h1x ((σ1.holeOwner_eq_none_iff e.2).mp h2 x)
          · intro x hx hnot
            simp only [List.map_cons, List.mem_cons, not_or] at hnot
            have hx1 : σ1.toFun x = none := by rw [σ.extend_toFun_ne j hi' hj hnot.1]; exact hx
            exact hunch x hx1 hnot.2
      · rename_i hi
        rw [PHPTree.height] at hh
        simp only [List.length_cons] at hgt
        have hh1 := Nat.sub_le_sub_right hh 1
        rw [Nat.add_comm 1, Nat.add_sub_cancel] at hh1
        obtain ⟨j', _, hj'h⟩ := foldl_max_exists_ge _ (List.finRange n) 0 (h - 1) hh1 (by omega)
        have hj' : σ.holeOwner j' = none := by
          by_contra hne
          simp only [hne, ↓reduceDIte, PHPTree.height] at hj'h; omega
        simp only [hj', ↓reduceDIte] at hj'h
        let σ1 := σ.extend i j' hi hj'
        split at hj'h
        · rename_i i₀ hj1
          have hj1_ne : σ1.holeOwner j ≠ none := by rw [hj1]; exact Option.some_ne_none i₀
          obtain ⟨ms, σ', edges, hlen, hrep, hle1, hch, hall, hedge, hunch⟩ :=
            queryPairs_height_extract cont hzero rest σ1 (h - 1) (by omega) hj'h
          have hle : σ.le σ' := PMatch.le_trans (σ.le_extend i j' hi hj') hle1
          refine ⟨(some j', none) :: ms, σ', (i, j') :: edges, by simp [hlen], ?_, hle,
            by simp only [List.length_cons]; omega, ?_, ?_, ?_⟩
          · dsimp only [List.zip_cons_cons, replayMicroSteps]
            simp only [hi, hj', ↓reduceDIte]
            dsimp only [σ1] at hj1_ne hrep
            simp only [hj1_ne, ↓reduceDIte, hrep, List.cons_append, List.nil_append]
          · intro p hp
            rcases List.mem_cons.mp hp with rfl | hrest
            · exact ⟨by rw [hle1 i j' (σ.extend_toFun_self i j' hi hj')]; rfl,
                by rw [σ1.holeOwner_of_le hle1 hj1]; rfl⟩
            · exact hall p hrest
          · intro e he
            rcases List.mem_cons.mp he with rfl | herest
            · exact ⟨hi, hj', hle1 i j' (σ.extend_toFun_self i j' hi hj')⟩
            · obtain ⟨h1, h2, h3⟩ := hedge e herest
              refine ⟨?_, ?_, h3⟩
              · by_cases hx : e.1 = i
                · subst hx; rw [σ.extend_toFun_self] at h1; cases h1
                · rwa [σ.extend_toFun_ne j' hi hj' hx] at h1
              · refine (σ.holeOwner_eq_none_iff e.2).mpr fun x hx => ?_
                exact absurd ((σ.le_extend i j' hi hj') x e.2 hx) ((σ1.holeOwner_eq_none_iff e.2).mp h2 x)
          · intro x hx hnot
            simp only [List.map_cons, List.mem_cons, not_or] at hnot
            have hx1 : σ1.toFun x = none := by rw [σ.extend_toFun_ne j' hi hj' hnot.1]; exact hx
            exact hunch x hx1 hnot.2
        · rename_i hj1
          rw [PHPTree.height] at hj'h
          obtain ⟨i', _, hi'h⟩ := foldl_max_exists_ge
            (fun x => (if hi' : (σ.extend i j' hi hj').toFun x = none then
              queryPairs cont rest ((σ.extend i j' hi hj').extend x j hi' hj1) else .leaf false).height)
            (List.finRange (n + 1)) 0 (h - 2) (by omega) (by omega)
          have hi' : σ1.toFun i' = none := by
            by_contra hne
            have hne0 : (σ.extend i j' hi hj').toFun i' ≠ none := hne
            simp only [hne0, ↓reduceDIte, PHPTree.height] at hi'h; omega
          have hi'0 : (σ.extend i j' hi hj').toFun i' = none := hi'
          simp only [hi'0, ↓reduceDIte] at hi'h
          let σ2 := σ1.extend i' j hi' hj1
          obtain ⟨ms, σ', edges, hlen, hrep, hle2, hch, hall, hedge, hunch⟩ :=
            queryPairs_height_extract cont hzero rest σ2 (h - 2) (by omega) hi'h
          have hle1 : σ1.le σ' := PMatch.le_trans (σ1.le_extend i' j hi' hj1) hle2
          have hle : σ.le σ' := PMatch.le_trans (σ.le_extend i j' hi hj') hle1
          have hi'ne : i' ≠ i := fun heq => by
            subst heq; rw [σ.extend_toFun_self] at hi'; cases hi'
          have hi'σ : σ.toFun i' = none := by rwa [σ.extend_toFun_ne j' hi hj' hi'ne] at hi'
          have hjσ : σ.holeOwner j = none :=
            (σ.holeOwner_eq_none_iff j).mpr fun x hx =>
              absurd ((σ.le_extend i j' hi hj') x j hx) ((σ1.holeOwner_eq_none_iff j).mp hj1 x)
          refine ⟨(some j', some i') :: ms, σ', (i, j') :: (i', j) :: edges, by simp [hlen], ?_, hle,
            by simp only [List.length_cons]; omega, ?_, ?_, ?_⟩
          · dsimp only [List.zip_cons_cons, replayMicroSteps]
            simp only [hi, hj', ↓reduceDIte]
            dsimp only [σ1, σ2] at hrep
            simp only [hj1, hi'0, ↓reduceDIte, hrep, List.cons_append, List.nil_append]
          · intro p hp
            rcases List.mem_cons.mp hp with rfl | hrest
            · have hj2 : σ2.holeOwner j = some i' :=
                (σ2.holeOwner_eq_some_iff i' j).mpr (σ1.extend_toFun_self i' j hi' hj1)
              exact ⟨by rw [hle1 i j' (σ.extend_toFun_self i j' hi hj')]; rfl,
                by rw [σ2.holeOwner_of_le hle2 hj2]; rfl⟩
            · exact hall p hrest
          · intro e he
            rcases List.mem_cons.mp he with rfl | h2
            · exact ⟨hi, hj', hle1 i j' (σ.extend_toFun_self i j' hi hj')⟩
            · rcases List.mem_cons.mp h2 with rfl | herest
              · exact ⟨hi'σ, hjσ, hle2 i' j (σ1.extend_toFun_self i' j hi' hj1)⟩
              · obtain ⟨h1, h2', h3⟩ := hedge e herest
                refine ⟨?_, ?_, h3⟩
                · have hne2 : e.1 ≠ i' := fun hx => by
                    subst hx; rw [σ1.extend_toFun_self] at h1; cases h1
                  rw [σ1.extend_toFun_ne j hi' hj1 hne2] at h1
                  have hne1 : e.1 ≠ i := fun hx => by
                    subst hx; rw [σ.extend_toFun_self] at h1; cases h1
                  rwa [σ.extend_toFun_ne j' hi hj' hne1] at h1
                · refine (σ.holeOwner_eq_none_iff e.2).mpr fun x hx => ?_
                  have hx2 := (σ1.le_extend i' j hi' hj1) x e.2 ((σ.le_extend i j' hi hj') x e.2 hx)
                  exact absurd hx2 ((σ2.holeOwner_eq_none_iff e.2).mp h2' x)
          · intro x hx hnot
            simp only [List.map_cons, List.mem_cons, not_or] at hnot
            have hx1 : σ1.toFun x = none := by rw [σ.extend_toFun_ne j' hi hj' hnot.1]; exact hx
            have hx2 : σ2.toFun x = none := by rw [σ1.extend_toFun_ne j hi' hj1 hnot.2.1]; exact hx1
            exact hunch x hx2 hnot.2.2

/-! ## Section 5: Razborov Injective Encoding & the PHP-Switching Lemma -/

/-- Index of the first occurrence of `x` in `l` (`0` if absent). -/
def findIdxOf {α : Type} [DecidableEq α] (x : α) : List α → Nat
  | [] => 0
  | y :: ys => if y = x then 0 else findIdxOf x ys + 1

/-- If `x ∈ l`, then `findIdxOf x l < l.length`. -/
theorem findIdxOf_lt {α : Type} [DecidableEq α] {x : α} :
    ∀ {l : List α}, x ∈ l → findIdxOf x l < l.length
  | [], h => by cases h
  | y :: ys, h => by
    dsimp only [findIdxOf, List.length_cons]
    by_cases hxy : y = x
    · simp only [hxy, ↓reduceIte]; exact Nat.zero_lt_succ _
    · simp only [hxy, ↓reduceIte]
      rcases List.mem_cons.mp h with rfl | hrest
      · exact absurd rfl hxy
      · exact Nat.succ_lt_succ (findIdxOf_lt hrest)

/-- If `x ∈ l`, then `l[findIdxOf x l]? = some x`. -/
theorem getElem?_findIdxOf {α : Type} [DecidableEq α] {x : α} :
    ∀ {l : List α}, x ∈ l → l[findIdxOf x l]? = some x
  | [], h => by cases h
  | y :: ys, h => by
    dsimp only [findIdxOf]
    by_cases hxy : y = x
    · subst hxy; simp
    · simp only [hxy, ↓reduceIte, List.getElem?_cons_succ]
      rcases List.mem_cons.mp h with rfl | hrest
      · exact absurd rfl hxy
      · exact getElem?_findIdxOf hrest

/-- If `x ∈ l`, then `l[findIdxOf x l] = x`. -/
theorem getElem_findIdxOf {α : Type} [DecidableEq α] {x : α} {l : List α} (hx : x ∈ l) :
    l[findIdxOf x l]'(findIdxOf_lt hx) = x :=
  Option.some.inj (by rw [← List.getElem?_eq_getElem (findIdxOf_lt hx), getElem?_findIdxOf hx])

/-- Single-step auxiliary code for Razborov's injective PHP-Switching Lemma encoding. -/
structure StepCode (t ℓ : Nat) where
  termIdx : Fin t
  endOfBlock : Bool
  holeRank : Fin ℓ
  pigeonRank : Fin (ℓ + 1)
  deriving DecidableEq

/-- Complete enumeration of all `StepCode t ℓ` values. -/
def allStepCodes (t ℓ : Nat) : List (StepCode t ℓ) :=
  (List.finRange t).flatMap fun ti =>
    [false, true].flatMap fun eb =>
      (List.finRange ℓ).flatMap fun hr =>
        (List.finRange (ℓ + 1)).map fun pr =>
          ⟨ti, eb, hr, pr⟩

/-- Exact cardinality of `allStepCodes t ℓ`: `2 * t * ℓ * (ℓ + 1)`. -/
theorem allStepCodes_length (t ℓ : Nat) :
    (allStepCodes t ℓ).length = 2 * t * ℓ * (ℓ + 1) := by
  dsimp only [allStepCodes]
  rw [length_flatMap_const _ _ (2 * ℓ * (ℓ + 1)) (fun _ _ => by
    rw [length_flatMap_const _ _ (ℓ * (ℓ + 1)) (fun _ _ => by
      rw [length_flatMap_const _ _ (ℓ + 1) (fun _ _ => by simp)]
      rw [List.length_finRange])]
    simp only [List.length_cons, List.length_nil]
    rw [Nat.mul_assoc])]
  rw [List.length_finRange]
  calc t * (2 * ℓ * (ℓ + 1)) = t * (2 * (ℓ * (ℓ + 1))) := by rw [Nat.mul_assoc]
    _ = 2 * (t * (ℓ * (ℓ + 1))) := Nat.mul_left_comm _ _ _
    _ = 2 * t * ℓ * (ℓ + 1) := by rw [← Nat.mul_assoc, ← Nat.mul_assoc]

/-- Every `StepCode t ℓ` belongs to `allStepCodes t ℓ`. -/
theorem mem_allStepCodes {t ℓ : Nat} (sc : StepCode t ℓ) :
    sc ∈ allStepCodes t ℓ := by
  rcases sc with ⟨ti, eb, hr, pr⟩
  dsimp only [allStepCodes]
  refine List.mem_flatMap.mpr ⟨ti, List.mem_finRange ti, ?_⟩
  refine List.mem_flatMap.mpr ⟨eb, by cases eb <;> simp, ?_⟩
  refine List.mem_flatMap.mpr ⟨hr, List.mem_finRange hr, ?_⟩
  exact List.mem_map.mpr ⟨pr, List.mem_finRange pr, rfl⟩

/-- Complete enumeration of all `List (StepCode t ℓ)` of exact length `s`. -/
def allCodeLists (t ℓ : Nat) : Nat → List (List (StepCode t ℓ))
  | 0 => [[]]
  | s + 1 => (allStepCodes t ℓ).flatMap fun sc => (allCodeLists t ℓ s).map (sc :: ·)

/-- Exact cardinality of `allCodeLists t ℓ s`: `(2 * t * ℓ * (ℓ + 1)) ^ s`. -/
theorem allCodeLists_length (t ℓ : Nat) :
    ∀ s : Nat, (allCodeLists t ℓ s).length = (2 * t * ℓ * (ℓ + 1)) ^ s
  | 0 => rfl
  | s + 1 => by
    dsimp only [allCodeLists]
    rw [length_flatMap_const _ _ ((2 * t * ℓ * (ℓ + 1)) ^ s)
      (fun _ _ => by rw [List.length_map, allCodeLists_length t ℓ s])]
    rw [allStepCodes_length, Nat.pow_succ, Nat.mul_comm]

/-- Every code list of length `s` belongs to `allCodeLists t ℓ s`. -/
theorem mem_allCodeLists {t ℓ : Nat} :
    ∀ {s : Nat} (cs : List (StepCode t ℓ)), cs.length = s → cs ∈ allCodeLists t ℓ s
  | 0, [], _ => List.mem_singleton.mpr rfl
  | 0, _ :: _, h => by simp at h
  | s + 1, [], h => by simp at h
  | s + 1, sc :: rest, h => by
    simp only [List.length_cons] at h
    dsimp only [allCodeLists]
    refine List.mem_flatMap.mpr ⟨sc, mem_allStepCodes sc, ?_⟩
    exact List.mem_map.mpr ⟨rest, mem_allCodeLists rest (by omega), rfl⟩

/-- Split a list into consecutive blocks terminating at elements with `isEnd = true`. -/
def splitBlocks {α : Type} (isEnd : α → Bool) : List α → List (List α)
  | [] => []
  | x :: xs =>
      if isEnd x then [x] :: splitBlocks isEnd xs
      else
        match splitBlocks isEnd xs with
        | [] => [[x]]
        | b :: bs => (x :: b) :: bs

private theorem splitBlocks_last_block {α : Type} (isEnd : α → Bool) :
    ∀ b : List α, b ≠ [] → (∀ x ∈ b, isEnd x = false) →
      splitBlocks isEnd b = [b]
  | [], h, _ => absurd rfl h
  | [x], _, hall => by
    dsimp only [splitBlocks]
    rw [hall x List.mem_cons_self]; rfl
  | x :: y :: rest, _, hall => by
    have ih := splitBlocks_last_block isEnd (y :: rest) (List.cons_ne_nil _ _)
      (fun z hz => hall z (List.mem_cons_of_mem _ hz))
    rw [splitBlocks, hall x List.mem_cons_self]
    simp only [Bool.false_eq_true, ↓reduceIte, ih]

private theorem splitBlocks_append_block {α : Type} (isEnd : α → Bool) :
    ∀ (b rest : List α), b ≠ [] →
      (∀ k : Nat, (hk : k + 1 < b.length) → isEnd (b[k]'(by omega)) = false) →
      (∀ hpos : 0 < b.length, isEnd (b[b.length - 1]'(by omega)) = true) →
      splitBlocks isEnd (b ++ rest) = b :: splitBlocks isEnd rest
  | [], _, h, _, _ => absurd rfl h
  | [x], rest, _, _, hlast => by
    have hx : isEnd x = true := hlast (Nat.zero_lt_one)
    simp only [List.singleton_append, splitBlocks, hx, ↓reduceIte]
  | x :: y :: bs, rest, _, hinit, hlast => by
    have hx : isEnd x = false := hinit 0 (by simp)
    have ih := splitBlocks_append_block isEnd (y :: bs) rest (List.cons_ne_nil _ _)
      (fun k hk => by
        have h := hinit (k + 1) (by simp only [List.length_cons] at hk ⊢; omega)
        simpa using h)
      (fun _ => by
        have h := hlast (by simp)
        simpa only [List.length_cons, Nat.add_sub_cancel, List.getElem_cons_succ] using h)
    rw [List.cons_append, splitBlocks, hx]
    simp only [Bool.false_eq_true, ↓reduceIte, ih]

/-- Replay one non-final block `D` paired with its auxiliary codes `B` on `(τ, er)`. -/
def decodeReplayBlock {n t ℓ : Nat} :
    List ((Fin (n + 1) × Fin n) × StepCode t ℓ) →
      PMatch n → List (Fin (n + 1)) → Option (PMatch n × List (Fin (n + 1)))
  | [], τ, er => some (τ, er)
  | ((i, j), sc) :: rest, τ, er =>
      let step1 : Option (PMatch n × List (Fin (n + 1))) :=
        if hi : τ.toFun i = none then
          if hlt : sc.holeRank.val < τ.freeHoles.length then
            let j' := τ.freeHoles[sc.holeRank.val]'hlt
            some (τ.extend i j' hi ((τ.mem_freeHoles_iff j').mp (List.getElem_mem hlt)), i :: er)
          else none
        else some (τ, er)
      match step1 with
      | none => none
      | some (τ1, er1) =>
          let step2 : Option (PMatch n × List (Fin (n + 1))) :=
            if hj : τ1.holeOwner j = none then
              if hlt : sc.pigeonRank.val < τ1.freePigeons.length then
                let i' := τ1.freePigeons[sc.pigeonRank.val]'hlt
                some (τ1.extend i' j ((τ1.mem_freePigeons_iff i').mp (List.getElem_mem hlt)) hj,
                  i' :: er1)
              else none
            else some (τ1, er1)
          match step2 with
          | none => none
          | some (τ2, er2) => decodeReplayBlock rest τ2 er2

/-- Decode a split sequence of auxiliary code blocks starting from `(τ, er)` back to `ρ`. -/
def decodeBlocks {n t ℓ : Nat} (F : List (PMatch n)) :
    List (List (StepCode t ℓ)) → PMatch n → List (Fin (n + 1)) → Option (PMatch n)
  | [], _, _ => none
  | [lastB], τ, er =>
      match F.find? (fun C => τ.compat C) with
      | none => none
      | some C =>
          match lastB.mapM (fun sc => C.pairs[sc.termIdx.val]?) with
          | none => none
          | some D => some ((τ.erasePigeons (D.map Prod.fst)).erasePigeons er)
  | B :: B2 :: rest, τ, er =>
      match F.find? (fun C => τ.compat C) with
      | none => none
      | some C =>
          match B.mapM (fun sc => C.pairs[sc.termIdx.val]?) with
          | none => none
          | some D =>
              let τ0 := τ.erasePigeons (D.map Prod.fst)
              match decodeReplayBlock (D.zip B) τ0 er with
              | none => none
              | some (τ', er') => decodeBlocks F (B2 :: rest) τ' er'

/-- Full Razborov decoder mapping `(ρstar, code)` back to `some ρ`. -/
def decodeBad {n t ℓ : Nat} (F : List (PMatch n)) (ρstar : PMatch n)
    (code : List (StepCode t ℓ)) : Option (PMatch n) :=
  decodeBlocks F (splitBlocks (fun sc => sc.endOfBlock) code) ρstar []

private theorem erasePigeons_congr {n : Nat} (ρ : PMatch n) {er₁ er₂ : List (Fin (n + 1))}
    (heq : ∀ x, x ∈ er₁ ↔ x ∈ er₂) :
    ρ.erasePigeons er₁ = ρ.erasePigeons er₂ := by
  apply PMatch.ext; intro x
  simp only [PMatch.erasePigeons_toFun, heq x]

private theorem decodeReplayBlock_congr_er {n t ℓ : Nat} :
    ∀ (ps : List ((Fin (n + 1) × Fin n) × StepCode t ℓ)) (τ : PMatch n)
      (er₁ er₂ : List (Fin (n + 1))),
      (∀ x, x ∈ er₁ ↔ x ∈ er₂) →
      match decodeReplayBlock ps τ er₁, decodeReplayBlock ps τ er₂ with
      | none, none => True
      | some (τ₁, out₁), some (τ₂, out₂) => τ₁ = τ₂ ∧ ∀ x, x ∈ out₁ ↔ x ∈ out₂
      | _, _ => False
  | [], τ, er₁, er₂, heq => ⟨rfl, heq⟩
  | ((i, j), sc) :: rest, τ, er₁, er₂, heq => by
    dsimp only [decodeReplayBlock]
    by_cases hi : τ.toFun i = none
    · simp only [hi, ↓reduceDIte]
      by_cases hlt : sc.holeRank.val < τ.freeHoles.length
      · simp only [hlt, ↓reduceDIte]
        by_cases hj : (τ.extend i (τ.freeHoles[sc.holeRank.val]'hlt) hi
            ((τ.mem_freeHoles_iff _).mp (List.getElem_mem hlt))).holeOwner j = none
        · simp only [hj, ↓reduceDIte]
          by_cases hlt2 : sc.pigeonRank.val < (τ.extend i (τ.freeHoles[sc.holeRank.val]'hlt) hi
              ((τ.mem_freeHoles_iff _).mp (List.getElem_mem hlt))).freePigeons.length
          · simp only [hlt2, ↓reduceDIte]
            exact decodeReplayBlock_congr_er rest _
              (_ :: i :: er₁) (_ :: i :: er₂) fun x => by
              simp only [List.mem_cons, heq x]
          · simp only [hlt2, ↓reduceDIte]
        · simp only [hj, ↓reduceDIte]
          exact decodeReplayBlock_congr_er rest _ (i :: er₁) (i :: er₂) fun x => by
            simp only [List.mem_cons, heq x]
      · simp only [hlt, ↓reduceDIte]
    · simp only [hi, ↓reduceDIte]
      by_cases hj : τ.holeOwner j = none
      · simp only [hj, ↓reduceDIte]
        by_cases hlt2 : sc.pigeonRank.val < τ.freePigeons.length
        · simp only [hlt2, ↓reduceDIte]
          exact decodeReplayBlock_congr_er rest _ (τ.freePigeons[sc.pigeonRank.val]'hlt2 :: er₁)
            (τ.freePigeons[sc.pigeonRank.val]'hlt2 :: er₂) fun x => by
            simp only [List.mem_cons, heq x]
        · simp only [hlt2, ↓reduceDIte]
      · simp only [hj, ↓reduceDIte]
        exact decodeReplayBlock_congr_er rest τ er₁ er₂ heq

private theorem decodeBlocks_congr_er {n t ℓ : Nat} (F : List (PMatch n)) :
    ∀ (bs : List (List (StepCode t ℓ))) (τ : PMatch n) (er₁ er₂ : List (Fin (n + 1))),
      (∀ x, x ∈ er₁ ↔ x ∈ er₂) →
      decodeBlocks F bs τ er₁ = decodeBlocks F bs τ er₂
  | [], _, _, _, _ => rfl
  | [lastB], τ, er₁, er₂, heq => by
    dsimp only [decodeBlocks]
    cases F.find? (fun C => τ.compat C) with
    | none => rfl
    | some C =>
      dsimp only
      cases lastB.mapM (fun sc => C.pairs[sc.termIdx.val]?) with
      | none => rfl
      | some D => exact congrArg some (erasePigeons_congr _ heq)
  | B :: B2 :: rest, τ, er₁, er₂, heq => by
    dsimp only [decodeBlocks]
    cases F.find? (fun C => τ.compat C) with
    | none => rfl
    | some C =>
      dsimp only
      cases B.mapM (fun sc => C.pairs[sc.termIdx.val]?) with
      | none => rfl
      | some D =>
        dsimp only
        have hrep := decodeReplayBlock_congr_er (D.zip B) (τ.erasePigeons (D.map Prod.fst)) er₁ er₂ heq
        cases h1 : decodeReplayBlock (D.zip B) (τ.erasePigeons (D.map Prod.fst)) er₁ <;>
        cases h2 : decodeReplayBlock (D.zip B) (τ.erasePigeons (D.map Prod.fst)) er₂
        · rfl
        · rw [h1, h2] at hrep; exact False.elim hrep
        · rw [h1, h2] at hrep; exact False.elim hrep
        · rw [h1, h2] at hrep
          dsimp only at hrep ⊢
          rcases hrep with ⟨h1eq, hout⟩
          rw [h1eq]
          exact decodeBlocks_congr_er F (B2 :: rest) _ _ _ hout

private theorem size_union_of_disjoint {n : Nat} {ρ δ : PMatch n} (hd : δ.disjointFrom ρ) :
    (ρ.union δ (PMatch.compat_of_disjointFrom hd)).size = ρ.size + δ.size := by
  have h1 : ∀ l : List (Fin (n + 1)),
      (l.filter fun x => ((ρ.union δ (PMatch.compat_of_disjointFrom hd)).toFun x).isSome).length =
      (l.filter fun x => (ρ.toFun x).isSome).length +
      (l.filter fun x => (δ.toFun x).isSome).length := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih =>
      rw [List.filter_cons, List.filter_cons, List.filter_cons]
      have hu : (ρ.union δ (PMatch.compat_of_disjointFrom hd)).toFun x =
          match ρ.toFun x with | some j => some j | none => δ.toFun x := rfl
      rw [hu]
      cases hr : ρ.toFun x with
      | none =>
        cases hδ : δ.toFun x <;>
          simp only [Option.isSome_none, Option.isSome_some, Bool.false_eq_true, ↓reduceIte,
            List.length_cons] <;> omega
      | some j =>
        have hδn : δ.toFun x = none := by
          cases hδ : δ.toFun x with
          | none => rfl
          | some j' => have hno := (hd x j' hδ).1; rw [hr] at hno; cases hno
        simp only [hδn, Option.isSome_none, Option.isSome_some, Bool.false_eq_true, ↓reduceIte,
          List.length_cons]
        omega
  dsimp only [PMatch.size, PMatch.pairs]
  rw [filterMap_isSome_length, filterMap_isSome_length, filterMap_isSome_length, h1]

private theorem union_extend_left {n : Nat} {σ R : PMatch n} (hR : R.disjointFrom σ)
    {i : Fin (n + 1)} {j : Fin n}
    (hiσ : σ.toFun i = none) (hjσ : σ.holeOwner j = none)
    (hR' : R.disjointFrom (σ.extend i j hiσ hjσ))
    (hiτ : (σ.union R (PMatch.compat_of_disjointFrom hR)).toFun i = none)
    (hjτ : (σ.union R (PMatch.compat_of_disjointFrom hR)).holeOwner j = none) :
    (σ.union R (PMatch.compat_of_disjointFrom hR)).extend i j hiτ hjτ =
      (σ.extend i j hiσ hjσ).union R (PMatch.compat_of_disjointFrom hR') := by
  apply PMatch.ext; intro x
  by_cases hxi : x = i
  · subst hxi; simp [PMatch.union]
  · simp [PMatch.extend, PMatch.union, hxi]

private theorem disjointFrom_of_le_right {n : Nat} {R σ σ' : PMatch n}
    (hR : R.disjointFrom σ') (hle : σ.le σ') : R.disjointFrom σ := by
  intro x y hxy
  obtain ⟨h1, h2⟩ := hR x y hxy
  refine ⟨?_, ?_⟩
  · cases hs : σ.toFun x with
    | none => rfl
    | some j' => have := hle x j' hs; rw [h1] at this; cases this
  · refine (σ.holeOwner_eq_none_iff y).mpr fun x' hx' => ?_
    exact absurd (hle x' y hx') ((σ'.holeOwner_eq_none_iff y).mp h2 x')

private theorem mapM_getElem?_eq_some {α β : Type} (l : List α) (f : α → Option β) (ys : List β)
    (h : l.length = ys.length)
    (hget : ∀ k : Nat, (hk : k < l.length) → f (l[k]'hk) = some (ys[k]'(h ▸ hk))) :
    l.mapM f = some ys := by
  induction l generalizing ys with
  | nil => cases ys with | nil => rfl | cons _ _ => simp at h
  | cons a xs ih =>
    cases ys with
    | nil => simp at h
    | cons b bs =>
      simp only [List.length_cons] at h
      have h0 := hget 0 (Nat.zero_lt_succ _)
      simp only [List.getElem_cons_zero] at h0
      have hrest := ih bs (by omega) fun k hk => by
        have hk' := hget (k + 1) (Nat.succ_lt_succ hk)
        simpa only [List.getElem_cons_succ] using hk'
      simp only [List.mapM_cons, h0, hrest]; rfl

private def replayStep2 {n : Nat} (j : Fin n) (oi' : Option (Fin (n + 1))) (σ1 : PMatch n) :
    Option (PMatch n × List (Fin (n + 1) × Fin n)) :=
  if hj : σ1.holeOwner j = none then
    match oi' with
    | some i' =>
        if hi' : σ1.toFun i' = none then some (σ1.extend i' j hi' hj, [(i', j)]) else none
    | none => none
  else
    match oi' with
    | none => some (σ1, [])
    | some _ => none

private theorem replayStep2_le {n : Nat} {j : Fin n} {oi' : Option (Fin (n + 1))}
    {σ1 σ2 : PMatch n} {e2 : List (Fin (n + 1) × Fin n)}
    (h : replayStep2 j oi' σ1 = some (σ2, e2)) : σ1.le σ2 := by
  dsimp only [replayStep2] at h
  by_cases hj : σ1.holeOwner j = none
  · simp only [hj, ↓reduceDIte] at h
    cases oi' with
    | none => cases h
    | some i' =>
      by_cases hi' : σ1.toFun i' = none
      · simp only [hi', ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.1]; exact σ1.le_extend i' j hi' hj
      · simp only [hi', ↓reduceDIte] at h; cases h
  · simp only [hj, ↓reduceDIte] at h
    cases oi' with
    | some _ => cases h
    | none => simp only [Option.some.injEq, Prod.mk.injEq] at h; rw [← h.1]; exact σ1.le_refl

private theorem replayMicroSteps_le {n : Nat} :
    ∀ (qs : List ((Fin (n + 1) × Fin n) × MicroChoice n)) (a b : PMatch n)
      (es : List (Fin (n + 1) × Fin n)),
      replayMicroSteps qs a = some (b, es) → a.le b
  | [], a, b, _, h => by
    simp only [replayMicroSteps, Option.some.injEq, Prod.mk.injEq] at h
    rw [h.1]; exact b.le_refl
  | ((u, v), (ou, ov)) :: qs', a, b, es, h => by
    have hcont : ∀ (a1 : PMatch n) (e1 : List (Fin (n + 1) × Fin n)), a.le a1 →
        (match replayStep2 v ov a1 with
         | none => none
         | some (a2, e2) =>
             match replayMicroSteps qs' a2 with
             | none => none
             | some (af, ef) => some (af, e1 ++ e2 ++ ef)) = some (b, es) → a.le b := by
      intro a1 e1 hla1 hs2
      cases h2 : replayStep2 v ov a1 with
      | none => rw [h2] at hs2; cases hs2
      | some p2 =>
        rw [h2] at hs2; rcases p2 with ⟨a2, e2⟩
        dsimp only at hs2
        cases h3 : replayMicroSteps qs' a2 with
        | none => rw [h3] at hs2; cases hs2
        | some p3 =>
          rw [h3] at hs2; rcases p3 with ⟨af, ef⟩
          simp only [Option.some.injEq, Prod.mk.injEq] at hs2
          exact PMatch.le_trans hla1
            (PMatch.le_trans (replayStep2_le h2) (hs2.1 ▸ replayMicroSteps_le qs' a2 af ef h3))
    dsimp only [replayMicroSteps] at h
    by_cases hu : a.toFun u = none
    · simp only [hu, ↓reduceDIte] at h
      cases ou with
      | none => cases h
      | some v' =>
        dsimp only at h
        by_cases hv' : a.holeOwner v' = none
        · simp only [hv', ↓reduceDIte] at h
          exact hcont (a.extend u v' hu hv') [(u, v')] (a.le_extend u v' hu hv') h
        · simp only [hv', ↓reduceDIte] at h; cases h
    · simp only [hu, ↓reduceDIte] at h
      cases ou with
      | some _ => cases h
      | none => dsimp only at h; exact hcont a [] a.le_refl h

private theorem disjoint_endpoints_none {n : Nat} {R σ' : PMatch n} (hR : R.disjointFrom σ')
    {i : Fin (n + 1)} {j : Fin n}
    (hi : (σ'.toFun i).isSome = true) (hj : (σ'.holeOwner j).isSome = true) :
    R.toFun i = none ∧ R.holeOwner j = none := by
  refine ⟨?_, ?_⟩
  · cases hri : R.toFun i with
    | none => rfl
    | some jr => have hno := (hR i jr hri).1; rw [hno] at hi; cases hi
  · cases hrj : R.holeOwner j with
    | none => rfl
    | some ir =>
      have hno := (hR ir j ((R.holeOwner_eq_some_iff ir j).mp hrj)).2
      rw [hno] at hj; cases hj

private theorem encode_replayBlock_of_replayMicroSteps {n t ℓ : Nat}
    (C : PMatch n) (hCt : C.size ≤ t) (hℓ : 1 ≤ ℓ) (ρbase : PMatch n) (hρsz : ρbase.size = n - ℓ)
    (R : PMatch n) :
    ∀ (ps : List (Fin (n + 1) × Fin n)) (ms : List (MicroChoice n))
      (σ σ' : PMatch n) (edges : List (Fin (n + 1) × Fin n)) (er : List (Fin (n + 1))),
      ps.length = ms.length →
      (∀ p ∈ ps, p ∈ C.pairs) →
      replayMicroSteps (ps.zip ms) σ = some (σ', edges) →
      ρbase.le σ →
      ∀ (hRσ' : R.disjointFrom σ'),
      (∀ p ∈ ps, (σ'.toFun p.1).isSome = true ∧ (σ'.holeOwner p.2).isSome = true) →
      ∀ (hRσ : R.disjointFrom σ),
      ∃ (B : List (StepCode t ℓ)) (erOut : List (Fin (n + 1))),
        B.length = ps.length ∧
        (B.mapM fun sc => C.pairs[sc.termIdx.val]?) = some ps ∧
        (∀ k : Nat, (hk : k + 1 < B.length) → (B[k]'(by omega)).endOfBlock = false) ∧
        (∀ hpos : 0 < B.length, (B[B.length - 1]'(by omega)).endOfBlock = true) ∧
        decodeReplayBlock (ps.zip B) (σ.union R (PMatch.compat_of_disjointFrom hRσ)) er =
          some (σ'.union R (PMatch.compat_of_disjointFrom hRσ'), erOut) ∧
        (∀ x, x ∈ erOut ↔ x ∈ edges.map Prod.fst ∨ x ∈ er)
  | [], [], σ, σ', edges, er, _, _, hrep, _, hRσ', _, hRσ => by
    simp only [List.zip_nil_left, replayMicroSteps, Option.some.injEq, Prod.mk.injEq] at hrep
    rcases hrep with ⟨rfl, rfl⟩
    refine ⟨[], er, rfl, rfl, (fun _ hk => by simp at hk), (fun h => by simp at h), rfl,
      fun x => by simp⟩
  | [], _ :: _, _, _, _, _, hlen, _, _, _, _, _, _ => by simp at hlen
  | _ :: _, [], _, _, _, _, hlen, _, _, _, _, _, _ => by simp at hlen
  | (i, j) :: rest, (oj', oi') :: ms, σ, σ', edges, er, hlen, hpsC, hrep, hρle, hRσ', hall, hRσ => by
    simp only [List.length_cons] at hlen
    dsimp only [List.zip_cons_cons, replayMicroSteps] at hrep
    have hmemij : (i, j) ∈ C.pairs := hpsC (i, j) List.mem_cons_self
    have hti_lt : findIdxOf (i, j) C.pairs < t :=
      Nat.lt_of_lt_of_le (findIdxOf_lt hmemij) hCt
    let ti : Fin t := ⟨findIdxOf (i, j) C.pairs, hti_lt⟩
    let eb : Bool := rest.isEmpty
    let τ := σ.union R (PMatch.compat_of_disjointFrom hRσ)
    have hτsz_ge : ρbase.size ≤ τ.size :=
      PMatch.size_le_of_le (PMatch.le_trans hρle (σ.le_union_left R _))
    have hfh_le : τ.freeHoles.length ≤ ℓ := by rw [τ.freeHoles_length]; omega
    obtain ⟨hRi_none, hRj_none⟩ :=
      disjoint_endpoints_none hRσ' (hall (i, j) List.mem_cons_self).1 (hall (i, j) List.mem_cons_self).2
    -- Extract step 1 matching and hole rank.
    have hstep1 :
        ∃ (σ1 : PMatch n) (e1 : List (Fin (n + 1) × Fin n)) (hr : Fin ℓ)
          (hR1 : R.disjointFrom σ1) (er1 : List (Fin (n + 1))),
          σ.le σ1 ∧
          (if hi : τ.toFun i = none then
              if hlt : hr.val < τ.freeHoles.length then
                let j' := τ.freeHoles[hr.val]'hlt
                some (τ.extend i j' hi ((τ.mem_freeHoles_iff j').mp (List.getElem_mem hlt)), i :: er)
              else none
            else some (τ, er)) = some (σ1.union R (PMatch.compat_of_disjointFrom hR1), er1) ∧
          (∀ x, x ∈ er1 ↔ x ∈ e1.map Prod.fst ∨ x ∈ er) ∧
          (match replayStep2 j oi' σ1 with
           | none => none
           | some (σ2, e2) =>
               match replayMicroSteps (rest.zip ms) σ2 with
               | none => none
               | some (σf, eRest) => some (σf, e1 ++ e2 ++ eRest)) = some (σ', edges) := by
      by_cases hi : σ.toFun i = none
      · simp only [hi, ↓reduceDIte] at hrep
        cases oj' with
        | none => cases hrep
        | some j' =>
          dsimp only at hrep
          by_cases hj' : σ.holeOwner j' = none
          · simp only [hj', ↓reduceDIte] at hrep
            let σ1 := σ.extend i j' hi hj'
            have hσ1le : σ1.le σ' := by
              have hrep' : (match replayStep2 j oi' σ1 with
                  | none => none
                  | some (σ2, e2) =>
                      match replayMicroSteps (rest.zip ms) σ2 with
                      | none => none
                      | some (σf, eRest) => some (σf, [(i, j')] ++ e2 ++ eRest)) =
                  some (σ', edges) := hrep
              cases h2 : replayStep2 j oi' σ1 with
              | none => rw [h2] at hrep'; cases hrep'
              | some p2 =>
                rw [h2] at hrep'; rcases p2 with ⟨σ2, e2⟩
                dsimp only at hrep'
                cases h3 : replayMicroSteps (rest.zip ms) σ2 with
                | none => rw [h3] at hrep'; cases hrep'
                | some p3 =>
                  rw [h3] at hrep'; rcases p3 with ⟨σf, eRest⟩
                  simp only [Option.some.injEq, Prod.mk.injEq] at hrep'
                  exact PMatch.le_trans (replayStep2_le h2)
                    (hrep'.1 ▸ replayMicroSteps_le _ σ2 σf eRest h3)
            have hR1 : R.disjointFrom σ1 := disjointFrom_of_le_right hRσ' hσ1le
            have hRj'_none : R.holeOwner j' = none :=
              (disjoint_endpoints_none hR1
                (by rw [σ.extend_toFun_self]; rfl)
                (by rw [(σ1.holeOwner_eq_some_iff i j').mpr (σ.extend_toFun_self i j' hi hj')]; rfl)).2
            have hτi : τ.toFun i = none := (union_toFun_none_iff _ i).mpr ⟨hi, hRi_none⟩
            have hτj' : τ.holeOwner j' = none := (union_holeOwner_none_iff _ j').mpr ⟨hj', hRj'_none⟩
            have hj'mem : j' ∈ τ.freeHoles := (τ.mem_freeHoles_iff j').mpr hτj'
            let hr : Fin ℓ := ⟨findIdxOf j' τ.freeHoles, Nat.lt_of_lt_of_le (findIdxOf_lt hj'mem) hfh_le⟩
            refine ⟨σ1, [(i, j')], hr, hR1, i :: er, σ.le_extend i j' hi hj', ?_,
              fun x => by simp, hrep⟩
            have hlt_hr : hr.val < τ.freeHoles.length := findIdxOf_lt hj'mem
            simp only [hτi, hlt_hr, ↓reduceDIte]
            congr 1; apply Prod.ext
            · have hget : τ.freeHoles[hr.val]'hlt_hr = j' := getElem_findIdxOf hj'mem
              refine (PMatch.ext fun x => ?_).trans
                (union_extend_left hRσ hi hj' hR1 hτi hτj')
              by_cases hxi : x = i
              · subst hxi; simp [PMatch.extend, hget]
              · simp only [PMatch.extend, hxi, ↓reduceIte]; rfl
            · rfl
          · simp only [hj', ↓reduceDIte] at hrep; cases hrep
      · simp only [hi, ↓reduceDIte] at hrep
        cases oj' with
        | some _ => cases hrep
        | none =>
          dsimp only at hrep
          have hτi : τ.toFun i ≠ none := fun h => hi ((union_toFun_none_iff _ i).mp h).1
          let hr : Fin ℓ := ⟨0, hℓ⟩
          refine ⟨σ, [], hr, hRσ, er, σ.le_refl, ?_, fun x => by simp, hrep⟩
          simp only [hτi, ↓reduceDIte]; rfl
    obtain ⟨σ1, e1, hr, hR1, er1, hσσ1, hdec1, her1, hrep2⟩ := hstep1
    let τ1 := σ1.union R (PMatch.compat_of_disjointFrom hR1)
    have hτ1sz_ge : ρbase.size ≤ τ1.size :=
      PMatch.size_le_of_le (PMatch.le_trans hρle (PMatch.le_trans hσσ1 (σ1.le_union_left R _)))
    have hfp1_le : τ1.freePigeons.length ≤ ℓ + 1 := by rw [τ1.freePigeons_length]; omega
    -- Extract step 2 matching and pigeon rank.
    have hstep2 :
        ∃ (σ2 : PMatch n) (e2 : List (Fin (n + 1) × Fin n)) (pr : Fin (ℓ + 1))
          (hR2 : R.disjointFrom σ2) (er2 : List (Fin (n + 1))) (eRest : List (Fin (n + 1) × Fin n)),
          σ1.le σ2 ∧
          replayMicroSteps (rest.zip ms) σ2 = some (σ', eRest) ∧
          edges = e1 ++ e2 ++ eRest ∧
          (if hj : τ1.holeOwner j = none then
              if hlt : pr.val < τ1.freePigeons.length then
                let i' := τ1.freePigeons[pr.val]'hlt
                some (τ1.extend i' j ((τ1.mem_freePigeons_iff i').mp (List.getElem_mem hlt)) hj,
                  i' :: er1)
              else none
            else some (τ1, er1)) = some (σ2.union R (PMatch.compat_of_disjointFrom hR2), er2) ∧
          (∀ x, x ∈ er2 ↔ x ∈ e2.map Prod.fst ∨ x ∈ er1) := by
      dsimp only [replayStep2] at hrep2
      by_cases hj : σ1.holeOwner j = none
      · simp only [hj, ↓reduceDIte] at hrep2
        cases oi' with
        | none => cases hrep2
        | some i' =>
          dsimp only at hrep2
          by_cases hi' : σ1.toFun i' = none
          · simp only [hi', ↓reduceDIte] at hrep2
            let σ2 := σ1.extend i' j hi' hj
            cases h3 : replayMicroSteps (rest.zip ms) σ2 with
            | none => rw [h3] at hrep2; cases hrep2
            | some p3 =>
              rw [h3] at hrep2; rcases p3 with ⟨σf, eRest⟩
              simp only [Option.some.injEq, Prod.mk.injEq] at hrep2
              rcases hrep2 with ⟨rfl, rfl⟩
              have hσ2le : σ2.le σf := replayMicroSteps_le _ σ2 σf eRest h3
              have hR2 : R.disjointFrom σ2 := disjointFrom_of_le_right hRσ' hσ2le
              have hRi'_none : R.toFun i' = none :=
                (disjoint_endpoints_none hR2
                  (by rw [σ1.extend_toFun_self]; rfl)
                  (by rw [(σ2.holeOwner_eq_some_iff i' j).mpr (σ1.extend_toFun_self i' j hi' hj)]; rfl)).1
              have hτ1j : τ1.holeOwner j = none := (union_holeOwner_none_iff _ j).mpr ⟨hj, hRj_none⟩
              have hτ1i' : τ1.toFun i' = none := (union_toFun_none_iff _ i').mpr ⟨hi', hRi'_none⟩
              have hi'mem : i' ∈ τ1.freePigeons := (τ1.mem_freePigeons_iff i').mpr hτ1i'
              let pr : Fin (ℓ + 1) :=
                ⟨findIdxOf i' τ1.freePigeons, Nat.lt_of_lt_of_le (findIdxOf_lt hi'mem) hfp1_le⟩
              refine ⟨σ2, [(i', j)], pr, hR2, i' :: er1, eRest, σ1.le_extend i' j hi' hj, h3, rfl,
                ?_, fun x => by simp⟩
              have hlt_pr : pr.val < τ1.freePigeons.length := findIdxOf_lt hi'mem
              simp only [hτ1j, hlt_pr, ↓reduceDIte]
              have hget : τ1.freePigeons[pr.val]'hlt_pr = i' := getElem_findIdxOf hi'mem
              congr 1; apply Prod.ext
              · refine (PMatch.ext fun x => ?_).trans
                  (union_extend_left hR1 hi' hj hR2 hτ1i' hτ1j)
                by_cases hxi : x = i'
                · subst hxi; simp [PMatch.extend, hget]
                · simp only [PMatch.extend, hget, hxi, ↓reduceIte]; rfl
              · dsimp only; rw [hget]
          · simp only [hi', ↓reduceDIte] at hrep2; cases hrep2
      · simp only [hj, ↓reduceDIte] at hrep2
        cases oi' with
        | some _ => cases hrep2
        | none =>
          dsimp only at hrep2
          cases h3 : replayMicroSteps (rest.zip ms) σ1 with
          | none => rw [h3] at hrep2; cases hrep2
          | some p3 =>
            rw [h3] at hrep2; rcases p3 with ⟨σf, eRest⟩
            simp only [Option.some.injEq, Prod.mk.injEq] at hrep2
            rcases hrep2 with ⟨rfl, rfl⟩
            have hτ1j : τ1.holeOwner j ≠ none := fun h => hj ((union_holeOwner_none_iff _ j).mp h).1
            let pr : Fin (ℓ + 1) := ⟨0, Nat.zero_lt_succ ℓ⟩
            refine ⟨σ1, [], pr, hR1, er1, eRest, σ1.le_refl, h3, rfl, ?_, fun x => by simp⟩
            simp only [hτ1j, ↓reduceDIte]; rfl
    obtain ⟨σ2, e2, pr, hR2, er2, eRest, hσ12, hrepRest, hedges, hdec2, her2⟩ := hstep2
    let sc : StepCode t ℓ := ⟨ti, eb, hr, pr⟩
    obtain ⟨Brest, erOut, hBlen, hBmap, hBinit, hBlast, hBdec, hBer⟩ :=
      encode_replayBlock_of_replayMicroSteps C hCt hℓ ρbase hρsz R rest ms σ2 σ' eRest er2
        (by omega) (fun p hp => hpsC p (List.mem_cons_of_mem _ hp)) hrepRest
        (PMatch.le_trans hρle (PMatch.le_trans hσσ1 hσ12)) hRσ'
        (fun p hp => hall p (List.mem_cons_of_mem _ hp)) hR2
    refine ⟨sc :: Brest, erOut, by simp [hBlen], ?_, ?_, ?_, ?_, ?_⟩
    · simp only [List.mapM_cons, sc, ti, getElem?_findIdxOf hmemij, hBmap]; rfl
    · intro k hk
      cases k with
      | zero =>
        simp only [List.length_cons] at hk
        have hne : rest ≠ [] := by intro hr0; rw [hr0] at hBlen; simp only [List.length_nil] at hBlen; omega
        dsimp only [sc, eb]
        cases rest with | nil => exact absurd rfl hne | cons _ _ => rfl
      | succ k' =>
        simp only [List.length_cons] at hk
        exact hBinit k' (by omega)
    · intro _
      cases hrest : rest with
      | nil =>
        have hb0 : Brest = [] := List.eq_nil_of_length_eq_zero (by rw [hBlen, hrest]; rfl)
        subst hb0; simp [sc, eb, hrest]
      | cons _ _ =>
        have hblpos : 0 < Brest.length := by rw [hBlen, hrest]; exact Nat.zero_lt_succ _
        have hlast := hBlast hblpos
        cases Brest with
        | nil => cases hblpos
        | cons b0 bs0 =>
          simpa only [List.length_cons, Nat.add_sub_cancel, List.getElem_cons_succ] using hlast
    · dsimp only [List.zip_cons_cons, decodeReplayBlock]
      dsimp only [sc]
      rw [hdec1]; dsimp only
      rw [hdec2]; dsimp only
      exact hBdec
    · intro x
      rw [hBer x, her2 x, her1 x, hedges, List.map_append, List.map_append, List.mem_append,
        List.mem_append]
      constructor
      · rintro (h | h | h | h)
        · exact Or.inl (Or.inr h)
        · exact Or.inl (Or.inl (Or.inr h))
        · exact Or.inl (Or.inl (Or.inl h))
        · exact Or.inr h
      · rintro (((h | h) | h) | h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inr h))

private theorem disjointFrom_addPairs {n : Nat} {A σ : PMatch n}
    (hA : A.disjointFrom σ) (ps : List (Fin (n + 1) × Fin n))
    (hval : (∀ p ∈ ps, A.toFun p.1 = none ∧ A.holeOwner p.2 = none) ∧
      (∀ p ∈ ps, ∀ q ∈ ps, p.1 = q.1 → p.2 = q.2) ∧
      (∀ p ∈ ps, ∀ q ∈ ps, p.2 = q.2 → p.1 = q.1))
    (hfree : ∀ p ∈ ps, σ.toFun p.1 = none ∧ σ.holeOwner p.2 = none) :
    (A.addPairs ps hval).disjointFrom σ := by
  intro i j hij
  by_cases hm : i ∈ ps.map Prod.fst
  · obtain ⟨p, hpm, hpf⟩ := List.mem_map.mp hm
    have hlu := A.addPairs_toFun_mem ps hval (show (p.1, p.2) ∈ ps from hpm)
    rw [hpf] at hlu; rw [hlu] at hij
    have heq := Option.some.inj hij; subst heq
    have := hfree p hpm; rwa [hpf] at this
  · rw [A.addPairs_toFun_not_mem ps hval hm] at hij
    exact hA i j hij

private theorem extract_blocks_ind {n t ℓ : Nat} (F : List (PMatch n))
    (hF : ∀ C ∈ F, C.size ≤ t) (hℓ : 1 ≤ ℓ)
    (ρbase : PMatch n) (hρsz : ρbase.size = n - ℓ) :
    ∀ (rem : Nat), 1 ≤ rem →
    ∀ (fuel : Nat) (σ : PMatch n) (er : List (Fin (n + 1))),
      ρbase.le σ →
      σ.erasePigeons er = ρbase →
      n - σ.size ≤ fuel →
      2 * rem ≤ (canonPHPTreeAux fuel F σ).height →
      ∃ (Dunion : PMatch n) (code : List (StepCode t ℓ)),
        Dunion.disjointFrom σ ∧
        Dunion.size = rem ∧
        code.length = rem ∧
        ∀ hD : Dunion.disjointFrom σ,
          decodeBlocks F (splitBlocks (fun sc => sc.endOfBlock) code)
            (σ.union Dunion (PMatch.compat_of_disjointFrom hD)) er = some ρbase := by
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro hrem fuel σ er hρσ her hfuel hheight
    cases fuel with
    | zero =>
      have hfull : σ.size = n := by have := σ.size_le; omega
      rw [canonPHPTreeAux_height_zero_of_full 0 F σ hfull] at hheight
      omega
    | succ fuel' =>
      dsimp only [canonPHPTreeAux] at hheight
      cases hf : F.find? (fun C => σ.compat C) with
      | none => rw [hf] at hheight; rw [PHPTree.height] at hheight; omega
      | some C =>
        rw [hf] at hheight; dsimp only at hheight
        have hCmem : C ∈ F := List.mem_of_find?_eq_some hf
        have hCcompat : σ.compat C = true := List.find?_some (p := fun C' => σ.compat C') hf
        have hCsize : C.size ≤ t := hF C hCmem
        cases hle : C.leBool σ with
        | true => rw [hle] at hheight; simp only [↓reduceIte, PHPTree.height] at hheight; omega
        | false =>
          rw [hle] at hheight; simp only [Bool.false_eq_true, ↓reduceIte] at hheight
          let D := diffPairs C σ
          have hDne : D ≠ [] := fun h0 => by
            have := (diffPairs_eq_nil_iff C σ).mp h0
            rw [(C.leBool_eq_true_iff σ).mpr this] at hle; cases hle
          have hDsub : ∀ p ∈ D, p ∈ C.pairs := fun p hp => (List.mem_filter.mp hp).1
          have hDfree : ∀ p ∈ D, σ.toFun p.1 = none ∧ σ.holeOwner p.2 = none :=
            fun p hp => diffPairs_endpoints_free hCcompat hp
          have hDinj1 : ∀ p ∈ D, ∀ q ∈ D, p.1 = q.1 → p.2 = q.2 := fun p hp q hq h1 => by
            have hpC := (C.mem_pairs_iff p.1 p.2).mp (hDsub p hp)
            have hqC := (C.mem_pairs_iff q.1 q.2).mp (hDsub q hq)
            rw [h1] at hpC; rw [hqC] at hpC; exact (Option.some.inj hpC).symm
          have hDinj2 : ∀ p ∈ D, ∀ q ∈ D, p.2 = q.2 → p.1 = q.1 := fun p hp q hq h2 =>
            C.inj p.1 q.1 p.2 ((C.mem_pairs_iff p.1 p.2).mp (hDsub p hp))
              (h2 ▸ (C.mem_pairs_iff q.1 q.2).mp (hDsub q hq))
          have hDnd_fst : (D.map Prod.fst).Nodup :=
            C.nodup_map_fst_of_sub D (C.nodup_pairs.filter _)
              fun p hp => (C.mem_pairs_iff p.1 p.2).mp (hDsub p hp)
          -- Helper: any union extending σ that stays compatible with C still finds C first in F.
          have hfind_first : ∀ (τ : PMatch n), σ.le τ → τ.compat C = true →
              F.find? (fun C' => τ.compat C') = some C := by
            intro τ hστ hτC
            have haux : ∀ (l : List (PMatch n)), l.find? (fun C' => σ.compat C') = some C →
                l.find? (fun C' => τ.compat C') = some C := by
              intro l; induction l with
              | nil => intro h; cases h
              | cons A As ihl =>
                intro h
                dsimp only [List.find?] at h ⊢
                cases hA : σ.compat A with
                | true =>
                  rw [hA] at h; have rfl' := Option.some.inj h; subst rfl'
                  rw [hτC]
                | false =>
                  rw [hA] at h
                  have hτA : τ.compat A = false := by
                    cases hta : τ.compat A with
                    | false => rfl
                    | true => rw [PMatch.compat_of_le hστ hta] at hA; cases hA
                  rw [hτA]; exact ihl h
            exact haux F hf
          by_cases hcase : rem ≤ D.length
          · -- Case 1: Last block (truncate D to length rem).
            let D' := D.take rem
            have hD'len : D'.length = rem := by dsimp only [D']; rw [List.length_take]; omega
            have hD'sub : ∀ p ∈ D', p ∈ D := fun p hp => List.mem_of_mem_take hp
            have hD'val : (∀ p ∈ D', (PMatch.empty n).toFun p.1 = none ∧ (PMatch.empty n).holeOwner p.2 = none) ∧
                (∀ p ∈ D', ∀ q ∈ D', p.1 = q.1 → p.2 = q.2) ∧
                (∀ p ∈ D', ∀ q ∈ D', p.2 = q.2 → p.1 = q.1) :=
              ⟨fun _ _ => ⟨rfl, ((PMatch.empty n).holeOwner_eq_none_iff _).mpr (fun _ h => by cases h)⟩,
               fun p hp q hq => hDinj1 p (hD'sub p hp) q (hD'sub q hq),
               fun p hp q hq => hDinj2 p (hD'sub p hp) q (hD'sub q hq)⟩
            let Dunion := (PMatch.empty n).addPairs D' hD'val
            have hDunion_disj : Dunion.disjointFrom σ :=
              disjointFrom_addPairs (fun _ _ h => by cases h) D' hD'val fun p hp => hDfree p (hD'sub p hp)
            have hD'nd : (D'.map Prod.fst).Nodup := by
              have hsub : D'.Sublist D := List.take_sublist rem D
              exact hDnd_fst.sublist (hsub.map Prod.fst)
            have hDunion_sz : Dunion.size = rem := by
              rw [PMatch.size_addPairs _ D' hD'val hD'nd, PMatch.size_empty, Nat.zero_add, hD'len]
            let code : List (StepCode t ℓ) := D'.attach.map fun ⟨p, hp⟩ =>
              ⟨⟨findIdxOf p C.pairs, Nat.lt_of_lt_of_le (findIdxOf_lt (hDsub p (hD'sub p hp))) hCsize⟩,
               false, ⟨0, hℓ⟩, ⟨0, Nat.zero_lt_succ ℓ⟩⟩
            have hcode_len : code.length = rem := by
              dsimp only [code]; rw [List.length_map, List.length_attach, hD'len]
            have hcode_ne : code ≠ [] := fun h0 => by rw [h0] at hcode_len; simp at hcode_len; omega
            have hcode_end : ∀ sc ∈ code, sc.endOfBlock = false := by
              intro sc hsc
              obtain ⟨⟨p, hp⟩, _, rfl⟩ := List.mem_map.mp hsc; rfl
            refine ⟨Dunion, code, hDunion_disj, hDunion_sz, hcode_len, fun hD => ?_⟩
            rw [splitBlocks_last_block _ code hcode_ne hcode_end]
            dsimp only [decodeBlocks]
            let τ := σ.union Dunion (PMatch.compat_of_disjointFrom hD)
            have hDunion_le_C : Dunion.le C := by
              intro i j hij
              by_cases hm : i ∈ D'.map Prod.fst
              · obtain ⟨p, hpm, hpf⟩ := List.mem_map.mp hm
                have hlu := (PMatch.empty n).addPairs_toFun_mem D' hD'val (show (p.1, p.2) ∈ D' from hpm)
                rw [hpf] at hlu; rw [hlu] at hij
                have hpC := (C.mem_pairs_iff p.1 p.2).mp (hDsub p (hD'sub p hpm))
                rwa [hpf, Option.some.inj hij] at hpC
              · rw [(PMatch.empty n).addPairs_toFun_not_mem D' hD'val hm] at hij; cases hij
            have hτC : τ.compat C = true := by
              have hτ_le_σC : τ.le (σ.union C hCcompat) := by
                intro i j hij
                dsimp only [τ, PMatch.union] at hij ⊢
                cases hσi : σ.toFun i with
                | some j0 => rwa [hσi] at hij
                | none => rw [hσi] at hij; exact hDunion_le_C i j hij
              exact PMatch.compat_of_common_ext hτ_le_σC (σ.le_union_right C hCcompat)
            rw [hfind_first τ (σ.le_union_left Dunion _) hτC]
            dsimp only
            have hmapM : code.mapM (fun sc => C.pairs[sc.termIdx.val]?) = some D' := by
              refine mapM_getElem?_eq_some code _ D' (by rw [hcode_len, hD'len]) fun k hk => ?_
              dsimp only [code]
              simp only [List.getElem_map, List.getElem_attach]
              have hk' : k < D'.length := by omega
              exact getElem?_findIdxOf (hDsub (D'[k]'hk') (hD'sub _ (List.getElem_mem hk')))
            rw [hmapM]
            dsimp only
            have herase : τ.erasePigeons (D'.map Prod.fst) = σ := by
              apply PMatch.ext; intro x
              rw [PMatch.erasePigeons_toFun]
              by_cases hm : x ∈ D'.map Prod.fst
              · simp only [hm, ↓reduceIte]
                obtain ⟨p, hpm, hpf⟩ := List.mem_map.mp hm
                exact (hpf ▸ (hDfree p (hD'sub p hpm)).1).symm
              · simp only [hm, ↓reduceIte]
                dsimp only [τ, PMatch.union]
                cases hσx : σ.toFun x with
                | some j => rfl
                | none => exact (PMatch.empty n).addPairs_toFun_not_mem D' hD'val hm
            rw [herase, her]
          · -- Case 2: Non-final block (D.length < rem).
            have hDlt : D.length < rem := by omega
            obtain ⟨ms, σ', edges, hmslen, hrep, hσσ', hch', hall', hedges, hunch⟩ :=
              queryPairs_height_extract (fun σ1 => canonPHPTreeAux fuel' F σ1)
                (canonPHPTreeAux_height_zero_of_full fuel' F) D σ (2 * rem) (by omega) hheight
            have hsz_inc : σ.size + 1 ≤ σ'.size := by
              cases hDcons : D with
              | nil => exact absurd hDcons hDne
              | cons p0 _ =>
                have hp0 : p0 ∈ D := by rw [hDcons]; exact List.mem_cons_self
                have hp0_none : σ.toFun p0.1 = none := (hDfree p0 hp0).1
                have hp0_some : (σ'.toFun p0.1).isSome = true := (hall' p0 hp0).1
                cases hp0' : σ'.toFun p0.1 with
                | none => rw [hp0'] at hp0_some; cases hp0_some
                | some j0' =>
                  have hj0'_none : σ.holeOwner j0' = none := (σ.holeOwner_eq_none_iff j0').mpr fun x hx => by
                    have := σ'.inj x p0.1 j0' (hσσ' x j0' hx) hp0'; subst this; rw [hp0_none] at hx; cases hx
                  have hle1 : (σ.extend p0.1 j0' hp0_none hj0'_none).le σ' := fun x y hxy => by
                    by_cases hxp : x = p0.1
                    · subst hxp; rw [σ.extend_toFun_self] at hxy; rwa [← Option.some.inj hxy]
                    · rw [σ.extend_toFun_ne j0' hp0_none hj0'_none hxp] at hxy; exact hσσ' x y hxy
                  have := PMatch.size_le_of_le hle1; rw [σ.size_extend] at this; exact this
            let er' := edges.map Prod.fst ++ er
            have her' : σ'.erasePigeons er' = ρbase := by
              apply PMatch.ext; intro x
              rw [PMatch.erasePigeons_toFun]
              by_cases hx : x ∈ er'
              · simp only [hx, ↓reduceIte]
                rcases List.mem_append.mp hx with h1 | h2
                · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h1
                  have hσe := (hedges e he).1
                  cases hρe : ρbase.toFun e.1 with
                  | none => rfl
                  | some j => have := hρσ e.1 j hρe; rw [hσe] at this; cases this
                · have h0 := congrArg (fun ρ => ρ.toFun x) her
                  rw [PMatch.erasePigeons_toFun] at h0; simp only [h2, ↓reduceIte] at h0; exact h0
              · simp only [hx, ↓reduceIte]
                have hx1 : x ∉ edges.map Prod.fst := fun h => hx (List.mem_append_left _ h)
                have hx2 : x ∉ er := fun h => hx (List.mem_append_right _ h)
                have h0 := congrArg (fun ρ => ρ.toFun x) her
                rw [PMatch.erasePigeons_toFun] at h0; simp only [hx2, ↓reduceIte] at h0
                cases hσx : σ.toFun x with
                | none => rw [hunch x hσx hx1, ← h0, hσx]
                | some j => rw [hσσ' x j hσx, ← h0, hσx]
            have hrem' : 1 ≤ rem - D.length := by omega
            have hrem'_lt : rem - D.length < rem := by
              have hDpos : 0 < D.length := List.length_pos_of_ne_nil hDne; omega
            have hheight' : 2 * (rem - D.length) ≤ (canonPHPTreeAux fuel' F σ').height := by omega
            obtain ⟨Drest, codeRest, hDrest_disj, hDrest_sz, hcodeRest_len, hDrest_dec⟩ :=
              ih (rem - D.length) hrem'_lt hrem' fuel' σ' er'
                (PMatch.le_trans hρσ hσσ') her' (by omega) hheight'
            have hDrest_disjσ : Drest.disjointFrom σ := disjointFrom_of_le_right hDrest_disj hσσ'
            -- D is disjoint from Drest because all endpoints of D are matched in σ'.
            have hD_free_Drest : ∀ p ∈ D, Drest.toFun p.1 = none ∧ Drest.holeOwner p.2 = none :=
              fun p hp => disjoint_endpoints_none hDrest_disj (hall' p hp).1 (hall' p hp).2
            have hDval : (∀ p ∈ D, Drest.toFun p.1 = none ∧ Drest.holeOwner p.2 = none) ∧
                (∀ p ∈ D, ∀ q ∈ D, p.1 = q.1 → p.2 = q.2) ∧
                (∀ p ∈ D, ∀ q ∈ D, p.2 = q.2 → p.1 = q.1) :=
              ⟨hD_free_Drest, hDinj1, hDinj2⟩
            let Dunion := Drest.addPairs D hDval
            have hDunion_disj : Dunion.disjointFrom σ :=
              disjointFrom_addPairs hDrest_disjσ D hDval hDfree
            have hDunion_sz : Dunion.size = rem := by
              rw [Drest.size_addPairs D hDval hDnd_fst, hDrest_sz]; omega
            obtain ⟨B, erOut, hBlen, hBmap, hBinit, hBlast, hBdec, hBer⟩ :=
              encode_replayBlock_of_replayMicroSteps C hCsize hℓ ρbase hρsz Drest D ms σ σ' edges er
                hmslen.symm hDsub hrep hρσ hDrest_disj hall' hDrest_disjσ
            refine ⟨Dunion, B ++ codeRest, hDunion_disj, hDunion_sz,
              by rw [List.length_append, hBlen, hcodeRest_len]; omega, fun hD => ?_⟩
            have hBne : B ≠ [] := fun h0 => by
              rw [h0] at hBlen; exact hDne (List.eq_nil_of_length_eq_zero hBlen.symm)
            rw [splitBlocks_append_block _ B codeRest hBne hBinit hBlast]
            have hrest_ne : splitBlocks (fun sc => sc.endOfBlock) codeRest ≠ [] := by
              cases hcr : codeRest with
              | nil => rw [hcr] at hcodeRest_len; simp at hcodeRest_len; omega
              | cons c0 cs0 =>
                dsimp only [splitBlocks]
                split
                · exact List.cons_ne_nil _ _
                · cases splitBlocks (fun sc => sc.endOfBlock) cs0 <;> exact List.cons_ne_nil _ _
            cases hsb : splitBlocks (fun sc => sc.endOfBlock) codeRest with
            | nil => exact absurd hsb hrest_ne
            | cons B2 restB =>
              dsimp only [decodeBlocks]
              let τ := σ.union Dunion (PMatch.compat_of_disjointFrom hD)
              have hC_le_τ : C.le τ := by
                intro i j hCij
                by_cases hσij : σ.toFun i = some j
                · exact σ.le_union_left Dunion _ i j hσij
                · have hmemD : (i, j) ∈ D := (mem_diffPairs_iff C σ i j).mpr ⟨hCij, hσij⟩
                  exact σ.le_union_right Dunion _ i j (Drest.addPairs_toFun_mem D hDval hmemD)
              have hτC : τ.compat C = true := PMatch.compat_of_common_ext τ.le_refl hC_le_τ
              rw [hfind_first τ (σ.le_union_left Dunion _) hτC]
              dsimp only
              rw [hBmap]
              dsimp only
              have herase : τ.erasePigeons (D.map Prod.fst) =
                  σ.union Drest (PMatch.compat_of_disjointFrom hDrest_disjσ) := by
                apply PMatch.ext; intro x
                rw [PMatch.erasePigeons_toFun]
                by_cases hm : x ∈ D.map Prod.fst
                · simp only [hm, ↓reduceIte]
                  obtain ⟨p, hpm, hpf⟩ := List.mem_map.mp hm
                  subst hpf
                  dsimp only [PMatch.union]
                  rw [(hDfree p hpm).1, (hD_free_Drest p hpm).1]
                · simp only [hm, ↓reduceIte]
                  dsimp only [τ, PMatch.union]
                  cases hσx : σ.toFun x with
                  | some _ => rfl
                  | none => exact Drest.addPairs_toFun_not_mem D hDval hm
              rw [herase, hBdec]
              dsimp only
              have hcongr := decodeBlocks_congr_er F (B2 :: restB)
                (σ'.union Drest (PMatch.compat_of_disjointFrom hDrest_disj)) erOut er'
                (fun x => by rw [hBer x]; exact (List.mem_append).symm)
              rw [hcongr, ← hsb]
              exact hDrest_dec hDrest_disj

/-- **PHP-Switching Lemma (Pure Natural-Number Form, `[propext, Quot.sound]`):**
For any disjunction `F` of partial matchings of size `≤ t`, and any `1 ≤ s ≤ ℓ ≤ n`,
the number of bad matchings `ρ ∈ M(n, ℓ)` with `2 * s ≤ (canonPHPTree F ρ).height` satisfies
`badCount * (n - ℓ + 1) ^ s ≤ |M(n, ℓ)| * (2 * t * ℓ ^ 2 * (ℓ + 1) ^ 2) ^ s`. -/
theorem php_switching_lemma (n ℓ s t : Nat) (hs : 1 ≤ s) (hsℓ : s ≤ ℓ) (hℓn : ℓ ≤ n)
    (F : List (PMatch n)) (hF : ∀ C ∈ F, C.size ≤ t) :
    ((allMatchings n ℓ).filter fun ρ => decide (2 * s ≤ (canonPHPTree F ρ).height)).length *
        (n - ℓ + 1) ^ s ≤
      (allMatchings n ℓ).length * (2 * t * ℓ ^ 2 * (ℓ + 1) ^ 2) ^ s := by
  let bad := (allMatchings n ℓ).filter fun ρ => decide (2 * s ≤ (canonPHPTree F ρ).height)
  let target : List (PMatch n × List (StepCode t ℓ)) :=
    (allMatchings n (ℓ - s)).flatMap fun ρ' => (allCodeLists t ℓ s).map (ρ', ·)
  have htarget_len : target.length =
      (allMatchings n (ℓ - s)).length * (2 * t * ℓ * (ℓ + 1)) ^ s := by
    dsimp only [target]
    rw [length_flatMap_const _ _ ((2 * t * ℓ * (ℓ + 1)) ^ s)
      (fun _ _ => by rw [List.length_map, allCodeLists_length])]
  have hex : ∀ ρ ∈ bad, ∃ p ∈ target, decodeBad F p.1 p.2 = some ρ := by
    intro ρ hρ
    obtain ⟨hρmem, hρbad⟩ := List.mem_filter.mp hρ
    have hρsz : ρ.size = n - ℓ := (mem_allMatchings_iff n ℓ ρ).mp hρmem
    have hhh : 2 * s ≤ (canonPHPTreeAux (n - ρ.size) F ρ).height := of_decide_eq_true hρbad
    have her0 : ρ.erasePigeons [] = ρ := PMatch.ext fun _ => rfl
    obtain ⟨Dunion, code, hDdisj, hDsz, hcodelen, hdec⟩ :=
      extract_blocks_ind F hF (by omega) ρ hρsz s hs (n - ρ.size) ρ [] ρ.le_refl her0
        (Nat.le_refl _) hhh
    let ρstar := ρ.union Dunion (PMatch.compat_of_disjointFrom hDdisj)
    have hρstar_sz : ρstar.size = n - (ℓ - s) := by
      rw [size_union_of_disjoint hDdisj, hρsz, hDsz]; omega
    have hmemTarget : (ρstar, code) ∈ target := by
      refine List.mem_flatMap.mpr ⟨ρstar, (mem_allMatchings_iff n (ℓ - s) ρstar).mpr hρstar_sz, ?_⟩
      exact List.mem_map.mpr ⟨code, mem_allCodeLists code hcodelen, rfl⟩
    exact ⟨(ρstar, code), hmemTarget, hdec hDdisj⟩
  let enc : PMatch n → PMatch n × List (StepCode t ℓ) := fun ρ =>
    match target.find? (fun p => decide (decodeBad F p.1 p.2 = some ρ)) with
    | some p => p
    | none => (PMatch.empty n, [])
  have henc_spec : ∀ ρ ∈ bad, enc ρ ∈ target ∧ decodeBad F (enc ρ).1 (enc ρ).2 = some ρ := by
    intro ρ hρ
    obtain ⟨p₀, hp₀, hp₀dec⟩ := hex ρ hρ
    dsimp only [enc]
    cases hf : target.find? (fun p => decide (decodeBad F p.1 p.2 = some ρ)) with
    | none =>
      have hno := List.find?_eq_none.mp hf p₀ hp₀
      rw [decide_eq_true hp₀dec] at hno; exact absurd rfl hno
    | some p =>
      exact ⟨List.mem_of_find?_eq_some hf,
        of_decide_eq_true
          (List.find?_some (p := fun (q : PMatch n × List (StepCode t ℓ)) =>
            decide (decodeBad F q.1 q.2 = some ρ)) hf)⟩
  have hbad_nd : bad.Nodup := (nodup_allMatchings n ℓ).filter _
  have hbad_le : bad.length ≤ target.length :=
    nodup_length_le_of_inj bad target hbad_nd enc
      (fun ρ hρ => (henc_spec ρ hρ).1)
      (fun ρ₁ h₁ ρ₂ h₂ heq => by
        have d1 := (henc_spec ρ₁ h₁).2
        have d2 := (henc_spec ρ₂ h₂).2
        rw [heq] at d1; exact Option.some.inj (d1.symm.trans d2))
  rw [htarget_len] at hbad_le
  have hcard := allMatchings_card_pow_le n ℓ s hsℓ hℓn
  have hfactor : ((ℓ + 1) * ℓ) ^ s * (2 * t * ℓ * (ℓ + 1)) ^ s =
      (2 * t * ℓ ^ 2 * (ℓ + 1) ^ 2) ^ s := by
    rw [← Nat.mul_pow]
    congr 1
    rw [Nat.pow_two, Nat.pow_two]
    calc (ℓ + 1) * ℓ * (2 * t * ℓ * (ℓ + 1))
        = (2 * t * ℓ * ℓ) * ((ℓ + 1) * (ℓ + 1)) := by
            simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      _ = 2 * t * (ℓ * ℓ) * ((ℓ + 1) * (ℓ + 1)) := by
            simp only [Nat.mul_assoc]
  calc bad.length * (n - ℓ + 1) ^ s
      ≤ (allMatchings n (ℓ - s)).length * (2 * t * ℓ * (ℓ + 1)) ^ s * (n - ℓ + 1) ^ s :=
          Nat.mul_le_mul_right _ hbad_le
    _ = ((allMatchings n (ℓ - s)).length * (n - ℓ + 1) ^ s) * (2 * t * ℓ * (ℓ + 1)) ^ s := by
          rw [Nat.mul_right_comm]
    _ ≤ ((allMatchings n ℓ).length * ((ℓ + 1) * ℓ) ^ s) * (2 * t * ℓ * (ℓ + 1)) ^ s :=
          Nat.mul_le_mul_right _ hcard
    _ = (allMatchings n ℓ).length * (((ℓ + 1) * ℓ) ^ s * (2 * t * ℓ * (ℓ + 1)) ^ s) := by
          rw [Nat.mul_assoc]
    _ = (allMatchings n ℓ).length * (2 * t * ℓ ^ 2 * (ℓ + 1) ^ 2) ^ s := by
          rw [hfactor]

private theorem foldl_add_init {β : Type} (w : β → Nat) :
    ∀ (l : List β) (init : Nat),
      l.foldl (fun acc x => acc + w x) init = init + l.foldl (fun acc x => acc + w x) 0
  | [], init => by simp
  | x :: rest, init => by
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_add_init w rest (init + w x), foldl_add_init w rest (w x), Nat.add_assoc]

private theorem sum_filter_ge_union_filter {α β : Type} (xs : List α) (fs : List β)
    (bad : β → α → Bool) :
    (xs.filter fun x => fs.any fun f => bad f x).length ≤
      fs.foldl (fun acc f => acc + (xs.filter fun x => bad f x).length) 0 := by
  induction fs with
  | nil => simp
  | cons f rest ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_add_init (fun g => (xs.filter fun x => bad g x).length) rest]
    have hsplit : (xs.filter fun x => (f :: rest).any fun g => bad g x).length ≤
        (xs.filter fun x => bad f x).length +
        (xs.filter fun x => rest.any fun g => bad g x).length := by
      clear ih
      induction xs with
      | nil => simp
      | cons x xs' ihx =>
        rw [List.filter_cons, List.filter_cons, List.filter_cons]
        have hany : ((f :: rest).any fun g => bad g x) = (bad f x || rest.any fun g => bad g x) :=
          List.any_cons
        rw [hany]
        cases bad f x <;> cases rest.any (fun g => bad g x) <;>
          simp only [Bool.true_or, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
            List.length_cons] <;> omega
    omega

/-- **Multi-Formula Union-Bound Existence Corollary (`exists_good_matching_for_family`):**
If `ℱ` is a family of `t`-DNFs with `ℱ.length * (2 * t * ℓ ^ 2 * (ℓ + 1) ^ 2) ^ s < (n - ℓ + 1) ^ s`,
then there exists a partial matching `ρ ∈ M(n, ℓ)` (`ρ.size = n - ℓ`) such that every `F ∈ ℱ`
has `(canonPHPTree F ρ).height < 2 * s`. -/
theorem exists_good_matching_for_family (n ℓ s t : Nat)
    (hs : 1 ≤ s) (hsℓ : s ≤ ℓ) (hℓn : ℓ ≤ n)
    (ℱ : List (List (PMatch n)))
    (hℱ : ∀ F ∈ ℱ, ∀ C ∈ F, C.size ≤ t)
    (hbound : ℱ.length * (2 * t * ℓ ^ 2 * (ℓ + 1) ^ 2) ^ s < (n - ℓ + 1) ^ s) :
    ∃ ρ : PMatch n, ρ.size = n - ℓ ∧ ∀ F ∈ ℱ, (canonPHPTree F ρ).height < 2 * s := by
  let M := allMatchings n ℓ
  let isBad : List (PMatch n) → PMatch n → Bool := fun F ρ =>
    decide (2 * s ≤ (canonPHPTree F ρ).height)
  have hsum : ∀ (gs : List (List (PMatch n))), (∀ F ∈ gs, ∀ C ∈ F, C.size ≤ t) →
      (gs.foldl (fun acc F => acc + (M.filter (isBad F)).length) 0) * (n - ℓ + 1) ^ s ≤
        gs.length * (M.length * (2 * t * ℓ ^ 2 * (ℓ + 1) ^ 2) ^ s) := by
    intro gs
    induction gs with
    | nil => intro _; simp
    | cons F rest ih =>
      intro hgs
      simp only [List.foldl_cons, Nat.zero_add, List.length_cons]
      rw [foldl_add_init (fun G => (M.filter (isBad G)).length) rest, Nat.add_mul]
      have h1 : (M.filter (isBad F)).length * (n - ℓ + 1) ^ s ≤
          M.length * (2 * t * ℓ ^ 2 * (ℓ + 1) ^ 2) ^ s :=
        php_switching_lemma n ℓ s t hs hsℓ hℓn F (hgs F List.mem_cons_self)
      have h2 := ih fun G hG => hgs G (List.mem_cons_of_mem _ hG)
      rw [Nat.add_mul, Nat.one_mul]
      omega
  have htot := hsum ℱ hℱ
  have hunion := sum_filter_ge_union_filter M ℱ isBad
  have hMpos : 0 < M.length := allMatchings_length_pos n ℓ
  have hlt_mul : (M.filter fun ρ => ℱ.any fun F => isBad F ρ).length * (n - ℓ + 1) ^ s <
      M.length * (n - ℓ + 1) ^ s := by
    calc (M.filter fun ρ => ℱ.any fun F => isBad F ρ).length * (n - ℓ + 1) ^ s
        ≤ (ℱ.foldl (fun acc F => acc + (M.filter (isBad F)).length) 0) * (n - ℓ + 1) ^ s :=
            Nat.mul_le_mul_right _ hunion
      _ ≤ ℱ.length * (M.length * (2 * t * ℓ ^ 2 * (ℓ + 1) ^ 2) ^ s) := htot
      _ = M.length * (ℱ.length * (2 * t * ℓ ^ 2 * (ℓ + 1) ^ 2) ^ s) := Nat.mul_left_comm _ _ _
      _ < M.length * (n - ℓ + 1) ^ s := Nat.mul_lt_mul_of_pos_left hbound hMpos
  have hlt : (M.filter fun ρ => ℱ.any fun F => isBad F ρ).length < M.length :=
    Nat.lt_of_mul_lt_mul_right hlt_mul
  have hgood_pos : 0 < (M.filter fun ρ => !(ℱ.any fun F => isBad F ρ)).length := by
    have hpart := filter_length_add_not (fun ρ => ℱ.any fun F => isBad F ρ) M
    omega
  cases hgf : M.filter (fun ρ => !(ℱ.any fun F => isBad F ρ)) with
  | nil => rw [hgf] at hgood_pos; cases hgood_pos
  | cons ρ _ =>
    have hmem : ρ ∈ M.filter (fun ρ => !(ℱ.any fun F => isBad F ρ)) := by
      rw [hgf]; exact List.mem_cons_self
    obtain ⟨hρM, hρok⟩ := List.mem_filter.mp hmem
    refine ⟨ρ, (mem_allMatchings_iff n ℓ ρ).mp hρM, fun F hFmem => ?_⟩
    have hnot : (ℱ.any fun G => isBad G ρ) = false := by
      cases h : ℱ.any fun G => isBad G ρ <;> simp [h] at hρok ⊢
    have hFb : isBad F ρ = false := by
      cases h : isBad F ρ with
      | false => rfl
      | true =>
        have ha : (ℱ.any fun G => isBad G ρ) = true :=
          List.any_eq_true.mpr ⟨F, hFmem, h⟩
        rw [ha] at hnot; cases hnot
    have hge := of_decide_eq_false hFb
    omega

end PNP.AC0FregePHPSwitching
