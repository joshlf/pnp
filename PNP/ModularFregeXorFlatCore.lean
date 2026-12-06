/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ModularFregeSeparations

/-!
# XOR-Free `xorFlat` Sequent Calculus Core for Subexponential `gridTseitin` Refutations

Formalizes the XOR-free flat parity formula calculus (`xorTerms`, `xorFlat`, `BOut`) and
bounded-depth `AC⁰`-Frege sequent combinators (`pushXorFlatOfParityClauses`, `pushXorFlatMerge`,
`pushXorFlatSubstOne`, `pushXorFlatSubstAtL1`, `pushXorFlatSubstAtL1Bwd`, `pushXorFlatEvalTrue`,
`pushXorFlatEvalFalse`) used by `PNP.ModularFregeGridRefutation`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.ModularFregeXorFlatCore

open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.DAGResolutionWidthSize
open PNP.ParisWilkieAC0FregeIndependence
open PNP.BussFregePHP
open PNP.AC02FregeWRPBarrier hiding Word
open PNP.AC0FregeTseitinCore
open PNP.AC0FregeTseitinSeparations
open PNP.ModularBoundedArith
open PNP.ModularFregeCore
open PNP.ModularFregeTranslation
open PNP.ModularFregeParisWilkie
open PNP.ModularFregeRefutations
open PNP.ModularFregeSeparations
/-! ### Depth-`6` Subexponential `gridTseitin` Refutation Primitives (`xorFlat` & `BOut`) -/

/-- Output witness bundling an extended `AC0FregeBuilder`, derived line index, and step bound. -/
structure BOut {n : Nat} {cnf : CNF n} {d maxSz : Nat}
    (b : AC0FregeBuilder cnf d maxSz) (S : AC0Sequent n) (bound : Nat) where
  builder : AC0FregeBuilder cnf d maxSz
  idx : Nat
  extra : List (AC0FregeStep n)
  steps_eq : builder.steps = b.steps ++ extra
  extra_le : extra.length ≤ bound
  valid_get : ac0FregeGet (ac0FregeRun [] builder.steps) idx = some S

/-- Append one valid step to `b` and wrap it in `BOut`. -/
def BOut.ofPush {n : Nat} {cnf : CNF n} {d maxSz : Nat}
    (b : AC0FregeBuilder cnf d maxSz) (s : AC0FregeStep n)
    (hv : s.isValid cnf (ac0FregeRun [] b.steps) = true)
    (hd : s.sequent.depth ≤ d) (hs : s.sequent.size ≤ maxSz) :
    BOut b s.sequent 1 :=
  let b' := b.push s hv hd hs
  { builder := b'.1.1
    idx := b'.1.2
    extra := [s]
    steps_eq := b'.2.1
    extra_le := Nat.le_refl 1
    valid_get := b'.2.2.2 }

/-- Compose two sequential `BOut` derivations and sum their step bounds. -/
def BOut.seqStep {n : Nat} {cnf : CNF n} {d maxSz : Nat}
    {b : AC0FregeBuilder cnf d maxSz} {S₁ S₂ : AC0Sequent n} {k₁ k₂ : Nat}
    (o₁ : BOut b S₁ k₁) (o₂ : BOut o₁.builder S₂ k₂) :
    BOut b S₂ (k₁ + k₂) :=
  { builder := o₂.builder
    idx := o₂.idx
    extra := o₁.extra ++ o₂.extra
    steps_eq := by rw [o₂.steps_eq, o₁.steps_eq, List.append_assoc]
    extra_le := by
      rw [List.length_append]
      exact Nat.add_le_add o₁.extra_le o₂.extra_le
    valid_get := o₂.valid_get }

/-- Relax the step-count upper bound of a `BOut` witness. -/
def BOut.weakenBound {n : Nat} {cnf : CNF n} {d maxSz : Nat}
    {b : AC0FregeBuilder cnf d maxSz} {S : AC0Sequent n} {k₁ k₂ : Nat}
    (o : BOut b S k₁) (hle : k₁ ≤ k₂) : BOut b S k₂ :=
  { builder := o.builder
    idx := o.idx
    extra := o.extra
    steps_eq := o.steps_eq
    extra_le := Nat.le_trans o.extra_le hle
    valid_get := o.valid_get }

/-- Upper bound on sequent depth from component formula depth bounds. -/
theorem seq_depth_le {n d : Nat} (lhs rhs : List (AC02Formula n))
    (hl : ∀ x ∈ lhs, x.depth ≤ d) (hr : ∀ x ∈ rhs, x.depth ≤ d) :
    (AC0Sequent.mk lhs rhs).depth ≤ d := by
  dsimp only [AC0Sequent.depth]
  have hmax : ∀ xs : List (AC02Formula n), (∀ x ∈ xs, x.depth ≤ d) →
      AC02Formula.depth.maxDepth xs ≤ d := by
    intro xs hxs
    induction xs with
    | nil => exact Nat.zero_le d
    | cons x xs ih =>
        dsimp only [AC02Formula.depth.maxDepth]
        exact Nat.max_le.mpr ⟨hxs x List.mem_cons_self, ih fun y hy => hxs y (List.mem_cons_of_mem _ hy)⟩
  exact Nat.max_le.mpr ⟨hmax lhs hl, hmax rhs hr⟩

/-- Individual formula size is bounded by list `sumSize`. -/
theorem sumSize_mem_le {n : Nat} :
    ∀ (xs : List (AC02Formula n)) {x : AC02Formula n}, x ∈ xs → x.size ≤ AC02Formula.size.sumSize xs
  | [], _, h => by cases h
  | y :: xs, x, h => by
      dsimp only [AC02Formula.size.sumSize]
      rcases List.mem_cons.mp h with rfl | h'
      · omega
      · have := sumSize_mem_le xs h'
        omega

/-- Disjunctive normal form (DNF) terms for `XOR(fs) = b` over `AC02Formula n`. -/
def xorTerms {n : Nat} : List (AC02Formula n) → Bool → List (List (AC02Formula n))
  | [], b => if b then [] else [[]]
  | f :: fs, b =>
      (xorTerms fs (!b)).map (f :: ·) ++ (xorTerms fs b).map (.neg f :: ·)

/-- Flat depth-`(D + 2)` XOR-free parity formula asserting `XOR(fs) = b`. -/
def xorFlat {n : Nat} (fs : List (AC02Formula n)) (b : Bool) : AC02Formula n :=
  .orList ((xorTerms fs b).map .andList)

/-- Exact formula size of `.andList ts`. -/
theorem size_andList {n : Nat} (ts : List (AC02Formula n)) :
    (AC02Formula.andList ts).size = AC02Formula.size.sumSize ts + 1 := by
  dsimp only [AC02Formula.size]
  omega

/-- Exact formula size of `.orList ts`. -/
theorem size_orList {n : Nat} (ts : List (AC02Formula n)) :
    (AC02Formula.orList ts).size = AC02Formula.size.sumSize ts + 1 := by
  dsimp only [AC02Formula.size]
  omega

/-- Every `xorFlat fs b` has strictly positive formula size. -/
theorem xorFlat_size_pos {n : Nat} (fs : List (AC02Formula n)) (b : Bool) :
    0 < (xorFlat fs b).size := by
  dsimp only [xorFlat, AC02Formula.size]
  omega


/-- Number of terms in `xorTerms fs b` is at most `2 ^ fs.length`. -/
theorem xorTerms_len_le {n : Nat} :
    ∀ (fs : List (AC02Formula n)) (b : Bool), (xorTerms fs b).length ≤ 2 ^ fs.length
  | [], false => by simp [xorTerms]
  | [], true => by simp [xorTerms]
  | _ :: fs, b => by
      simp only [xorTerms, List.length_append, List.length_map, List.length_cons, Nat.pow_succ]
      have h1 := xorTerms_len_le fs (!b)
      have h2 := xorTerms_len_le fs b
      omega

/-- Every term in `xorTerms fs b` has length `fs.length`. -/
theorem xorTerms_mem_len {n : Nat} :
    ∀ {fs : List (AC02Formula n)} {b : Bool} {t : List (AC02Formula n)},
      t ∈ xorTerms fs b → t.length = fs.length
  | [], false, _, h => by simp [xorTerms] at h; subst h; rfl
  | [], true, _, h => by simp [xorTerms] at h
  | _ :: _, _, _, h => by
      simp only [xorTerms, List.mem_append, List.mem_map] at h
      rcases h with ⟨t', ht', rfl⟩ | ⟨t', ht', rfl⟩
      · simp [xorTerms_mem_len ht']
      · simp [xorTerms_mem_len ht']

/-- Every literal in a `xorTerms` disjunct is `f` or `.neg f` for some `f ∈ fs`. -/
theorem xorTerms_mem_elem {n : Nat} :
    ∀ {fs : List (AC02Formula n)} {b : Bool} {t : List (AC02Formula n)} {x : AC02Formula n},
      t ∈ xorTerms fs b → x ∈ t → ∃ f ∈ fs, x = f ∨ x = .neg f
  | [], false, _, _, h, hx => by simp [xorTerms] at h; subst h; cases hx
  | [], true, _, _, h, _ => by simp [xorTerms] at h
  | f :: fs, b, _, x, h, hx => by
      simp only [xorTerms, List.mem_append, List.mem_map] at h
      rcases h with ⟨t', ht', rfl⟩ | ⟨t', ht', rfl⟩
      · rcases List.mem_cons.mp hx with hxf | hx'
        · exact ⟨f, List.mem_cons_self, Or.inl hxf⟩
        · obtain ⟨g, hg, ho⟩ := xorTerms_mem_elem ht' hx'
          exact ⟨g, List.mem_cons_of_mem _ hg, ho⟩
      · rcases List.mem_cons.mp hx with hxf | hx'
        · exact ⟨f, List.mem_cons_self, Or.inr hxf⟩
        · obtain ⟨g, hg, ho⟩ := xorTerms_mem_elem ht' hx'
          exact ⟨g, List.mem_cons_of_mem _ hg, ho⟩

/-- Lift pointwise `hasNoXor = true` to `List.all`. -/
theorem allNoXor_of_forall {n : Nat} (xs : List (AC02Formula n))
    (h : ∀ x ∈ xs, x.hasNoXor = true) : xs.all AC02Formula.hasNoXor = true :=
  List.all_eq_true.mpr h

/-- Conjunction of XOR-free formulas is XOR-free. -/
theorem hasNoXor_andList_of {n : Nat} (xs : List (AC02Formula n))
    (h : ∀ x ∈ xs, x.hasNoXor = true) : (AC02Formula.andList xs).hasNoXor = true := by
  dsimp only [AC02Formula.hasNoXor]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [AC02Formula.hasNoXor.allNoXor, Bool.and_eq_true]
      exact ⟨h x List.mem_cons_self, ih fun y hy => h y (List.mem_cons_of_mem _ hy)⟩

/-- Disjunction of XOR-free formulas is XOR-free. -/
theorem hasNoXor_orList_of {n : Nat} (xs : List (AC02Formula n))
    (h : ∀ x ∈ xs, x.hasNoXor = true) : (AC02Formula.orList xs).hasNoXor = true := by
  dsimp only [AC02Formula.hasNoXor]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [AC02Formula.hasNoXor.allNoXor, Bool.and_eq_true]
      exact ⟨h x List.mem_cons_self, ih fun y hy => h y (List.mem_cons_of_mem _ hy)⟩

/-- `xorFlat fs b` is XOR-free whenever every element of `fs` is XOR-free. -/
theorem xorFlat_hasNoXor {n : Nat} (fs : List (AC02Formula n)) (b : Bool)
    (h : ∀ f ∈ fs, f.hasNoXor = true) : (xorFlat fs b).hasNoXor = true := by
  refine hasNoXor_orList_of _ fun φ hφ => ?_
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hφ
  refine hasNoXor_andList_of t fun x hx => ?_
  obtain ⟨f, hf, hxf | hxf⟩ := xorTerms_mem_elem ht hx
  · rw [hxf]
    exact h f hf
  · rw [hxf]
    exact h f hf

private theorem mem_cons_hasNoXor {n : Nat} {a : AC02Formula n} {xs : List (AC02Formula n)}
    (ha : a.hasNoXor = true) (hxs : ∀ x ∈ xs, x.hasNoXor = true) :
    ∀ x ∈ a :: xs, x.hasNoXor = true := fun x hx => by
  rcases List.mem_cons.mp hx with rfl | hx'
  · exact ha
  · exact hxs x hx'

private theorem mem_cons_depth {n d : Nat} {a : AC02Formula n} {xs : List (AC02Formula n)}
    (ha : a.depth ≤ d) (hxs : ∀ x ∈ xs, x.depth ≤ d) :
    ∀ x ∈ a :: xs, x.depth ≤ d := fun x hx => by
  rcases List.mem_cons.mp hx with rfl | hx'
  · exact ha
  · exact hxs x hx'

private theorem mem_append_hasNoXor {n : Nat} {xs ys : List (AC02Formula n)}
    (hxs : ∀ x ∈ xs, x.hasNoXor = true) (hys : ∀ x ∈ ys, x.hasNoXor = true) :
    ∀ x ∈ xs ++ ys, x.hasNoXor = true := fun x hx => by
  rcases List.mem_append.mp hx with h1 | h2
  · exact hxs x h1
  · exact hys x h2

private theorem mem_append_depth {n d : Nat} {xs ys : List (AC02Formula n)}
    (hxs : ∀ x ∈ xs, x.depth ≤ d) (hys : ∀ x ∈ ys, x.depth ≤ d) :
    ∀ x ∈ xs ++ ys, x.depth ≤ d := fun x hx => by
  rcases List.mem_append.mp hx with h1 | h2
  · exact hxs x h1
  · exact hys x h2

private theorem mem_cons_depth_add {n d k : Nat} {a : AC02Formula n} {xs : List (AC02Formula n)}
    (ha : a.depth + k ≤ d) (hxs : ∀ x ∈ xs, x.depth + k ≤ d) :
    ∀ x ∈ a :: xs, x.depth + k ≤ d := fun x hx => by
  rcases List.mem_cons.mp hx with rfl | hx'
  · exact ha
  · exact hxs x hx'

private theorem mem_append_depth_add {n d k : Nat} {xs ys : List (AC02Formula n)}
    (hxs : ∀ x ∈ xs, x.depth + k ≤ d) (hys : ∀ x ∈ ys, x.depth + k ≤ d) :
    ∀ x ∈ xs ++ ys, x.depth + k ≤ d := fun x hx => by
  rcases List.mem_append.mp hx with h1 | h2
  · exact hxs x h1
  · exact hys x h2

private theorem mem_singleton_hasNoXor {n : Nat} {a : AC02Formula n}
    (ha : a.hasNoXor = true) : ∀ x ∈ ([a] : List (AC02Formula n)), x.hasNoXor = true :=
  fun _ h => by rcases List.mem_singleton.mp h; exact ha

private theorem mem_singleton_depth {n d : Nat} {a : AC02Formula n}
    (ha : a.depth ≤ d) : ∀ x ∈ ([a] : List (AC02Formula n)), x.depth ≤ d :=
  fun _ h => by rcases List.mem_singleton.mp h; exact ha

private theorem empty_hasNoXor {n : Nat} :
    ∀ x ∈ ([] : List (AC02Formula n)), x.hasNoXor = true := fun _ h => by cases h

private theorem empty_depth {n d : Nat} :
    ∀ x ∈ ([] : List (AC02Formula n)), x.depth ≤ d := fun _ h => by cases h

private theorem xorTerms_elem_hasNoXor {n : Nat} {fs t : List (AC02Formula n)} {b : Bool}
    (ht : t ∈ xorTerms fs b) (hfs_nx : ∀ f ∈ fs, f.hasNoXor = true) :
    ∀ y ∈ t, y.hasNoXor = true := fun y hy => by
  obtain ⟨f, hf, hxf | hxf⟩ := xorTerms_mem_elem ht hy <;> rw [hxf] <;> exact hfs_nx f hf

private theorem xorTerms_elem_depth_le {n d : Nat} {fs t : List (AC02Formula n)} {b : Bool}
    (ht : t ∈ xorTerms fs b) (hfs_d : ∀ f ∈ fs, f.depth + 2 ≤ d) :
    ∀ y ∈ t, y.depth ≤ d := fun y hy => by
  obtain ⟨f, hf, hxf | hxf⟩ := xorTerms_mem_elem ht hy
  · rw [hxf]; have := hfs_d f hf; omega
  · rw [hxf]; dsimp only [AC02Formula.depth]; have := hfs_d f hf; omega

private theorem xorTerms_elem_depth_succ_le {n d : Nat} {fs t : List (AC02Formula n)} {b : Bool}
    (ht : t ∈ xorTerms fs b) (hfs_d : ∀ f ∈ fs, f.depth + 2 ≤ d) :
    ∀ y ∈ t, y.depth + 1 ≤ d := fun y hy => by
  obtain ⟨f, hf, hxf | hxf⟩ := xorTerms_mem_elem ht hy
  · rw [hxf]; have := hfs_d f hf; omega
  · rw [hxf]; dsimp only [AC02Formula.depth]; have := hfs_d f hf; omega

private theorem xorTerms_andList_hasNoXor {n : Nat} {fs : List (AC02Formula n)} (b : Bool)
    (hfs_nx : ∀ f ∈ fs, f.hasNoXor = true) :
    ∀ x ∈ (xorTerms fs b).map AC02Formula.andList, x.hasNoXor = true := by
  intro x hx
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
  exact hasNoXor_andList_of t (xorTerms_elem_hasNoXor ht hfs_nx)

private theorem maxDepth_le_of_all {n D : Nat} (xs : List (AC02Formula n))
    (h : ∀ x ∈ xs, x.depth ≤ D) : AC02Formula.depth.maxDepth xs ≤ D := by
  induction xs with
  | nil => exact Nat.zero_le D
  | cons x xs ih =>
      dsimp only [AC02Formula.depth.maxDepth]
      exact Nat.max_le.mpr ⟨h x List.mem_cons_self, ih fun y hy => h y (List.mem_cons_of_mem _ hy)⟩

/-- `sumSize` distributes additively over list concatenation. -/
theorem sumSize_append {n : Nat} (xs ys : List (AC02Formula n)) :
    AC02Formula.size.sumSize (xs ++ ys) =
      AC02Formula.size.sumSize xs + AC02Formula.size.sumSize ys := by
  induction xs with
  | nil => simp [AC02Formula.size.sumSize]
  | cons _ _ ih => simp [AC02Formula.size.sumSize, ih, Nat.add_assoc]

private theorem depth_mem_maxDepth_loc {n : Nat} {xs : List (AC02Formula n)} {φ : AC02Formula n}
    (h : φ ∈ xs) : φ.depth ≤ AC02Formula.depth.maxDepth xs := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
      dsimp only [AC02Formula.depth.maxDepth]
      rcases List.mem_cons.mp h with rfl | hrest
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih hrest) (Nat.le_max_right _ _)

private theorem allNoXor_eq_all_loc {n : Nat} :
    ∀ xs : List (AC02Formula n),
      AC02Formula.hasNoXor.allNoXor xs = xs.all AC02Formula.hasNoXor
  | [] => rfl
  | _ :: xs => by
      simp only [AC02Formula.hasNoXor.allNoXor, List.all_cons, allNoXor_eq_all_loc xs]

private theorem hasNoXor_all_of_and_loc {n : Nat} {xs : List (AC02Formula n)}
    (h : (AC02Formula.andList xs).hasNoXor = true) :
    xs.all AC02Formula.hasNoXor = true := by
  dsimp only [AC02Formula.hasNoXor] at h
  rwa [← allNoXor_eq_all_loc xs]

private theorem unpack_step_sz {n : Nat} (t pfx rest Γ Δ : List (AC02Formula n)) (f : AC02Formula n)
    (ht_eq : t = pfx ++ f :: rest) (maxSz : Nat)
    (hsz_bound : AC02Formula.size.sumSize t + 2 * (AC02Formula.andList t).size +
      AC02Formula.size.sumSize Γ + AC02Formula.size.sumSize Δ + 1 ≤ maxSz) :
    (AC02Formula.andList t).size + (AC02Formula.size.sumSize rest + ((AC02Formula.andList t).size +
      AC02Formula.size.sumSize Γ)) + AC02Formula.size.sumSize Δ + 1 ≤ maxSz ∧
    AC02Formula.size.sumSize rest + ((AC02Formula.andList t).size +
      AC02Formula.size.sumSize Γ) + AC02Formula.size.sumSize Δ + 1 ≤ maxSz := by
  have hrest_sub : AC02Formula.size.sumSize rest ≤ AC02Formula.size.sumSize t := by
    rw [ht_eq, sumSize_append, AC02Formula.size.sumSize]
    exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_left _ _)
  have h1 : (AC02Formula.andList t).size + (AC02Formula.size.sumSize rest + ((AC02Formula.andList t).size +
      AC02Formula.size.sumSize Γ)) + AC02Formula.size.sumSize Δ + 1 ≤
      AC02Formula.size.sumSize t + 2 * (AC02Formula.andList t).size +
        AC02Formula.size.sumSize Γ + AC02Formula.size.sumSize Δ + 1 := by
    clear * - hrest_sub; omega
  have h2 : AC02Formula.size.sumSize rest + ((AC02Formula.andList t).size +
      AC02Formula.size.sumSize Γ) + AC02Formula.size.sumSize Δ + 1 ≤
      AC02Formula.size.sumSize t + 2 * (AC02Formula.andList t).size +
        AC02Formula.size.sumSize Γ + AC02Formula.size.sumSize Δ + 1 := by
    clear * - hrest_sub; omega
  exact ⟨Nat.le_trans h1 hsz_bound, Nat.le_trans h2 hsz_bound⟩

private def pushUnpackAndStep {n : Nat} {cnf : CNF n} {d maxSz : Nat}
    (t Γ Δ : List (AC02Formula n))
    (ht_nx : (AC02Formula.andList t).hasNoXor = true)
    (ht_d : (AC02Formula.andList t).depth ≤ d)
    (hΓ_nx : ∀ x ∈ Γ, x.hasNoXor = true) (hΔ_nx : ∀ x ∈ Δ, x.hasNoXor = true)
    (hΓ_d : ∀ x ∈ Γ, x.depth ≤ d) (hΔ_d : ∀ x ∈ Δ, x.depth ≤ d)
    (hsz_bound : AC02Formula.size.sumSize t + 2 * (AC02Formula.andList t).size +
      AC02Formula.size.sumSize Γ + AC02Formula.size.sumSize Δ + 1 ≤ maxSz)
    (pfx rest : List (AC02Formula n)) (f : AC02Formula n) (ht_eq : t = pfx ++ f :: rest)
    (b : AC0FregeBuilder cnf d maxSz) (i0 : Nat)
    (hi0 : ac0FregeGet (ac0FregeRun [] b.steps) i0 = some ⟨(f :: rest) ++ .andList t :: Γ, Δ⟩) :
    BOut b ⟨rest ++ .andList t :: Γ, Δ⟩ 2 := by
  have hrest_d : ∀ x ∈ rest, x.depth ≤ d := fun x hx =>
    Nat.le_trans
      (depth_mem_maxDepth_loc (xs := t)
        (by rw [ht_eq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hx)))
      (by dsimp only [AC02Formula.depth] at ht_d; omega)
  have hrest_nx : ∀ x ∈ rest, x.hasNoXor = true := fun x hx =>
    List.all_eq_true.mp (hasNoXor_all_of_and_loc ht_nx) x
      (by rw [ht_eq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hx))
  have hk : pfx.length < t.length := by
    rw [ht_eq, List.length_append, List.length_cons]
    omega
  have hgetD : t.getD pfx.length (.const false) = f := by
    rw [ht_eq, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
      Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
  have hand_v : (AC0FregeStep.andL i0 pfx.length t (rest ++ .andList t :: Γ) Δ).isValid cnf
      (ac0FregeRun [] b.steps) = true := by
    dsimp only [AC0FregeStep.isValid, ac0FregeGet] at hi0 ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨hk, hasNoXor_all_of_and_loc ht_nx⟩, ?_⟩
    rw [hgetD]
    exact hi0
  have htail_d := mem_append_depth hrest_d (mem_cons_depth ht_d hΓ_d)
  have htail_nx := mem_append_hasNoXor hrest_nx (mem_cons_hasNoXor ht_nx hΓ_nx)
  have hand_d : (AC0FregeStep.andL i0 pfx.length t (rest ++ .andList t :: Γ) Δ).sequent.depth ≤ d :=
    seq_depth_le _ Δ (mem_cons_depth ht_d htail_d) hΔ_d
  have hsz_pair := unpack_step_sz t pfx rest Γ Δ f ht_eq maxSz hsz_bound
  have hand_s : (AC0FregeStep.andL i0 pfx.length t (rest ++ .andList t :: Γ) Δ).sequent.size ≤ maxSz := by
    dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize]
    rw [sumSize_append, AC02Formula.size.sumSize]
    exact hsz_pair.1
  let o1 := BOut.ofPush b (.andL i0 pfx.length t (rest ++ .andList t :: Γ) Δ) hand_v hand_d hand_s
  have hst_v : (AC0FregeStep.struct o1.idx (rest ++ .andList t :: Γ) Δ).isValid cnf
      (ac0FregeRun [] o1.builder.steps) = true := by
    have hget := o1.valid_get
    dsimp only [AC0FregeStep.isValid, ac0FregeGet, AC0FregeStep.sequent] at hget ⊢
    rw [hget]
    simp only [Bool.and_eq_true, listSubsetBool_eq_true_iff]
    exact ⟨⟨⟨fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx1
        · exact List.mem_append_right _ List.mem_cons_self
        · exact hx1,
      fun _ hx => hx⟩, allNoXor_of_forall _ htail_nx⟩, allNoXor_of_forall _ hΔ_nx⟩
  have hst_d : (AC0Sequent.mk (rest ++ .andList t :: Γ) Δ).depth ≤ d :=
    seq_depth_le _ Δ htail_d hΔ_d
  have hst_s : (AC0Sequent.mk (rest ++ .andList t :: Γ) Δ).size ≤ maxSz := by
    dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
    rw [sumSize_append, AC02Formula.size.sumSize]
    exact hsz_pair.2
  let o2 := BOut.ofPush o1.builder (.struct o1.idx (rest ++ .andList t :: Γ) Δ) hst_v hst_d hst_s
  exact (o1.seqStep o2).weakenBound (by omega)

private def pushUnpackAndListLoop {n : Nat} {cnf : CNF n} {d maxSz : Nat}
    (t Γ Δ : List (AC02Formula n))
    (ht_nx : (AC02Formula.andList t).hasNoXor = true)
    (ht_d : (AC02Formula.andList t).depth ≤ d)
    (hΓ_nx : ∀ x ∈ Γ, x.hasNoXor = true) (hΔ_nx : ∀ x ∈ Δ, x.hasNoXor = true)
    (hΓ_d : ∀ x ∈ Γ, x.depth ≤ d) (hΔ_d : ∀ x ∈ Δ, x.depth ≤ d)
    (hsz_bound : AC02Formula.size.sumSize t + 2 * (AC02Formula.andList t).size +
      AC02Formula.size.sumSize Γ + AC02Formula.size.sumSize Δ + 1 ≤ maxSz)
    (sfx : List (AC02Formula n)) :
    ∀ (pfx : List (AC02Formula n)), t = pfx ++ sfx →
      ∀ (b : AC0FregeBuilder cnf d maxSz) (i0 : Nat),
        ac0FregeGet (ac0FregeRun [] b.steps) i0 = some ⟨sfx ++ .andList t :: Γ, Δ⟩ →
        BOut b ⟨.andList t :: Γ, Δ⟩ (2 * sfx.length) := by
  induction sfx with
  | nil =>
      intro pfx _ b i0 hi0
      exact {
        builder := b
        idx := i0
        extra := []
        steps_eq := by simp
        extra_le := by simp
        valid_get := hi0 }
  | cons f rest ih =>
      intro pfx ht_eq b i0 hi0
      let o12 := pushUnpackAndStep t Γ Δ ht_nx ht_d hΓ_nx hΔ_nx hΓ_d hΔ_d hsz_bound
        pfx rest f ht_eq b i0 hi0
      let o3 := ih (pfx ++ [f]) (by rw [ht_eq, List.append_assoc, List.singleton_append])
        o12.builder o12.idx o12.valid_get
      exact (o12.seqStep o3).weakenBound
        (Nat.le_of_eq (by rw [List.length_cons, Nat.mul_succ, Nat.add_comm]))

private def pushUnpackAndList {n : Nat} {cnf : CNF n} {d maxSz : Nat}
    (t Γ Δ : List (AC02Formula n))
    (ht_nx : (AC02Formula.andList t).hasNoXor = true)
    (ht_d : (AC02Formula.andList t).depth ≤ d)
    (hΓ_nx : ∀ x ∈ Γ, x.hasNoXor = true) (hΔ_nx : ∀ x ∈ Δ, x.hasNoXor = true)
    (hΓ_d : ∀ x ∈ Γ, x.depth ≤ d) (hΔ_d : ∀ x ∈ Δ, x.depth ≤ d)
    (hsz_bound : AC02Formula.size.sumSize t + 2 * (AC02Formula.andList t).size +
      AC02Formula.size.sumSize Γ + AC02Formula.size.sumSize Δ + 1 ≤ maxSz)
    (b : AC0FregeBuilder cnf d maxSz) (i0 : Nat)
    (hi0 : ac0FregeGet (ac0FregeRun [] b.steps) i0 = some ⟨t ++ Γ, Δ⟩) :
    BOut b ⟨.andList t :: Γ, Δ⟩ (2 * t.length + 1) := by
  have ht_sub_d : ∀ x ∈ t, x.depth ≤ d := fun x hx =>
    Nat.le_trans (depth_mem_maxDepth_loc hx) (by dsimp only [AC02Formula.depth] at ht_d; omega)
  have ht_sub_nx : ∀ x ∈ t, x.hasNoXor = true := fun x hx =>
    List.all_eq_true.mp (hasNoXor_all_of_and_loc ht_nx) x hx
  have htail_d := mem_append_depth ht_sub_d (mem_cons_depth ht_d hΓ_d)
  have htail_nx := mem_append_hasNoXor ht_sub_nx (mem_cons_hasNoXor ht_nx hΓ_nx)
  have hst_v : (AC0FregeStep.struct i0 (t ++ .andList t :: Γ) Δ).isValid cnf
      (ac0FregeRun [] b.steps) = true := by
    dsimp only [AC0FregeStep.isValid, ac0FregeGet] at hi0 ⊢
    rw [hi0]
    simp only [Bool.and_eq_true, listSubsetBool_eq_true_iff]
    exact ⟨⟨⟨fun x hx => by
        rcases List.mem_append.mp hx with h1 | h2
        · exact List.mem_append_left _ h1
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2),
      fun _ hx => hx⟩, allNoXor_of_forall _ htail_nx⟩, allNoXor_of_forall _ hΔ_nx⟩
  have hst_d : (AC0Sequent.mk (t ++ .andList t :: Γ) Δ).depth ≤ d :=
    seq_depth_le _ Δ htail_d hΔ_d
  have hst_s : (AC0Sequent.mk (t ++ .andList t :: Γ) Δ).size ≤ maxSz := by
    dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
    rw [sumSize_append, AC02Formula.size.sumSize]
    omega
  let o1 := BOut.ofPush b (.struct i0 (t ++ .andList t :: Γ) Δ) hst_v hst_d hst_s
  let o2 := pushUnpackAndListLoop t Γ Δ ht_nx ht_d hΓ_nx hΔ_nx hΓ_d hΔ_d hsz_bound
    t [] rfl o1.builder o1.idx o1.valid_get
  exact (o1.seqStep o2).weakenBound (by omega)

/-- Propositional witness that builder `b'` extends `b` by appending steps. -/
def BuilderExtends {n : Nat} {cnf : CNF n} {d maxSz : Nat}
    (b b' : AC0FregeBuilder cnf d maxSz) : Prop :=
  ∃ ex, b'.steps = b.steps ++ ex

/-- Reflexivity of `BuilderExtends`. -/
theorem BuilderExtends.refl {n : Nat} {cnf : CNF n} {d maxSz : Nat}
    (b : AC0FregeBuilder cnf d maxSz) : BuilderExtends b b :=
  ⟨[], by simp⟩

/-- Transitivity of `BuilderExtends`. -/
theorem BuilderExtends.trans {n : Nat} {cnf : CNF n} {d maxSz : Nat}
    {b₁ b₂ b₃ : AC0FregeBuilder cnf d maxSz}
    (h12 : BuilderExtends b₁ b₂) (h23 : BuilderExtends b₂ b₃) : BuilderExtends b₁ b₃ := by
  obtain ⟨e1, h1⟩ := h12
  obtain ⟨e2, h2⟩ := h23
  exact ⟨e1 ++ e2, by rw [h2, h1, List.append_assoc]⟩

/-- Preserve any previously derived sequent across `BuilderExtends`. -/
theorem BuilderExtends.get {n : Nat} {cnf : CNF n} {d maxSz : Nat}
    {b b' : AC0FregeBuilder cnf d maxSz} (hext : BuilderExtends b b')
    {i : Nat} {S : AC0Sequent n}
    (hi : ac0FregeGet (ac0FregeRun [] b.steps) i = some S) :
    ac0FregeGet (ac0FregeRun [] b'.steps) i = some S := by
  obtain ⟨ex, hex⟩ := hext
  rw [hex]
  exact ac0FregeRun_mono_get b.steps ex i S hi

private def pushMapCollectGen {α : Type} {n : Nat} {cnf : CNF n} {d maxSz : Nat}
    (b0 : AC0FregeBuilder cnf d maxSz)
    (mkSeq : AC02Formula n → AC0Sequent n)
    (fn : α → AC02Formula n) (stepB : Nat)
    (mkBranch : (b : AC0FregeBuilder cnf d maxSz) → BuilderExtends b0 b → (x : α) →
      BOut b (mkSeq (fn x)) stepB)
    (xs : List α) :
    ∀ (b : AC0FregeBuilder cnf d maxSz), BuilderExtends b0 b →
      { p : AC0FregeBuilder cnf d maxSz × List Nat × List (AC0FregeStep n) //
        p.1.steps = b.steps ++ p.2.2 ∧
        p.2.2.length ≤ xs.length * stepB ∧
        p.2.1.length = xs.length ∧
        (∀ (k : Nat) (hk : k < xs.length),
          ac0FregeGet (ac0FregeRun [] p.1.steps) (p.2.1.getD k 0) =
            some (mkSeq (fn (xs[k]'hk)))) } := by
  induction xs with
  | nil =>
      intro b _
      exact ⟨(b, [], []), by simp⟩
  | cons x xs ih =>
      intro b hext
      have res := ih b hext
      let b1 := res.1.1
      let idxs1 := res.1.2.1
      let ex1 := res.1.2.2
      have hext1 : BuilderExtends b0 b1 := hext.trans ⟨ex1, res.2.1⟩
      let o := mkBranch b1 hext1 x
      have hex1_len : ex1.length ≤ xs.length * stepB := res.2.2.1
      refine ⟨(o.builder, o.idx :: idxs1, ex1 ++ o.extra),
        by rw [o.steps_eq, res.2.1, List.append_assoc],
        by
          rw [List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
          have := o.extra_le
          omega,
        by dsimp only [idxs1]; simp [res.2.2.2.1],
        fun k hk => ?_⟩
      cases k with
      | zero => exact o.valid_get
      | succ k' =>
          rw [o.steps_eq]
          exact ac0FregeRun_mono_get b1.steps o.extra _ _
            (res.2.2.2.2 k' (Nat.succ_lt_succ_iff.mp hk))

private def pushMapCollect {α : Type} {n : Nat} {cnf : CNF n} {d maxSz : Nat}
    (b0 : AC0FregeBuilder cnf d maxSz)
    (fn : α → AC02Formula n) (Γ Δ : List (AC02Formula n)) (stepB : Nat)
    (mkBranch : (b : AC0FregeBuilder cnf d maxSz) → BuilderExtends b0 b → (x : α) →
      BOut b ⟨fn x :: Γ, Δ⟩ stepB)
    (xs : List α) (b : AC0FregeBuilder cnf d maxSz) (hext : BuilderExtends b0 b) :=
  pushMapCollectGen b0 (fun φ => ⟨φ :: Γ, Δ⟩) fn stepB mkBranch xs b hext

private def pushMapCollectR {α : Type} {n : Nat} {cnf : CNF n} {d maxSz : Nat}
    (b0 : AC0FregeBuilder cnf d maxSz)
    (fn : α → AC02Formula n) (Γ Δ : List (AC02Formula n)) (stepB : Nat)
    (mkBranch : (b : AC0FregeBuilder cnf d maxSz) → BuilderExtends b0 b → (x : α) →
      BOut b ⟨Γ, fn x :: Δ⟩ stepB)
    (xs : List α) (b : AC0FregeBuilder cnf d maxSz) (hext : BuilderExtends b0 b) :=
  pushMapCollectGen b0 (fun φ => ⟨Γ, φ :: Δ⟩) fn stepB mkBranch xs b hext

private theorem orL_valid_of_map {α : Type} {n : Nat} {cnf : CNF n}
    (xs : List α) (fn : α → AC02Formula n) (Γ Δ : List (AC02Formula n))
    (idxs : List Nat) (steps : List (AC0FregeStep n))
    (hlen : idxs.length = xs.length)
    (hΓ_nx : ∀ x ∈ Γ, x.hasNoXor = true) (hΔ_nx : ∀ x ∈ Δ, x.hasNoXor = true)
    (hget : ∀ (k : Nat) (hk : k < xs.length),
      ac0FregeGet (ac0FregeRun [] steps) (idxs.getD k 0) = some ⟨fn (xs[k]'hk) :: Γ, Δ⟩) :
    (AC0FregeStep.orL idxs (xs.map fn) Γ Δ).isValid cnf (ac0FregeRun [] steps) = true := by
  dsimp only [AC0FregeStep.isValid]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨by rw [hlen, List.length_map], allNoXor_of_forall _ hΓ_nx⟩,
    allNoXor_of_forall _ hΔ_nx⟩, List.all_eq_true.mpr fun pr hpr => ?_⟩
  obtain ⟨k, hk, hpr_eq⟩ := List.mem_iff_getElem.mp hpr
  rw [List.length_zip, hlen, List.length_map, min_self] at hk
  have hk1 : k < idxs.length := by rw [hlen]; exact hk
  rw [List.getElem_zip] at hpr_eq
  rw [← hpr_eq, List.getElem_map]
  have hk_get := hget k hk
  dsimp only [ac0FregeGet] at hk_get
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk1, Option.getD_some] at hk_get
  exact decide_eq_true hk_get

private def pushOrCollect {α : Type} {n : Nat} {cnf : CNF n} {d maxSz : Nat}
    (fn : α → AC02Formula n) (Γ Δ : List (AC02Formula n)) (stepB : Nat)
    (hΓ_nx : ∀ x ∈ Γ, x.hasNoXor = true) (hΔ_nx : ∀ x ∈ Δ, x.hasNoXor = true)
    (hΓ_d : ∀ x ∈ Γ, x.depth ≤ d) (hΔ_d : ∀ x ∈ Δ, x.depth ≤ d)
    (xs : List α)
    (hor_d : (AC02Formula.orList (xs.map fn)).depth ≤ d)
    (hor_sz : (AC02Formula.orList (xs.map fn)).size + AC02Formula.size.sumSize Γ +
      AC02Formula.size.sumSize Δ + 1 ≤ maxSz)
    (b : AC0FregeBuilder cnf d maxSz)
    (mkBranch : (b' : AC0FregeBuilder cnf d maxSz) → BuilderExtends b b' → (x : α) →
      BOut b' ⟨fn x :: Γ, Δ⟩ stepB) :
    BOut b ⟨.orList (xs.map fn) :: Γ, Δ⟩ (xs.length * stepB + 1) := by
  have col := pushMapCollect b fn Γ Δ stepB mkBranch xs b (BuilderExtends.refl b)
  let b1 := col.1.1
  let idxs := col.1.2.1
  let ex := col.1.2.2
  have hor_v := @orL_valid_of_map _ n cnf xs fn Γ Δ idxs b1.steps col.2.2.2.1 hΓ_nx hΔ_nx col.2.2.2.2
  have hor_d' : (AC0FregeStep.orL idxs (xs.map fn) Γ Δ).sequent.depth ≤ d :=
    seq_depth_le _ Δ (mem_cons_depth hor_d hΓ_d) hΔ_d
  have hor_s' : (AC0FregeStep.orL idxs (xs.map fn) Γ Δ).sequent.size ≤ maxSz := by
    dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize]
    exact hor_sz
  let o2 := BOut.ofPush b1 (.orL idxs (xs.map fn) Γ Δ) hor_v hor_d' hor_s'
  exact {
    builder := o2.builder
    idx := o2.idx
    extra := ex ++ o2.extra
    steps_eq := by rw [o2.steps_eq, col.2.1, List.append_assoc]
    extra_le := by
      rw [List.length_append]
      have h1 : ex.length ≤ xs.length * stepB := col.2.2.1
      have h2 : o2.extra.length ≤ 1 := o2.extra_le
      clear * - h1 h2; omega
    valid_get := o2.valid_get }

/-- Depth of `xorFlat fs b` is at most `D + 2` when elements have depth `≤ D`. -/
theorem xorFlat_depth_le {n D : Nat} (fs : List (AC02Formula n)) (b : Bool)
    (h : ∀ f ∈ fs, f.depth ≤ D) : (xorFlat fs b).depth ≤ D + 2 := by
  dsimp only [xorFlat, AC02Formula.depth]
  have h1 : AC02Formula.depth.maxDepth ((xorTerms fs b).map .andList) ≤ D + 1 := by
    refine maxDepth_le_of_all _ fun φ hφ => ?_
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hφ
    dsimp only [AC02Formula.depth]
    have h2 : AC02Formula.depth.maxDepth t ≤ D := by
      refine maxDepth_le_of_all t fun x hx => ?_
      obtain ⟨f, hf, hxf | hxf⟩ := xorTerms_mem_elem ht hx
      · rw [hxf]
        exact h f hf
      · rw [hxf]
        dsimp only [AC02Formula.depth]
        exact h f hf
    omega
  omega

private theorem xorFlat_depth_le_of {n d : Nat} (hd2 : 2 ≤ d) {fs : List (AC02Formula n)} (b : Bool)
    (hfs_d : ∀ f ∈ fs, f.depth + 2 ≤ d) : (xorFlat fs b).depth ≤ d :=
  Nat.le_trans (xorFlat_depth_le fs b (D := d - 2) fun f hf => by have := hfs_d f hf; omega)
    (by omega)

/-- Eliminate a left `xorFlat` hypothesis by branching over all disjuncts in `xorTerms`. -/
def pushXorFlatElim {n : Nat} {cnf : CNF n} {d maxSz : Nat}
    (hd2 : 2 ≤ d)
    (fs Γ Δ : List (AC02Formula n)) (bBool : Bool) (stepB : Nat)
    (hfs_nx : ∀ f ∈ fs, f.hasNoXor = true)
    (hΓ_nx : ∀ x ∈ Γ, x.hasNoXor = true) (hΔ_nx : ∀ x ∈ Δ, x.hasNoXor = true)
    (hfs_d : ∀ f ∈ fs, f.depth + 2 ≤ d)
    (hΓ_d : ∀ x ∈ Γ, x.depth ≤ d) (hΔ_d : ∀ x ∈ Δ, x.depth ≤ d)
    (hsz_bound : ∀ t ∈ xorTerms fs bBool,
      AC02Formula.size.sumSize t + 2 * (AC02Formula.andList t).size +
        AC02Formula.size.sumSize Γ + AC02Formula.size.sumSize Δ + 1 ≤ maxSz)
    (hor_sz : (xorFlat fs bBool).size + AC02Formula.size.sumSize Γ +
      AC02Formula.size.sumSize Δ + 1 ≤ maxSz)
    (b : AC0FregeBuilder cnf d maxSz)
    (mkBranch : (b' : AC0FregeBuilder cnf d maxSz) → BuilderExtends b b' →
      (t : { x : List (AC02Formula n) // x ∈ xorTerms fs bBool }) →
      BOut b' ⟨t.1 ++ Γ, Δ⟩ stepB) :
    BOut b ⟨xorFlat fs bBool :: Γ, Δ⟩
      ((xorTerms fs bBool).length * (stepB + 2 * fs.length + 1) + 1) := by
  have ht_nx : ∀ (t : { x : List (AC02Formula n) // x ∈ xorTerms fs bBool }),
      (AC02Formula.andList t.1).hasNoXor = true := fun t =>
    hasNoXor_andList_of t.1 fun x hx => by
      obtain ⟨f, hf, hxf | hxf⟩ := xorTerms_mem_elem t.2 hx
      · rw [hxf]
        exact hfs_nx f hf
      · rw [hxf]
        exact hfs_nx f hf
  have ht_d : ∀ (t : { x : List (AC02Formula n) // x ∈ xorTerms fs bBool }),
      (AC02Formula.andList t.1).depth ≤ d := fun t => by
    dsimp only [AC02Formula.depth]
    have hmax : AC02Formula.depth.maxDepth t.1 ≤ d - 2 := by
      refine maxDepth_le_of_all t.1 fun x hx => ?_
      obtain ⟨f, hf, hxf | hxf⟩ := xorTerms_mem_elem t.2 hx
      · rw [hxf]
        have := hfs_d f hf
        omega
      · rw [hxf]
        dsimp only [AC02Formula.depth]
        have := hfs_d f hf
        omega
    omega
  let fn : { x : List (AC02Formula n) // x ∈ xorTerms fs bBool } → AC02Formula n :=
    fun t => AC02Formula.andList t.1
  have hmap_eq : (xorTerms fs bBool).attach.map fn = (xorTerms fs bBool).map AC02Formula.andList := by
    simp [fn]
  have hor_d : (AC02Formula.orList ((xorTerms fs bBool).attach.map fn)).depth ≤ d := by
    rw [hmap_eq]
    have h1 := xorFlat_depth_le fs bBool (D := d - 2) fun f hf => by
      have := hfs_d f hf
      omega
    dsimp only [xorFlat] at h1
    omega
  have hor_sz' : (AC02Formula.orList ((xorTerms fs bBool).attach.map fn)).size +
      AC02Formula.size.sumSize Γ + AC02Formula.size.sumSize Δ + 1 ≤ maxSz := by
    rw [hmap_eq]
    exact hor_sz
  have oCol := pushOrCollect fn Γ Δ (stepB + 2 * fs.length + 1) hΓ_nx hΔ_nx hΓ_d hΔ_d
    (xorTerms fs bBool).attach hor_d hor_sz' b fun b' hext t => by
    let o1 := mkBranch b' hext t
    let o2 := pushUnpackAndList t.1 Γ Δ (ht_nx t) (ht_d t) hΓ_nx hΔ_nx hΓ_d hΔ_d
      (hsz_bound t.1 t.2) o1.builder o1.idx o1.valid_get
    have hlen := xorTerms_mem_len t.2
    exact (o1.seqStep o2).weakenBound (by rw [hlen]; omega)
  have hseq_eq : AC02Formula.orList ((xorTerms fs bBool).attach.map fn) = xorFlat fs bBool := by
    rw [hmap_eq]
    rfl
  rw [List.length_attach, hseq_eq] at oCol
  exact oCol

/-- Push a structural weakening/permutation step onto an `AC0FregeBuilder`. -/
def pushStruct {n : Nat} {cnf : CNF n} {d maxSz : Nat}
    (Γ₁ Δ₁ Γ₂ Δ₂ : List (AC02Formula n))
    (hL : ∀ x ∈ Γ₁, x ∈ Γ₂) (hR : ∀ x ∈ Δ₁, x ∈ Δ₂)
    (hΓ₂_nx : ∀ x ∈ Γ₂, x.hasNoXor = true) (hΔ₂_nx : ∀ x ∈ Δ₂, x.hasNoXor = true)
    (hΓ₂_d : ∀ x ∈ Γ₂, x.depth ≤ d) (hΔ₂_d : ∀ x ∈ Δ₂, x.depth ≤ d)
    (hsz : AC02Formula.size.sumSize Γ₂ + AC02Formula.size.sumSize Δ₂ + 1 ≤ maxSz)
    (b : AC0FregeBuilder cnf d maxSz) (i0 : Nat)
    (hi0 : ac0FregeGet (ac0FregeRun [] b.steps) i0 = some ⟨Γ₁, Δ₁⟩) :
    BOut b ⟨Γ₂, Δ₂⟩ 1 := by
  have hv : (AC0FregeStep.struct i0 Γ₂ Δ₂).isValid cnf (ac0FregeRun [] b.steps) = true := by
    dsimp only [AC0FregeStep.isValid, ac0FregeGet] at hi0 ⊢
    rw [hi0]
    simp only [Bool.and_eq_true, listSubsetBool_eq_true_iff]
    exact ⟨⟨⟨hL, hR⟩, allNoXor_of_forall _ hΓ₂_nx⟩, allNoXor_of_forall _ hΔ₂_nx⟩
  have hd' : (AC0Sequent.mk Γ₂ Δ₂).depth ≤ d := seq_depth_le Γ₂ Δ₂ hΓ₂_d hΔ₂_d
  have hs' : (AC0Sequent.mk Γ₂ Δ₂).size ≤ maxSz := hsz
  exact BOut.ofPush b (.struct i0 Γ₂ Δ₂) hv hd' hs'

/-- Push a cut step eliminating pivot `φ` onto an `AC0FregeBuilder`. -/
def pushCut {n : Nat} {cnf : CNF n} {d maxSz : Nat}
    (φ : AC02Formula n) (Γ Δ : List (AC02Formula n))
    (hΓ_d : ∀ x ∈ Γ, x.depth ≤ d) (hΔ_d : ∀ x ∈ Δ, x.depth ≤ d)
    (hsz : AC02Formula.size.sumSize Γ + AC02Formula.size.sumSize Δ + 1 ≤ maxSz)
    (b : AC0FregeBuilder cnf d maxSz) (i1 i2 : Nat)
    (hi1 : ac0FregeGet (ac0FregeRun [] b.steps) i1 = some ⟨Γ, φ :: Δ⟩)
    (hi2 : ac0FregeGet (ac0FregeRun [] b.steps) i2 = some ⟨φ :: Γ, Δ⟩) :
    BOut b ⟨Γ, Δ⟩ 1 := by
  have hv : (AC0FregeStep.cut i1 i2 φ Γ Δ).isValid cnf (ac0FregeRun [] b.steps) = true := by
    dsimp only [AC0FregeStep.isValid, ac0FregeGet] at hi1 hi2 ⊢
    rw [Bool.and_eq_true]
    exact ⟨decide_eq_true hi1, decide_eq_true hi2⟩
  have hd' : (AC0Sequent.mk Γ Δ).depth ≤ d := seq_depth_le Γ Δ hΓ_d hΔ_d
  have hs' : (AC0Sequent.mk Γ Δ).size ≤ maxSz := hsz
  exact BOut.ofPush b (.cut i1 i2 φ Γ Δ) hv hd' hs'

/-- Push a left-negation step onto an `AC0FregeBuilder`. -/
def pushNegL {n : Nat} {cnf : CNF n} {d maxSz : Nat}
    (φ : AC02Formula n) (Γ Δ : List (AC02Formula n))
    (hφ_d : φ.depth + 1 ≤ d)
    (hΓ_d : ∀ x ∈ Γ, x.depth ≤ d) (hΔ_d : ∀ x ∈ Δ, x.depth ≤ d)
    (hsz : (AC02Formula.neg φ).size + AC02Formula.size.sumSize Γ +
      AC02Formula.size.sumSize Δ + 1 ≤ maxSz)
    (b : AC0FregeBuilder cnf d maxSz) (i0 : Nat)
    (hi0 : ac0FregeGet (ac0FregeRun [] b.steps) i0 = some ⟨Γ, φ :: Δ⟩) :
    BOut b ⟨.neg φ :: Γ, Δ⟩ 1 := by
  have hv : (AC0FregeStep.negL i0 φ Γ Δ).isValid cnf (ac0FregeRun [] b.steps) = true := by
    dsimp only [AC0FregeStep.isValid, ac0FregeGet] at hi0 ⊢
    exact decide_eq_true hi0
  have hd' : (AC0Sequent.mk (.neg φ :: Γ) Δ).depth ≤ d :=
    seq_depth_le (.neg φ :: Γ) Δ (fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx'
      · dsimp only [AC02Formula.depth]
        omega
      · exact hΓ_d x hx') hΔ_d
  have hs' : (AC0Sequent.mk (.neg φ :: Γ) Δ).size ≤ maxSz := by
    dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
    exact hsz
  exact BOut.ofPush b (.negL i0 φ Γ Δ) hv hd' hs'

/-- Push a right-negation step onto an `AC0FregeBuilder`. -/
def pushNegR {n : Nat} {cnf : CNF n} {d maxSz : Nat}
    (φ : AC02Formula n) (Γ Δ : List (AC02Formula n))
    (hφ_d : φ.depth + 1 ≤ d)
    (hΓ_d : ∀ x ∈ Γ, x.depth ≤ d) (hΔ_d : ∀ x ∈ Δ, x.depth ≤ d)
    (hsz : (AC02Formula.neg φ).size + AC02Formula.size.sumSize Γ +
      AC02Formula.size.sumSize Δ + 1 ≤ maxSz)
    (b : AC0FregeBuilder cnf d maxSz) (i0 : Nat)
    (hi0 : ac0FregeGet (ac0FregeRun [] b.steps) i0 = some ⟨φ :: Γ, Δ⟩) :
    BOut b ⟨Γ, .neg φ :: Δ⟩ 1 := by
  have hv : (AC0FregeStep.negR i0 φ Γ Δ).isValid cnf (ac0FregeRun [] b.steps) = true := by
    dsimp only [AC0FregeStep.isValid, ac0FregeGet] at hi0 ⊢
    exact decide_eq_true hi0
  have hd' : (AC0Sequent.mk Γ (.neg φ :: Δ)).depth ≤ d :=
    seq_depth_le Γ (.neg φ :: Δ) hΓ_d fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx'
      · dsimp only [AC02Formula.depth]
        omega
      · exact hΔ_d x hx'
  have hs' : (AC0Sequent.mk Γ (.neg φ :: Δ)).size ≤ maxSz := by
    dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
    omega
  exact BOut.ofPush b (.negR i0 φ Γ Δ) hv hd' hs'

/-- Push an identity axiom `⊢ x ⊢ x` onto an `AC0FregeBuilder`. -/
def pushAx {n : Nat} {cnf : CNF n} {d maxSz : Nat}
    (x : AC02Formula n) (hx_nx : x.hasNoXor = true) (hx_d : x.depth ≤ d)
    (hsz : 2 * x.size + 1 ≤ maxSz)
    (b : AC0FregeBuilder cnf d maxSz) :
    BOut b ⟨[x], [x]⟩ 1 := by
  have hv : (AC0FregeStep.ax x).isValid cnf (ac0FregeRun [] b.steps) = true := hx_nx
  have hd' : (AC0FregeStep.ax x).sequent.depth ≤ d :=
    seq_depth_le [x] [x]
      (fun _ h => by rcases List.mem_singleton.mp h; exact hx_d)
      (fun _ h => by rcases List.mem_singleton.mp h; exact hx_d)
  have hs' : (AC0FregeStep.ax x).sequent.size ≤ maxSz := by
    dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize]
    omega
  exact BOut.ofPush b (.ax x) hv hd' hs'

/-- Push `⊥ ⊢` onto an `AC0FregeBuilder`. -/
def pushConstFalseL {n : Nat} {cnf : CNF n} {d maxSz : Nat}
    (hsz : 2 ≤ maxSz) (b : AC0FregeBuilder cnf d maxSz) :
    BOut b ⟨[.const false], []⟩ 1 :=
  BOut.ofPush b .constFalseL rfl
    (seq_depth_le [.const false] []
      (fun _ h => by rcases List.mem_singleton.mp h; exact Nat.zero_le d)
      (fun _ h => by cases h))
    (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)

/-- Push `⊢ ⊤` onto an `AC0FregeBuilder`. -/
def pushConstTrueR {n : Nat} {cnf : CNF n} {d maxSz : Nat}
    (hsz : 2 ≤ maxSz) (b : AC0FregeBuilder cnf d maxSz) :
    BOut b ⟨[], [.const true]⟩ 1 :=
  BOut.ofPush b .constTrueR rfl
    (seq_depth_le [] [.const true]
      (fun _ h => by cases h)
      (fun _ h => by rcases List.mem_singleton.mp h; exact Nat.zero_le d))
    (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)

/-- Push an axiom weakened to `Γ ⊢ x :: Δ` when `x ∈ Γ`. -/
def pushAxStruct {n : Nat} {cnf : CNF n} {d maxSz : Nat}
    (x : AC02Formula n) (Γ Δ : List (AC02Formula n))
    (hx_mem : x ∈ Γ) (hx_nx : x.hasNoXor = true)
    (hΓ_nx : ∀ y ∈ Γ, y.hasNoXor = true) (hΔ_nx : ∀ y ∈ Δ, y.hasNoXor = true)
    (hΓ_d : ∀ y ∈ Γ, y.depth ≤ d) (hΔ_d : ∀ y ∈ Δ, y.depth ≤ d)
    (hax_sz : 2 * x.size + 1 ≤ maxSz)
    (hseq_sz : x.size + AC02Formula.size.sumSize Γ + AC02Formula.size.sumSize Δ + 1 ≤ maxSz)
    (b : AC0FregeBuilder cnf d maxSz) :
    BOut b ⟨Γ, x :: Δ⟩ 2 := by
  have hx_d : x.depth ≤ d := hΓ_d x hx_mem
  let o1 := pushAx x hx_nx hx_d hax_sz b
  let o2 := pushStruct [x] [x] Γ (x :: Δ)
    (fun _ hy => by rcases List.mem_singleton.mp hy; exact hx_mem)
    (fun _ hy => by rcases List.mem_singleton.mp hy; exact List.mem_cons_self)
    hΓ_nx
    (fun y hy => by rcases List.mem_cons.mp hy with rfl | hy'; exact hx_nx; exact hΔ_nx y hy')
    hΓ_d
    (fun y hy => by rcases List.mem_cons.mp hy with rfl | hy'; exact hx_d; exact hΔ_d y hy')
    (by dsimp only [AC02Formula.size.sumSize]; omega)
    o1.builder o1.idx o1.valid_get
  exact (o1.seqStep o2).weakenBound (by omega)

/-- Derive `⊢ .andList ts` by proving each conjunct and packing with `andR`. -/
def pushPackAndListWith {n : Nat} {cnf : CNF n} {d maxSz : Nat}
    (hd1 : 1 ≤ d)
    (ts Γ Δ : List (AC02Formula n)) (elemBound : Nat)
    (hts_d : ∀ x ∈ ts, x.depth + 1 ≤ d)
    (hΓ_nx : ∀ y ∈ Γ, y.hasNoXor = true) (hΔ_nx : ∀ y ∈ Δ, y.hasNoXor = true)
    (hΓ_d : ∀ y ∈ Γ, y.depth ≤ d) (hΔ_d : ∀ y ∈ Δ, y.depth ≤ d)
    (hseq_sz : (AC02Formula.andList ts).size + AC02Formula.size.sumSize Γ +
      AC02Formula.size.sumSize Δ + 1 ≤ maxSz)
    (b : AC0FregeBuilder cnf d maxSz)
    (mkElem : (b' : AC0FregeBuilder cnf d maxSz) → BuilderExtends b b' →
      (x : { y : AC02Formula n // y ∈ ts }) → BOut b' ⟨Γ, x.1 :: Δ⟩ elemBound) :
    BOut b ⟨Γ, .andList ts :: Δ⟩ (ts.length * elemBound + 1) := by
  let fn : { y : AC02Formula n // y ∈ ts } → AC02Formula n := fun x => x.1
  have hcol := pushMapCollectR b fn Γ Δ elemBound mkElem ts.attach b
    (BuilderExtends.refl b)
  let b1 := hcol.1.1
  let idxs := hcol.1.2.1
  let ex := hcol.1.2.2
  have hand_v : (AC0FregeStep.andR idxs ts Γ Δ).isValid cnf (ac0FregeRun [] b1.steps) = true := by
    dsimp only [AC0FregeStep.isValid]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨by rw [hcol.2.2.2.1, List.length_attach], allNoXor_of_forall _ hΓ_nx⟩,
      allNoXor_of_forall _ hΔ_nx⟩, List.all_eq_true.mpr fun pr hpr => ?_⟩
    obtain ⟨k, hk, hpr_eq⟩ := List.mem_iff_getElem.mp hpr
    rw [List.length_zip, hcol.2.2.2.1, List.length_attach, min_self] at hk
    have hk1 : k < idxs.length := by rw [hcol.2.2.2.1, List.length_attach]; exact hk
    have hk2 : k < ts.attach.length := by rw [List.length_attach]; exact hk
    rw [List.getElem_zip] at hpr_eq
    rw [← hpr_eq]
    have hget := hcol.2.2.2.2 k hk2
    dsimp only [ac0FregeGet, fn, b1, idxs] at hget
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk1, Option.getD_some,
      List.getElem_attach] at hget
    exact decide_eq_true hget
  have hand_d : (AC0FregeStep.andR idxs ts Γ Δ).sequent.depth ≤ d := by
    refine seq_depth_le Γ (.andList ts :: Δ) hΓ_d fun y hy => ?_
    rcases List.mem_cons.mp hy with rfl | hy'
    · dsimp only [AC02Formula.depth]
      have hmax : AC02Formula.depth.maxDepth ts ≤ d - 1 := by
        refine maxDepth_le_of_all ts fun z hz => ?_
        have := hts_d z hz
        omega
      omega
    · exact hΔ_d y hy'
  have hand_s : (AC0FregeStep.andR idxs ts Γ Δ).sequent.size ≤ maxSz := by
    dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize]
    omega
  let o2 := BOut.ofPush b1 (.andR idxs ts Γ Δ) hand_v hand_d hand_s
  exact {
    builder := o2.builder
    idx := o2.idx
    extra := ex ++ o2.extra
    steps_eq := by rw [o2.steps_eq, hcol.2.1, List.append_assoc]
    extra_le := by
      rw [List.length_append]
      have h1 : ex.length ≤ ts.attach.length * elemBound := hcol.2.2.1
      rw [List.length_attach] at h1
      have h2 : o2.extra.length ≤ 1 := o2.extra_le
      omega
    valid_get := o2.valid_get }

/-- Introduce `.orList xs` on the right by locating derived disjunct `φ ∈ xs`. -/
def pushOrRFind {n : Nat} {cnf : CNF n} {d maxSz : Nat}
    (φ : AC02Formula n) (xs Γ Δ : List (AC02Formula n))
    (hmem : φ ∈ xs)
    (hxs_nx : ∀ x ∈ xs, x.hasNoXor = true)
    (hor_d : (AC02Formula.orList xs).depth ≤ d)
    (hΓ_d : ∀ y ∈ Γ, y.depth ≤ d) (hΔ_d : ∀ y ∈ Δ, y.depth ≤ d)
    (hseq_sz : (AC02Formula.orList xs).size + AC02Formula.size.sumSize Γ +
      AC02Formula.size.sumSize Δ + 1 ≤ maxSz)
    (b : AC0FregeBuilder cnf d maxSz) (i0 : Nat)
    (hi0 : ac0FregeGet (ac0FregeRun [] b.steps) i0 = some ⟨Γ, φ :: Δ⟩) :
    BOut b ⟨Γ, .orList xs :: Δ⟩ 1 := by
  have hk_ex : ∃ k : Nat, ∃ hk : k < xs.length, xs[k]'hk = φ := List.mem_iff_getElem.mp hmem
  let k : Nat := Nat.find hk_ex
  have hk_spec : ∃ hk : k < xs.length, xs[k]'hk = φ := Nat.find_spec hk_ex
  have hk : k < xs.length := hk_spec.1
  have hgetD : xs.getD k (.const false) = φ := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
    exact hk_spec.2
  have hor_v : (AC0FregeStep.orR i0 k xs Γ Δ).isValid cnf (ac0FregeRun [] b.steps) = true := by
    dsimp only [AC0FregeStep.isValid, ac0FregeGet] at hi0 ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨hk, allNoXor_of_forall _ hxs_nx⟩, ?_⟩
    rw [hgetD]
    exact hi0
  have hor_d' : (AC0FregeStep.orR i0 k xs Γ Δ).sequent.depth ≤ d :=
    seq_depth_le Γ (.orList xs :: Δ) hΓ_d fun y hy => by
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact hor_d
      · exact hΔ_d y hy'
  have hor_s' : (AC0FregeStep.orR i0 k xs Γ Δ).sequent.size ≤ maxSz := by
    dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize]
    omega
  exact BOut.ofPush b (.orR i0 k xs Γ Δ) hor_v hor_d' hor_s'

/-- `sumSize` of any `xorTerms` disjunct is bounded by `sumSize fs + fs.length`. -/
theorem xorTerms_sumSize_le {n : Nat} :
    ∀ {fs : List (AC02Formula n)} {b : Bool} {t : List (AC02Formula n)},
      t ∈ xorTerms fs b → AC02Formula.size.sumSize t ≤ AC02Formula.size.sumSize fs + fs.length
  | [], false, _, h => by simp [xorTerms] at h; subst h; simp [AC02Formula.size.sumSize]
  | [], true, _, h => by simp [xorTerms] at h
  | f :: fs, b, _, h => by
      simp only [xorTerms, List.mem_append, List.mem_map] at h
      rcases h with ⟨t', ht', rfl⟩ | ⟨t', ht', rfl⟩
      · have ih := xorTerms_sumSize_le ht'
        simp only [AC02Formula.size.sumSize, List.length_cons]
        omega
      · have ih := xorTerms_sumSize_le ht'
        simp only [AC02Formula.size.sumSize, AC02Formula.size, List.length_cons]
        omega

private theorem sumSize_map_andList_le {n : Nat} :
    ∀ (ts : List (List (AC02Formula n))) (M : Nat),
      (∀ t ∈ ts, AC02Formula.size.sumSize t ≤ M) →
      AC02Formula.size.sumSize (ts.map .andList) ≤ ts.length * (M + 1)
  | [], _, _ => by simp [AC02Formula.size.sumSize]
  | t :: ts, M, h => by
      have ih := sumSize_map_andList_le ts M fun u hu => h u (List.mem_cons_of_mem _ hu)
      have h0 := h t List.mem_cons_self
      simp only [List.map_cons, AC02Formula.size.sumSize, AC02Formula.size, List.length_cons]
      have hmul : (ts.length + 1) * (M + 1) = ts.length * (M + 1) + (M + 1) := by
        rw [Nat.add_mul, Nat.one_mul]
      omega

/-- Exponential upper bound on the formula size of `xorFlat fs b`. -/
theorem xorFlat_size_le {n : Nat} (fs : List (AC02Formula n)) (b : Bool) :
    (xorFlat fs b).size ≤ 2 ^ fs.length * (AC02Formula.size.sumSize fs + fs.length + 1) + 1 := by
  dsimp only [xorFlat, AC02Formula.size]
  have hsum := sumSize_map_andList_le (xorTerms fs b) (AC02Formula.size.sumSize fs + fs.length)
    (fun _ ht => xorTerms_sumSize_le ht)
  have hlen := xorTerms_len_le fs b
  have hmul : (xorTerms fs b).length * (AC02Formula.size.sumSize fs + fs.length + 1) ≤
      2 ^ fs.length * (AC02Formula.size.sumSize fs + fs.length + 1) :=
    Nat.mul_le_mul_right _ hlen
  omega

private theorem xorTerms_append_mem {n : Nat} :
    ∀ {A B : List (AC02Formula n)} {bA bB : Bool} {tA tB : List (AC02Formula n)},
      tA ∈ xorTerms A bA → tB ∈ xorTerms B bB →
      tA ++ tB ∈ xorTerms (A ++ B) (xor bA bB)
  | [], B, false, bB, _, tB, hA, hB => by
      simp [xorTerms] at hA
      subst hA
      simpa using hB
  | [], _, true, _, _, _, hA, _ => by simp [xorTerms] at hA
  | f :: A, B, bA, bB, _, tB, hA, hB => by
      simp only [xorTerms, List.mem_append, List.mem_map] at hA
      rcases hA with ⟨tA', htA', rfl⟩ | ⟨tA', htA', rfl⟩
      · have ih := xorTerms_append_mem htA' hB
        simp only [List.cons_append, xorTerms, List.mem_append, List.mem_map]
        left
        refine ⟨tA' ++ tB, ?_, rfl⟩
        simpa [Bool.xor_comm, Bool.not_xor] using ih
      · have ih := xorTerms_append_mem htA' hB
        simp only [List.cons_append, xorTerms, List.mem_append, List.mem_map]
        right
        exact ⟨tA' ++ tB, ih, rfl⟩

/-- No formula equals its own negation. -/
theorem formula_ne_neg {n : Nat} (f : AC02Formula n) : f ≠ .neg f := by
  intro h
  have hs := congrArg AC02Formula.size h
  dsimp only [AC02Formula.size] at hs
  omega

/-- Decomposed occurrence of `f` or `.neg f` inside a `xorTerms` disjunct. -/
structure XorTermPos {n : Nat} (f g : AC02Formula n)
    (pfx sfx : List (AC02Formula n)) (bPos bNeg : Bool) (t : List (AC02Formula n)) where
  t1 : List (AC02Formula n)
  t2 : List (AC02Formula n)
  eq_pos : t = t1 ++ f :: t2
  len_eq : t1.length = pfx.length
  mem_g : t1 ++ g :: t2 ∈ xorTerms (pfx ++ g :: sfx) bPos
  mem_neg_g : t1 ++ .neg g :: t2 ∈ xorTerms (pfx ++ g :: sfx) bNeg

private theorem xorTerms_cons_nil {n : Nat} {h : AC02Formula n} {fs : List (AC02Formula n)}
    {b : Bool} (ht : [] ∈ xorTerms (h :: fs) b) : False := by
  simp only [xorTerms, List.mem_append, List.mem_map] at ht
  rcases ht with ⟨_, _, heq⟩ | ⟨_, _, heq⟩ <;> cases heq

private theorem xorTerms_cons_pos {n : Nat} {h x : AC02Formula n}
    {fs t' : List (AC02Formula n)} {b : Bool}
    (ht : x :: t' ∈ xorTerms (h :: fs) b) (hx : x = h) :
    t' ∈ xorTerms fs (!b) := by
  simp only [xorTerms, List.mem_append, List.mem_map] at ht
  rcases ht with ⟨u, hu, heq⟩ | ⟨_, _, heq⟩
  · cases heq; exact hu
  · cases heq; exact False.elim (formula_ne_neg h hx.symm)

private theorem xorTerms_cons_neg {n : Nat} {h x : AC02Formula n}
    {fs t' : List (AC02Formula n)} {b : Bool}
    (ht : x :: t' ∈ xorTerms (h :: fs) b) (hx : x ≠ h) :
    x = .neg h ∧ t' ∈ xorTerms fs b := by
  simp only [xorTerms, List.mem_append, List.mem_map] at ht
  rcases ht with ⟨_, _, heq⟩ | ⟨u, hu, heq⟩
  · cases heq; exact False.elim (hx rfl)
  · cases heq; exact ⟨rfl, hu⟩

private theorem xorTerms_mem_cons_left {n : Nat} {h : AC02Formula n}
    {fs t : List (AC02Formula n)} {b : Bool} (ht : t ∈ xorTerms fs (!b)) :
    h :: t ∈ xorTerms (h :: fs) b := by
  simp only [xorTerms, List.mem_append, List.mem_map]
  exact Or.inl ⟨t, ht, rfl⟩

private theorem xorTerms_mem_cons_right {n : Nat} {h : AC02Formula n}
    {fs t : List (AC02Formula n)} {b : Bool} (ht : t ∈ xorTerms fs b) :
    .neg h :: t ∈ xorTerms (h :: fs) b := by
  simp only [xorTerms, List.mem_append, List.mem_map]
  exact Or.inr ⟨t, ht, rfl⟩

private def XorTermPos.consLeft {n : Nat} {a g h : AC02Formula n}
    {pfx sfx : List (AC02Formula n)} {b1 b2 : Bool} {t' : List (AC02Formula n)}
    (r : XorTermPos a g pfx sfx (!b1) (!b2) t') :
    XorTermPos a g (h :: pfx) sfx b1 b2 (h :: t') :=
  { t1 := h :: r.t1
    t2 := r.t2
    eq_pos := congrArg (h :: ·) r.eq_pos
    len_eq := by simp [r.len_eq]
    mem_g := xorTerms_mem_cons_left r.mem_g
    mem_neg_g := xorTerms_mem_cons_left r.mem_neg_g }

private def XorTermPos.consRight {n : Nat} {a g h : AC02Formula n}
    {pfx sfx : List (AC02Formula n)} {b1 b2 : Bool} {t' : List (AC02Formula n)}
    (r : XorTermPos a g pfx sfx b1 b2 t') :
    XorTermPos a g (h :: pfx) sfx b1 b2 (.neg h :: t') :=
  { t1 := .neg h :: r.t1
    t2 := r.t2
    eq_pos := (congrArg (.neg h :: ·) r.eq_pos).trans List.cons_append.symm
    len_eq := by simp [r.len_eq]
    mem_g := xorTerms_mem_cons_right r.mem_g
    mem_neg_g := xorTerms_mem_cons_right r.mem_neg_g }

/-- Locate and replace `f` (or `.neg f`) with `g` (or `.neg g`) in a `xorTerms` disjunct. -/
def xorTermsReplaceAt {n : Nat} (f g : AC02Formula n) :
    ∀ (pfx sfx : List (AC02Formula n)) (b : Bool) (t : List (AC02Formula n)),
      t ∈ xorTerms (pfx ++ f :: sfx) b →
      XorTermPos f g pfx sfx b (!b) t ⊕ XorTermPos (.neg f) g pfx sfx (!b) b t := by
  intro pfx
  induction pfx with
  | nil =>
      intro sfx b t ht
      cases t with
      | nil => exact False.elim (xorTerms_cons_nil ht)
      | cons x t' =>
          by_cases hx : x = f
          · have ht' := xorTerms_cons_pos ht hx
            exact Sum.inl {
              t1 := []
              t2 := t'
              eq_pos := by rw [hx]; rfl
              len_eq := rfl
              mem_g := xorTerms_mem_cons_left ht'
              mem_neg_g := xorTerms_mem_cons_right ht' }
          · have hneg := xorTerms_cons_neg ht hx
            exact Sum.inr {
              t1 := []
              t2 := t'
              eq_pos := by rw [hneg.1]; rfl
              len_eq := rfl
              mem_g := xorTerms_mem_cons_left (by simpa [Bool.not_not] using hneg.2)
              mem_neg_g := xorTerms_mem_cons_right hneg.2 }
  | cons h pfx ih =>
      intro sfx b t ht
      cases t with
      | nil => exact False.elim (xorTerms_cons_nil ht)
      | cons x t' =>
          by_cases hx : x = h
          · have ht' := xorTerms_cons_pos ht hx
            rcases ih sfx (!b) t' ht' with r | r
            · exact Sum.inl (hx ▸ r.consLeft)
            · exact Sum.inr (hx ▸ r.consLeft)
          · have hneg := xorTerms_cons_neg ht hx
            rcases ih sfx b t' hneg.2 with r | r
            · exact Sum.inl (hneg.1 ▸ r.consRight)
            · exact Sum.inr (hneg.1 ▸ r.consRight)

private def antiLit {n : Nat} (l : Lit n) : AC02Formula n :=
  litToAC02 ⟨l.var, !l.sign⟩

private def antiTerm {n : Nat} (pfx : Clause n) : List (AC02Formula n) :=
  pfx.reverse.map (antiLit (n := n))

private theorem antiLit_hasNoXor {n : Nat} (l : Lit n) : (antiLit l).hasNoXor = true := by
  dsimp only [antiLit, litToAC02]
  cases !l.sign <;> rfl

private theorem antiLit_depth {n : Nat} (l : Lit n) : (antiLit l).depth ≤ 1 := by
  dsimp only [antiLit, litToAC02]
  cases !l.sign <;> simp [AC02Formula.depth]

private theorem antiLit_size {n : Nat} (l : Lit n) : (antiLit l).size ≤ 2 := by
  dsimp only [antiLit, litToAC02]
  cases !l.sign <;> simp [AC02Formula.size]

private theorem antiTerm_sumSize {n : Nat} (pfx : Clause n) :
    AC02Formula.size.sumSize (antiTerm pfx) ≤ 2 * pfx.length := by
  dsimp only [antiTerm]
  have h1 : ∀ c : Clause n, AC02Formula.size.sumSize (c.map (antiLit (n := n))) ≤ 2 * c.length := by
    intro c
    induction c with
    | nil => simp [AC02Formula.size.sumSize]
    | cons l ls ih =>
        simp only [List.map_cons, AC02Formula.size.sumSize, List.length_cons]
        have := antiLit_size l
        omega
  simpa [List.length_reverse] using h1 pfx.reverse

private theorem antiTerm_cons_var {n : Nat} (v : Fin n) (pfx : Clause n) :
    antiTerm (⟨v, false⟩ :: pfx) = antiTerm pfx ++ [.var v] := by
  simp [antiTerm, List.reverse_cons, List.map_append, antiLit, litToAC02]

private theorem antiTerm_cons_negVar {n : Nat} (v : Fin n) (pfx : Clause n) :
    antiTerm (⟨v, true⟩ :: pfx) = antiTerm pfx ++ [.neg (.var v)] := by
  simp [antiTerm, List.reverse_cons, List.map_append, antiLit, litToAC02]

private def pushAntiNegLitPair {n : Nat} {cnf : CNF n} {d maxSz : Nat}
    (hd1 : 1 ≤ d) (pfx : Clause n) (l : Lit n) (hl_mem : l ∈ pfx.reverse)
    (hsz : 2 * pfx.length + 7 ≤ maxSz)
    (b : AC0FregeBuilder cnf d maxSz) :
    BOut b ⟨litToAC02 l :: antiTerm pfx, []⟩ 3 := by
  have hx_mem : antiLit l ∈ antiTerm pfx := List.mem_map_of_mem hl_mem
  have hl_nx : (litToAC02 l).hasNoXor = true := by
    dsimp only [litToAC02]; cases l.sign <;> rfl
  have hl_d : (litToAC02 l).depth ≤ d := by
    have hle : (litToAC02 l).depth ≤ 1 := by
      dsimp only [litToAC02]
      cases l.sign
      · simp [AC02Formula.depth]
      · simp [AC02Formula.depth]
    exact Nat.le_trans hle hd1
  have hΓ_nx : ∀ y ∈ litToAC02 l :: antiTerm pfx, y.hasNoXor = true := fun y hy => by
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact hl_nx
    · obtain ⟨u, _, rfl⟩ := List.mem_map.mp hy'; exact antiLit_hasNoXor u
  have hΓ_d : ∀ y ∈ litToAC02 l :: antiTerm pfx, y.depth ≤ d := fun y hy => by
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact hl_d
    · obtain ⟨u, _, rfl⟩ := List.mem_map.mp hy'; exact Nat.le_trans (antiLit_depth u) hd1
  have h1_v : (AC0FregeStep.ax (.var l.var)).isValid cnf (ac0FregeRun [] b.steps) = true := rfl
  have h1_d : (AC0FregeStep.ax (.var l.var)).sequent.depth ≤ d :=
    seq_depth_le [.var l.var] [.var l.var]
      (fun _ h => by rcases List.mem_singleton.mp h with rfl; simp [AC02Formula.depth])
      (fun _ h => by rcases List.mem_singleton.mp h with rfl; simp [AC02Formula.depth])
  have h1_s : (AC0FregeStep.ax (.var l.var)).sequent.size ≤ maxSz := by
    dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]
    omega
  let o1 := BOut.ofPush b (.ax (.var l.var)) h1_v h1_d h1_s
  have h2_v : (AC0FregeStep.negL o1.idx (.var l.var) [.var l.var] []).isValid cnf
      (ac0FregeRun [] o1.builder.steps) = true := by
    have hget := o1.valid_get
    dsimp only [AC0FregeStep.isValid, ac0FregeGet] at hget ⊢
    exact decide_eq_true hget
  have h2_d : (AC0FregeStep.negL o1.idx (.var l.var) [.var l.var] []).sequent.depth ≤ d :=
    seq_depth_le _ [] (fun _ h => by
      rcases List.mem_cons.mp h with rfl | h'
      · dsimp only [AC02Formula.depth]
        omega
      · rcases List.mem_singleton.mp h' with rfl
        simp [AC02Formula.depth]) (fun _ h => by cases h)
  have h2_s : (AC0FregeStep.negL o1.idx (.var l.var) [.var l.var] []).sequent.size ≤ maxSz := by
    dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]
    omega
  let o2 := BOut.ofPush o1.builder (.negL o1.idx (.var l.var) [.var l.var] []) h2_v h2_d h2_s
  have hsub : ∀ z ∈ [.neg (.var l.var), .var l.var], z ∈ litToAC02 l :: antiTerm pfx := fun z hz => by
    have hpair : z = .neg (.var l.var) ∨ z = .var l.var := by
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact Or.inl rfl
      · exact Or.inr (List.mem_singleton.mp hz')
    cases hs : l.sign
    · have hlit : litToAC02 l = .neg (.var l.var) := by simp [litToAC02, hs]
      have hanti : antiLit l = .var l.var := by simp [antiLit, litToAC02, hs]
      rcases hpair with rfl | rfl
      · exact hlit ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hanti ▸ hx_mem)
    · have hlit : litToAC02 l = .var l.var := by simp [litToAC02, hs]
      have hanti : antiLit l = .neg (.var l.var) := by simp [antiLit, litToAC02, hs]
      rcases hpair with rfl | rfl
      · exact List.mem_cons_of_mem _ (hanti ▸ hx_mem)
      · exact hlit ▸ List.mem_cons_self
  have h3_v : (AC0FregeStep.struct o2.idx (litToAC02 l :: antiTerm pfx) []).isValid cnf
      (ac0FregeRun [] o2.builder.steps) = true := by
    have hget := o2.valid_get
    dsimp only [AC0FregeStep.isValid, ac0FregeGet, AC0FregeStep.sequent] at hget ⊢
    rw [hget]
    simp only [Bool.and_eq_true, listSubsetBool_eq_true_iff]
    exact ⟨⟨⟨hsub, fun _ h => by cases h⟩, allNoXor_of_forall _ hΓ_nx⟩, rfl⟩
  have h3_d : (AC0Sequent.mk (litToAC02 l :: antiTerm pfx) []).depth ≤ d :=
    seq_depth_le _ [] hΓ_d fun _ h => by cases h
  have h3_s : (AC0Sequent.mk (litToAC02 l :: antiTerm pfx) []).size ≤ maxSz := by
    dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
    have hsl : (litToAC02 l).size ≤ 2 := by dsimp only [litToAC02]; cases l.sign <;> simp [AC02Formula.size]
    have hsa := antiTerm_sumSize pfx
    omega
  let o3 := BOut.ofPush o2.builder (.struct o2.idx (litToAC02 l :: antiTerm pfx) []) h3_v h3_d h3_s
  exact (o1.seqStep (o2.seqStep o3)).weakenBound (by omega)

private theorem parityClauses_cons_extra_le (k totalLen : Nat) :
    1 + 1 + 1 + (2 ^ k * (4 * totalLen + 24) - 16 +
      (2 ^ k * (4 * totalLen + 24) - 16) + (1 + 1 + (1 + 1))) ≤
      2 ^ (k + 1) * (4 * totalLen + 24) - 16 := by
  have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by omega)
  have h1 : 16 ≤ 2 ^ k * (4 * totalLen + 24) :=
    Nat.le_trans (by omega) (Nat.mul_le_mul_right _ hpow)
  rw [Nat.pow_succ, Nat.mul_two, Nat.add_mul]
  omega

private theorem antiTerm_hasNoXor {n : Nat} (pfx : Clause n) :
    ∀ y ∈ antiTerm pfx, y.hasNoXor = true := fun y hy => by
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp hy
  exact antiLit_hasNoXor u

private theorem antiTerm_depth_le {n : Nat} (d : Nat) (hd1 : 1 ≤ d) (pfx : Clause n) :
    ∀ y ∈ antiTerm pfx, y.depth ≤ d := fun y hy => by
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp hy
  exact Nat.le_trans (antiLit_depth u) hd1

private theorem antiTerm_depth_succ_le {n d : Nat} (hd2 : 2 ≤ d) (pfx : Clause n) :
    ∀ y ∈ antiTerm pfx, y.depth + 1 ≤ d := fun y hy => by
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp hy
  exact Nat.le_trans (Nat.succ_le_succ (antiLit_depth u)) hd2

private theorem bout_get_after {n : Nat} {cnf : CNF n} {d maxSz : Nat}
    {b1 : AC0FregeBuilder cnf d maxSz} {S1 : AC0Sequent n} {k : Nat}
    (o2 : BOut b1 S1 k) {i : Nat} {S0 : AC0Sequent n}
    (hi : ac0FregeGet (ac0FregeRun [] b1.steps) i = some S0) :
    ac0FregeGet (ac0FregeRun [] o2.builder.steps) i = some S0 := by
  have hg := ac0FregeRun_mono_get b1.steps o2.extra i S0 hi
  rw [← o2.steps_eq] at hg
  exact hg

private def pushParityBaseFalse {n : Nat} {cnf : CNF n} {d maxSz : Nat}
    (hd2 : 2 ≤ d) (fs₀ : List (AC02Formula n)) (target₀ : Bool) (totalLen : Nat)
    (hfs₀_nx : ∀ f ∈ fs₀, f.hasNoXor = true)
    (hfs₀_d : ∀ f ∈ fs₀, f.depth = 0)
    (hsz : (xorFlat fs₀ target₀).size + 4 * totalLen + 12 ≤ maxSz)
    (pfx : Clause n) (hlen : pfx.length + 0 ≤ totalLen)
    (hterm : ∀ t ∈ xorTerms (([] : List (Fin n)).map .var) false,
      antiTerm pfx ++ t ∈ xorTerms fs₀ target₀)
    (b : AC0FregeBuilder cnf d maxSz) :
    BOut b ⟨antiTerm pfx, [xorFlat fs₀ target₀]⟩ (2 ^ 0 * (4 * totalLen + 24) - 16) := by
  have ht_mem : antiTerm pfx ∈ xorTerms fs₀ target₀ := by
    have h0 := hterm [] (by simp [xorTerms])
    simpa using h0
  have hΓ_nx := antiTerm_hasNoXor pfx
  have hΓ_d := antiTerm_depth_le d (by omega) pfx
  have ht_d := antiTerm_depth_succ_le hd2 pfx
  have ha := antiTerm_sumSize pfx
  have hxf_pos := xorFlat_size_pos fs₀ target₀
  have hseq_sz : (AC02Formula.andList (antiTerm pfx)).size +
      AC02Formula.size.sumSize (antiTerm pfx) +
      AC02Formula.size.sumSize ([] : List (AC02Formula n)) + 1 ≤ maxSz := by
    dsimp only [AC02Formula.size, AC02Formula.size.sumSize]
    omega
  let o1 := pushPackAndListWith (by omega) (antiTerm pfx) (antiTerm pfx) [] 2
    ht_d hΓ_nx empty_hasNoXor hΓ_d empty_depth hseq_sz b
    (fun b0 _ x => pushAxStruct x.1 (antiTerm pfx) [] x.2 (hΓ_nx _ x.2)
      hΓ_nx empty_hasNoXor hΓ_d empty_depth
      (by have hs := sumSize_mem_le (antiTerm pfx) x.2; omega)
      (by have hs := sumSize_mem_le (antiTerm pfx) x.2
          dsimp only [AC02Formula.size.sumSize]; omega) b0)
  have hxs_nx := xorTerms_andList_hasNoXor target₀ hfs₀_nx
  have hor_d := xorFlat_depth_le_of (n := n) hd2 target₀ (fun f hf => by rw [hfs₀_d f hf]; exact hd2)
  have hseq_sz2 : (xorFlat fs₀ target₀).size + AC02Formula.size.sumSize (antiTerm pfx) +
      AC02Formula.size.sumSize ([] : List (AC02Formula n)) + 1 ≤ maxSz := by
    dsimp only [AC02Formula.size.sumSize]; omega
  let o2 := pushOrRFind (.andList (antiTerm pfx)) ((xorTerms fs₀ target₀).map .andList)
    (antiTerm pfx) [] (List.mem_map_of_mem ht_mem) hxs_nx hor_d hΓ_d
    empty_depth hseq_sz2 o1.builder o1.idx o1.valid_get
  exact (o1.seqStep o2).weakenBound (by
    simp only [Nat.add_zero] at hlen
    simp only [Nat.pow_zero, Nat.one_mul, antiTerm, List.length_map, List.length_reverse]
    omega)

private def pushParityBaseTrue {n : Nat} {cnf : CNF n} {d maxSz : Nat}
    (hd2 : 2 ≤ d) (fs₀ : List (AC02Formula n)) (target₀ : Bool) (totalLen : Nat)
    (hfs₀_nx : ∀ f ∈ fs₀, f.hasNoXor = true)
    (hfs₀_d : ∀ f ∈ fs₀, f.depth = 0)
    (hsz : (xorFlat fs₀ target₀).size + 4 * totalLen + 12 ≤ maxSz)
    (pfx : Clause n) (hlen : pfx.length + 0 ≤ totalLen)
    (hsuf : ∀ c ∈ parityClausesAux [] true, pfx.reverse ++ c ∈ cnf)
    (b : AC0FregeBuilder cnf d maxSz) :
    BOut b ⟨antiTerm pfx, [xorFlat fs₀ target₀]⟩ (2 ^ 0 * (4 * totalLen + 24) - 16) := by
  have hc_mem : pfx.reverse ∈ cnf := by
    have h0 := hsuf [] (by simp [parityClausesAux])
    simpa using h0
  have hΓ_nx := antiTerm_hasNoXor pfx
  have hΓ_d := antiTerm_depth_le d (by omega) pfx
  have ha := antiTerm_sumSize pfx
  have hxf_pos := xorFlat_size_pos fs₀ target₀
  have hcol := pushMapCollect b (fun (l : { x : Lit n // x ∈ pfx.reverse }) => litToAC02 l.1)
    (antiTerm pfx) [] 3
    (fun b0 _ x => pushAntiNegLitPair (by omega) pfx x.1 x.2 (by clear * - hsz hlen hxf_pos; omega) b0)
    pfx.reverse.attach b (BuilderExtends.refl b)
  let b1 := hcol.1.1
  let idxs := hcol.1.2.1
  let ex1 := hcol.1.2.2
  have horL_v : (AC0FregeStep.orL idxs (pfx.reverse.map litToAC02) (antiTerm pfx) []).isValid cnf
      (ac0FregeRun [] b1.steps) = true := by
    have hmap : pfx.reverse.map litToAC02 = pfx.reverse.attach.map (fun l => litToAC02 l.1) :=
      List.ext_getElem (by simp) (fun i _ _ => by simp)
    rw [hmap]
    exact @orL_valid_of_map _ n cnf pfx.reverse.attach (fun l => litToAC02 l.1) (antiTerm pfx) []
      idxs b1.steps hcol.2.2.2.1 hΓ_nx empty_hasNoXor hcol.2.2.2.2
  have hcl_nx : (clauseToAC02 pfx.reverse).hasNoXor = true := by
    dsimp only [clauseToAC02]
    exact hasNoXor_orList_of _ fun y hy => by
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hy
      dsimp only [litToAC02]
      cases u.sign <;> rfl
  have hcl_d : (clauseToAC02 pfx.reverse).depth ≤ d := by
    dsimp only [clauseToAC02, AC02Formula.depth]
    have hm : AC02Formula.depth.maxDepth (pfx.reverse.map litToAC02) ≤ 1 := by
      refine maxDepth_le_of_all _ fun y hy => ?_
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hy
      dsimp only [litToAC02]
      cases u.sign <;> simp [AC02Formula.depth]
    clear * - hd2 hm; omega
  have hcl_s : (clauseToAC02 pfx.reverse).size ≤ 2 * pfx.length + 1 := by
    dsimp only [clauseToAC02, AC02Formula.size]
    have hs : ∀ c : Clause n, AC02Formula.size.sumSize (c.map litToAC02) ≤ 2 * c.length := by
      intro c
      induction c with
      | nil => simp [AC02Formula.size.sumSize]
      | cons l ls ih =>
          simp only [List.map_cons, AC02Formula.size.sumSize, List.length_cons]
          have hl : (litToAC02 l).size ≤ 2 := by
            dsimp only [litToAC02]; cases l.sign <;> simp [AC02Formula.size]
          clear * - ih hl; omega
    have := hs pfx.reverse
    rw [List.length_reverse] at this
    clear * - this; omega
  have horL_d : (AC0FregeStep.orL idxs (pfx.reverse.map litToAC02) (antiTerm pfx) []).sequent.depth ≤ d :=
    seq_depth_le _ [] (mem_cons_depth hcl_d hΓ_d) empty_depth
  have horL_s : (AC0FregeStep.orL idxs (pfx.reverse.map litToAC02) (antiTerm pfx) []).sequent.size ≤ maxSz := by
    dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize]
    change (clauseToAC02 pfx.reverse).size + AC02Formula.size.sumSize (antiTerm pfx) + 0 + 1 ≤ maxSz
    clear * - hsz hlen ha hcl_s hxf_pos; omega
  let oOrL := BOut.ofPush b1 (.orL idxs (pfx.reverse.map litToAC02) (antiTerm pfx) []) horL_v horL_d horL_s
  have hhyp_v : (AC0FregeStep.hyp pfx.reverse).isValid cnf (ac0FregeRun [] oOrL.builder.steps) = true :=
    decide_eq_true hc_mem
  have hhyp_d : (AC0FregeStep.hyp pfx.reverse).sequent.depth ≤ d :=
    seq_depth_le [] [clauseToAC02 pfx.reverse] empty_depth (mem_singleton_depth hcl_d)
  have hhyp_s : (AC0FregeStep.hyp pfx.reverse).sequent.size ≤ maxSz := by
    dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize]
    clear * - hsz hlen hcl_s hxf_pos; omega
  let oHyp := BOut.ofPush oOrL.builder (.hyp pfx.reverse) hhyp_v hhyp_d hhyp_s
  let oWk := pushStruct [] [clauseToAC02 pfx.reverse] (antiTerm pfx) [clauseToAC02 pfx.reverse]
    (fun _ h => by cases h) (fun _ h => h) hΓ_nx (mem_singleton_hasNoXor hcl_nx)
    hΓ_d (mem_singleton_depth hcl_d)
    (by dsimp only [AC02Formula.size.sumSize]; clear * - hsz hlen ha hcl_s hxf_pos; omega)
    oHyp.builder oHyp.idx oHyp.valid_get
  have hOrL_at_oWk : ac0FregeGet (ac0FregeRun [] oWk.builder.steps) oOrL.idx =
      some ⟨clauseToAC02 pfx.reverse :: antiTerm pfx, []⟩ :=
    bout_get_after oWk (bout_get_after oHyp oOrL.valid_get)
  let oCut := pushCut (clauseToAC02 pfx.reverse) (antiTerm pfx) [] hΓ_d empty_depth
    (by dsimp only [AC02Formula.size.sumSize]; clear * - hsz hlen ha hxf_pos; omega)
    oWk.builder oWk.idx oOrL.idx oWk.valid_get hOrL_at_oWk
  have hfin_nx := xorFlat_hasNoXor fs₀ target₀ hfs₀_nx
  have hfin_d := xorFlat_depth_le_of (n := n) hd2 target₀ (fun f hf => by rw [hfs₀_d f hf]; exact hd2)
  let oFin := pushStruct (antiTerm pfx) [] (antiTerm pfx) [xorFlat fs₀ target₀]
    (fun _ h => h) (fun _ h => by cases h) hΓ_nx (mem_singleton_hasNoXor hfin_nx)
    hΓ_d (mem_singleton_depth hfin_d)
    (by dsimp only [AC02Formula.size.sumSize]; clear * - hsz hlen ha; omega)
    oCut.builder oCut.idx oCut.valid_get
  let oTail := ((oOrL.seqStep oHyp).seqStep oWk).seqStep (oCut.seqStep oFin)
  exact {
    builder := oTail.builder
    idx := oTail.idx
    extra := ex1 ++ oTail.extra
    steps_eq := by rw [oTail.steps_eq]; dsimp only [b1]; rw [hcol.2.1, List.append_assoc]
    extra_le := by
      have h1 : ex1.length ≤ pfx.reverse.attach.length * 3 := hcol.2.2.1
      rw [List.length_attach, List.length_reverse] at h1
      have h2 := oTail.extra_le
      simp only [Nat.add_zero] at hlen
      simp only [List.length_append, Nat.pow_zero, Nat.one_mul]
      clear * - h1 h2 hlen; omega
    valid_get := oTail.valid_get }

private def pushParityStep {n : Nat} {cnf : CNF n} {d maxSz : Nat}
    (hd2 : 2 ≤ d) (fs₀ : List (AC02Formula n)) (target₀ : Bool) (totalLen : Nat)
    (hfs₀_nx : ∀ f ∈ fs₀, f.hasNoXor = true)
    (hfs₀_d : ∀ f ∈ fs₀, f.depth = 0)
    (hsz : (xorFlat fs₀ target₀).size + 4 * totalLen + 12 ≤ maxSz)
    (v : Fin n) (vs : List (Fin n)) (pfx : Clause n)
    (hlen : pfx.length + (v :: vs).length ≤ totalLen)
    (mkL : (b' : AC0FregeBuilder cnf d maxSz) →
      BOut b' ⟨antiTerm (⟨v, false⟩ :: pfx), [xorFlat fs₀ target₀]⟩ (2 ^ vs.length * (4 * totalLen + 24) - 16))
    (mkR : (b' : AC0FregeBuilder cnf d maxSz) →
      BOut b' ⟨antiTerm (⟨v, true⟩ :: pfx), [xorFlat fs₀ target₀]⟩ (2 ^ vs.length * (4 * totalLen + 24) - 16))
    (b : AC0FregeBuilder cnf d maxSz) :
    BOut b ⟨antiTerm pfx, [xorFlat fs₀ target₀]⟩ (2 ^ (v :: vs).length * (4 * totalLen + 24) - 16) := by
  have hΓ_nx := antiTerm_hasNoXor pfx
  have hΓ_d := antiTerm_depth_le d (by omega) pfx
  have ha := antiTerm_sumSize pfx
  have hxf_pos := xorFlat_size_pos fs₀ target₀
  have hfin_nx := xorFlat_hasNoXor fs₀ target₀ hfs₀_nx
  have hfin_d := xorFlat_depth_le_of (n := n) hd2 target₀ (fun f hf => by rw [hfs₀_d f hf]; exact hd2)
  have hvar_d : (AC02Formula.var v : AC02Formula n).depth ≤ d := by simp [AC02Formula.depth]
  have hnvar_d : (AC02Formula.neg (.var v) : AC02Formula n).depth ≤ d := by
    dsimp only [AC02Formula.depth]; omega
  let oAx := pushAx (.var v) rfl hvar_d (by simp [AC02Formula.size]; clear * - hsz hlen hxf_pos; omega) b
  let oNr := pushNegR (.var v) [] [.var v] (by simp [AC02Formula.depth]; clear * - hd2; omega)
    empty_depth (mem_singleton_depth hvar_d)
    (by dsimp only [AC02Formula.size, AC02Formula.size.sumSize]; clear * - hsz hlen hxf_pos; omega)
    oAx.builder oAx.idx oAx.valid_get
  let oLem := pushStruct [] [.neg (.var v), .var v] (antiTerm pfx)
    [.neg (.var v), .var v, xorFlat fs₀ target₀]
    (fun _ h => by cases h)
    (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact List.mem_cons_self
      · rcases List.mem_singleton.mp hz'
        exact List.mem_cons_of_mem _ List.mem_cons_self)
    hΓ_nx (mem_cons_hasNoXor rfl (mem_cons_hasNoXor rfl (mem_singleton_hasNoXor hfin_nx)))
    hΓ_d (mem_cons_depth hnvar_d (mem_cons_depth hvar_d (mem_singleton_depth hfin_d)))
    (by dsimp only [AC02Formula.size, AC02Formula.size.sumSize]; clear * - hsz hlen ha; omega)
    oNr.builder oNr.idx oNr.valid_get
  let oL := mkL oLem.builder
  let oR := mkR oL.builder
  let oWkL := pushStruct (antiTerm (⟨v, false⟩ :: pfx)) [xorFlat fs₀ target₀]
    (.var v :: antiTerm pfx) [xorFlat fs₀ target₀]
    (fun z hz => by
      rw [antiTerm_cons_var] at hz
      rcases List.mem_append.mp hz with h1 | h2
      · exact List.mem_cons_of_mem _ h1
      · rcases List.mem_singleton.mp h2; exact List.mem_cons_self)
    (fun _ h => h)
    (mem_cons_hasNoXor rfl hΓ_nx) (mem_singleton_hasNoXor hfin_nx)
    (mem_cons_depth hvar_d hΓ_d) (mem_singleton_depth hfin_d)
    (by dsimp only [AC02Formula.size, AC02Formula.size.sumSize]; clear * - hsz hlen ha; omega)
    oR.builder oL.idx (bout_get_after oR oL.valid_get)
  let oWkR := pushStruct (antiTerm (⟨v, true⟩ :: pfx)) [xorFlat fs₀ target₀]
    (.neg (.var v) :: antiTerm pfx) [.var v, xorFlat fs₀ target₀]
    (fun z hz => by
      rw [antiTerm_cons_negVar] at hz
      rcases List.mem_append.mp hz with h1 | h2
      · exact List.mem_cons_of_mem _ h1
      · rcases List.mem_singleton.mp h2; exact List.mem_cons_self)
    (fun _ h => List.mem_cons_of_mem _ h)
    (mem_cons_hasNoXor rfl hΓ_nx) (mem_cons_hasNoXor rfl (mem_singleton_hasNoXor hfin_nx))
    (mem_cons_depth hnvar_d hΓ_d) (mem_cons_depth hvar_d (mem_singleton_depth hfin_d))
    (by dsimp only [AC02Formula.size, AC02Formula.size.sumSize]; clear * - hsz hlen ha; omega)
    oWkL.builder oR.idx (bout_get_after oWkL oR.valid_get)
  have hoLem_at_oWkR := bout_get_after oWkR (bout_get_after oWkL (bout_get_after oR (bout_get_after oL oLem.valid_get)))
  let oCut1 := pushCut (.neg (.var v)) (antiTerm pfx) [.var v, xorFlat fs₀ target₀]
    hΓ_d (mem_cons_depth hvar_d (mem_singleton_depth hfin_d))
    (by dsimp only [AC02Formula.size, AC02Formula.size.sumSize]; clear * - hsz hlen ha; omega)
    oWkR.builder oLem.idx oWkR.idx hoLem_at_oWkR oWkR.valid_get
  have hoWkL_at_oCut1 := bout_get_after oCut1 (bout_get_after oWkR oWkL.valid_get)
  let oCut2 := pushCut (.var v) (antiTerm pfx) [xorFlat fs₀ target₀]
    hΓ_d (mem_singleton_depth hfin_d)
    (by dsimp only [AC02Formula.size, AC02Formula.size.sumSize]; clear * - hsz hlen ha; omega)
    oCut1.builder oCut1.idx oWkL.idx oCut1.valid_get hoWkL_at_oCut1
  exact (((oAx.seqStep oNr).seqStep oLem).seqStep
    ((oL.seqStep oR).seqStep ((oWkL.seqStep oWkR).seqStep (oCut1.seqStep oCut2)))).weakenBound
    (by simpa only [List.length_cons] using parityClauses_cons_extra_le vs.length totalLen)

private def pushXorFlatOfParityClausesAux {n : Nat} {cnf : CNF n} {d maxSz : Nat}
    (hd2 : 2 ≤ d) (fs₀ : List (AC02Formula n)) (target₀ : Bool) (totalLen : Nat)
    (hfs₀_nx : ∀ f ∈ fs₀, f.hasNoXor = true)
    (hfs₀_d : ∀ f ∈ fs₀, f.depth = 0)
    (hsz : (xorFlat fs₀ target₀).size + 4 * totalLen + 12 ≤ maxSz)
    (vs : List (Fin n)) :
    ∀ (target : Bool) (pfx : Clause n),
      pfx.length + vs.length ≤ totalLen →
      (∀ c ∈ parityClausesAux vs target, pfx.reverse ++ c ∈ cnf) →
      (∀ t ∈ xorTerms (vs.map .var) target, antiTerm pfx ++ t ∈ xorTerms fs₀ target₀) →
      (b : AC0FregeBuilder cnf d maxSz) →
      BOut b ⟨antiTerm pfx, [xorFlat fs₀ target₀]⟩ (2 ^ vs.length * (4 * totalLen + 24) - 16) := by
  induction vs with
  | nil =>
      intro target pfx hlen hsuf hterm b
      cases target with
      | false => exact pushParityBaseFalse hd2 fs₀ target₀ totalLen hfs₀_nx hfs₀_d hsz pfx hlen hterm b
      | true => exact pushParityBaseTrue hd2 fs₀ target₀ totalLen hfs₀_nx hfs₀_d hsz pfx hlen hsuf b
  | cons v vs ih =>
      intro target pfx hlen hsuf hterm b
      have hsufL : ∀ c ∈ parityClausesAux vs (!target), (⟨v, false⟩ :: pfx).reverse ++ c ∈ cnf := fun c hc => by
        rw [List.reverse_cons, List.append_assoc, List.singleton_append]
        exact hsuf (⟨v, false⟩ :: c) (by
          simp only [parityClausesAux, List.mem_append, List.mem_map]
          exact Or.inl ⟨c, hc, rfl⟩)
      have htermL : ∀ t ∈ xorTerms (vs.map .var) (!target),
          antiTerm (⟨v, false⟩ :: pfx) ++ t ∈ xorTerms fs₀ target₀ := fun t ht => by
        rw [antiTerm_cons_var, List.append_assoc, List.singleton_append]
        exact hterm (.var v :: t) (by
          simp only [List.map_cons, xorTerms, List.mem_append, List.mem_map]
          exact Or.inl ⟨t, ht, rfl⟩)
      have hsufR : ∀ c ∈ parityClausesAux vs target, (⟨v, true⟩ :: pfx).reverse ++ c ∈ cnf := fun c hc => by
        rw [List.reverse_cons, List.append_assoc, List.singleton_append]
        exact hsuf (⟨v, true⟩ :: c) (by
          simp only [parityClausesAux, List.mem_append, List.mem_map]
          exact Or.inr ⟨c, hc, rfl⟩)
      have htermR : ∀ t ∈ xorTerms (vs.map .var) target,
          antiTerm (⟨v, true⟩ :: pfx) ++ t ∈ xorTerms fs₀ target₀ := fun t ht => by
        rw [antiTerm_cons_negVar, List.append_assoc, List.singleton_append]
        exact hterm (.neg (.var v) :: t) (by
          simp only [List.map_cons, xorTerms, List.mem_append, List.mem_map]
          exact Or.inr ⟨t, ht, rfl⟩)
      have hlen' : (⟨v, false⟩ :: pfx).length + vs.length ≤ totalLen := by
        simp only [List.length_cons] at hlen ⊢; omega
      exact pushParityStep hd2 fs₀ target₀ totalLen hfs₀_nx hfs₀_d hsz v vs pfx hlen
        (ih (!target) (⟨v, false⟩ :: pfx) hlen' hsufL htermL)
        (ih target (⟨v, true⟩ :: pfx) hlen' hsufR htermR)
        b

/-- Derive `⊢ xorFlat (es.map .var) target` from the vertex parity clauses in `cnf`. -/
def pushXorFlatOfParityClauses {n : Nat} {cnf : CNF n} {d maxSz : Nat}
    (hd2 : 2 ≤ d) (es : List (Fin n)) (target : Bool)
    (hsuf : ∀ c ∈ parityClausesAux es target, c ∈ cnf)
    (hsz : (xorFlat (es.map .var) target).size + 4 * es.length + 12 ≤ maxSz)
    (b : AC0FregeBuilder cnf d maxSz) :
    BOut b ⟨[], [xorFlat (es.map .var) target]⟩ (2 ^ es.length * (4 * es.length + 24)) := by
  have hfs_nx : ∀ f ∈ es.map (AC02Formula.var (n := n)), f.hasNoXor = true := fun f hf => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hf
    rfl
  have hfs_d : ∀ f ∈ es.map (AC02Formula.var (n := n)), f.depth = 0 := fun f hf => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hf
    rfl
  exact (pushXorFlatOfParityClausesAux hd2 (es.map .var) target es.length hfs_nx hfs_d hsz
    es target [] (by simp) hsuf (fun t ht => by simpa [antiTerm] using ht) b).weakenBound (by omega)

private theorem merge_outer_bound (lenA lenB lenXA : Nat) (hla : lenXA ≤ 2 ^ lenA) :
    lenXA * (2 ^ lenB * (2 * lenA + 4 * lenB + 6) + 4 + 2 * lenA + 1) + 1 + 1 + 1 ≤
      2 ^ (lenA + lenB) * (4 * (lenA + lenB) + 12) + 8 := by
  have hpB : 1 ≤ 2 ^ lenB := Nat.one_le_pow _ _ (by omega)
  have htail : 4 + 2 * lenA + 1 ≤ 2 ^ lenB * (2 * lenA + 6) :=
    Nat.le_trans (by omega) (Nat.mul_le_mul_right _ hpB)
  have h1 : 2 ^ lenB * (2 * lenA + 4 * lenB + 6) + 4 + 2 * lenA + 1 ≤
      2 ^ lenB * (4 * (lenA + lenB) + 12) := by
    have hmulB : 2 ^ lenB * (2 * lenA + 4 * lenB + 6) +
        2 ^ lenB * (2 * lenA + 6) ≤
        2 ^ lenB * (4 * (lenA + lenB) + 12) := by
      rw [← Nat.mul_add]
      exact Nat.mul_le_mul_left _ (by omega)
    omega
  have h2 := Nat.mul_le_mul hla h1
  rw [← Nat.mul_assoc, ← Nat.pow_add] at h2
  omega

private def pushXorFlatMergeInner {n : Nat} {cnf : CNF n} {d maxSz : Nat}
    (hd2 : 2 ≤ d) (A B : List (AC02Formula n)) (bA bB : Bool)
    (hB_nx : ∀ f ∈ B, f.hasNoXor = true)
    (hA_d : ∀ f ∈ A, f.depth + 2 ≤ d) (hB_d : ∀ f ∈ B, f.depth + 2 ≤ d)
    (hAB_xs_nx : ∀ x ∈ (xorTerms (A ++ B) (xor bA bB)).map AC02Formula.andList, x.hasNoXor = true)
    (hgoal_d : (xorFlat (A ++ B) (xor bA bB)).depth ≤ d)
    (hsz_B : ∀ tA ∈ xorTerms A bA, ∀ tB ∈ xorTerms B bB,
      AC02Formula.size.sumSize tB + 2 * (AC02Formula.andList (tA ++ tB)).size +
        AC02Formula.size.sumSize tA + (xorFlat (A ++ B) (xor bA bB)).size + 10 ≤ maxSz)
    (tA : { t : List (AC02Formula n) // t ∈ xorTerms A bA })
    (htA_nx : ∀ x ∈ tA.1, x.hasNoXor = true) (htA_d : ∀ x ∈ tA.1, x.depth ≤ d)
    (b1 : AC0FregeBuilder cnf d maxSz)
    (tB : { t : List (AC02Formula n) // t ∈ xorTerms B bB }) :
    BOut b1 ⟨tB.1 ++ tA.1, [xorFlat (A ++ B) (xor bA bB)]⟩ (2 * (A.length + B.length) + 2) := by
  let goalF := xorFlat (A ++ B) (xor bA bB)
  have hmemAB : tA.1 ++ tB.1 ∈ xorTerms (A ++ B) (xor bA bB) := xorTerms_append_mem tA.2 tB.2
  have htB_nx := xorTerms_elem_hasNoXor tB.2 hB_nx
  have hΓ_nx := mem_append_hasNoXor htB_nx htA_nx
  have hΓ_d := mem_append_depth (xorTerms_elem_depth_le tB.2 hB_d) htA_d
  have hts_d := mem_append_depth_add (xorTerms_elem_depth_succ_le tA.2 hA_d)
    (xorTerms_elem_depth_succ_le tB.2 hB_d)
  have h0 := hsz_B tA.1 tA.2 tB.1 tB.2
  have h0' := h0
  rw [size_andList, sumSize_append] at h0'
  have hpk_sz : (AC02Formula.andList (tA.1 ++ tB.1)).size +
      AC02Formula.size.sumSize (tB.1 ++ tA.1) +
      AC02Formula.size.sumSize ([] : List (AC02Formula n)) + 1 ≤ maxSz := by
    dsimp only [AC02Formula.size.sumSize]
    rw [sumSize_append]
    clear * - h0; omega
  let op1 := pushPackAndListWith (by clear * - hd2; omega) (tA.1 ++ tB.1) (tB.1 ++ tA.1) [] 2
    hts_d hΓ_nx empty_hasNoXor hΓ_d empty_depth hpk_sz b1
    (fun b2 _ x => by
      have hx_mem : x.1 ∈ tB.1 ++ tA.1 := by
        rcases List.mem_append.mp x.2 with h1 | h2
        · exact List.mem_append_right _ h1
        · exact List.mem_append_left _ h2
      have hs1 := sumSize_mem_le (tA.1 ++ tB.1) x.2
      rw [sumSize_append] at hs1
      exact pushAxStruct x.1 (tB.1 ++ tA.1) [] hx_mem (hΓ_nx x.1 hx_mem)
        hΓ_nx empty_hasNoXor hΓ_d empty_depth
        (by clear * - h0' hs1; omega)
        (by dsimp only [AC02Formula.size.sumSize]; rw [sumSize_append]; clear * - h0' hs1; omega)
        b2)
  have hor_sz2 : goalF.size + AC02Formula.size.sumSize (tB.1 ++ tA.1) +
      AC02Formula.size.sumSize ([] : List (AC02Formula n)) + 1 ≤ maxSz := by
    dsimp only [goalF, AC02Formula.size, AC02Formula.size.sumSize] at h0 ⊢
    rw [sumSize_append] at h0 ⊢
    clear * - h0; omega
  let op2 := pushOrRFind (.andList (tA.1 ++ tB.1))
    ((xorTerms (A ++ B) (xor bA bB)).map .andList)
    (tB.1 ++ tA.1) [] (List.mem_map_of_mem hmemAB) hAB_xs_nx hgoal_d hΓ_d
    empty_depth hor_sz2 op1.builder op1.idx op1.valid_get
  exact (op1.seqStep op2).weakenBound (by
    have hl1 := xorTerms_mem_len tA.2
    have hl2 := xorTerms_mem_len tB.2
    rw [List.length_append, hl1, hl2]
    clear * -; omega)

/-- Merge `⊢ xorFlat A bA` and `⊢ xorFlat B bB` into `⊢ xorFlat (A ++ B) (xor bA bB)`. -/
def pushXorFlatMerge {n : Nat} {cnf : CNF n} {d maxSz : Nat}
    (hd2 : 2 ≤ d) (A B : List (AC02Formula n)) (bA bB : Bool)
    (hA_nx : ∀ f ∈ A, f.hasNoXor = true) (hB_nx : ∀ f ∈ B, f.hasNoXor = true)
    (hA_d : ∀ f ∈ A, f.depth + 2 ≤ d) (hB_d : ∀ f ∈ B, f.depth + 2 ≤ d)
    (hsz_A : ∀ tA ∈ xorTerms A bA,
      AC02Formula.size.sumSize tA + 2 * (AC02Formula.andList tA).size +
        (xorFlat B bB).size + (xorFlat (A ++ B) (xor bA bB)).size + 10 ≤ maxSz)
    (hsz_B : ∀ tA ∈ xorTerms A bA, ∀ tB ∈ xorTerms B bB,
      AC02Formula.size.sumSize tB + 2 * (AC02Formula.andList (tA ++ tB)).size +
        AC02Formula.size.sumSize tA + (xorFlat (A ++ B) (xor bA bB)).size + 10 ≤ maxSz)
    (hsz_AB : (xorFlat (A ++ B) (xor bA bB)).size + (xorFlat A bA).size + (xorFlat B bB).size + 10 ≤ maxSz)
    (b : AC0FregeBuilder cnf d maxSz) (iA iB : Nat)
    (hiA : ac0FregeGet (ac0FregeRun [] b.steps) iA = some ⟨[], [xorFlat A bA]⟩)
    (hiB : ac0FregeGet (ac0FregeRun [] b.steps) iB = some ⟨[], [xorFlat B bB]⟩) :
    BOut b ⟨[], [xorFlat (A ++ B) (xor bA bB)]⟩
      (2 ^ (A.length + B.length) * (4 * (A.length + B.length) + 12) + 8) := by
  let goalF := xorFlat (A ++ B) (xor bA bB)
  have hAB_nx := mem_append_hasNoXor hA_nx hB_nx
  have hAB_d := mem_append_depth_add hA_d hB_d
  have hgoal_nx : goalF.hasNoXor = true := xorFlat_hasNoXor (A ++ B) (xor bA bB) hAB_nx
  have hgoal_d : goalF.depth ≤ d := xorFlat_depth_le_of hd2 (xor bA bB) hAB_d
  have hAB_xs_nx := xorTerms_andList_hasNoXor (xor bA bB) hAB_nx
  have hB_nx' : (xorFlat B bB).hasNoXor = true := xorFlat_hasNoXor B bB hB_nx
  have hB_d' : (xorFlat B bB).depth ≤ d := xorFlat_depth_le_of hd2 bB hB_d
  have hA_nx' : (xorFlat A bA).hasNoXor = true := xorFlat_hasNoXor A bA hA_nx
  have hA_d' : (xorFlat A bA).depth ≤ d := xorFlat_depth_le_of hd2 bA hA_d
  have hBpos := xorFlat_size_pos B bB
  have hElimA := pushXorFlatElim hd2 A [] [goalF] bA
    (2 ^ B.length * (2 * A.length + 4 * B.length + 6) + 4)
    hA_nx empty_hasNoXor (mem_singleton_hasNoXor hgoal_nx)
    hA_d empty_depth (mem_singleton_depth hgoal_d)
    (fun tA htA => by
      have h0 := hsz_A tA htA
      dsimp only [goalF, AC02Formula.size.sumSize]
      clear * - h0 hBpos; omega)
    (by dsimp only [goalF, AC02Formula.size.sumSize]; clear * - hsz_AB hBpos; omega)
    b
    (fun b0 hext tA => by
      have hjB := hext.get hiB
      have htA_nx := xorTerms_elem_hasNoXor tA.2 hA_nx
      have htA_d := xorTerms_elem_depth_le tA.2 hA_d
      have htA0 := hsz_A tA.1 tA.2
      let oWkB := pushStruct [] [xorFlat B bB] tA.1 [xorFlat B bB, goalF]
        (fun _ h => by cases h)
        (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact List.mem_cons_self)
        htA_nx (mem_cons_hasNoXor hB_nx' (mem_singleton_hasNoXor hgoal_nx))
        htA_d (mem_cons_depth hB_d' (mem_singleton_depth hgoal_d))
        (by dsimp only [goalF, AC02Formula.size.sumSize]; clear * - htA0; omega)
        b0 iB hjB
      have hElimB := pushXorFlatElim hd2 B tA.1 [goalF] bB (2 * (A.length + B.length) + 2)
        hB_nx htA_nx (mem_singleton_hasNoXor hgoal_nx)
        hB_d htA_d (mem_singleton_depth hgoal_d)
        (fun tB htB => by
          have h0 := hsz_B tA.1 tA.2 tB htB
          dsimp only [goalF, AC02Formula.size.sumSize] at h0 ⊢
          rw [size_andList, sumSize_append] at h0
          have htb_sz := size_andList tB
          clear * - h0 htb_sz; omega)
        (by dsimp only [goalF, AC02Formula.size.sumSize]; clear * - htA0; omega)
        oWkB.builder
        (fun b1 _ tB => pushXorFlatMergeInner hd2 A B bA bB hB_nx hA_d hB_d
          hAB_xs_nx hgoal_d hsz_B tA htA_nx htA_d b1 tB)
      let oCutB := pushCut (xorFlat B bB) tA.1 [goalF] htA_d (mem_singleton_depth hgoal_d)
        (by dsimp only [goalF, AC02Formula.size.sumSize]; clear * - htA0; omega)
        hElimB.builder oWkB.idx hElimB.idx (bout_get_after hElimB oWkB.valid_get) hElimB.valid_get
      refine congrArg (fun l => AC0Sequent.mk l [goalF]) (List.append_nil tA.1).symm ▸
        ((oWkB.seqStep hElimB).seqStep oCutB).weakenBound ?_
      have hlb := xorTerms_len_le B bB
      have hmul : (xorTerms B bB).length * (2 * (A.length + B.length) + 2 + 2 * B.length + 1) ≤
          2 ^ B.length * (2 * A.length + 4 * B.length + 6) :=
        Nat.mul_le_mul hlb (by clear * -; omega)
      clear * - hmul; omega)
  let oWkA := pushStruct [] [xorFlat A bA] [] [xorFlat A bA, goalF]
    (fun _ h => by cases h)
    (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact List.mem_cons_self)
    empty_hasNoXor (mem_cons_hasNoXor hA_nx' (mem_singleton_hasNoXor hgoal_nx))
    empty_depth (mem_cons_depth hA_d' (mem_singleton_depth hgoal_d))
    (by dsimp only [goalF, AC02Formula.size.sumSize]; clear * - hsz_AB; omega)
    hElimA.builder iA (bout_get_after hElimA hiA)
  let oCutA := pushCut (xorFlat A bA) [] [goalF] empty_depth (mem_singleton_depth hgoal_d)
    (by dsimp only [goalF, AC02Formula.size.sumSize]; clear * - hsz_AB; omega)
    oWkA.builder oWkA.idx hElimA.idx oWkA.valid_get (bout_get_after oWkA hElimA.valid_get)
  exact ((hElimA.seqStep oWkA).seqStep oCutA).weakenBound
    (merge_outer_bound A.length B.length (xorTerms A bA).length (xorTerms_len_le A bA))

private def pushXorSubstOneNegB {n : Nat} {cnf : CNF n} {d maxSz : Nat}
    (A B : AC02Formula n) (t Γ₀ : List (AC02Formula n))
    (hA_nx : A.hasNoXor = true) (hB_nx : B.hasNoXor = true)
    (hΓ_nx : ∀ x ∈ Γ₀, x.hasNoXor = true)
    (hΓ_nx' : ∀ y ∈ t ++ Γ₀, y.hasNoXor = true)
    (hA_d : A.depth + 2 ≤ d) (hB_d : B.depth + 2 ≤ d)
    (hΓ_d : ∀ x ∈ Γ₀, x.depth ≤ d) (hΓ_d' : ∀ y ∈ t ++ Γ₀, y.depth ≤ d)
    (hnA_in : .neg A ∈ t ++ Γ₀)
    (hsz_b : B.size + 1 + A.size + 1 + AC02Formula.size.sumSize Γ₀ + 1 ≤ maxSz)
    (hsz_t : B.size + 1 + AC02Formula.size.sumSize t + AC02Formula.size.sumSize Γ₀ + 1 ≤ maxSz)
    (b1 : AC0FregeBuilder cnf d maxSz) (iBA : Nat)
    (hiBA : ac0FregeGet (ac0FregeRun [] b1.steps) iBA = some ⟨B :: Γ₀, [A]⟩) :
    BOut b1 ⟨t ++ Γ₀, [.neg B]⟩ 4 := by
  have hAd : A.depth ≤ d := by omega
  have hBd : B.depth ≤ d := by omega
  have hnAd : (AC02Formula.neg A).depth ≤ d := by dsimp only [AC02Formula.depth]; omega
  have hnBd : (AC02Formula.neg B).depth ≤ d := by dsimp only [AC02Formula.depth]; omega
  let s1 := pushNegL A (B :: Γ₀) [] (by omega)
    (mem_cons_depth hBd hΓ_d) empty_depth
    (by dsimp only [AC02Formula.size, AC02Formula.size.sumSize]; omega)
    b1 iBA hiBA
  let s2 := pushStruct (.neg A :: B :: Γ₀) [] (B :: .neg A :: Γ₀) []
    (fun y hy => by
      rcases List.mem_cons.mp hy with rfl | hy1
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · rcases List.mem_cons.mp hy1 with rfl | hy2
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy2))
    (fun _ h => by cases h)
    (mem_cons_hasNoXor hB_nx (mem_cons_hasNoXor hA_nx hΓ_nx)) empty_hasNoXor
    (mem_cons_depth hBd (mem_cons_depth hnAd hΓ_d)) empty_depth
    (by dsimp only [AC02Formula.size, AC02Formula.size.sumSize]; omega)
    s1.builder s1.idx s1.valid_get
  let s3 := pushNegR B (.neg A :: Γ₀) [] (by omega)
    (mem_cons_depth hnAd hΓ_d) empty_depth
    (by dsimp only [AC02Formula.size, AC02Formula.size.sumSize]; omega)
    s2.builder s2.idx s2.valid_get
  let s4 := pushStruct (.neg A :: Γ₀) [.neg B] (t ++ Γ₀) [.neg B]
    (fun y hy => by
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact hnA_in
      · exact List.mem_append_right _ hy')
    (fun _ h => h) hΓ_nx' (mem_singleton_hasNoXor hB_nx)
    hΓ_d' (mem_singleton_depth hnBd)
    (by simp only [sumSize_append, AC02Formula.size, AC02Formula.size.sumSize]; omega)
    s3.builder s3.idx s3.valid_get
  exact (((s1.seqStep s2).seqStep s3).seqStep s4).weakenBound (by omega)

private def pushXorSubstOneBranch {n : Nat} {cnf : CNF n} {d maxSz : Nat}
    (hd2 : 2 ≤ d) (fsB : List (AC02Formula n)) (bBool : Bool)
    (t Γ₀ t1 t2 : List (AC02Formula n)) (litOld litNew : AC02Formula n)
    (heq_pos : t = t1 ++ litOld :: t2)
    (ht'_mem : t1 ++ litNew :: t2 ∈ xorTerms fsB bBool)
    (hfsB_d : ∀ f ∈ fsB, f.depth + 2 ≤ d)
    (ht_nx : ∀ y ∈ t, y.hasNoXor = true)
    (hΓ_nx' : ∀ y ∈ t ++ Γ₀, y.hasNoXor = true)
    (hΓ_d' : ∀ y ∈ t ++ Γ₀, y.depth ≤ d)
    (hxsB_nx : ∀ x ∈ (xorTerms fsB bBool).map AC02Formula.andList, x.hasNoXor = true)
    (hgoal_d : (xorFlat fsB bBool).depth ≤ d)
    (hsz_pack : (AC02Formula.andList (t1 ++ litNew :: t2)).size +
      AC02Formula.size.sumSize t + AC02Formula.size.sumSize Γ₀ + 1 ≤ maxSz)
    (hsz_ax : 2 * AC02Formula.size.sumSize t + 1 ≤ maxSz)
    (hsz_axseq : 2 * AC02Formula.size.sumSize t + AC02Formula.size.sumSize Γ₀ + 1 ≤ maxSz)
    (hsz_goal : (xorFlat fsB bBool).size + AC02Formula.size.sumSize t + AC02Formula.size.sumSize Γ₀ + 1 ≤ maxSz)
    (b0 : AC0FregeBuilder cnf d maxSz)
    (mkNew : (b1 : AC0FregeBuilder cnf d maxSz) → BuilderExtends b0 b1 →
      BOut b1 ⟨t ++ Γ₀, [litNew]⟩ 4) :
    BOut b0 ⟨t ++ Γ₀, [xorFlat fsB bBool]⟩ (4 * fsB.length + 2) := by
  let t' := t1 ++ litNew :: t2
  have ht'_d := xorTerms_elem_depth_succ_le ht'_mem hfsB_d
  have hlen_t' : t'.length = fsB.length := xorTerms_mem_len ht'_mem
  let op1 := pushPackAndListWith (by omega) t' (t ++ Γ₀) [] 4
    ht'_d hΓ_nx' empty_hasNoXor hΓ_d' empty_depth
    (by dsimp only [t']
        simpa only [sumSize_append, AC02Formula.size.sumSize, Nat.add_zero, Nat.add_assoc] using hsz_pack)
    b0
    (fun b1 hext1 x => by
      by_cases hxN : x.1 = litNew
      · rw [hxN]; exact mkNew b1 hext1
      · have hx_in_t : x.1 ∈ t := by
          have hm := x.2
          dsimp only [t'] at hm
          rw [heq_pos]
          rcases List.mem_append.mp hm with h1 | h2
          · exact List.mem_append_left _ h1
          · rcases List.mem_cons.mp h2 with hxb | h3
            · exact False.elim (hxN hxb)
            · exact List.mem_append_right _ (List.mem_cons_of_mem _ h3)
        exact (pushAxStruct x.1 (t ++ Γ₀) [] (List.mem_append_left _ hx_in_t)
          (ht_nx x.1 hx_in_t) hΓ_nx' empty_hasNoXor hΓ_d' empty_depth
          (by have := sumSize_mem_le t hx_in_t; omega)
          (by have := sumSize_mem_le t hx_in_t; simp only [sumSize_append, AC02Formula.size.sumSize]; omega)
          b1).weakenBound (by omega))
  let op2 := pushOrRFind (.andList t') ((xorTerms fsB bBool).map .andList)
    (t ++ Γ₀) [] (List.mem_map_of_mem ht'_mem) hxsB_nx
    (by dsimp only [xorFlat] at hgoal_d; exact hgoal_d) hΓ_d' empty_depth
    (by dsimp only [xorFlat] at hsz_goal
        simpa only [sumSize_append, AC02Formula.size.sumSize, Nat.add_zero, Nat.add_assoc] using hsz_goal)
    op1.builder op1.idx op1.valid_get
  exact (op1.seqStep op2).weakenBound (by rw [hlen_t']; omega)

/-- Substitute equivalent formula `A ↔ B` under `Γ₀` inside `xorFlat (pfx ++ A :: sfx) b`. -/
def pushXorFlatSubstOne {n : Nat} {cnf : CNF n} {d maxSz : Nat}
    (hd2 : 2 ≤ d) (A B : AC02Formula n) (pfx sfx Γ₀ : List (AC02Formula n)) (bBool : Bool)
    (hA_nx : A.hasNoXor = true) (hB_nx : B.hasNoXor = true)
    (hp_nx : ∀ f ∈ pfx, f.hasNoXor = true) (hs_nx : ∀ f ∈ sfx, f.hasNoXor = true)
    (hΓ_nx : ∀ x ∈ Γ₀, x.hasNoXor = true)
    (hA_d : A.depth + 2 ≤ d) (hB_d : B.depth + 2 ≤ d)
    (hp_d : ∀ f ∈ pfx, f.depth + 2 ≤ d) (hs_d : ∀ f ∈ sfx, f.depth + 2 ≤ d)
    (hΓ_d : ∀ x ∈ Γ₀, x.depth ≤ d)
    (hsz_max : (xorFlat (pfx ++ A :: sfx) bBool).size + (xorFlat (pfx ++ B :: sfx) bBool).size +
      3 * (AC02Formula.size.sumSize (pfx ++ B :: sfx) + pfx.length + sfx.length + 1) +
      3 * (AC02Formula.size.sumSize (pfx ++ A :: sfx) + pfx.length + sfx.length + 1) +
      AC02Formula.size.sumSize Γ₀ + 20 ≤ maxSz)
    (b : AC0FregeBuilder cnf d maxSz) (iAB iBA : Nat)
    (hiAB : ac0FregeGet (ac0FregeRun [] b.steps) iAB = some ⟨A :: Γ₀, [B]⟩)
    (hiBA : ac0FregeGet (ac0FregeRun [] b.steps) iBA = some ⟨B :: Γ₀, [A]⟩) :
    BOut b ⟨xorFlat (pfx ++ A :: sfx) bBool :: Γ₀, [xorFlat (pfx ++ B :: sfx) bBool]⟩
      (2 ^ (pfx.length + 1 + sfx.length) * (6 * (pfx.length + 1 + sfx.length) + 8) + 2) := by
  let fsA := pfx ++ A :: sfx
  let fsB := pfx ++ B :: sfx
  let goalF := xorFlat fsB bBool
  have hsz_exp : (xorFlat fsA bBool).size + (xorFlat fsB bBool).size +
      3 * (AC02Formula.size.sumSize pfx + B.size + AC02Formula.size.sumSize sfx +
        pfx.length + sfx.length + 1) +
      3 * (AC02Formula.size.sumSize pfx + A.size + AC02Formula.size.sumSize sfx +
        pfx.length + sfx.length + 1) +
      AC02Formula.size.sumSize Γ₀ + 20 ≤ maxSz := by
    dsimp only [fsA, fsB]
    simp only [sumSize_append, AC02Formula.size.sumSize] at hsz_max ⊢
    omega
  have hfsA_nx := mem_append_hasNoXor hp_nx (mem_cons_hasNoXor hA_nx hs_nx)
  have hfsB_nx := mem_append_hasNoXor hp_nx (mem_cons_hasNoXor hB_nx hs_nx)
  have hfsA_d := mem_append_depth_add hp_d (mem_cons_depth_add hA_d hs_d)
  have hfsB_d := mem_append_depth_add hp_d (mem_cons_depth_add hB_d hs_d)
  have hgoal_nx : goalF.hasNoXor = true := xorFlat_hasNoXor fsB bBool hfsB_nx
  have hgoal_d : goalF.depth ≤ d := xorFlat_depth_le_of hd2 bBool hfsB_d
  have hxsB_nx := xorTerms_andList_hasNoXor (fs := fsB) bBool hfsB_nx
  have hlenA : fsA.length = pfx.length + 1 + sfx.length := by simp [fsA]; omega
  have hlenB : fsB.length = pfx.length + 1 + sfx.length := by simp [fsB]; omega
  have hElim := pushXorFlatElim hd2 fsA Γ₀ [goalF] bBool (4 * (pfx.length + 1 + sfx.length) + 5)
    hfsA_nx hΓ_nx (mem_singleton_hasNoXor hgoal_nx)
    hfsA_d hΓ_d (mem_singleton_depth hgoal_d)
    (fun t ht => by
      have hs := xorTerms_sumSize_le ht
      simp only [goalF, fsA, List.length_append, List.length_cons, sumSize_append,
        AC02Formula.size.sumSize, AC02Formula.size] at hs ⊢
      omega)
    (by dsimp only [goalF, fsA, fsB, AC02Formula.size.sumSize]; omega)
    b
    (fun b0 hext t => by
      have ht_nx := xorTerms_elem_hasNoXor t.2 hfsA_nx
      have hΓ_nx' := mem_append_hasNoXor ht_nx hΓ_nx
      have hΓ_d' := mem_append_depth (xorTerms_elem_depth_le t.2 hfsA_d) hΓ_d
      have hsz_t : AC02Formula.size.sumSize t.1 ≤
          AC02Formula.size.sumSize pfx + A.size + AC02Formula.size.sumSize sfx +
            pfx.length + sfx.length + 1 := by
        have hs := xorTerms_sumSize_le t.2
        simp only [fsA, List.length_append, List.length_cons, sumSize_append,
          AC02Formula.size.sumSize] at hs
        clear * - hs; omega
      match xorTermsReplaceAt A B pfx sfx bBool t.1 t.2 with
      | Sum.inl pos =>
        have hsz_t' : AC02Formula.size.sumSize pos.t1 + B.size + AC02Formula.size.sumSize pos.t2 ≤
            AC02Formula.size.sumSize pfx + B.size + AC02Formula.size.sumSize sfx +
              pfx.length + sfx.length + 1 := by
          have hs := xorTerms_sumSize_le pos.mem_g
          simp only [fsB, List.length_append, List.length_cons, sumSize_append,
            AC02Formula.size.sumSize] at hs
          clear * - hs; omega
        have hA_in : A ∈ t.1 ++ Γ₀ :=
          List.mem_append_left _ (pos.eq_pos ▸ List.mem_append_right _ List.mem_cons_self)
        exact (pushXorSubstOneBranch hd2 fsB bBool t.1 Γ₀ pos.t1 pos.t2 A B
          pos.eq_pos pos.mem_g hfsB_d ht_nx hΓ_nx' hΓ_d' hxsB_nx hgoal_d
          (by simp only [sumSize_append, AC02Formula.size, AC02Formula.size.sumSize]
              clear * - hsz_exp hsz_t hsz_t'; omega)
          (by clear * - hsz_exp hsz_t; omega) (by clear * - hsz_exp hsz_t; omega)
          (by clear * - hsz_exp hsz_t; omega)
          b0
          (fun b1 hext1 => (pushStruct (A :: Γ₀) [B] (t.1 ++ Γ₀) [B]
            (fun y hy => by
              rcases List.mem_cons.mp hy with rfl | hy'
              · exact hA_in
              · exact List.mem_append_right _ hy')
            (fun _ h => h) hΓ_nx' (mem_singleton_hasNoXor hB_nx)
            hΓ_d' (mem_singleton_depth (by clear * - hB_d; omega))
            (by simp only [sumSize_append, AC02Formula.size.sumSize]; clear * - hsz_exp hsz_t; omega)
            b1 iAB ((hext.trans hext1).get hiAB)).weakenBound (by clear * -; omega))).weakenBound
          (by rw [hlenB]; clear * -; omega)
      | Sum.inr pos =>
        have hsz_t' : AC02Formula.size.sumSize pos.t1 + (B.size + 1) + AC02Formula.size.sumSize pos.t2 ≤
            AC02Formula.size.sumSize pfx + B.size + AC02Formula.size.sumSize sfx +
              pfx.length + sfx.length + 1 := by
          have hs := xorTerms_sumSize_le pos.mem_neg_g
          simp only [fsB, List.length_append, List.length_cons, sumSize_append,
            AC02Formula.size.sumSize, AC02Formula.size] at hs
          clear * - hs; omega
        have hnA_in : .neg A ∈ t.1 ++ Γ₀ :=
          List.mem_append_left _ (pos.eq_pos ▸ List.mem_append_right _ List.mem_cons_self)
        exact (pushXorSubstOneBranch hd2 fsB bBool t.1 Γ₀ pos.t1 pos.t2 (.neg A) (.neg B)
          pos.eq_pos pos.mem_neg_g hfsB_d ht_nx hΓ_nx' hΓ_d' hxsB_nx hgoal_d
          (by simp only [sumSize_append, AC02Formula.size, AC02Formula.size.sumSize]
              clear * - hsz_exp hsz_t hsz_t'; omega)
          (by clear * - hsz_exp hsz_t; omega) (by clear * - hsz_exp hsz_t; omega)
          (by clear * - hsz_exp hsz_t; omega)
          b0
          (fun b1 hext1 => pushXorSubstOneNegB A B t.1 Γ₀ hA_nx hB_nx hΓ_nx hΓ_nx'
            hA_d hB_d hΓ_d hΓ_d' hnA_in
            (by clear * - hsz_exp; omega) (by clear * - hsz_exp hsz_t; omega)
            b1 iBA ((hext.trans hext1).get hiBA))).weakenBound
          (by rw [hlenB]; clear * -; omega))
  refine hElim.weakenBound ?_
  have hl := xorTerms_len_le fsA bBool
  rw [hlenA] at hl ⊢
  have hm := Nat.mul_le_mul hl (by omega :
    4 * (pfx.length + 1 + sfx.length) + 5 + 2 * (pfx.length + 1 + sfx.length) + 1 ≤
      6 * (pfx.length + 1 + sfx.length) + 8)
  omega

private def pushXorSubstSameAtom {n : Nat} {cnf : CNF n} {d maxSz : Nat}
    (hd1 : 1 ≤ d) (e : Fin n) (t Γ₀ : List (AC02Formula n)) (goalF : AC02Formula n)
    (hv_mem : .var e ∈ t ++ Γ₀) (hnv_mem : .neg (.var e) ∈ t ++ Γ₀)
    (hΓ_nx' : ∀ y ∈ t ++ Γ₀, y.hasNoXor = true) (hgoal_nx : goalF.hasNoXor = true)
    (hΓ_d' : ∀ y ∈ t ++ Γ₀, y.depth ≤ d) (hgoal_d : goalF.depth ≤ d)
    (hsz_ax : 3 ≤ maxSz) (hsz_nr : 4 ≤ maxSz)
    (hsz_st : AC02Formula.size.sumSize t + AC02Formula.size.sumSize Γ₀ + goalF.size + 1 ≤ maxSz)
    (b0 : AC0FregeBuilder cnf d maxSz) :
    BOut b0 ⟨t ++ Γ₀, [goalF]⟩ 3 := by
  let o1 := pushAx (.var e) rfl (by simp [AC02Formula.depth]) hsz_ax b0
  let o2 := pushNegL (.var e) [.var e] [] (by dsimp only [AC02Formula.depth]; omega)
    (fun _ h => by rcases List.mem_singleton.mp h; simp [AC02Formula.depth])
    (fun _ h => by cases h)
    (by dsimp only [AC02Formula.size, AC02Formula.size.sumSize]; omega)
    o1.builder o1.idx o1.valid_get
  let o3 := pushStruct [.neg (.var e), .var e] [] (t ++ Γ₀) [goalF]
    (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact hnv_mem
      · rcases List.mem_singleton.mp hz'; exact hv_mem)
    (fun _ h => by cases h) hΓ_nx' (fun _ h => by rcases List.mem_singleton.mp h; exact hgoal_nx)
    hΓ_d' (fun _ h => by rcases List.mem_singleton.mp h; exact hgoal_d)
    (by dsimp only [AC02Formula.size.sumSize]; rw [sumSize_append]; omega)
    o2.builder o2.idx o2.valid_get
  exact ((o1.seqStep o2).seqStep o3).weakenBound (by omega)

private def pushXorSubstConstTerm {n : Nat} {cnf : CNF n} {d maxSz : Nat}
    (hd2 : 2 ≤ d) {e : Fin n} (pfx sfx Γ₀ : List (AC02Formula n)) (bC : Bool)
    (t t1 t2 : List (AC02Formula n))
    (heq_pos : t = t1 ++ .var e :: t2 ∨ t = t1 ++ .neg (.var e) :: t2)
    (ht'_mem : t1 ++ .neg (.const false) :: t2 ∈ xorTerms (pfx ++ .const false :: sfx) bC)
    (hfsC_d : ∀ f ∈ pfx ++ .const false :: sfx, f.depth + 2 ≤ d)
    (ht_nx : ∀ y ∈ t, y.hasNoXor = true) (hΓ_nx' : ∀ y ∈ t ++ Γ₀, y.hasNoXor = true)
    (hΓ_d' : ∀ y ∈ t ++ Γ₀, y.depth ≤ d)
    (hxsC_nx : ∀ x ∈ (xorTerms (pfx ++ .const false :: sfx) bC).map AC02Formula.andList, x.hasNoXor = true)
    (hgoal_d : (xorFlat (pfx ++ .const false :: sfx) bC).depth ≤ d)
    (hsz_cf : 4 ≤ maxSz)
    (hsz_ax2 : 2 * AC02Formula.size.sumSize t + 1 ≤ maxSz)
    (hsz_axseq : 2 * AC02Formula.size.sumSize t + AC02Formula.size.sumSize Γ₀ + 1 ≤ maxSz)
    (hsz_pack : AC02Formula.size.sumSize t1 + AC02Formula.size.sumSize t2 +
      AC02Formula.size.sumSize t + AC02Formula.size.sumSize Γ₀ + 6 ≤ maxSz)
    (hsz_goal : (xorFlat (pfx ++ .const false :: sfx) bC).size +
      AC02Formula.size.sumSize t + AC02Formula.size.sumSize Γ₀ + 1 ≤ maxSz)
    (b0 : AC0FregeBuilder cnf d maxSz) :
    BOut b0 ⟨t ++ Γ₀, [xorFlat (pfx ++ .const false :: sfx) bC]⟩
      (3 * (pfx.length + 1 + sfx.length) + 4) := by
  let t' := t1 ++ .neg (.const false) :: t2
  have ht'_d : ∀ y ∈ t', y.depth + 1 ≤ d := fun y hy => by
    obtain ⟨f, hf, hxf | hxf⟩ := xorTerms_mem_elem ht'_mem hy
    · rw [hxf]; have := hfsC_d f hf; omega
    · rw [hxf]; dsimp only [AC02Formula.depth]; have := hfsC_d f hf; omega
  have hlen_t' : t'.length = pfx.length + 1 + sfx.length := by
    have h1 := xorTerms_mem_len ht'_mem
    simp only [t', List.length_append, List.length_cons] at h1 ⊢
    omega
  let op1 := pushPackAndListWith (by omega) t' (t ++ Γ₀) [] 3
    ht'_d hΓ_nx' (fun _ h => by cases h) hΓ_d' (fun _ h => by cases h)
    (by simp only [t', sumSize_append, AC02Formula.size, AC02Formula.size.sumSize]; omega)
    b0
    (fun b1 _ x => by
      by_cases hxnc : x.1 = .neg (.const false)
      · rw [hxnc]
        let s1 := pushConstFalseL (by omega) b1
        let s2 := pushNegR (.const false) [] [] (by dsimp only [AC02Formula.depth]; omega)
          (fun _ h => by cases h) (fun _ h => by cases h)
          (by simp [AC02Formula.size, AC02Formula.size.sumSize]; omega) s1.builder s1.idx s1.valid_get
        let s3 := pushStruct [] [.neg (.const false)] (t ++ Γ₀) [.neg (.const false)]
          (fun _ h => by cases h) (fun _ h => h) hΓ_nx'
          (fun _ h => by rcases List.mem_singleton.mp h; rfl)
          hΓ_d' (fun _ h => by rcases List.mem_singleton.mp h; dsimp only [AC02Formula.depth]; omega)
          (by simp only [sumSize_append, AC02Formula.size, AC02Formula.size.sumSize]; omega)
          s2.builder s2.idx s2.valid_get
        exact ((s1.seqStep s2).seqStep s3).weakenBound (by omega)
      · have hx_in_t : x.1 ∈ t := by
          have hm := x.2
          dsimp only [t'] at hm
          rcases List.mem_append.mp hm with h1 | h2
          · rcases heq_pos with heq | heq <;> rw [heq] <;> exact List.mem_append_left _ h1
          · rcases List.mem_cons.mp h2 with hxc | h3
            · exact False.elim (hxnc hxc)
            · rcases heq_pos with heq | heq <;> rw [heq] <;>
                exact List.mem_append_right _ (List.mem_cons_of_mem _ h3)
        exact (pushAxStruct x.1 (t ++ Γ₀) [] (List.mem_append_left _ hx_in_t)
          (ht_nx x.1 hx_in_t) hΓ_nx' (fun _ h => by cases h) hΓ_d' (fun _ h => by cases h)
          (by have := sumSize_mem_le t hx_in_t; omega)
          (by have := sumSize_mem_le t hx_in_t; simp only [sumSize_append, AC02Formula.size.sumSize]; omega)
          b1).weakenBound (by omega))
  let op2 := pushOrRFind (.andList t') ((xorTerms (pfx ++ .const false :: sfx) bC).map .andList)
    (t ++ Γ₀) [] (List.mem_map_of_mem ht'_mem) hxsC_nx hgoal_d hΓ_d'
    (fun _ h => by cases h)
    (by
      dsimp only [xorFlat] at hsz_goal
      simp only [sumSize_append, AC02Formula.size.sumSize]
      omega)
    op1.builder op1.idx op1.valid_get
  exact (op1.seqStep op2).weakenBound (by rw [hlen_t']; omega)

private theorem l1_fs_hasNoXor {n : Nat} {a : AC02Formula n} {pfx sfx : List (AC02Formula n)}
    (ha : a.hasNoXor = true) (hp : ∀ f ∈ pfx, f.hasNoXor = true) (hs : ∀ f ∈ sfx, f.hasNoXor = true) :
    ∀ f ∈ pfx ++ a :: sfx, f.hasNoXor = true :=
  mem_append_hasNoXor hp (mem_cons_hasNoXor ha hs)

private theorem l1_fs_depth_le {n d : Nat} {a : AC02Formula n} {pfx sfx : List (AC02Formula n)}
    (ha : a.depth + 2 ≤ d) (hp : ∀ f ∈ pfx, f.depth + 2 ≤ d) (hs : ∀ f ∈ sfx, f.depth + 2 ≤ d) :
    ∀ f ∈ pfx ++ a :: sfx, f.depth + 2 ≤ d :=
  mem_append_depth_add hp (mem_cons_depth_add ha hs)

private def pushXorL1Const {n : Nat} {cnf : CNF n} {d maxSz : Nat}
    (hd2 : 2 ≤ d) {e : Fin n} (pfx sfx Γ₀ : List (AC02Formula n)) (bBool bC : Bool)
    (t t1 t2 : List (AC02Formula n))
    (heq_pos : t = t1 ++ .var e :: t2 ∨ t = t1 ++ .neg (.var e) :: t2)
    (hmem_neg_g : t1 ++ .neg (.const false) :: t2 ∈ xorTerms (pfx ++ .const false :: sfx) bC)
    (hfsC_d : ∀ f ∈ pfx ++ .const false :: sfx, f.depth + 2 ≤ d)
    (ht_nx : ∀ y ∈ t, y.hasNoXor = true) (hΓ_nx' : ∀ y ∈ t ++ Γ₀, y.hasNoXor = true)
    (hΓ_d' : ∀ y ∈ t ++ Γ₀, y.depth ≤ d)
    (hxsC_nx : ∀ x ∈ (xorTerms (pfx ++ .const false :: sfx) bC).map AC02Formula.andList, x.hasNoXor = true)
    (hgoal_d : (xorFlat (pfx ++ .const false :: sfx) bC).depth ≤ d)
    (ht_mem : t ∈ xorTerms (pfx ++ .var e :: sfx) bBool)
    (hsz_exp : (xorFlat (pfx ++ .var e :: sfx) bBool).size +
      (xorFlat (pfx ++ .const false :: sfx) bC).size +
      3 * (AC02Formula.size.sumSize pfx + AC02Formula.size.sumSize sfx +
        pfx.length + sfx.length + 4) +
      AC02Formula.size.sumSize Γ₀ + 20 ≤ maxSz)
    (b0 : AC0FregeBuilder cnf d maxSz) :
    BOut b0 ⟨t ++ Γ₀, [xorFlat (pfx ++ .const false :: sfx) bC]⟩
      (3 * (pfx.length + 1 + sfx.length) + 5) := by
  have hs1 := xorTerms_sumSize_le hmem_neg_g
  have hs2 := xorTerms_sumSize_le ht_mem
  simp only [List.length_append, List.length_cons, sumSize_append,
    AC02Formula.size.sumSize, AC02Formula.size] at hs1 hs2
  exact (pushXorSubstConstTerm hd2 pfx sfx Γ₀ bC t t1 t2 heq_pos hmem_neg_g hfsC_d
    ht_nx hΓ_nx' hΓ_d' hxsC_nx hgoal_d
    (by omega) (by omega) (by omega) (by omega) (by omega) b0).weakenBound (by omega)

/-- Replace atom `.var e` with `.const false` at L1 under signed assumption `Γ₀`. -/
def pushXorFlatSubstAtL1 {n : Nat} {cnf : CNF n} {d maxSz : Nat}
    (hd2 : 2 ≤ d) (e : Fin n) (hsig : Bool)
    (pfx sfx Γ₀ : List (AC02Formula n)) (bBool : Bool)
    (hmemΓ : (if hsig then .var e else .neg (.var e)) ∈ Γ₀)
    (hp_nx : ∀ f ∈ pfx, f.hasNoXor = true) (hs_nx : ∀ f ∈ sfx, f.hasNoXor = true)
    (hΓ_nx : ∀ x ∈ Γ₀, x.hasNoXor = true)
    (hp_d : ∀ f ∈ pfx, f.depth + 2 ≤ d) (hs_d : ∀ f ∈ sfx, f.depth + 2 ≤ d)
    (hΓ_d : ∀ x ∈ Γ₀, x.depth ≤ d)
    (hsz_max : (xorFlat (pfx ++ .var e :: sfx) bBool).size +
      (xorFlat (pfx ++ .const false :: sfx) (xor bBool hsig)).size +
      3 * (AC02Formula.size.sumSize (pfx ++ .var e :: sfx) + pfx.length + sfx.length + 3) +
      AC02Formula.size.sumSize Γ₀ + 20 ≤ maxSz)
    (b : AC0FregeBuilder cnf d maxSz) :
    BOut b ⟨xorFlat (pfx ++ .var e :: sfx) bBool :: Γ₀,
      [xorFlat (pfx ++ .const false :: sfx) (xor bBool hsig)]⟩
      (2 ^ (pfx.length + 1 + sfx.length) * (5 * (pfx.length + 1 + sfx.length) + 8) + 2) := by
  let fsV := pfx ++ .var e :: sfx
  let fsC := pfx ++ .const false :: sfx
  let bC := xor bBool hsig
  let goalF := xorFlat fsC bC
  have hposV := xorFlat_size_pos fsV bBool
  have hsz_exp : (xorFlat (pfx ++ .var e :: sfx) bBool).size +
      (xorFlat (pfx ++ .const false :: sfx) (xor bBool hsig)).size +
      3 * (AC02Formula.size.sumSize pfx + AC02Formula.size.sumSize sfx +
        pfx.length + sfx.length + 4) +
      AC02Formula.size.sumSize Γ₀ + 20 ≤ maxSz := by
    have h0 := hsz_max
    simp only [sumSize_append, AC02Formula.size.sumSize, AC02Formula.size] at h0
    omega
  have hfsV_nx := l1_fs_hasNoXor (a := .var e) rfl hp_nx hs_nx
  have hfsC_nx := l1_fs_hasNoXor (a := .const false) rfl hp_nx hs_nx
  have hfsV_d := l1_fs_depth_le (a := .var e) (by simp [AC02Formula.depth]; exact hd2) hp_d hs_d
  have hfsC_d := l1_fs_depth_le (a := .const false) (by simp [AC02Formula.depth]; exact hd2) hp_d hs_d
  have hgoal_nx : goalF.hasNoXor = true := xorFlat_hasNoXor fsC bC hfsC_nx
  have hgoal_d : goalF.depth ≤ d := xorFlat_depth_le_of hd2 bC hfsC_d
  have hxsC_nx := xorTerms_andList_hasNoXor (fs := fsC) bC hfsC_nx
  have hlenV : fsV.length = pfx.length + 1 + sfx.length := by simp [fsV]; omega
  have hElim := pushXorFlatElim hd2 fsV Γ₀ [goalF] bBool (3 * (pfx.length + 1 + sfx.length) + 5)
    hfsV_nx hΓ_nx (mem_singleton_hasNoXor hgoal_nx)
    hfsV_d hΓ_d (mem_singleton_depth hgoal_d)
    (fun t ht => by
      have hs := xorTerms_sumSize_le ht
      simp only [goalF, fsV, fsC, bC, List.length_append, List.length_cons, sumSize_append,
        AC02Formula.size.sumSize, AC02Formula.size] at hs ⊢
      omega)
    (by dsimp only [goalF, fsV, fsC, bC, AC02Formula.size.sumSize] at hposV ⊢; omega)
    b
    (fun b0 _ t => by
      have ht_nx := xorTerms_elem_hasNoXor t.2 hfsV_nx
      have hΓ_nx' := mem_append_hasNoXor ht_nx hΓ_nx
      have hΓ_d' := mem_append_depth (xorTerms_elem_depth_le t.2 hfsV_d) hΓ_d
      have hsz_same : AC02Formula.size.sumSize t.1 + AC02Formula.size.sumSize Γ₀ + goalF.size + 1 ≤ maxSz := by
        have hs := xorTerms_sumSize_le t.2
        simp only [fsV, List.length_append, List.length_cons, sumSize_append,
          AC02Formula.size.sumSize, AC02Formula.size] at hs
        dsimp only [goalF, fsC, bC]
        clear * - hs hsz_exp; omega
      match xorTermsReplaceAt (.var e) (.const false) pfx sfx bBool t.1 t.2 with
      | Sum.inl pos =>
        cases hsig
        · exact (pushXorSubstSameAtom (by clear * - hd2; omega) e t.1 Γ₀ goalF
            (List.mem_append_left _ (pos.eq_pos ▸ List.mem_append_right _ List.mem_cons_self))
            (List.mem_append_right _ hmemΓ) hΓ_nx' hgoal_nx hΓ_d' hgoal_d
            (by clear * - hsz_exp; omega) (by clear * - hsz_exp; omega) hsz_same b0).weakenBound
            (by clear * -; omega)
        · exact pushXorL1Const hd2 pfx sfx Γ₀ bBool bC t.1 pos.t1 pos.t2 (Or.inl pos.eq_pos)
            (by simpa [bC] using pos.mem_neg_g) hfsC_d ht_nx hΓ_nx' hΓ_d' hxsC_nx hgoal_d
            t.2 hsz_exp b0
      | Sum.inr pos =>
        cases hsig
        · exact pushXorL1Const hd2 pfx sfx Γ₀ bBool bC t.1 pos.t1 pos.t2 (Or.inr pos.eq_pos)
            (by simpa [bC] using pos.mem_neg_g) hfsC_d ht_nx hΓ_nx' hΓ_d' hxsC_nx hgoal_d
            t.2 hsz_exp b0
        · exact (pushXorSubstSameAtom (by clear * - hd2; omega) e t.1 Γ₀ goalF
            (List.mem_append_right _ hmemΓ)
            (List.mem_append_left _ (pos.eq_pos ▸ List.mem_append_right _ List.mem_cons_self))
            hΓ_nx' hgoal_nx hΓ_d' hgoal_d
            (by clear * - hsz_exp; omega) (by clear * - hsz_exp; omega) hsz_same b0).weakenBound
            (by clear * -; omega))
  refine hElim.weakenBound ?_
  have hl := xorTerms_len_le fsV bBool
  rw [hlenV] at hl ⊢
  have hm := Nat.mul_le_mul hl (by omega :
    3 * (pfx.length + 1 + sfx.length) + 5 + 2 * (pfx.length + 1 + sfx.length) + 1 ≤
      5 * (pfx.length + 1 + sfx.length) + 8)
  omega

/-- Reverse substitution from `.const false` back to `.var e` at L1 under `Γ₀`. -/
def pushXorFlatSubstAtL1Bwd {n : Nat} {cnf : CNF n} {d maxSz : Nat}
    (hd2 : 2 ≤ d) (e : Fin n) (hsig : Bool)
    (pfx sfx Γ₀ : List (AC02Formula n)) (bBool : Bool)
    (hmemΓ : (if hsig then .var e else .neg (.var e)) ∈ Γ₀)
    (hp_nx : ∀ f ∈ pfx, f.hasNoXor = true) (hs_nx : ∀ f ∈ sfx, f.hasNoXor = true)
    (hΓ_nx : ∀ x ∈ Γ₀, x.hasNoXor = true)
    (hp_d : ∀ f ∈ pfx, f.depth + 2 ≤ d) (hs_d : ∀ f ∈ sfx, f.depth + 2 ≤ d)
    (hΓ_d : ∀ x ∈ Γ₀, x.depth ≤ d)
    (hsz_max : (xorFlat (pfx ++ .var e :: sfx) bBool).size +
      (xorFlat (pfx ++ .const false :: sfx) (xor bBool hsig)).size +
      3 * (AC02Formula.size.sumSize (pfx ++ .var e :: sfx) + pfx.length + sfx.length + 3) +
      AC02Formula.size.sumSize Γ₀ + 20 ≤ maxSz)
    (b : AC0FregeBuilder cnf d maxSz) :
    BOut b ⟨xorFlat (pfx ++ .const false :: sfx) (xor bBool hsig) :: Γ₀,
      [xorFlat (pfx ++ .var e :: sfx) bBool]⟩
      (2 ^ (pfx.length + 1 + sfx.length) * (5 * (pfx.length + 1 + sfx.length) + 8) + 2) := by
  let fsV := pfx ++ .var e :: sfx
  let fsC := pfx ++ .const false :: sfx
  let bC := xor bBool hsig
  let goalF := xorFlat fsV bBool
  have hposC := xorFlat_size_pos fsC bC
  have hsz_exp : (xorFlat (pfx ++ .var e :: sfx) bBool).size +
      (xorFlat (pfx ++ .const false :: sfx) (xor bBool hsig)).size +
      3 * (AC02Formula.size.sumSize pfx + AC02Formula.size.sumSize sfx +
        pfx.length + sfx.length + 4) +
      AC02Formula.size.sumSize Γ₀ + 20 ≤ maxSz := by
    have h0 := hsz_max
    simp only [sumSize_append, AC02Formula.size.sumSize, AC02Formula.size] at h0
    omega
  have hfsV_nx := l1_fs_hasNoXor (a := .var e) rfl hp_nx hs_nx
  have hfsC_nx := l1_fs_hasNoXor (a := .const false) rfl hp_nx hs_nx
  have hfsV_d := l1_fs_depth_le (a := .var e) (by simp [AC02Formula.depth]; exact hd2) hp_d hs_d
  have hfsC_d := l1_fs_depth_le (a := .const false) (by simp [AC02Formula.depth]; exact hd2) hp_d hs_d
  have hgoal_nx : goalF.hasNoXor = true := xorFlat_hasNoXor fsV bBool hfsV_nx
  have hgoal_d : goalF.depth ≤ d := xorFlat_depth_le_of hd2 bBool hfsV_d
  have hxsV_nx := xorTerms_andList_hasNoXor (fs := fsV) bBool hfsV_nx
  have hlenC : fsC.length = pfx.length + 1 + sfx.length := by simp [fsC]; omega
  have hElim := pushXorFlatElim hd2 fsC Γ₀ [goalF] bC (3 * (pfx.length + 1 + sfx.length) + 5)
    hfsC_nx hΓ_nx (mem_singleton_hasNoXor hgoal_nx)
    hfsC_d hΓ_d (mem_singleton_depth hgoal_d)
    (fun t ht => by
      have hs := xorTerms_sumSize_le ht
      simp only [goalF, fsV, fsC, bC, List.length_append, List.length_cons, sumSize_append,
        AC02Formula.size.sumSize, AC02Formula.size] at hs ⊢
      omega)
    (by dsimp only [goalF, fsV, fsC, bC, AC02Formula.size.sumSize] at hposC ⊢; omega)
    b
    (fun b0 _ t => by
      have ht_nx := xorTerms_elem_hasNoXor t.2 hfsC_nx
      have hΓ_nx' := mem_append_hasNoXor ht_nx hΓ_nx
      have hΓ_d' := mem_append_depth (xorTerms_elem_depth_le t.2 hfsC_d) hΓ_d
      match xorTermsReplaceAt (.const false) (.var e) pfx sfx bC t.1 t.2 with
      | Sum.inl pos =>
        have hcf_mem : .const false ∈ t.1 ++ Γ₀ :=
          List.mem_append_left _ (pos.eq_pos ▸ List.mem_append_right _ List.mem_cons_self)
        let o1 := pushConstFalseL (by clear * - hsz_exp; omega) b0
        let o2 := pushStruct [.const false] [] (t.1 ++ Γ₀) [goalF]
          (fun _ hz => by rcases List.mem_singleton.mp hz; exact hcf_mem)
          (fun _ h => by cases h) hΓ_nx' (mem_singleton_hasNoXor hgoal_nx)
          hΓ_d' (mem_singleton_depth hgoal_d)
          (by
            have hs := xorTerms_sumSize_le t.2
            simp only [fsC, List.length_append, List.length_cons, sumSize_append,
              AC02Formula.size.sumSize, AC02Formula.size] at hs
            dsimp only [goalF, fsV, bC, AC02Formula.size.sumSize] at hposC ⊢
            rw [sumSize_append]
            clear * - hs hsz_exp; omega)
          o1.builder o1.idx o1.valid_get
        exact (o1.seqStep o2).weakenBound (by clear * -; omega)
      | Sum.inr pos =>
        let litE := if hsig then AC02Formula.var e else AC02Formula.neg (.var e)
        let t' := pos.t1 ++ litE :: pos.t2
        have ht'_mem : t' ∈ xorTerms fsV bBool := by
          cases hsig
          · simpa [litE, t', bC, fsV] using pos.mem_neg_g
          · simpa [litE, t', bC, fsV] using pos.mem_g
        have ht'_d := xorTerms_elem_depth_succ_le ht'_mem hfsV_d
        have hlen_t' : t'.length = pfx.length + 1 + sfx.length := by
          have h1 := xorTerms_mem_len ht'_mem
          simp only [fsV, List.length_append, List.length_cons] at h1
          clear * - h1; omega
        have hsz_t' : AC02Formula.size.sumSize pos.t1 + litE.size + AC02Formula.size.sumSize pos.t2 ≤
            AC02Formula.size.sumSize pfx + AC02Formula.size.sumSize sfx + pfx.length + sfx.length + 2 := by
          have hs := xorTerms_sumSize_le ht'_mem
          simp only [t', fsV, List.length_append, List.length_cons, sumSize_append,
            AC02Formula.size.sumSize, AC02Formula.size] at hs
          clear * - hs; omega
        have hsz_t : AC02Formula.size.sumSize t.1 ≤
            AC02Formula.size.sumSize pfx + AC02Formula.size.sumSize sfx + pfx.length + sfx.length + 2 := by
          have hs := xorTerms_sumSize_le t.2
          simp only [fsC, List.length_append, List.length_cons, sumSize_append,
            AC02Formula.size.sumSize, AC02Formula.size] at hs
          clear * - hs; omega
        have hlit_nx : litE.hasNoXor = true := by dsimp only [litE]; cases hsig <;> rfl
        let op1 := pushPackAndListWith (by clear * - hd2; omega) t' (t.1 ++ Γ₀) [] 2
          ht'_d hΓ_nx' empty_hasNoXor hΓ_d' empty_depth
          (by simp only [t', sumSize_append, AC02Formula.size, AC02Formula.size.sumSize]
              clear * - hsz_exp hsz_t' hsz_t; omega)
          b0
          (fun b1 _ x => by
            by_cases hxl : x.1 = litE
            · exact pushAxStruct x.1 (t.1 ++ Γ₀) [] (by rw [hxl]; exact List.mem_append_right _ hmemΓ)
                (by rw [hxl]; exact hlit_nx)
                hΓ_nx' empty_hasNoXor hΓ_d' empty_depth
                (by rw [hxl]; dsimp only [litE]; cases hsig <;> simp [AC02Formula.size] <;>
                      clear * - hsz_exp <;> omega)
                (by rw [hxl]; dsimp only [litE]
                    simp only [sumSize_append, AC02Formula.size.sumSize]
                    have hl : (if hsig then AC02Formula.var e else AC02Formula.neg (.var e)).size ≤ 2 := by
                      cases hsig <;> simp [AC02Formula.size]
                    clear * - hl hsz_exp hsz_t; omega)
                b1
            · have hx_in_t : x.1 ∈ t.1 := by
                have hm := x.2
                dsimp only [t'] at hm
                rw [pos.eq_pos]
                rcases List.mem_append.mp hm with h1 | h2
                · exact List.mem_append_left _ h1
                · rcases List.mem_cons.mp h2 with hxc | h3
                  · exact False.elim (hxl hxc)
                  · exact List.mem_append_right _ (List.mem_cons_of_mem _ h3)
              have hs_x := sumSize_mem_le t.1 hx_in_t
              exact pushAxStruct x.1 (t.1 ++ Γ₀) [] (List.mem_append_left _ hx_in_t)
                (ht_nx x.1 hx_in_t) hΓ_nx' empty_hasNoXor hΓ_d' empty_depth
                (by clear * - hs_x hsz_exp hsz_t; omega)
                (by simp only [sumSize_append, AC02Formula.size.sumSize]
                    clear * - hs_x hsz_exp hsz_t; omega)
                b1)
        let op2 := pushOrRFind (.andList t') ((xorTerms fsV bBool).map .andList)
          (t.1 ++ Γ₀) [] (List.mem_map_of_mem ht'_mem) hxsV_nx hgoal_d hΓ_d' empty_depth
          (by dsimp only [xorFlat] at hsz_exp
              simp only [fsV, sumSize_append, AC02Formula.size.sumSize]
              clear * - hsz_exp hsz_t; omega)
          op1.builder op1.idx op1.valid_get
        exact (op1.seqStep op2).weakenBound (by rw [hlen_t']; clear * -; omega))
  refine hElim.weakenBound ?_
  have hl := xorTerms_len_le fsC bC
  rw [hlenC] at hl ⊢
  have hm := Nat.mul_le_mul hl (by omega :
    3 * (pfx.length + 1 + sfx.length) + 5 + 2 * (pfx.length + 1 + sfx.length) + 1 ≤
      5 * (pfx.length + 1 + sfx.length) + 8)
  omega

/-- Fold `xor` over a list of Booleans. -/
def xorBoolList : List Bool → Bool
  | [] => false
  | x :: xs => xor x (xorBoolList xs)

private def constTerm {n : Nat} : List (AC02Formula n) → List Bool → List (AC02Formula n)
  | [], _ => []
  | _ :: _, [] => []
  | f :: fs, b :: bs => (if b then f else .neg f) :: constTerm fs bs

private theorem constTerm_length {n : Nat} :
    ∀ (fs : List (AC02Formula n)) (bs : List Bool), bs.length = fs.length →
      (constTerm fs bs).length = fs.length
  | [], [], _ => rfl
  | _ :: fs, _ :: bs, h => by
      simp only [constTerm, List.length_cons]
      exact congrArg Nat.succ (constTerm_length fs bs (by simp at h; exact h))

private theorem constTerm_mem_xorTerms {n : Nat} :
    ∀ {fs : List (AC02Formula n)} {bs : List Bool}, bs.length = fs.length →
      constTerm fs bs ∈ xorTerms fs (xorBoolList bs)
  | [], [], _ => by simp [constTerm, xorTerms, xorBoolList]
  | f :: fs, b :: bs, h => by
      have hlen : bs.length = fs.length := by simp at h; exact h
      have ih := constTerm_mem_xorTerms hlen
      cases b
      · simp only [constTerm, Bool.false_eq_true, ite_false, xorBoolList, Bool.false_xor,
          xorTerms, List.mem_append, List.mem_map]
        right
        exact ⟨constTerm fs bs, ih, rfl⟩
      · simp only [constTerm, ite_true, xorBoolList, Bool.true_xor,
          xorTerms, List.mem_append, List.mem_map]
        left
        refine ⟨constTerm fs bs, ?_, rfl⟩
        simpa using ih

private structure XorMismatch {n : Nat} (fs : List (AC02Formula n)) (bs : List Bool)
    (hlen : bs.length = fs.length) (t : List (AC02Formula n)) where
  idx : Fin fs.length
  isNeg : Bool
  match_bool : bs[idx.1]'(by omega) = isNeg
  mem_t : (if isNeg then .neg (fs[idx.1]'idx.2) else fs[idx.1]'idx.2) ∈ t

private def findXorMismatch {n : Nat} :
    ∀ (fs : List (AC02Formula n)) (bs : List Bool) (hlen : bs.length = fs.length)
      (b : Bool) (t : List (AC02Formula n)),
      b = !(xorBoolList bs) → t ∈ xorTerms fs b → XorMismatch fs bs hlen t := by
  intro fs
  induction fs with
  | nil =>
      intro bs hlen b t hne ht
      cases bs with
      | nil =>
          dsimp only [xorBoolList] at hne
          subst hne
          simp [xorTerms] at ht
      | cons _ _ => simp at hlen
  | cons f fs ih =>
      intro bs hlen b t hne ht
      cases bs with
      | nil => simp at hlen
      | cons b0 bs =>
          have hlen' : bs.length = fs.length := by simp at hlen; exact hlen
          cases t with
          | nil => exact False.elim (xorTerms_cons_nil ht)
          | cons x t' =>
              by_cases hx : x = f
              · cases b0 with
                | false =>
                    exact {
                      idx := ⟨0, by simp⟩
                      isNeg := false
                      match_bool := rfl
                      mem_t := by simp [hx] }
                | true =>
                    have ht' := xorTerms_cons_pos ht hx
                    have hne' : (!b) = !(xorBoolList bs) := by
                      dsimp only [xorBoolList] at hne
                      rw [Bool.true_xor, Bool.not_not] at hne
                      rw [hne]
                    let m := ih bs hlen' (!b) t' hne' ht'
                    exact {
                      idx := ⟨m.idx.1 + 1, by simp [m.idx.2]⟩
                      isNeg := m.isNeg
                      match_bool := m.match_bool
                      mem_t := List.mem_cons_of_mem _ m.mem_t }
              · have hneg := xorTerms_cons_neg ht hx
                cases b0 with
                | true =>
                    exact {
                      idx := ⟨0, by simp⟩
                      isNeg := true
                      match_bool := rfl
                      mem_t := by simp [hneg.1] }
                | false =>
                    have hne' : b = !(xorBoolList bs) := by
                      dsimp only [xorBoolList] at hne
                      rw [Bool.false_xor] at hne
                      exact hne
                    let m := ih bs hlen' b t' hne' hneg.2
                    exact {
                      idx := ⟨m.idx.1 + 1, by simp [m.idx.2]⟩
                      isNeg := m.isNeg
                      match_bool := m.match_bool
                      mem_t := List.mem_cons_of_mem _ m.mem_t }

private theorem constTerm_getElem {n : Nat} :
    ∀ (fs : List (AC02Formula n)) (bs : List Bool) (j : Nat)
      (hj : j < fs.length) (hje : bs.length = fs.length) (ct : List (AC02Formula n))
      (hct : ct = constTerm fs bs),
      ct[j]'(by rw [hct, constTerm_length fs bs hje]; exact hj) =
        if bs[j]'(by omega) then fs[j]'hj else .neg (fs[j]'hj) := by
  intro fs
  induction fs with
  | nil => intro _ j hj; cases hj
  | cons f fs' ih =>
      intro bs j hj hje ct hct
      cases bs with
      | nil => simp at hje
      | cons b0 bs' =>
          cases j with
          | zero => subst hct; rfl
          | succ j' =>
              subst hct
              simp only [constTerm, List.getElem_cons_succ]
              exact ih bs' j' (Nat.succ_lt_succ_iff.mp hj) (by simp at hje; exact hje)
                (constTerm fs' bs') rfl

private def pushElimConstFalse {n : Nat} {cnf : CNF n} {d maxSz : Nat}
    (φ : AC02Formula n) (hφ_nx : φ.hasNoXor = true) (hφ_d : φ.depth ≤ d)
    (hsz : φ.size + 3 ≤ maxSz)
    (b0 : AC0FregeBuilder cnf d maxSz) (idx : Nat)
    (hidx : ac0FregeGet (ac0FregeRun [] b0.steps) idx = some ⟨[φ], [.const false]⟩) :
    BOut b0 ⟨[φ], []⟩ 3 := by
  let o1 := pushConstFalseL (by omega) b0
  let oWk := pushStruct [.const false] [] [.const false, φ] []
    (fun _ h => by rcases List.mem_singleton.mp h; exact List.mem_cons_self)
    (fun _ h => by cases h)
    (mem_cons_hasNoXor rfl (mem_singleton_hasNoXor hφ_nx)) empty_hasNoXor
    (mem_cons_depth (Nat.zero_le d) (mem_singleton_depth hφ_d)) empty_depth
    (by dsimp only [AC02Formula.size.sumSize, AC02Formula.size]; omega)
    o1.builder o1.idx o1.valid_get
  let oCut := pushCut (.const false) [φ] []
    (mem_singleton_depth hφ_d) empty_depth
    (by dsimp only [AC02Formula.size.sumSize]; omega)
    oWk.builder idx oWk.idx (bout_get_after oWk (bout_get_after o1 hidx)) oWk.valid_get
  exact ((o1.seqStep oWk).seqStep oCut).weakenBound (by omega)

private def pushElimConstTrue {n : Nat} {cnf : CNF n} {d maxSz : Nat}
    (φ : AC02Formula n) (hφ_nx : φ.hasNoXor = true) (hφ_d : φ.depth ≤ d)
    (hsz : φ.size + 3 ≤ maxSz)
    (b0 : AC0FregeBuilder cnf d maxSz) (idx : Nat)
    (hidx : ac0FregeGet (ac0FregeRun [] b0.steps) idx = some ⟨[.const true], [φ]⟩) :
    BOut b0 ⟨[], [φ]⟩ 3 := by
  let o1 := pushConstTrueR (by omega) b0
  let oWk := pushStruct [] [.const true] [] [.const true, φ]
    (fun _ h => by cases h)
    (fun _ hz => by rcases List.mem_singleton.mp hz; exact List.mem_cons_self)
    empty_hasNoXor (mem_cons_hasNoXor rfl (mem_singleton_hasNoXor hφ_nx))
    empty_depth (mem_cons_depth (Nat.zero_le d) (mem_singleton_depth hφ_d))
    (by dsimp only [AC02Formula.size.sumSize, AC02Formula.size]; omega)
    o1.builder o1.idx o1.valid_get
  let oCut := pushCut (.const true) [] [φ]
    empty_depth (mem_singleton_depth hφ_d)
    (by dsimp only [AC02Formula.size.sumSize]; omega)
    oWk.builder oWk.idx idx oWk.valid_get (bout_get_after oWk (bout_get_after o1 hidx))
  exact ((o1.seqStep oWk).seqStep oCut).weakenBound (by omega)

/-- Derive `⊢ xorFlat fs (xorBoolList bs)` from `fs[k] ↔ .const bs[k]` equivalences. -/
def pushXorFlatEvalTrue {n : Nat} {cnf : CNF n} {d maxSz : Nat}
    (hd2 : 2 ≤ d) (fs : List (AC02Formula n)) (bs : List Bool) (hlen : bs.length = fs.length)
    (hfs_nx : ∀ f ∈ fs, f.hasNoXor = true)
    (hfs_d : ∀ f ∈ fs, f.depth + 2 ≤ d)
    (hsz : (xorFlat fs (xorBoolList bs)).size + 2 * AC02Formula.size.sumSize fs + 2 * fs.length + 10 ≤ maxSz)
    (idxs : List (Nat × Nat)) (hid_len : idxs.length = fs.length)
    (b : AC0FregeBuilder cnf d maxSz)
    (hidxs : ∀ (k : Nat) (hk : k < fs.length),
      ac0FregeGet (ac0FregeRun [] b.steps) (idxs[k]'(by omega)).1 =
        some ⟨[fs[k]'hk], [.const (bs[k]'(by omega))]⟩ ∧
      ac0FregeGet (ac0FregeRun [] b.steps) (idxs[k]'(by omega)).2 =
        some ⟨[.const (bs[k]'(by omega))], [fs[k]'hk]⟩) :
    BOut b ⟨[], [xorFlat fs (xorBoolList bs)]⟩ (4 * fs.length + 2) := by
  let t := constTerm fs bs
  have ht_mem : t ∈ xorTerms fs (xorBoolList bs) := constTerm_mem_xorTerms hlen
  have ht_len : t.length = fs.length := constTerm_length fs bs hlen
  have hxs_nx := xorTerms_andList_hasNoXor (fs := fs) (xorBoolList bs) hfs_nx
  have hgoal_d : (xorFlat fs (xorBoolList bs)).depth ≤ d :=
    xorFlat_depth_le_of hd2 (xorBoolList bs) hfs_d
  have hsz_t : AC02Formula.size.sumSize t ≤ AC02Formula.size.sumSize fs + fs.length :=
    xorTerms_sumSize_le ht_mem
  let fn : Fin fs.length → AC02Formula n := fun k => t[k.1]'(by omega)
  have hcol := pushMapCollectR b fn [] [] 4
    (fun b0 hext k => by
      have hk : k.1 < fs.length := k.2
      have hpr := hidxs k.1 hk
      have hb_ex := List.getElem_mem (l := fs) hk
      have hfk_nx := hfs_nx _ hb_ex
      have hfk_d : (fs[k.1]'hk).depth + 1 ≤ d := by have := hfs_d _ hb_ex; omega
      have hfk_sz : (fs[k.1]'hk).size ≤ AC02Formula.size.sumSize fs := sumSize_mem_le fs hb_ex
      have htk := constTerm_getElem fs bs k.1 hk hlen t rfl
      dsimp only [fn]
      cases hbk : bs[k.1]'(by omega)
      · have htk' : t[k.1]'(by omega) = .neg (fs[k.1]'hk) := by simpa [t, hbk] using htk
        rw [htk']
        have hi1 : ac0FregeGet (ac0FregeRun [] b0.steps) (idxs[k.1]'(by omega)).1 =
            some ⟨[fs[k.1]'hk], [.const false]⟩ := by
          have h1 := hpr.1; rw [hbk] at h1; exact hext.get h1
        let oCut := pushElimConstFalse (fs[k.1]'hk) hfk_nx (by clear * - hfk_d; omega)
          (by clear * - hsz hfk_sz; omega)
          b0 (idxs[k.1]'(by clear * - hid_len hk; omega)).1 hi1
        let oNr := pushNegR (fs[k.1]'hk) [] [] hfk_d empty_depth empty_depth
          (by dsimp only [AC02Formula.size, AC02Formula.size.sumSize]; clear * - hsz hfk_sz; omega)
          oCut.builder oCut.idx oCut.valid_get
        exact (oCut.seqStep oNr).weakenBound (by clear * -; omega)
      · have htk' : t[k.1]'(by omega) = fs[k.1]'hk := by simpa [t, hbk] using htk
        rw [htk']
        have hi2 : ac0FregeGet (ac0FregeRun [] b0.steps) (idxs[k.1]'(by omega)).2 =
            some ⟨[.const true], [fs[k.1]'hk]⟩ := by
          have h2 := hpr.2; rw [hbk] at h2; exact hext.get h2
        exact (pushElimConstTrue (fs[k.1]'hk) hfk_nx (by clear * - hfk_d; omega)
          (by clear * - hsz hfk_sz; omega)
          b0 (idxs[k.1]'(by clear * - hid_len hk; omega)).2 hi2).weakenBound (by clear * -; omega))
    (List.finRange fs.length) b (BuilderExtends.refl b)
  let b1 := hcol.1.1
  let idxsR := hcol.1.2.1
  let ex1 := hcol.1.2.2
  have hand_v : (AC0FregeStep.andR idxsR t [] []).isValid cnf (ac0FregeRun [] b1.steps) = true := by
    dsimp only [AC0FregeStep.isValid]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨by rw [hcol.2.2.2.1, List.length_finRange, ht_len], rfl⟩, rfl⟩,
      List.all_eq_true.mpr fun pr hpr => ?_⟩
    obtain ⟨k, hk, hpr_eq⟩ := List.mem_iff_getElem.mp hpr
    rw [List.length_zip, hcol.2.2.2.1, List.length_finRange, ht_len, min_self] at hk
    have hk1 : k < idxsR.length := by rw [hcol.2.2.2.1, List.length_finRange]; exact hk
    let fr := List.finRange fs.length
    have hk2 : k < fr.length := by simp only [fr, List.length_finRange]; exact hk
    rw [List.getElem_zip] at hpr_eq
    rw [← hpr_eq]
    have hget := hcol.2.2.2.2 k hk2
    dsimp only [ac0FregeGet, b1, idxsR] at hget
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk1, Option.getD_some] at hget
    have hfin_k : fn (fr[k]'hk2) = t[k]'(by omega) := by simp [fn, fr]
    rw [hfin_k] at hget
    exact decide_eq_true hget
  have hand_d : (AC0FregeStep.andR idxsR t [] []).sequent.depth ≤ d :=
    seq_depth_le [] [.andList t] empty_depth fun y hy => by
      rcases List.mem_singleton.mp hy
      dsimp only [AC02Formula.depth]
      have hm : AC02Formula.depth.maxDepth t ≤ d - 2 :=
        maxDepth_le_of_all t fun x hx => by
          have := xorTerms_elem_depth_le ht_mem hfs_d x hx
          obtain ⟨f, hf, hxf | hxf⟩ := xorTerms_mem_elem ht_mem hx
          · rw [hxf]; have := hfs_d f hf; clear * - this; omega
          · rw [hxf]; dsimp only [AC02Formula.depth]; have := hfs_d f hf; clear * - this; omega
      clear * - hd2 hm; omega
  have hand_s : (AC0FregeStep.andR idxsR t [] []).sequent.size ≤ maxSz := by
    dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size, AC02Formula.size.sumSize]
    clear * - hsz hsz_t; omega
  let oAnd := BOut.ofPush b1 (.andR idxsR t [] []) hand_v hand_d hand_s
  let oOr := pushOrRFind (.andList t) ((xorTerms fs (xorBoolList bs)).map .andList) [] []
    (List.mem_map_of_mem ht_mem) hxs_nx hgoal_d empty_depth empty_depth
    (by dsimp only [xorFlat] at hsz; dsimp only [AC02Formula.size.sumSize]; clear * - hsz; omega)
    oAnd.builder oAnd.idx oAnd.valid_get
  exact {
    builder := oOr.builder
    idx := oOr.idx
    extra := ex1 ++ oAnd.extra ++ oOr.extra
    steps_eq := by
      rw [oOr.steps_eq, oAnd.steps_eq]
      dsimp only [b1]
      rw [hcol.2.1]
      dsimp only [ex1]
      simp [List.append_assoc]
    extra_le := by
      have h1 : ex1.length ≤ (List.finRange fs.length).length * 4 := hcol.2.2.1
      rw [List.length_finRange] at h1
      have h2 := oAnd.extra_le
      have h3 := oOr.extra_le
      simp only [List.length_append]
      clear * - h1 h2 h3; omega
    valid_get := oOr.valid_get }

/-- Refute `xorFlat fs (!(xorBoolList bs)) ⊢` from `fs[k] ↔ .const bs[k]` equivalences. -/
def pushXorFlatEvalFalse {n : Nat} {cnf : CNF n} {d maxSz : Nat}
    (hd2 : 2 ≤ d) (fs : List (AC02Formula n)) (bs : List Bool) (hlen : bs.length = fs.length)
    (hfs_nx : ∀ f ∈ fs, f.hasNoXor = true)
    (hfs_d : ∀ f ∈ fs, f.depth + 2 ≤ d)
    (hsz : (xorFlat fs (!(xorBoolList bs))).size + 3 * AC02Formula.size.sumSize fs +
      3 * fs.length + 12 ≤ maxSz)
    (idxs : List (Nat × Nat)) (hid_len : idxs.length = fs.length)
    (b : AC0FregeBuilder cnf d maxSz)
    (hidxs : ∀ (k : Nat) (hk : k < fs.length),
      ac0FregeGet (ac0FregeRun [] b.steps) (idxs[k]'(by omega)).1 =
        some ⟨[fs[k]'hk], [.const (bs[k]'(by omega))]⟩ ∧
      ac0FregeGet (ac0FregeRun [] b.steps) (idxs[k]'(by omega)).2 =
        some ⟨[.const (bs[k]'(by omega))], [fs[k]'hk]⟩) :
    BOut b ⟨[xorFlat fs (!(xorBoolList bs))], []⟩ (2 ^ fs.length * (2 * fs.length + 6) + 2) := by
  have hElim := pushXorFlatElim hd2 fs [] [] (!(xorBoolList bs)) 5
    hfs_nx empty_hasNoXor empty_hasNoXor hfs_d empty_depth empty_depth
    (fun t ht => by
      have hs := xorTerms_sumSize_le ht
      dsimp only [AC02Formula.size, AC02Formula.size.sumSize]
      clear * - hs hsz; omega)
    (by dsimp only [AC02Formula.size.sumSize]; clear * - hsz; omega)
    b
    (fun b0 hext t => by
      have ht_nx := xorTerms_elem_hasNoXor t.2 hfs_nx
      have ht_d := xorTerms_elem_depth_le t.2 hfs_d
      have hsz_t : AC02Formula.size.sumSize t.1 ≤ AC02Formula.size.sumSize fs + fs.length :=
        xorTerms_sumSize_le t.2
      let mm := findXorMismatch fs bs hlen (!(xorBoolList bs)) t.1 rfl t.2
      let k := mm.idx.1
      have hk : k < fs.length := mm.idx.2
      have hfk_mem := List.getElem_mem (l := fs) hk
      have hfk_nx := hfs_nx _ hfk_mem
      have hfk_d : (fs[k]'hk).depth + 1 ≤ d := by have := hfs_d _ hfk_mem; clear * - this; omega
      have hfk_sz : (fs[k]'hk).size ≤ AC02Formula.size.sumSize fs := sumSize_mem_le fs hfk_mem
      have hpr := hidxs k hk
      cases hneg : mm.isNeg
      · have hbk : bs[k]'(by omega) = false := by rw [mm.match_bool, hneg]
        have hf : fs[k]'hk ∈ t.1 := by simpa [hneg] using mm.mem_t
        have hi1 : ac0FregeGet (ac0FregeRun [] b0.steps) (idxs[k]'(by omega)).1 =
            some ⟨[fs[k]'hk], [.const false]⟩ := by
          have h1 := hpr.1; rw [hbk] at h1; exact hext.get h1
        let oCut := pushElimConstFalse (fs[k]'hk) hfk_nx (by clear * - hfk_d; omega)
          (by clear * - hsz hfk_sz; omega)
          b0 (idxs[k]'(by clear * - hid_len hk; omega)).1 hi1
        let oFin := pushStruct [fs[k]'hk] [] (t.1 ++ []) []
          (fun _ hz => by rcases List.mem_singleton.mp hz; exact List.mem_append_left _ hf)
          (fun _ h => by cases h)
          (mem_append_hasNoXor ht_nx empty_hasNoXor) empty_hasNoXor
          (mem_append_depth ht_d empty_depth) empty_depth
          (by simp only [sumSize_append, AC02Formula.size.sumSize]
              clear * - hsz hsz_t; omega)
          oCut.builder oCut.idx oCut.valid_get
        exact (oCut.seqStep oFin).weakenBound (Nat.le_succ 4)
      · have hbk : bs[k]'(by omega) = true := by rw [mm.match_bool, hneg]
        have hnf : .neg (fs[k]'hk) ∈ t.1 := by simpa [hneg] using mm.mem_t
        have hi2 : ac0FregeGet (ac0FregeRun [] b0.steps) (idxs[k]'(by omega)).2 =
            some ⟨[.const true], [fs[k]'hk]⟩ := by
          have h2 := hpr.2; rw [hbk] at h2; exact hext.get h2
        let oCut := pushElimConstTrue (fs[k]'hk) hfk_nx (by clear * - hfk_d; omega)
          (by clear * - hsz hfk_sz; omega)
          b0 (idxs[k]'(by clear * - hid_len hk; omega)).2 hi2
        let oNl := pushNegL (fs[k]'hk) [] [] hfk_d empty_depth empty_depth
          (by dsimp only [AC02Formula.size, AC02Formula.size.sumSize]; clear * - hsz hfk_sz; omega)
          oCut.builder oCut.idx oCut.valid_get
        let oFin := pushStruct [.neg (fs[k]'hk)] [] (t.1 ++ []) []
          (fun _ hz => by rcases List.mem_singleton.mp hz; exact List.mem_append_left _ hnf)
          (fun _ h => by cases h)
          (mem_append_hasNoXor ht_nx empty_hasNoXor) empty_hasNoXor
          (mem_append_depth ht_d empty_depth) empty_depth
          (by simp only [sumSize_append, AC02Formula.size.sumSize]; clear * - hsz hsz_t; omega)
          oNl.builder oNl.idx oNl.valid_get
        exact ((oCut.seqStep oNl).seqStep oFin).weakenBound (Nat.le_refl 5))
  refine hElim.weakenBound ?_
  have hl := xorTerms_len_le fs (!(xorBoolList bs))
  have hm := Nat.mul_le_mul hl (by clear * -; omega : 5 + 2 * fs.length + 1 ≤ 2 * fs.length + 6)
  clear * - hm; omega


end PNP.ModularFregeXorFlatCore
