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

set_option maxHeartbeats 400000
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

private def pushUnpackAndListLoop {n : Nat} {cnf : CNF n} {d maxSz : Nat}
    (t Γ Δ : List (AC02Formula n))
    (ht_nx : (AC02Formula.andList t).hasNoXor = true)
    (ht_d : (AC02Formula.andList t).depth ≤ d)
    (hΓ_nx : ∀ x ∈ Γ, x.hasNoXor = true) (hΔ_nx : ∀ x ∈ Δ, x.hasNoXor = true)
    (hΓ_d : ∀ x ∈ Γ, x.depth ≤ d) (hΔ_d : ∀ x ∈ Δ, x.depth ≤ d)
    (hsz_bound : AC02Formula.size.sumSize t + 2 * (AC02Formula.andList t).size +
      AC02Formula.size.sumSize Γ + AC02Formula.size.sumSize Δ + 1 ≤ maxSz) :
    ∀ (pfx sfx : List (AC02Formula n)), t = pfx ++ sfx →
      ∀ (b : AC0FregeBuilder cnf d maxSz) (i0 : Nat),
        ac0FregeGet (ac0FregeRun [] b.steps) i0 = some ⟨sfx ++ .andList t :: Γ, Δ⟩ →
        BOut b ⟨.andList t :: Γ, Δ⟩ (2 * sfx.length)
  | _, [], _, b, i0, hi0 =>
      { builder := b
        idx := i0
        extra := []
        steps_eq := by simp
        extra_le := by simp
        valid_get := hi0 }
  | pfx, f :: rest, ht_eq, b, i0, hi0 => by
      have hrest_sub : AC02Formula.size.sumSize rest ≤ AC02Formula.size.sumSize t := by
        rw [ht_eq, sumSize_append, AC02Formula.size.sumSize]
        omega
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
      have hand_d : (AC0FregeStep.andL i0 pfx.length t (rest ++ .andList t :: Γ) Δ).sequent.depth ≤ d :=
        seq_depth_le _ Δ
          (fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx1
            · exact ht_d
            · rcases List.mem_append.mp hx1 with h1 | h2
              · exact hrest_d x h1
              · rcases List.mem_cons.mp h2 with rfl | h3
                · exact ht_d
                · exact hΓ_d x h3)
          hΔ_d
      have hand_s : (AC0FregeStep.andL i0 pfx.length t (rest ++ .andList t :: Γ) Δ).sequent.size ≤ maxSz := by
        dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize]
        rw [sumSize_append, AC02Formula.size.sumSize]
        omega
      let o1 := BOut.ofPush b (.andL i0 pfx.length t (rest ++ .andList t :: Γ) Δ) hand_v hand_d hand_s
      have hst_v : (AC0FregeStep.struct o1.idx (rest ++ .andList t :: Γ) Δ).isValid cnf
          (ac0FregeRun [] o1.builder.steps) = true := by
        have hget := o1.valid_get
        dsimp only [AC0FregeStep.isValid, ac0FregeGet, AC0FregeStep.sequent] at hget ⊢
        rw [hget]
        simp only [Bool.and_eq_true, listSubsetBool_eq_true_iff]
        refine ⟨⟨⟨fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx1
            · exact List.mem_append_right _ List.mem_cons_self
            · exact hx1,
          fun x hx => hx⟩,
          allNoXor_of_forall _ fun x hx => by
            rcases List.mem_append.mp hx with h1 | h2
            · exact hrest_nx x h1
            · rcases List.mem_cons.mp h2 with rfl | h3
              · exact ht_nx
              · exact hΓ_nx x h3⟩,
          allNoXor_of_forall _ hΔ_nx⟩
      have hst_d : (AC0Sequent.mk (rest ++ .andList t :: Γ) Δ).depth ≤ d :=
        seq_depth_le _ Δ
          (fun x hx => by
            rcases List.mem_append.mp hx with h1 | h2
            · exact hrest_d x h1
            · rcases List.mem_cons.mp h2 with rfl | h3
              · exact ht_d
              · exact hΓ_d x h3)
          hΔ_d
      have hst_s : (AC0Sequent.mk (rest ++ .andList t :: Γ) Δ).size ≤ maxSz := by
        dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
        rw [sumSize_append, AC02Formula.size.sumSize]
        omega
      let o2 := BOut.ofPush o1.builder (.struct o1.idx (rest ++ .andList t :: Γ) Δ) hst_v hst_d hst_s
      have o3 := pushUnpackAndListLoop t Γ Δ ht_nx ht_d hΓ_nx hΔ_nx hΓ_d hΔ_d hsz_bound
        (pfx ++ [f]) rest (by rw [ht_eq, List.append_assoc, List.singleton_append])
        o2.builder o2.idx o2.valid_get
      exact (o1.seqStep (o2.seqStep o3)).weakenBound (by simp [List.length_cons]; omega)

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
  have hst_v : (AC0FregeStep.struct i0 (t ++ .andList t :: Γ) Δ).isValid cnf
      (ac0FregeRun [] b.steps) = true := by
    dsimp only [AC0FregeStep.isValid, ac0FregeGet] at hi0 ⊢
    rw [hi0]
    simp only [Bool.and_eq_true, listSubsetBool_eq_true_iff]
    refine ⟨⟨⟨fun x hx => by
        rcases List.mem_append.mp hx with h1 | h2
        · exact List.mem_append_left _ h1
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2),
      fun x hx => hx⟩,
      allNoXor_of_forall _ fun x hx => by
        rcases List.mem_append.mp hx with h1 | h2
        · exact ht_sub_nx x h1
        · rcases List.mem_cons.mp h2 with rfl | h3
          · exact ht_nx
          · exact hΓ_nx x h3⟩,
      allNoXor_of_forall _ hΔ_nx⟩
  have hst_d : (AC0Sequent.mk (t ++ .andList t :: Γ) Δ).depth ≤ d :=
    seq_depth_le _ Δ
      (fun x hx => by
        rcases List.mem_append.mp hx with h1 | h2
        · exact ht_sub_d x h1
        · rcases List.mem_cons.mp h2 with rfl | h3
          · exact ht_d
          · exact hΓ_d x h3)
      hΔ_d
  have hst_s : (AC0Sequent.mk (t ++ .andList t :: Γ) Δ).size ≤ maxSz := by
    dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
    rw [sumSize_append, AC02Formula.size.sumSize]
    omega
  let o1 := BOut.ofPush b (.struct i0 (t ++ .andList t :: Γ) Δ) hst_v hst_d hst_s
  let o2 := pushUnpackAndListLoop t Γ Δ ht_nx ht_d hΓ_nx hΔ_nx hΓ_d hΔ_d hsz_bound
    [] t rfl o1.builder o1.idx o1.valid_get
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

private def pushMapCollect {α : Type} {n : Nat} {cnf : CNF n} {d maxSz : Nat}
    (b0 : AC0FregeBuilder cnf d maxSz)
    (fn : α → AC02Formula n) (Γ Δ : List (AC02Formula n)) (stepB : Nat)
    (mkBranch : (b : AC0FregeBuilder cnf d maxSz) → BuilderExtends b0 b → (x : α) →
      BOut b ⟨fn x :: Γ, Δ⟩ stepB) :
    ∀ (xs : List α) (b : AC0FregeBuilder cnf d maxSz), BuilderExtends b0 b →
      { p : AC0FregeBuilder cnf d maxSz × List Nat × List (AC0FregeStep n) //
        p.1.steps = b.steps ++ p.2.2 ∧
        p.2.2.length ≤ xs.length * stepB ∧
        p.2.1.length = xs.length ∧
        (∀ (k : Nat) (hk : k < xs.length),
          ac0FregeGet (ac0FregeRun [] p.1.steps) (p.2.1.getD k 0) =
            some ⟨fn (xs[k]'hk) :: Γ, Δ⟩) }
  | [], b, _ => ⟨(b, [], []), by simp⟩
  | x :: xs, b, hext => by
      have ih := pushMapCollect b0 fn Γ Δ stepB mkBranch xs b hext
      let b1 := ih.1.1
      let idxs1 := ih.1.2.1
      let ex1 := ih.1.2.2
      have hext1 : BuilderExtends b0 b1 := hext.trans ⟨ex1, ih.2.1⟩
      let o := mkBranch b1 hext1 x
      have hex1_len : ex1.length ≤ xs.length * stepB := ih.2.2.1
      refine ⟨(o.builder, o.idx :: idxs1, ex1 ++ o.extra), ?_⟩
      refine ⟨by rw [o.steps_eq, ih.2.1, List.append_assoc],
        by
          rw [List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
          have := o.extra_le
          omega,
        by dsimp only [idxs1]; simp [ih.2.2.2.1],
        fun k hk => ?_⟩
      cases k with
      | zero => exact o.valid_get
      | succ k' =>
          rw [o.steps_eq]
          exact ac0FregeRun_mono_get b1.steps o.extra _ _
            (ih.2.2.2.2 k' (Nat.succ_lt_succ_iff.mp hk))

private def pushMapCollectR {α : Type} {n : Nat} {cnf : CNF n} {d maxSz : Nat}
    (b0 : AC0FregeBuilder cnf d maxSz)
    (fn : α → AC02Formula n) (Γ Δ : List (AC02Formula n)) (stepB : Nat)
    (mkBranch : (b : AC0FregeBuilder cnf d maxSz) → BuilderExtends b0 b → (x : α) →
      BOut b ⟨Γ, fn x :: Δ⟩ stepB) :
    ∀ (xs : List α) (b : AC0FregeBuilder cnf d maxSz), BuilderExtends b0 b →
      { p : AC0FregeBuilder cnf d maxSz × List Nat × List (AC0FregeStep n) //
        p.1.steps = b.steps ++ p.2.2 ∧
        p.2.2.length ≤ xs.length * stepB ∧
        p.2.1.length = xs.length ∧
        (∀ (k : Nat) (hk : k < xs.length),
          ac0FregeGet (ac0FregeRun [] p.1.steps) (p.2.1.getD k 0) =
            some ⟨Γ, fn (xs[k]'hk) :: Δ⟩) }
  | [], b, _ => ⟨(b, [], []), by simp⟩
  | x :: xs, b, hext => by
      have ih := pushMapCollectR b0 fn Γ Δ stepB mkBranch xs b hext
      let b1 := ih.1.1
      let idxs1 := ih.1.2.1
      let ex1 := ih.1.2.2
      have hext1 : BuilderExtends b0 b1 := hext.trans ⟨ex1, ih.2.1⟩
      let o := mkBranch b1 hext1 x
      have hex1_len : ex1.length ≤ xs.length * stepB := ih.2.2.1
      refine ⟨(o.builder, o.idx :: idxs1, ex1 ++ o.extra), ?_⟩
      refine ⟨by rw [o.steps_eq, ih.2.1, List.append_assoc],
        by
          rw [List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
          have := o.extra_le
          omega,
        by dsimp only [idxs1]; simp [ih.2.2.2.1],
        fun k hk => ?_⟩
      cases k with
      | zero => exact o.valid_get
      | succ k' =>
          rw [o.steps_eq]
          exact ac0FregeRun_mono_get b1.steps o.extra _ _
            (ih.2.2.2.2 k' (Nat.succ_lt_succ_iff.mp hk))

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
  have hor_v : (AC0FregeStep.orL idxs (xs.map fn) Γ Δ).isValid cnf (ac0FregeRun [] b1.steps) = true := by
    dsimp only [AC0FregeStep.isValid]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨by rw [col.2.2.2.1, List.length_map], allNoXor_of_forall _ hΓ_nx⟩,
      allNoXor_of_forall _ hΔ_nx⟩, List.all_eq_true.mpr fun pr hpr => ?_⟩
    obtain ⟨k, hk, hpr_eq⟩ := List.mem_iff_getElem.mp hpr
    rw [List.length_zip, col.2.2.2.1, List.length_map, min_self] at hk
    have hk1 : k < idxs.length := by rw [col.2.2.2.1]; exact hk
    rw [List.getElem_zip] at hpr_eq
    rw [← hpr_eq, List.getElem_map]
    have hget := col.2.2.2.2 k hk
    dsimp only [ac0FregeGet, b1, idxs] at hget
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk1, Option.getD_some] at hget
    exact decide_eq_true hget
  have hor_d' : (AC0FregeStep.orL idxs (xs.map fn) Γ Δ).sequent.depth ≤ d :=
    seq_depth_le _ Δ
      (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hor_d
        · exact hΓ_d x hx')
      hΔ_d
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
      omega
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
      have hmul : (ts.length + 1) * (M + 1) = ts.length * (M + 1) + (M + 1) := by ring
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

/-- Locate and replace `f` (or `.neg f`) with `g` (or `.neg g`) in a `xorTerms` disjunct. -/
def xorTermsReplaceAt {n : Nat} (f g : AC02Formula n) :
    ∀ (pfx sfx : List (AC02Formula n)) (b : Bool) (t : List (AC02Formula n)),
      t ∈ xorTerms (pfx ++ f :: sfx) b →
      XorTermPos f g pfx sfx b (!b) t ⊕ XorTermPos (.neg f) g pfx sfx (!b) b t
  | [], sfx, b, [], ht => False.elim (by
      simp only [List.nil_append, xorTerms, List.mem_append, List.mem_map] at ht
      rcases ht with ⟨t', _, heq⟩ | ⟨t', _, heq⟩ <;> cases heq)
  | [], sfx, b, x :: t', ht =>
      if hx : x = f then
        Sum.inl {
          t1 := []
          t2 := t'
          eq_pos := by rw [hx]; rfl
          len_eq := rfl
          mem_g := by
            have ht' : t' ∈ xorTerms sfx (!b) := by
              simp only [List.nil_append, xorTerms, List.mem_append, List.mem_map] at ht
              rcases ht with ⟨u, hu, heq⟩ | ⟨u, _, heq⟩
              · cases heq; exact hu
              · cases heq; exact False.elim (formula_ne_neg f hx.symm)
            simp only [List.nil_append, xorTerms, List.mem_append, List.mem_map]
            left
            exact ⟨t', ht', rfl⟩
          mem_neg_g := by
            have ht' : t' ∈ xorTerms sfx (!b) := by
              simp only [List.nil_append, xorTerms, List.mem_append, List.mem_map] at ht
              rcases ht with ⟨u, hu, heq⟩ | ⟨u, _, heq⟩
              · cases heq; exact hu
              · cases heq; exact False.elim (formula_ne_neg f hx.symm)
            simp only [List.nil_append, xorTerms, List.mem_append, List.mem_map]
            right
            exact ⟨t', ht', rfl⟩ }
      else
        Sum.inr {
          t1 := []
          t2 := t'
          eq_pos := by
            have hxneg : x = .neg f := by
              simp only [List.nil_append, xorTerms, List.mem_append, List.mem_map] at ht
              rcases ht with ⟨u, _, heq⟩ | ⟨u, _, heq⟩
              · cases heq; exact False.elim (hx rfl)
              · cases heq; rfl
            rw [hxneg]; rfl
          len_eq := rfl
          mem_g := by
            have ht' : t' ∈ xorTerms sfx b := by
              simp only [List.nil_append, xorTerms, List.mem_append, List.mem_map] at ht
              rcases ht with ⟨u, _, heq⟩ | ⟨u, hu, heq⟩
              · cases heq; exact False.elim (hx rfl)
              · cases heq; exact hu
            simp only [List.nil_append, xorTerms, List.mem_append, List.mem_map]
            left
            rw [Bool.not_not]
            exact ⟨t', ht', rfl⟩
          mem_neg_g := by
            have ht' : t' ∈ xorTerms sfx b := by
              simp only [List.nil_append, xorTerms, List.mem_append, List.mem_map] at ht
              rcases ht with ⟨u, _, heq⟩ | ⟨u, hu, heq⟩
              · cases heq; exact False.elim (hx rfl)
              · cases heq; exact hu
            simp only [List.nil_append, xorTerms, List.mem_append, List.mem_map]
            right
            exact ⟨t', ht', rfl⟩ }
  | h :: pfx, sfx, b, [], ht => False.elim (by
      simp only [List.cons_append, xorTerms, List.mem_append, List.mem_map] at ht
      rcases ht with ⟨t', _, heq⟩ | ⟨t', _, heq⟩ <;> cases heq)
  | h :: pfx, sfx, b, x :: t', ht =>
      if hx : x = h then by
        have ht' : t' ∈ xorTerms (pfx ++ f :: sfx) (!b) := by
          simp only [List.cons_append, xorTerms, List.mem_append, List.mem_map] at ht
          rcases ht with ⟨u, hu, heq⟩ | ⟨u, _, heq⟩
          · cases heq; exact hu
          · cases heq; exact False.elim (formula_ne_neg h hx.symm)
        rcases xorTermsReplaceAt f g pfx sfx (!b) t' ht' with r | r
        · exact Sum.inl {
            t1 := h :: r.t1
            t2 := r.t2
            eq_pos := hx ▸ congrArg (h :: ·) r.eq_pos
            len_eq := by simp [r.len_eq]
            mem_g := by
              simp only [List.cons_append, xorTerms, List.mem_append, List.mem_map]
              left
              exact ⟨r.t1 ++ g :: r.t2, r.mem_g, rfl⟩
            mem_neg_g := by
              simp only [List.cons_append, xorTerms, List.mem_append, List.mem_map]
              left
              exact ⟨r.t1 ++ .neg g :: r.t2, by simpa using r.mem_neg_g, rfl⟩ }
        · exact Sum.inr {
            t1 := h :: r.t1
            t2 := r.t2
            eq_pos := hx ▸ congrArg (h :: ·) r.eq_pos
            len_eq := by simp [r.len_eq]
            mem_g := by
              simp only [List.cons_append, xorTerms, List.mem_append, List.mem_map]
              left
              exact ⟨r.t1 ++ g :: r.t2, by simpa using r.mem_g, rfl⟩
            mem_neg_g := by
              simp only [List.cons_append, xorTerms, List.mem_append, List.mem_map]
              left
              exact ⟨r.t1 ++ .neg g :: r.t2, r.mem_neg_g, rfl⟩ }
      else by
        have hxneg : x = .neg h := by
          simp only [List.cons_append, xorTerms, List.mem_append, List.mem_map] at ht
          rcases ht with ⟨u, _, heq⟩ | ⟨u, _, heq⟩
          · cases heq; exact False.elim (hx rfl)
          · cases heq; rfl
        have ht' : t' ∈ xorTerms (pfx ++ f :: sfx) b := by
          simp only [List.cons_append, xorTerms, List.mem_append, List.mem_map] at ht
          rcases ht with ⟨u, _, heq⟩ | ⟨u, hu, heq⟩
          · cases heq; exact False.elim (hx rfl)
          · cases heq; exact hu
        rcases xorTermsReplaceAt f g pfx sfx b t' ht' with r | r
        · exact Sum.inl {
            t1 := .neg h :: r.t1
            t2 := r.t2
            eq_pos := by rw [hxneg]; exact (congrArg (.neg h :: ·) r.eq_pos).trans List.cons_append.symm
            len_eq := by simp [r.len_eq]
            mem_g := by
              simp only [List.cons_append, xorTerms, List.mem_append, List.mem_map]
              right
              exact ⟨r.t1 ++ g :: r.t2, r.mem_g, rfl⟩
            mem_neg_g := by
              simp only [List.cons_append, xorTerms, List.mem_append, List.mem_map]
              right
              exact ⟨r.t1 ++ .neg g :: r.t2, r.mem_neg_g, rfl⟩ }
        · exact Sum.inr {
            t1 := .neg h :: r.t1
            t2 := r.t2
            eq_pos := by rw [hxneg]; exact (congrArg (.neg h :: ·) r.eq_pos).trans List.cons_append.symm
            len_eq := by simp [r.len_eq]
            mem_g := by
              simp only [List.cons_append, xorTerms, List.mem_append, List.mem_map]
              right
              exact ⟨r.t1 ++ g :: r.t2, r.mem_g, rfl⟩
            mem_neg_g := by
              simp only [List.cons_append, xorTerms, List.mem_append, List.mem_map]
              right
              exact ⟨r.t1 ++ .neg g :: r.t2, r.mem_neg_g, rfl⟩ }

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

private theorem parityClauses_cons_extra_le (k totalLen j k1 l m o p q r s : Nat)
    (hj : j ≤ 1) (hk1 : k1 ≤ 1) (hl : l ≤ 1)
    (hm : m ≤ 2 ^ k * (4 * totalLen + 24) - 16)
    (ho : o ≤ 2 ^ k * (4 * totalLen + 24) - 16)
    (hp : p ≤ 1) (hq : q ≤ 1) (hr : r ≤ 1) (hs : s ≤ 1) :
    j + k1 + l + m + o + p + q + r + s ≤ 2 ^ (k + 1) * (4 * totalLen + 24) - 16 := by
  have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by omega)
  have h1 : 16 ≤ 2 ^ k * (4 * totalLen + 24) := by nlinarith
  rw [Nat.pow_succ, Nat.mul_two, Nat.add_mul]
  omega

private def pushXorFlatOfParityClausesAux {n : Nat} {cnf : CNF n} {d maxSz : Nat}
    (hd2 : 2 ≤ d) (fs₀ : List (AC02Formula n)) (target₀ : Bool) (totalLen : Nat)
    (hfs₀_nx : ∀ f ∈ fs₀, f.hasNoXor = true)
    (hfs₀_d : ∀ f ∈ fs₀, f.depth = 0)
    (hsz : (xorFlat fs₀ target₀).size + 4 * totalLen + 12 ≤ maxSz) :
    ∀ (vs : List (Fin n)) (target : Bool) (pfx : Clause n),
      pfx.length + vs.length ≤ totalLen →
      (∀ c ∈ parityClausesAux vs target, pfx.reverse ++ c ∈ cnf) →
      (∀ t ∈ xorTerms (vs.map .var) target, antiTerm pfx ++ t ∈ xorTerms fs₀ target₀) →
      (b : AC0FregeBuilder cnf d maxSz) →
      BOut b ⟨antiTerm pfx, [xorFlat fs₀ target₀]⟩ (2 ^ vs.length * (4 * totalLen + 24) - 16)
  | [], false, pfx, hlen, _, hterm, b => by
      have ht_mem : antiTerm pfx ∈ xorTerms fs₀ target₀ := by
        have h0 := hterm [] (by simp [xorTerms])
        simpa using h0
      have hΓ_nx : ∀ y ∈ antiTerm pfx, y.hasNoXor = true := fun y hy => by
        obtain ⟨u, _, rfl⟩ := List.mem_map.mp hy; exact antiLit_hasNoXor u
      have hΓ_d : ∀ y ∈ antiTerm pfx, y.depth ≤ d := fun y hy => by
        obtain ⟨u, _, rfl⟩ := List.mem_map.mp hy; exact Nat.le_trans (antiLit_depth u) (by omega)
      have ht_d : ∀ y ∈ antiTerm pfx, y.depth + 1 ≤ d := fun y hy => by
        obtain ⟨u, _, rfl⟩ := List.mem_map.mp hy; exact Nat.le_trans (Nat.succ_le_succ (antiLit_depth u)) hd2
      have hseq_sz : (AC02Formula.andList (antiTerm pfx)).size +
          AC02Formula.size.sumSize (antiTerm pfx) +
          AC02Formula.size.sumSize ([] : List (AC02Formula n)) + 1 ≤ maxSz := by
        dsimp only [AC02Formula.size, AC02Formula.size.sumSize]
        have ha := antiTerm_sumSize pfx
        omega
      let o1 := pushPackAndListWith (by omega) (antiTerm pfx) (antiTerm pfx) [] 2
        ht_d hΓ_nx (fun _ h => by cases h) hΓ_d (fun _ h => by cases h) hseq_sz b
        (fun b0 _ x => pushAxStruct x.1 (antiTerm pfx) [] x.2 (hΓ_nx _ x.2)
          hΓ_nx (fun _ h => by cases h) hΓ_d (fun _ h => by cases h)
          (by
            have ha := antiTerm_sumSize pfx
            have hs := sumSize_mem_le (antiTerm pfx) x.2
            omega)
          (by
            have ha := antiTerm_sumSize pfx
            have hs := sumSize_mem_le (antiTerm pfx) x.2
            dsimp only [AC02Formula.size.sumSize]
            omega) b0)
      have hxs_nx : ∀ x ∈ (xorTerms fs₀ target₀).map AC02Formula.andList, x.hasNoXor = true := by
        intro x hx
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
        exact hasNoXor_andList_of t fun y hy => by
          obtain ⟨f, hf, hxf | hxf⟩ := xorTerms_mem_elem ht hy
          · rw [hxf]
            exact hfs₀_nx f hf
          · rw [hxf]
            exact hfs₀_nx f hf
      have hor_d : (xorFlat fs₀ target₀).depth ≤ d :=
        Nat.le_trans
          (xorFlat_depth_le fs₀ target₀ fun f hf => by rw [hfs₀_d f hf])
          (by omega)
      have hseq_sz2 : (xorFlat fs₀ target₀).size + AC02Formula.size.sumSize (antiTerm pfx) +
          AC02Formula.size.sumSize ([] : List (AC02Formula n)) + 1 ≤ maxSz := by
        dsimp only [AC02Formula.size.sumSize]
        have ha := antiTerm_sumSize pfx
        omega
      let o2 := pushOrRFind (.andList (antiTerm pfx)) ((xorTerms fs₀ target₀).map .andList)
        (antiTerm pfx) [] (List.mem_map_of_mem ht_mem) hxs_nx hor_d hΓ_d
        (fun _ h => by cases h) hseq_sz2 o1.builder o1.idx o1.valid_get
      exact (o1.seqStep o2).weakenBound (by
        simp only [List.length_nil, Nat.add_zero] at hlen
        simp only [List.length_nil, Nat.pow_zero, Nat.one_mul, antiTerm, List.length_map, List.length_reverse]
        omega)
  | [], true, pfx, hlen, hsuf, _, b => by
      have hc_mem : pfx.reverse ∈ cnf := by
        have h0 := hsuf [] (by simp [parityClausesAux])
        simpa using h0
      have hΓ_nx : ∀ y ∈ antiTerm pfx, y.hasNoXor = true := fun y hy => by
        obtain ⟨u, _, rfl⟩ := List.mem_map.mp hy
        exact antiLit_hasNoXor u
      have hΓ_d : ∀ y ∈ antiTerm pfx, y.depth ≤ d := fun y hy => by
        obtain ⟨u, _, rfl⟩ := List.mem_map.mp hy
        exact Nat.le_trans (antiLit_depth u) (by omega)
      have hcol := pushMapCollect b (fun (l : { x : Lit n // x ∈ pfx.reverse }) => litToAC02 l.1)
        (antiTerm pfx) [] 3
        (fun b0 _ x => pushAntiNegLitPair (by omega) pfx x.1 x.2 (by omega) b0)
        pfx.reverse.attach b (BuilderExtends.refl b)
      let b1 := hcol.1.1
      let idxs := hcol.1.2.1
      let ex1 := hcol.1.2.2
      have horL_v : (AC0FregeStep.orL idxs (pfx.reverse.map litToAC02) (antiTerm pfx) []).isValid cnf
          (ac0FregeRun [] b1.steps) = true := by
        dsimp only [AC0FregeStep.isValid]
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨⟨⟨by rw [hcol.2.2.2.1, List.length_attach, List.length_map],
          allNoXor_of_forall _ hΓ_nx⟩, rfl⟩, List.all_eq_true.mpr fun pr hpr => ?_⟩
        obtain ⟨k, hk, hpr_eq⟩ := List.mem_iff_getElem.mp hpr
        rw [List.length_zip, hcol.2.2.2.1, List.length_attach, List.length_map, min_self] at hk
        have hk1 : k < idxs.length := by rw [hcol.2.2.2.1, List.length_attach]; exact hk
        have hk2 : k < pfx.reverse.attach.length := by rw [List.length_attach]; exact hk
        rw [List.getElem_zip] at hpr_eq
        rw [← hpr_eq, List.getElem_map]
        have hget := hcol.2.2.2.2 k hk2
        dsimp only [ac0FregeGet, b1, idxs] at hget
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk1, Option.getD_some,
          List.getElem_attach] at hget
        exact decide_eq_true hget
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
        omega
      have hcl_s : (clauseToAC02 pfx.reverse).size ≤ 2 * pfx.length + 1 := by
        dsimp only [clauseToAC02, AC02Formula.size]
        have hs : ∀ c : Clause n, AC02Formula.size.sumSize (c.map litToAC02) ≤ 2 * c.length := by
          intro c
          induction c with
          | nil => simp [AC02Formula.size.sumSize]
          | cons l ls ih =>
              simp only [List.map_cons, AC02Formula.size.sumSize, List.length_cons]
              have hl : (litToAC02 l).size ≤ 2 := by
                dsimp only [litToAC02]
                cases l.sign <;> simp [AC02Formula.size]
              omega
        have := hs pfx.reverse
        rw [List.length_reverse] at this
        omega
      have horL_d : (AC0FregeStep.orL idxs (pfx.reverse.map litToAC02) (antiTerm pfx) []).sequent.depth ≤ d :=
        seq_depth_le _ [] (fun y hy => by
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact hcl_d
          · exact hΓ_d y hy') (fun _ h => by cases h)
      have horL_s : (AC0FregeStep.orL idxs (pfx.reverse.map litToAC02) (antiTerm pfx) []).sequent.size ≤ maxSz := by
        dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize]
        have ha := antiTerm_sumSize pfx
        change (clauseToAC02 pfx.reverse).size + AC02Formula.size.sumSize (antiTerm pfx) + 0 + 1 ≤ maxSz
        omega
      let oOrL := BOut.ofPush b1 (.orL idxs (pfx.reverse.map litToAC02) (antiTerm pfx) []) horL_v horL_d horL_s
      have hhyp_v : (AC0FregeStep.hyp pfx.reverse).isValid cnf (ac0FregeRun [] oOrL.builder.steps) = true :=
        decide_eq_true hc_mem
      have hhyp_d : (AC0FregeStep.hyp pfx.reverse).sequent.depth ≤ d :=
        seq_depth_le [] [clauseToAC02 pfx.reverse] (fun _ h => by cases h)
          (fun _ h => by rcases List.mem_singleton.mp h; exact hcl_d)
      have hhyp_s : (AC0FregeStep.hyp pfx.reverse).sequent.size ≤ maxSz := by
        dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize]
        omega
      let oHyp := BOut.ofPush oOrL.builder (.hyp pfx.reverse) hhyp_v hhyp_d hhyp_s
      let oWk := pushStruct [] [clauseToAC02 pfx.reverse] (antiTerm pfx) [clauseToAC02 pfx.reverse]
        (fun _ h => by cases h) (fun _ h => h) hΓ_nx
        (fun _ h => by rcases List.mem_singleton.mp h; exact hcl_nx)
        hΓ_d (fun _ h => by rcases List.mem_singleton.mp h; exact hcl_d)
        (by dsimp only [AC02Formula.size.sumSize]; have ha := antiTerm_sumSize pfx; omega)
        oHyp.builder oHyp.idx oHyp.valid_get
      have hOrL_mono := ac0FregeRun_mono_get oOrL.builder.steps (oHyp.extra ++ oWk.extra) oOrL.idx _ oOrL.valid_get
      have hOrL_at_oWk : ac0FregeGet (ac0FregeRun [] oWk.builder.steps) oOrL.idx =
          some ⟨clauseToAC02 pfx.reverse :: antiTerm pfx, []⟩ := by
        rw [oWk.steps_eq, oHyp.steps_eq, List.append_assoc]
        exact hOrL_mono
      let oCut := pushCut (clauseToAC02 pfx.reverse) (antiTerm pfx) [] hΓ_d (fun _ h => by cases h)
        (by dsimp only [AC02Formula.size.sumSize]; have ha := antiTerm_sumSize pfx; omega)
        oWk.builder oWk.idx oOrL.idx oWk.valid_get hOrL_at_oWk
      have hfin_nx : (xorFlat fs₀ target₀).hasNoXor = true := xorFlat_hasNoXor fs₀ target₀ hfs₀_nx
      have hfin_d : (xorFlat fs₀ target₀).depth ≤ d :=
        Nat.le_trans
          (xorFlat_depth_le fs₀ target₀ fun f hf => by rw [hfs₀_d f hf])
          (by omega)
      let oFin := pushStruct (antiTerm pfx) [] (antiTerm pfx) [xorFlat fs₀ target₀]
        (fun _ h => h) (fun _ h => by cases h) hΓ_nx
        (fun _ h => by rcases List.mem_singleton.mp h; exact hfin_nx)
        hΓ_d (fun _ h => by rcases List.mem_singleton.mp h; exact hfin_d)
        (by dsimp only [AC02Formula.size.sumSize]; have ha := antiTerm_sumSize pfx; omega)
        oCut.builder oCut.idx oCut.valid_get
      exact {
        builder := oFin.builder
        idx := oFin.idx
        extra := ex1 ++ oOrL.extra ++ oHyp.extra ++ oWk.extra ++ oCut.extra ++ oFin.extra
        steps_eq := by
          rw [oFin.steps_eq, oCut.steps_eq, oWk.steps_eq, oHyp.steps_eq, oOrL.steps_eq]
          dsimp only [b1]
          rw [hcol.2.1]
          dsimp only [ex1]
          simp [List.append_assoc]
        extra_le := by
          have h1 : ex1.length ≤ pfx.reverse.attach.length * 3 := hcol.2.2.1
          rw [List.length_attach, List.length_reverse] at h1
          have h2 := oOrL.extra_le
          have h3 := oHyp.extra_le
          have h4 := oWk.extra_le
          have h5 := oCut.extra_le
          have h6 := oFin.extra_le
          simp only [List.length_nil, Nat.add_zero] at hlen
          simp only [List.length_append, List.length_nil, Nat.pow_zero, Nat.one_mul]
          omega
        valid_get := oFin.valid_get }
  | v :: vs, target, pfx, hlen, hsuf, hterm, b => by
      have hΓ_nx : ∀ y ∈ antiTerm pfx, y.hasNoXor = true := fun y hy => by
        obtain ⟨u, _, rfl⟩ := List.mem_map.mp hy
        exact antiLit_hasNoXor u
      have hΓ_d : ∀ y ∈ antiTerm pfx, y.depth ≤ d := fun y hy => by
        obtain ⟨u, _, rfl⟩ := List.mem_map.mp hy
        exact Nat.le_trans (antiLit_depth u) (by omega)
      have hfin_nx : (xorFlat fs₀ target₀).hasNoXor = true := xorFlat_hasNoXor fs₀ target₀ hfs₀_nx
      have hfin_d : (xorFlat fs₀ target₀).depth ≤ d :=
        Nat.le_trans
          (xorFlat_depth_le fs₀ target₀ fun f hf => by rw [hfs₀_d f hf])
          (by omega)
      let oAx := pushAx (.var v) rfl (by simp [AC02Formula.depth]) (by simp [AC02Formula.size]; omega) b
      let oNr := pushNegR (.var v) [] [.var v] (by simp [AC02Formula.depth]; omega)
        (fun _ h => by cases h)
        (fun _ h => by rcases List.mem_singleton.mp h; simp [AC02Formula.depth])
        (by dsimp only [AC02Formula.size, AC02Formula.size.sumSize]; omega)
        oAx.builder oAx.idx oAx.valid_get
      let oLem := pushStruct [] [.neg (.var v), .var v] (antiTerm pfx)
        [.neg (.var v), .var v, xorFlat fs₀ target₀]
        (fun _ h => by cases h)
        (fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact List.mem_cons_self
          · rcases List.mem_singleton.mp hz'
            exact List.mem_cons_of_mem _ List.mem_cons_self)
        hΓ_nx
        (fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz1
          · rfl
          · rcases List.mem_cons.mp hz1 with rfl | hz2
            · rfl
            · rcases List.mem_singleton.mp hz2; exact hfin_nx)
        hΓ_d
        (fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz1
          · dsimp only [AC02Formula.depth]
            omega
          · rcases List.mem_cons.mp hz1 with rfl | hz2
            · simp [AC02Formula.depth]
            · rcases List.mem_singleton.mp hz2; exact hfin_d)
        (by
          dsimp only [AC02Formula.size, AC02Formula.size.sumSize]
          have ha := antiTerm_sumSize pfx
          omega)
        oNr.builder oNr.idx oNr.valid_get
      have hsufL : ∀ c ∈ parityClausesAux vs (!target), (⟨v, false⟩ :: pfx).reverse ++ c ∈ cnf := fun c hc => by
        rw [List.reverse_cons, List.append_assoc, List.singleton_append]
        exact hsuf (⟨v, false⟩ :: c) (by
          simp only [parityClausesAux, List.mem_append, List.mem_map]
          left
          exact ⟨c, hc, rfl⟩)
      have htermL : ∀ t ∈ xorTerms (vs.map .var) (!target),
          antiTerm (⟨v, false⟩ :: pfx) ++ t ∈ xorTerms fs₀ target₀ := fun t ht => by
        rw [antiTerm_cons_var, List.append_assoc, List.singleton_append]
        exact hterm (.var v :: t) (by
          simp only [List.map_cons, xorTerms, List.mem_append, List.mem_map]
          left
          exact ⟨t, ht, rfl⟩)
      let oL := pushXorFlatOfParityClausesAux hd2 fs₀ target₀ totalLen hfs₀_nx hfs₀_d hsz
        vs (!target) (⟨v, false⟩ :: pfx) (by simp only [List.length_cons] at hlen ⊢; omega)
        hsufL htermL oLem.builder
      have hsufR : ∀ c ∈ parityClausesAux vs target, (⟨v, true⟩ :: pfx).reverse ++ c ∈ cnf := fun c hc => by
        rw [List.reverse_cons, List.append_assoc, List.singleton_append]
        exact hsuf (⟨v, true⟩ :: c) (by
          simp only [parityClausesAux, List.mem_append, List.mem_map]
          right
          exact ⟨c, hc, rfl⟩)
      have htermR : ∀ t ∈ xorTerms (vs.map .var) target,
          antiTerm (⟨v, true⟩ :: pfx) ++ t ∈ xorTerms fs₀ target₀ := fun t ht => by
        rw [antiTerm_cons_negVar, List.append_assoc, List.singleton_append]
        exact hterm (.neg (.var v) :: t) (by
          simp only [List.map_cons, xorTerms, List.mem_append, List.mem_map]
          right
          exact ⟨t, ht, rfl⟩)
      let oR := pushXorFlatOfParityClausesAux hd2 fs₀ target₀ totalLen hfs₀_nx hfs₀_d hsz
        vs target (⟨v, true⟩ :: pfx) (by simp only [List.length_cons] at hlen ⊢; omega)
        hsufR htermR oL.builder
      have hoL_at_oR : ac0FregeGet (ac0FregeRun [] oR.builder.steps) oL.idx =
          some ⟨antiTerm (⟨v, false⟩ :: pfx), [xorFlat fs₀ target₀]⟩ := by
        have hg := ac0FregeRun_mono_get oL.builder.steps oR.extra oL.idx _ oL.valid_get
        rw [← oR.steps_eq] at hg
        exact hg
      let oWkL := pushStruct (antiTerm (⟨v, false⟩ :: pfx)) [xorFlat fs₀ target₀]
        (.var v :: antiTerm pfx) [xorFlat fs₀ target₀]
        (fun z hz => by
          rw [antiTerm_cons_var] at hz
          rcases List.mem_append.mp hz with h1 | h2
          · exact List.mem_cons_of_mem _ h1
          · rcases List.mem_singleton.mp h2; exact List.mem_cons_self)
        (fun _ h => h)
        (fun z hz => by rcases List.mem_cons.mp hz with rfl | hz'; rfl; exact hΓ_nx z hz')
        (fun _ h => by rcases List.mem_singleton.mp h; exact hfin_nx)
        (fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz'
          · simp [AC02Formula.depth]
          · exact hΓ_d z hz')
        (fun _ h => by rcases List.mem_singleton.mp h; exact hfin_d)
        (by
          dsimp only [AC02Formula.size, AC02Formula.size.sumSize]
          have ha := antiTerm_sumSize pfx
          omega)
        oR.builder oL.idx hoL_at_oR
      have hoR_at_oWkL : ac0FregeGet (ac0FregeRun [] oWkL.builder.steps) oR.idx =
          some ⟨antiTerm (⟨v, true⟩ :: pfx), [xorFlat fs₀ target₀]⟩ := by
        have hg := ac0FregeRun_mono_get oR.builder.steps oWkL.extra oR.idx _ oR.valid_get
        rw [← oWkL.steps_eq] at hg
        exact hg
      let oWkR := pushStruct (antiTerm (⟨v, true⟩ :: pfx)) [xorFlat fs₀ target₀]
        (.neg (.var v) :: antiTerm pfx) [.var v, xorFlat fs₀ target₀]
        (fun z hz => by
          rw [antiTerm_cons_negVar] at hz
          rcases List.mem_append.mp hz with h1 | h2
          · exact List.mem_cons_of_mem _ h1
          · rcases List.mem_singleton.mp h2; exact List.mem_cons_self)
        (fun _ h => List.mem_cons_of_mem _ h)
        (fun z hz => by rcases List.mem_cons.mp hz with rfl | hz'; rfl; exact hΓ_nx z hz')
        (fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz'
          · rfl
          · rcases List.mem_singleton.mp hz'; exact hfin_nx)
        (fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz'
          · dsimp only [AC02Formula.depth]
            omega
          · exact hΓ_d z hz')
        (fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz'
          · simp [AC02Formula.depth]
          · rcases List.mem_singleton.mp hz'; exact hfin_d)
        (by
          dsimp only [AC02Formula.size, AC02Formula.size.sumSize]
          have ha := antiTerm_sumSize pfx
          omega)
        oWkL.builder oR.idx hoR_at_oWkL
      have hoLem_at_oWkR : ac0FregeGet (ac0FregeRun [] oWkR.builder.steps) oLem.idx =
          some ⟨antiTerm pfx, [.neg (.var v), .var v, xorFlat fs₀ target₀]⟩ := by
        have hg := ac0FregeRun_mono_get oLem.builder.steps
          (oL.extra ++ oR.extra ++ oWkL.extra ++ oWkR.extra) oLem.idx _ oLem.valid_get
        rw [← List.append_assoc, ← List.append_assoc, ← List.append_assoc,
          ← oL.steps_eq, ← oR.steps_eq, ← oWkL.steps_eq, ← oWkR.steps_eq] at hg
        exact hg
      let oCut1 := pushCut (.neg (.var v)) (antiTerm pfx) [.var v, xorFlat fs₀ target₀]
        hΓ_d (fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz'
          · simp [AC02Formula.depth]
          · rcases List.mem_singleton.mp hz'; exact hfin_d)
        (by
          dsimp only [AC02Formula.size, AC02Formula.size.sumSize]
          have ha := antiTerm_sumSize pfx
          omega)
        oWkR.builder oLem.idx oWkR.idx hoLem_at_oWkR oWkR.valid_get
      have hoWkL_at_oCut1 : ac0FregeGet (ac0FregeRun [] oCut1.builder.steps) oWkL.idx =
          some ⟨.var v :: antiTerm pfx, [xorFlat fs₀ target₀]⟩ := by
        have hg := ac0FregeRun_mono_get oWkL.builder.steps (oWkR.extra ++ oCut1.extra) oWkL.idx _ oWkL.valid_get
        rw [← List.append_assoc, ← oWkR.steps_eq, ← oCut1.steps_eq] at hg
        exact hg
      let oCut2 := pushCut (.var v) (antiTerm pfx) [xorFlat fs₀ target₀]
        hΓ_d (fun _ h => by rcases List.mem_singleton.mp h; exact hfin_d)
        (by
          dsimp only [AC02Formula.size, AC02Formula.size.sumSize]
          have ha := antiTerm_sumSize pfx
          omega)
        oCut1.builder oCut1.idx oWkL.idx oCut1.valid_get hoWkL_at_oCut1
      exact {
        builder := oCut2.builder
        idx := oCut2.idx
        extra := oAx.extra ++ oNr.extra ++ oLem.extra ++ oL.extra ++ oR.extra ++
          oWkL.extra ++ oWkR.extra ++ oCut1.extra ++ oCut2.extra
        steps_eq := by
          rw [oCut2.steps_eq, oCut1.steps_eq, oWkR.steps_eq, oWkL.steps_eq,
            oR.steps_eq, oL.steps_eq, oLem.steps_eq, oNr.steps_eq, oAx.steps_eq]
          simp [List.append_assoc]
        extra_le := by
          simp only [List.length_append, List.length_cons]
          exact parityClauses_cons_extra_le vs.length totalLen
            oAx.extra.length oNr.extra.length oLem.extra.length oL.extra.length oR.extra.length
            oWkL.extra.length oWkR.extra.length oCut1.extra.length oCut2.extra.length
            oAx.extra_le oNr.extra_le oLem.extra_le oL.extra_le oR.extra_le
            oWkL.extra_le oWkR.extra_le oCut1.extra_le oCut2.extra_le
        valid_get := oCut2.valid_get }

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
  have hgoal_nx : goalF.hasNoXor = true := xorFlat_hasNoXor (A ++ B) (xor bA bB) fun f hf => by
    rcases List.mem_append.mp hf with h1 | h2
    · exact hA_nx f h1
    · exact hB_nx f h2
  have hgoal_d : goalF.depth ≤ d :=
    Nat.le_trans (xorFlat_depth_le (A ++ B) (xor bA bB) (D := d - 2) fun f hf => by
      rcases List.mem_append.mp hf with h1 | h2
      · have := hA_d f h1; omega
      · have := hB_d f h2; omega) (by omega)
  have hAB_xs_nx : ∀ x ∈ (xorTerms (A ++ B) (xor bA bB)).map AC02Formula.andList, x.hasNoXor = true := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
    exact hasNoXor_andList_of t fun y hy => by
      obtain ⟨f, hf, hxf | hxf⟩ := xorTerms_mem_elem ht hy
      · rw [hxf]
        rcases List.mem_append.mp hf with h1 | h2
        · exact hA_nx f h1
        · exact hB_nx f h2
      · rw [hxf]
        rcases List.mem_append.mp hf with h1 | h2
        · exact hA_nx f h1
        · exact hB_nx f h2
  have hB_nx' : (xorFlat B bB).hasNoXor = true := xorFlat_hasNoXor B bB hB_nx
  have hB_d' : (xorFlat B bB).depth ≤ d :=
    Nat.le_trans (xorFlat_depth_le B bB (D := d - 2) fun f hf => by have := hB_d f hf; omega) (by omega)
  have hA_nx' : (xorFlat A bA).hasNoXor = true := xorFlat_hasNoXor A bA hA_nx
  have hA_d' : (xorFlat A bA).depth ≤ d :=
    Nat.le_trans (xorFlat_depth_le A bA (D := d - 2) fun f hf => by have := hA_d f hf; omega) (by omega)
  have hElimA := pushXorFlatElim hd2 A [] [goalF] bA
    (2 ^ B.length * (2 * A.length + 4 * B.length + 6) + 4)
    hA_nx (fun _ h => by cases h) (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact hgoal_nx)
    hA_d (fun _ h => by cases h) (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact hgoal_d)
    (fun tA htA => by
      have h0 := hsz_A tA htA
      dsimp only [goalF, AC02Formula.size.sumSize]
      have hBpos : 0 < (xorFlat B bB).size := by dsimp only [xorFlat, AC02Formula.size]; omega
      omega)
    (by
      dsimp only [goalF, AC02Formula.size.sumSize]
      have hBpos : 0 < (xorFlat B bB).size := by dsimp only [xorFlat, AC02Formula.size]; omega
      omega)
    b
    (fun b0 hext tA => by
      have hjB := hext.get hiB
      have htA_nx : ∀ y ∈ tA.1, y.hasNoXor = true := fun y hy => by
        obtain ⟨f, hf, hxf | hxf⟩ := xorTerms_mem_elem tA.2 hy
        · rw [hxf]; exact hA_nx f hf
        · rw [hxf]; exact hA_nx f hf
      have htA_d : ∀ y ∈ tA.1, y.depth ≤ d := fun y hy => by
        obtain ⟨f, hf, hxf | hxf⟩ := xorTerms_mem_elem tA.2 hy
        · rw [hxf]; have := hA_d f hf; omega
        · rw [hxf]; dsimp only [AC02Formula.depth]; have := hA_d f hf; omega
      let oWkB := pushStruct [] [xorFlat B bB] tA.1 [xorFlat B bB, goalF]
        (fun _ h => by cases h)
        (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact List.mem_cons_self)
        htA_nx
        (fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact hB_nx'
          · rcases List.mem_singleton.mp hz' with rfl; exact hgoal_nx)
        htA_d
        (fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact hB_d'
          · rcases List.mem_singleton.mp hz' with rfl; exact hgoal_d)
        (by
          dsimp only [goalF, AC02Formula.size.sumSize]
          have h0 := hsz_A tA.1 tA.2
          omega)
        b0 iB hjB
      have hElimB := pushXorFlatElim hd2 B tA.1 [goalF] bB (2 * (A.length + B.length) + 2)
        hB_nx htA_nx (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact hgoal_nx)
        hB_d htA_d (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact hgoal_d)
        (fun tB htB => by
          have h0 := hsz_B tA.1 tA.2 tB htB
          dsimp only [goalF, AC02Formula.size.sumSize] at h0 ⊢
          have hlen_sz : (AC02Formula.andList (tA.1 ++ tB)).size =
              AC02Formula.size.sumSize tA.1 + AC02Formula.size.sumSize tB + 1 := by
            rw [size_andList, sumSize_append]
          have htb_sz : (AC02Formula.andList tB).size = AC02Formula.size.sumSize tB + 1 := size_andList tB
          omega)
        (by
          dsimp only [goalF, AC02Formula.size.sumSize]
          have htA0 := hsz_A tA.1 tA.2
          omega)
        oWkB.builder
        (fun b1 _ tB => by
          have hmemAB : tA.1 ++ tB.1 ∈ xorTerms (A ++ B) (xor bA bB) := xorTerms_append_mem tA.2 tB.2
          have htB_nx : ∀ y ∈ tB.1, y.hasNoXor = true := fun y hy => by
            obtain ⟨f, hf, hxf | hxf⟩ := xorTerms_mem_elem tB.2 hy
            · rw [hxf]; exact hB_nx f hf
            · rw [hxf]; exact hB_nx f hf
          have hΓ_nx : ∀ y ∈ tB.1 ++ tA.1, y.hasNoXor = true := fun y hy => by
            rcases List.mem_append.mp hy with h1 | h2
            · exact htB_nx y h1
            · exact htA_nx y h2
          have hΓ_d : ∀ y ∈ tB.1 ++ tA.1, y.depth ≤ d := fun y hy => by
            rcases List.mem_append.mp hy with h1 | h2
            · obtain ⟨f, hf, hxf | hxf⟩ := xorTerms_mem_elem tB.2 h1
              · rw [hxf]; have := hB_d f hf; omega
              · rw [hxf]; dsimp only [AC02Formula.depth]; have := hB_d f hf; omega
            · exact htA_d y h2
          have hts_d : ∀ y ∈ tA.1 ++ tB.1, y.depth + 1 ≤ d := fun y hy => by
            rcases List.mem_append.mp hy with h1 | h2
            · obtain ⟨f, hf, hxf | hxf⟩ := xorTerms_mem_elem tA.2 h1
              · rw [hxf]; have := hA_d f hf; omega
              · rw [hxf]; dsimp only [AC02Formula.depth]; have := hA_d f hf; omega
            · obtain ⟨f, hf, hxf | hxf⟩ := xorTerms_mem_elem tB.2 h2
              · rw [hxf]; have := hB_d f hf; omega
              · rw [hxf]; dsimp only [AC02Formula.depth]; have := hB_d f hf; omega
          have hpk_sz : (AC02Formula.andList (tA.1 ++ tB.1)).size +
              AC02Formula.size.sumSize (tB.1 ++ tA.1) +
              AC02Formula.size.sumSize ([] : List (AC02Formula n)) + 1 ≤ maxSz := by
            have h0 := hsz_B tA.1 tA.2 tB.1 tB.2
            dsimp only [AC02Formula.size.sumSize]
            rw [sumSize_append]
            omega
          let op1 := pushPackAndListWith (by omega) (tA.1 ++ tB.1) (tB.1 ++ tA.1) [] 2
            hts_d hΓ_nx (fun _ h => by cases h) hΓ_d (fun _ h => by cases h) hpk_sz b1
            (fun b2 _ x => pushAxStruct x.1 (tB.1 ++ tA.1) []
              (by
                rcases List.mem_append.mp x.2 with h1 | h2
                · exact List.mem_append_right _ h1
                · exact List.mem_append_left _ h2)
              (hΓ_nx x.1 (by
                rcases List.mem_append.mp x.2 with h1 | h2
                · exact List.mem_append_right _ h1
                · exact List.mem_append_left _ h2))
              hΓ_nx (fun _ h => by cases h) hΓ_d (fun _ h => by cases h)
              (by
                have h0 := hsz_B tA.1 tA.2 tB.1 tB.2
                have hs1 := sumSize_mem_le (tA.1 ++ tB.1) x.2
                rw [size_andList, sumSize_append] at h0
                rw [sumSize_append] at hs1
                omega)
              (by
                have h0 := hsz_B tA.1 tA.2 tB.1 tB.2
                have hs1 := sumSize_mem_le (tA.1 ++ tB.1) x.2
                dsimp only [AC02Formula.size.sumSize]
                rw [size_andList, sumSize_append] at h0
                rw [sumSize_append] at hs1 ⊢
                omega)
              b2)
          have hor_sz2 : goalF.size + AC02Formula.size.sumSize (tB.1 ++ tA.1) +
              AC02Formula.size.sumSize ([] : List (AC02Formula n)) + 1 ≤ maxSz := by
            have h0 := hsz_B tA.1 tA.2 tB.1 tB.2
            dsimp only [goalF, AC02Formula.size, AC02Formula.size.sumSize] at h0 ⊢
            rw [sumSize_append] at h0 ⊢
            omega
          let op2 := pushOrRFind (.andList (tA.1 ++ tB.1))
            ((xorTerms (A ++ B) (xor bA bB)).map .andList)
            (tB.1 ++ tA.1) [] (List.mem_map_of_mem hmemAB) hAB_xs_nx hgoal_d hΓ_d
            (fun _ h => by cases h) hor_sz2 op1.builder op1.idx op1.valid_get
          exact (op1.seqStep op2).weakenBound (by
            rw [List.length_append, xorTerms_mem_len tA.2, xorTerms_mem_len tB.2]
            omega))
      have hoWkB_at_elim : ac0FregeGet (ac0FregeRun [] hElimB.builder.steps) oWkB.idx =
          some ⟨tA.1, [xorFlat B bB, goalF]⟩ := by
        have hg := ac0FregeRun_mono_get oWkB.builder.steps hElimB.extra oWkB.idx _ oWkB.valid_get
        rw [← hElimB.steps_eq] at hg
        exact hg
      let oCutB := pushCut (xorFlat B bB) tA.1 [goalF] htA_d
        (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact hgoal_d)
        (by have h0 := hsz_A tA.1 tA.2; dsimp only [goalF, AC02Formula.size.sumSize]; omega)
        hElimB.builder oWkB.idx hElimB.idx hoWkB_at_elim hElimB.valid_get
      refine congrArg (fun l => AC0Sequent.mk l [goalF]) (List.append_nil tA.1).symm ▸
        ((oWkB.seqStep hElimB).seqStep oCutB).weakenBound ?_
      have hlb := xorTerms_len_le B bB
      have hmul : (xorTerms B bB).length * (2 * (A.length + B.length) + 2 + 2 * B.length + 1) ≤
          2 ^ B.length * (2 * A.length + 4 * B.length + 6) :=
        Nat.mul_le_mul hlb (by omega)
      omega)
  have hiA_at : ac0FregeGet (ac0FregeRun [] hElimA.builder.steps) iA = some ⟨[], [xorFlat A bA]⟩ := by
    have hg := ac0FregeRun_mono_get b.steps hElimA.extra iA _ hiA
    rw [← hElimA.steps_eq] at hg
    exact hg
  let oWkA := pushStruct [] [xorFlat A bA] [] [xorFlat A bA, goalF]
    (fun _ h => by cases h)
    (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact List.mem_cons_self)
    (fun _ h => by cases h)
    (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact hA_nx'
      · rcases List.mem_singleton.mp hz' with rfl; exact hgoal_nx)
    (fun _ h => by cases h)
    (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact hA_d'
      · rcases List.mem_singleton.mp hz' with rfl; exact hgoal_d)
    (by dsimp only [goalF, AC02Formula.size.sumSize]; omega)
    hElimA.builder iA hiA_at
  have hElimA_at : ac0FregeGet (ac0FregeRun [] oWkA.builder.steps) hElimA.idx =
      some ⟨[xorFlat A bA], [goalF]⟩ := by
    have hg := ac0FregeRun_mono_get hElimA.builder.steps oWkA.extra hElimA.idx _ hElimA.valid_get
    rw [← oWkA.steps_eq] at hg
    exact hg
  let oCutA := pushCut (xorFlat A bA) [] [goalF] (fun _ h => by cases h)
    (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact hgoal_d)
    (by dsimp only [goalF, AC02Formula.size.sumSize]; omega)
    oWkA.builder oWkA.idx hElimA.idx oWkA.valid_get hElimA_at
  refine ((hElimA.seqStep oWkA).seqStep oCutA).weakenBound ?_
  have hla := xorTerms_len_le A bA
  have h1 : 2 ^ B.length * (2 * A.length + 4 * B.length + 6) + 4 + 2 * A.length + 1 ≤
      2 ^ B.length * (4 * (A.length + B.length) + 12) := by
    have hpB : 1 ≤ 2 ^ B.length := Nat.one_le_pow _ _ (by omega)
    nlinarith
  have h2 : (xorTerms A bA).length * (2 ^ B.length * (2 * A.length + 4 * B.length + 6) + 4 + 2 * A.length + 1) ≤
      2 ^ A.length * (2 ^ B.length * (4 * (A.length + B.length) + 12)) :=
    Nat.mul_le_mul hla h1
  rw [← Nat.mul_assoc, ← Nat.pow_add] at h2
  omega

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
  have hfsA_nx : ∀ f ∈ fsA, f.hasNoXor = true := fun f hf => by
    rcases List.mem_append.mp hf with h1 | h2
    · exact hp_nx f h1
    · rcases List.mem_cons.mp h2 with rfl | h3; exact hA_nx; exact hs_nx f h3
  have hfsB_nx : ∀ f ∈ fsB, f.hasNoXor = true := fun f hf => by
    rcases List.mem_append.mp hf with h1 | h2
    · exact hp_nx f h1
    · rcases List.mem_cons.mp h2 with rfl | h3; exact hB_nx; exact hs_nx f h3
  have hfsA_d : ∀ f ∈ fsA, f.depth + 2 ≤ d := fun f hf => by
    rcases List.mem_append.mp hf with h1 | h2
    · exact hp_d f h1
    · rcases List.mem_cons.mp h2 with rfl | h3; exact hA_d; exact hs_d f h3
  have hfsB_d : ∀ f ∈ fsB, f.depth + 2 ≤ d := fun f hf => by
    rcases List.mem_append.mp hf with h1 | h2
    · exact hp_d f h1
    · rcases List.mem_cons.mp h2 with rfl | h3; exact hB_d; exact hs_d f h3
  have hgoal_nx : goalF.hasNoXor = true := xorFlat_hasNoXor fsB bBool hfsB_nx
  have hgoal_d : goalF.depth ≤ d :=
    Nat.le_trans (xorFlat_depth_le fsB bBool (D := d - 2) fun f hf => by have := hfsB_d f hf; omega)
      (by omega)
  have hxsB_nx : ∀ x ∈ (xorTerms fsB bBool).map AC02Formula.andList, x.hasNoXor = true := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
    exact hasNoXor_andList_of t fun y hy => by
      obtain ⟨f, hf, hxf | hxf⟩ := xorTerms_mem_elem ht hy
      · rw [hxf]; exact hfsB_nx f hf
      · rw [hxf]; exact hfsB_nx f hf
  have hlenA : fsA.length = pfx.length + 1 + sfx.length := by simp [fsA]; omega
  have hElim := pushXorFlatElim hd2 fsA Γ₀ [goalF] bBool (4 * (pfx.length + 1 + sfx.length) + 5)
    hfsA_nx hΓ_nx (fun _ h => by rcases List.mem_singleton.mp h; exact hgoal_nx)
    hfsA_d hΓ_d (fun _ h => by rcases List.mem_singleton.mp h; exact hgoal_d)
    (fun t ht => by
      have hs := xorTerms_sumSize_le ht
      simp only [goalF, fsA, List.length_append, List.length_cons, sumSize_append,
        AC02Formula.size.sumSize, AC02Formula.size] at hs ⊢
      omega)
    (by
      dsimp only [goalF, fsA, fsB, AC02Formula.size.sumSize]
      omega)
    b
    (fun b0 hext t => by
      have ht_nx : ∀ y ∈ t.1, y.hasNoXor = true := fun y hy => by
        obtain ⟨f, hf, hxf | hxf⟩ := xorTerms_mem_elem t.2 hy
        · rw [hxf]; exact hfsA_nx f hf
        · rw [hxf]; exact hfsA_nx f hf
      have hΓ_nx' : ∀ y ∈ t.1 ++ Γ₀, y.hasNoXor = true := fun y hy => by
        rcases List.mem_append.mp hy with h1 | h2
        · exact ht_nx y h1
        · exact hΓ_nx y h2
      have hΓ_d' : ∀ y ∈ t.1 ++ Γ₀, y.depth ≤ d := fun y hy => by
        rcases List.mem_append.mp hy with h1 | h2
        · obtain ⟨f, hf, hxf | hxf⟩ := xorTerms_mem_elem t.2 h1
          · rw [hxf]; have := hfsA_d f hf; omega
          · rw [hxf]; dsimp only [AC02Formula.depth]; have := hfsA_d f hf; omega
        · exact hΓ_d y h2
      match xorTermsReplaceAt A B pfx sfx bBool t.1 t.2 with
      | Sum.inl pos =>
        let t' := pos.t1 ++ B :: pos.t2
        have ht'_mem : t' ∈ xorTerms fsB bBool := pos.mem_g
        have ht'_d : ∀ y ∈ t', y.depth + 1 ≤ d := fun y hy => by
          obtain ⟨f, hf, hxf | hxf⟩ := xorTerms_mem_elem ht'_mem hy
          · rw [hxf]; have := hfsB_d f hf; omega
          · rw [hxf]; dsimp only [AC02Formula.depth]; have := hfsB_d f hf; omega
        have hlen_t' : t'.length = pfx.length + 1 + sfx.length := by
          have h1 := xorTerms_mem_len ht'_mem; simp only [fsB, List.length_append, List.length_cons] at h1; omega
        have hsz_t' : AC02Formula.size.sumSize pos.t1 + B.size + AC02Formula.size.sumSize pos.t2 ≤
            AC02Formula.size.sumSize pfx + B.size + AC02Formula.size.sumSize sfx +
              pfx.length + sfx.length + 1 := by
          have hs := xorTerms_sumSize_le ht'_mem
          simp only [t', fsB, List.length_append, List.length_cons, sumSize_append,
            AC02Formula.size.sumSize] at hs
          omega
        have hsz_t : AC02Formula.size.sumSize t.1 ≤
            AC02Formula.size.sumSize pfx + A.size + AC02Formula.size.sumSize sfx +
              pfx.length + sfx.length + 1 := by
          have hs := xorTerms_sumSize_le t.2
          simp only [fsA, List.length_append, List.length_cons, sumSize_append,
            AC02Formula.size.sumSize] at hs
          omega
        have hA_in : A ∈ t.1 ++ Γ₀ :=
          List.mem_append_left _ (pos.eq_pos ▸ List.mem_append_right _ List.mem_cons_self)
        let op1 := pushPackAndListWith (by omega) t' (t.1 ++ Γ₀) [] 2
          ht'_d hΓ_nx' (fun _ h => by cases h) hΓ_d' (fun _ h => by cases h)
          (by simp only [t', sumSize_append, AC02Formula.size, AC02Formula.size.sumSize]; omega)
          b0
          (fun b1 hext1 x => by
            by_cases hxB : x.1 = B
            · have hiAB' : ac0FregeGet (ac0FregeRun [] b1.steps) iAB = some ⟨A :: Γ₀, [x.1]⟩ := by
                rw [hxB]; exact (hext.trans hext1).get hiAB
              exact (pushStruct (A :: Γ₀) [x.1] (t.1 ++ Γ₀) [x.1]
                (fun y hy => by
                  rcases List.mem_cons.mp hy with rfl | hy'
                  · exact hA_in
                  · exact List.mem_append_right _ hy')
                (fun _ h => h) hΓ_nx' (fun _ h => by rcases List.mem_singleton.mp h; rw [hxB]; exact hB_nx)
                hΓ_d' (fun _ h => by rcases List.mem_singleton.mp h; rw [hxB]; omega)
                (by simp only [sumSize_append, AC02Formula.size.sumSize]; rw [hxB]; omega)
                b1 iAB hiAB').weakenBound (by omega)
            · have hx_in_t : x.1 ∈ t.1 := by
                have hm := x.2
                dsimp only [t'] at hm
                rw [pos.eq_pos]
                rcases List.mem_append.mp hm with h1 | h2
                · exact List.mem_append_left _ h1
                · rcases List.mem_cons.mp h2 with hxb | h3
                  · exact False.elim (hxB hxb)
                  · exact List.mem_append_right _ (List.mem_cons_of_mem _ h3)
              exact pushAxStruct x.1 (t.1 ++ Γ₀) [] (List.mem_append_left _ hx_in_t)
                (ht_nx x.1 hx_in_t) hΓ_nx' (fun _ h => by cases h) hΓ_d' (fun _ h => by cases h)
                (by have := sumSize_mem_le t.1 hx_in_t; omega)
                (by have := sumSize_mem_le t.1 hx_in_t; simp only [sumSize_append, AC02Formula.size.sumSize]
                    omega)
                b1)
        let op2 := pushOrRFind (.andList t') ((xorTerms fsB bBool).map .andList)
          (t.1 ++ Γ₀) [] (List.mem_map_of_mem ht'_mem) hxsB_nx hgoal_d hΓ_d'
          (fun _ h => by cases h)
          (by dsimp only [xorFlat, fsB] at hsz_exp; simp only [fsB, sumSize_append, AC02Formula.size.sumSize]; omega)
          op1.builder op1.idx op1.valid_get
        exact (op1.seqStep op2).weakenBound (by rw [hlen_t']; omega)
      | Sum.inr pos =>
        let t' := pos.t1 ++ .neg B :: pos.t2
        have ht'_mem : t' ∈ xorTerms fsB bBool := pos.mem_neg_g
        have ht'_d : ∀ y ∈ t', y.depth + 1 ≤ d := fun y hy => by
          obtain ⟨f, hf, hxf | hxf⟩ := xorTerms_mem_elem ht'_mem hy
          · rw [hxf]; have := hfsB_d f hf; omega
          · rw [hxf]; dsimp only [AC02Formula.depth]; have := hfsB_d f hf; omega
        have hlen_t' : t'.length = pfx.length + 1 + sfx.length := by
          have h1 := xorTerms_mem_len ht'_mem; simp only [fsB, List.length_append, List.length_cons] at h1; omega
        have hsz_t' : AC02Formula.size.sumSize pos.t1 + B.size + 1 + AC02Formula.size.sumSize pos.t2 ≤
            AC02Formula.size.sumSize pfx + B.size + AC02Formula.size.sumSize sfx +
              pfx.length + sfx.length + 1 := by
          have hs := xorTerms_sumSize_le ht'_mem
          simp only [t', fsB, List.length_append, List.length_cons, sumSize_append,
            AC02Formula.size.sumSize, AC02Formula.size] at hs
          omega
        have hsz_t : AC02Formula.size.sumSize t.1 ≤
            AC02Formula.size.sumSize pfx + A.size + AC02Formula.size.sumSize sfx +
              pfx.length + sfx.length + 1 := by
          have hs := xorTerms_sumSize_le t.2
          simp only [fsA, List.length_append, List.length_cons, sumSize_append,
            AC02Formula.size.sumSize] at hs
          omega
        have hnA_in : .neg A ∈ t.1 ++ Γ₀ :=
          List.mem_append_left _ (pos.eq_pos ▸ List.mem_append_right _ List.mem_cons_self)
        let op1 := pushPackAndListWith (by omega) t' (t.1 ++ Γ₀) [] 4
          ht'_d hΓ_nx' (fun _ h => by cases h) hΓ_d' (fun _ h => by cases h)
          (by simp only [t', sumSize_append, AC02Formula.size, AC02Formula.size.sumSize]; omega)
          b0
          (fun b1 hext1 x => by
            by_cases hxB : x.1 = .neg B
            · let s1 := pushNegL A (B :: Γ₀) [] (by omega)
                (fun y hy => by rcases List.mem_cons.mp hy with rfl | hy'; omega; exact hΓ_d y hy')
                (fun _ h => by cases h)
                (by dsimp only [AC02Formula.size, AC02Formula.size.sumSize]; omega)
                b1 iBA ((hext.trans hext1).get hiBA)
              let s2 := pushStruct (.neg A :: B :: Γ₀) [] (B :: .neg A :: Γ₀) []
                (fun y hy => by
                  rcases List.mem_cons.mp hy with rfl | hy1
                  · exact List.mem_cons_of_mem _ List.mem_cons_self
                  · rcases List.mem_cons.mp hy1 with rfl | hy2
                    · exact List.mem_cons_self
                    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy2))
                (fun _ h => by cases h)
                (fun y hy => by
                  rcases List.mem_cons.mp hy with rfl | hy1
                  · exact hB_nx
                  · rcases List.mem_cons.mp hy1 with rfl | hy2
                    · exact hA_nx
                    · exact hΓ_nx y hy2)
                (fun _ h => by cases h)
                (fun y hy => by
                  rcases List.mem_cons.mp hy with rfl | hy1
                  · omega
                  · rcases List.mem_cons.mp hy1 with rfl | hy2
                    · dsimp only [AC02Formula.depth]; omega
                    · exact hΓ_d y hy2)
                (fun _ h => by cases h)
                (by dsimp only [AC02Formula.size, AC02Formula.size.sumSize]; omega)
                s1.builder s1.idx s1.valid_get
              let s3 := pushNegR B (.neg A :: Γ₀) [] (by omega)
                (fun y hy => by
                  rcases List.mem_cons.mp hy with rfl | hy'
                  · dsimp only [AC02Formula.depth]; omega
                  · exact hΓ_d y hy')
                (fun _ h => by cases h)
                (by dsimp only [AC02Formula.size, AC02Formula.size.sumSize]; omega)
                s2.builder s2.idx s2.valid_get
              let s4 := pushStruct (.neg A :: Γ₀) [.neg B] (t.1 ++ Γ₀) [x.1]
                (fun y hy => by
                  rcases List.mem_cons.mp hy with rfl | hy'
                  · exact hnA_in
                  · exact List.mem_append_right _ hy')
                (fun _ h => by rw [hxB]; exact h) hΓ_nx'
                (fun _ h => by rcases List.mem_singleton.mp h; rw [hxB]; exact hB_nx)
                hΓ_d' (fun _ h => by rcases List.mem_singleton.mp h; rw [hxB]; dsimp only [AC02Formula.depth]; omega)
                (by rw [hxB]; simp only [sumSize_append, AC02Formula.size, AC02Formula.size.sumSize]; omega)
                s3.builder s3.idx s3.valid_get
              exact (((s1.seqStep s2).seqStep s3).seqStep s4).weakenBound (by omega)
            · have hx_in_t : x.1 ∈ t.1 := by
                have hm := x.2
                dsimp only [t'] at hm
                rw [pos.eq_pos]
                rcases List.mem_append.mp hm with h1 | h2
                · exact List.mem_append_left _ h1
                · rcases List.mem_cons.mp h2 with hxb | h3
                  · exact False.elim (hxB hxb)
                  · exact List.mem_append_right _ (List.mem_cons_of_mem _ h3)
              exact (pushAxStruct x.1 (t.1 ++ Γ₀) [] (List.mem_append_left _ hx_in_t)
                (ht_nx x.1 hx_in_t) hΓ_nx' (fun _ h => by cases h) hΓ_d' (fun _ h => by cases h)
                (by have := sumSize_mem_le t.1 hx_in_t; omega)
                (by have := sumSize_mem_le t.1 hx_in_t; simp only [sumSize_append, AC02Formula.size.sumSize]
                    omega)
                b1).weakenBound (by omega))
        let op2 := pushOrRFind (.andList t') ((xorTerms fsB bBool).map .andList)
          (t.1 ++ Γ₀) [] (List.mem_map_of_mem ht'_mem) hxsB_nx hgoal_d hΓ_d'
          (fun _ h => by cases h)
          (by dsimp only [xorFlat, fsB] at hsz_exp; simp only [fsB, sumSize_append, AC02Formula.size.sumSize]; omega)
          op1.builder op1.idx op1.valid_get
        exact (op1.seqStep op2).weakenBound (by rw [hlen_t']; omega))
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
  have hsz_exp : (xorFlat (pfx ++ .var e :: sfx) bBool).size +
      (xorFlat (pfx ++ .const false :: sfx) (xor bBool hsig)).size +
      3 * (AC02Formula.size.sumSize pfx + AC02Formula.size.sumSize sfx +
        pfx.length + sfx.length + 4) +
      AC02Formula.size.sumSize Γ₀ + 20 ≤ maxSz := by
    have h0 := hsz_max
    simp only [sumSize_append, AC02Formula.size.sumSize, AC02Formula.size] at h0
    omega
  have hfsV_nx : ∀ f ∈ fsV, f.hasNoXor = true := fun f hf => by
    rcases List.mem_append.mp hf with h1 | h2
    · exact hp_nx f h1
    · rcases List.mem_cons.mp h2 with rfl | h3; rfl; exact hs_nx f h3
  have hfsC_nx : ∀ f ∈ fsC, f.hasNoXor = true := fun f hf => by
    rcases List.mem_append.mp hf with h1 | h2
    · exact hp_nx f h1
    · rcases List.mem_cons.mp h2 with rfl | h3; rfl; exact hs_nx f h3
  have hfsV_d : ∀ f ∈ fsV, f.depth + 2 ≤ d := fun f hf => by
    rcases List.mem_append.mp hf with h1 | h2
    · exact hp_d f h1
    · rcases List.mem_cons.mp h2 with rfl | h3; simp [AC02Formula.depth]; exact hd2; exact hs_d f h3
  have hfsC_d : ∀ f ∈ fsC, f.depth + 2 ≤ d := fun f hf => by
    rcases List.mem_append.mp hf with h1 | h2
    · exact hp_d f h1
    · rcases List.mem_cons.mp h2 with rfl | h3; simp [AC02Formula.depth]; exact hd2; exact hs_d f h3
  have hgoal_nx : goalF.hasNoXor = true := xorFlat_hasNoXor fsC bC hfsC_nx
  have hgoal_d : goalF.depth ≤ d :=
    Nat.le_trans (xorFlat_depth_le fsC bC (D := d - 2) fun f hf => by have := hfsC_d f hf; omega)
      (by omega)
  have hxsC_nx : ∀ x ∈ (xorTerms fsC bC).map AC02Formula.andList, x.hasNoXor = true := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
    exact hasNoXor_andList_of t fun y hy => by
      obtain ⟨f, hf, hxf | hxf⟩ := xorTerms_mem_elem ht hy
      · rw [hxf]; exact hfsC_nx f hf
      · rw [hxf]; exact hfsC_nx f hf
  have hlenV : fsV.length = pfx.length + 1 + sfx.length := by simp [fsV]; omega
  have hElim := pushXorFlatElim hd2 fsV Γ₀ [goalF] bBool (3 * (pfx.length + 1 + sfx.length) + 5)
    hfsV_nx hΓ_nx (fun _ h => by rcases List.mem_singleton.mp h; exact hgoal_nx)
    hfsV_d hΓ_d (fun _ h => by rcases List.mem_singleton.mp h; exact hgoal_d)
    (fun t ht => by
      have hs := xorTerms_sumSize_le ht
      simp only [goalF, fsV, fsC, bC, List.length_append, List.length_cons, sumSize_append,
        AC02Formula.size.sumSize, AC02Formula.size] at hs ⊢
      omega)
    (by
      dsimp only [goalF, fsV, fsC, bC, AC02Formula.size.sumSize]
      omega)
    b
    (fun b0 _ t => by
      have ht_nx : ∀ y ∈ t.1, y.hasNoXor = true := fun y hy => by
        obtain ⟨f, hf, hxf | hxf⟩ := xorTerms_mem_elem t.2 hy
        · rw [hxf]; exact hfsV_nx f hf
        · rw [hxf]; exact hfsV_nx f hf
      have hΓ_nx' : ∀ y ∈ t.1 ++ Γ₀, y.hasNoXor = true := fun y hy => by
        rcases List.mem_append.mp hy with h1 | h2
        · exact ht_nx y h1
        · exact hΓ_nx y h2
      have hΓ_d' : ∀ y ∈ t.1 ++ Γ₀, y.depth ≤ d := fun y hy => by
        rcases List.mem_append.mp hy with h1 | h2
        · obtain ⟨f, hf, hxf | hxf⟩ := xorTerms_mem_elem t.2 h1
          · rw [hxf]; have := hfsV_d f hf; omega
          · rw [hxf]; dsimp only [AC02Formula.depth]; have := hfsV_d f hf; omega
        · exact hΓ_d y h2
      match xorTermsReplaceAt (.var e) (.const false) pfx sfx bBool t.1 t.2 with
      | Sum.inl pos =>
        cases hsig
        · exact (pushXorSubstSameAtom (by omega) e t.1 Γ₀ goalF
            (List.mem_append_left _ (pos.eq_pos ▸ List.mem_append_right _ List.mem_cons_self))
            (List.mem_append_right _ hmemΓ) hΓ_nx' hgoal_nx hΓ_d' hgoal_d
            (by omega) (by omega)
            (by
              have hs := xorTerms_sumSize_le t.2
              simp only [fsV, List.length_append, List.length_cons, sumSize_append,
                AC02Formula.size.sumSize, AC02Formula.size] at hs
              dsimp only [goalF, fsC, bC]
              omega)
            b0).weakenBound (by omega)
        · exact (pushXorSubstConstTerm hd2 pfx sfx Γ₀ bC t.1 pos.t1 pos.t2 (Or.inl pos.eq_pos)
            (by simpa [bC, fsC] using pos.mem_neg_g) hfsC_d ht_nx hΓ_nx' hΓ_d' hxsC_nx hgoal_d
            (by omega)
            (by
              have hs := xorTerms_sumSize_le t.2
              simp only [fsV, List.length_append, List.length_cons, sumSize_append,
                AC02Formula.size.sumSize, AC02Formula.size] at hs
              omega)
            (by
              have hs := xorTerms_sumSize_le t.2
              simp only [fsV, List.length_append, List.length_cons, sumSize_append,
                AC02Formula.size.sumSize, AC02Formula.size] at hs
              omega)
            (by
              have hs1 := xorTerms_sumSize_le (by simpa [bC, fsC] using pos.mem_neg_g)
              have hs2 := xorTerms_sumSize_le t.2
              simp only [fsV, List.length_append, List.length_cons, sumSize_append,
                AC02Formula.size.sumSize, AC02Formula.size] at hs1 hs2
              omega)
            (by
              have hs := xorTerms_sumSize_le t.2
              simp only [fsV, List.length_append, List.length_cons, sumSize_append,
                AC02Formula.size.sumSize, AC02Formula.size] at hs
              dsimp only [fsC, bC]
              omega)
            b0).weakenBound (by omega)
      | Sum.inr pos =>
        cases hsig
        · exact (pushXorSubstConstTerm hd2 pfx sfx Γ₀ bC t.1 pos.t1 pos.t2 (Or.inr pos.eq_pos)
            (by simpa [bC, fsC] using pos.mem_neg_g) hfsC_d ht_nx hΓ_nx' hΓ_d' hxsC_nx hgoal_d
            (by omega)
            (by
              have hs := xorTerms_sumSize_le t.2
              simp only [fsV, List.length_append, List.length_cons, sumSize_append,
                AC02Formula.size.sumSize, AC02Formula.size] at hs
              omega)
            (by
              have hs := xorTerms_sumSize_le t.2
              simp only [fsV, List.length_append, List.length_cons, sumSize_append,
                AC02Formula.size.sumSize, AC02Formula.size] at hs
              omega)
            (by
              have hs1 := xorTerms_sumSize_le (by simpa [bC, fsC] using pos.mem_neg_g)
              have hs2 := xorTerms_sumSize_le t.2
              simp only [fsV, List.length_append, List.length_cons, sumSize_append,
                AC02Formula.size.sumSize, AC02Formula.size] at hs1 hs2
              omega)
            (by
              have hs := xorTerms_sumSize_le t.2
              simp only [fsV, List.length_append, List.length_cons, sumSize_append,
                AC02Formula.size.sumSize, AC02Formula.size] at hs
              dsimp only [fsC, bC]
              omega)
            b0).weakenBound (by omega)
        · exact (pushXorSubstSameAtom (by omega) e t.1 Γ₀ goalF
            (List.mem_append_right _ hmemΓ)
            (List.mem_append_left _ (pos.eq_pos ▸ List.mem_append_right _ List.mem_cons_self))
            hΓ_nx' hgoal_nx hΓ_d' hgoal_d
            (by omega) (by omega)
            (by
              have hs := xorTerms_sumSize_le t.2
              simp only [fsV, List.length_append, List.length_cons, sumSize_append,
                AC02Formula.size.sumSize, AC02Formula.size] at hs
              dsimp only [goalF, fsC, bC]
              omega)
            b0).weakenBound (by omega))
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
  have hsz_exp : (xorFlat (pfx ++ .var e :: sfx) bBool).size +
      (xorFlat (pfx ++ .const false :: sfx) (xor bBool hsig)).size +
      3 * (AC02Formula.size.sumSize pfx + AC02Formula.size.sumSize sfx +
        pfx.length + sfx.length + 4) +
      AC02Formula.size.sumSize Γ₀ + 20 ≤ maxSz := by
    have h0 := hsz_max
    simp only [sumSize_append, AC02Formula.size.sumSize, AC02Formula.size] at h0
    omega
  have hfsV_nx : ∀ f ∈ fsV, f.hasNoXor = true := fun f hf => by
    rcases List.mem_append.mp hf with h1 | h2
    · exact hp_nx f h1
    · rcases List.mem_cons.mp h2 with rfl | h3; rfl; exact hs_nx f h3
  have hfsC_nx : ∀ f ∈ fsC, f.hasNoXor = true := fun f hf => by
    rcases List.mem_append.mp hf with h1 | h2
    · exact hp_nx f h1
    · rcases List.mem_cons.mp h2 with rfl | h3; rfl; exact hs_nx f h3
  have hfsV_d : ∀ f ∈ fsV, f.depth + 2 ≤ d := fun f hf => by
    rcases List.mem_append.mp hf with h1 | h2
    · exact hp_d f h1
    · rcases List.mem_cons.mp h2 with rfl | h3; simp [AC02Formula.depth]; exact hd2; exact hs_d f h3
  have hfsC_d : ∀ f ∈ fsC, f.depth + 2 ≤ d := fun f hf => by
    rcases List.mem_append.mp hf with h1 | h2
    · exact hp_d f h1
    · rcases List.mem_cons.mp h2 with rfl | h3; simp [AC02Formula.depth]; exact hd2; exact hs_d f h3
  have hgoal_nx : goalF.hasNoXor = true := xorFlat_hasNoXor fsV bBool hfsV_nx
  have hgoal_d : goalF.depth ≤ d :=
    Nat.le_trans (xorFlat_depth_le fsV bBool (D := d - 2) fun f hf => by have := hfsV_d f hf; omega)
      (by omega)
  have hxsV_nx : ∀ x ∈ (xorTerms fsV bBool).map AC02Formula.andList, x.hasNoXor = true := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
    exact hasNoXor_andList_of t fun y hy => by
      obtain ⟨f, hf, hxf | hxf⟩ := xorTerms_mem_elem ht hy
      · rw [hxf]; exact hfsV_nx f hf
      · rw [hxf]; exact hfsV_nx f hf
  have hlenC : fsC.length = pfx.length + 1 + sfx.length := by simp [fsC]; omega
  have hElim := pushXorFlatElim hd2 fsC Γ₀ [goalF] bC (3 * (pfx.length + 1 + sfx.length) + 5)
    hfsC_nx hΓ_nx (fun _ h => by rcases List.mem_singleton.mp h; exact hgoal_nx)
    hfsC_d hΓ_d (fun _ h => by rcases List.mem_singleton.mp h; exact hgoal_d)
    (fun t ht => by
      have hs := xorTerms_sumSize_le ht
      simp only [goalF, fsV, fsC, bC, List.length_append, List.length_cons, sumSize_append,
        AC02Formula.size.sumSize, AC02Formula.size] at hs ⊢
      omega)
    (by
      dsimp only [goalF, fsV, fsC, bC, AC02Formula.size.sumSize]
      omega)
    b
    (fun b0 _ t => by
      have ht_nx : ∀ y ∈ t.1, y.hasNoXor = true := fun y hy => by
        obtain ⟨f, hf, hxf | hxf⟩ := xorTerms_mem_elem t.2 hy
        · rw [hxf]; exact hfsC_nx f hf
        · rw [hxf]; exact hfsC_nx f hf
      have hΓ_nx' : ∀ y ∈ t.1 ++ Γ₀, y.hasNoXor = true := fun y hy => by
        rcases List.mem_append.mp hy with h1 | h2
        · exact ht_nx y h1
        · exact hΓ_nx y h2
      have hΓ_d' : ∀ y ∈ t.1 ++ Γ₀, y.depth ≤ d := fun y hy => by
        rcases List.mem_append.mp hy with h1 | h2
        · obtain ⟨f, hf, hxf | hxf⟩ := xorTerms_mem_elem t.2 h1
          · rw [hxf]; have := hfsC_d f hf; omega
          · rw [hxf]; dsimp only [AC02Formula.depth]; have := hfsC_d f hf; omega
        · exact hΓ_d y h2
      match xorTermsReplaceAt (.const false) (.var e) pfx sfx bC t.1 t.2 with
      | Sum.inl pos =>
        have hcf_mem : .const false ∈ t.1 ++ Γ₀ :=
          List.mem_append_left _ (pos.eq_pos ▸ List.mem_append_right _ List.mem_cons_self)
        let o1 := pushConstFalseL (by omega) b0
        let o2 := pushStruct [.const false] [] (t.1 ++ Γ₀) [goalF]
          (fun _ hz => by rcases List.mem_singleton.mp hz; exact hcf_mem)
          (fun _ h => by cases h) hΓ_nx' (fun _ h => by rcases List.mem_singleton.mp h; exact hgoal_nx)
          hΓ_d' (fun _ h => by rcases List.mem_singleton.mp h; exact hgoal_d)
          (by
            have hs := xorTerms_sumSize_le t.2
            simp only [fsC, List.length_append, List.length_cons, sumSize_append,
              AC02Formula.size.sumSize, AC02Formula.size] at hs
            dsimp only [goalF, fsV, bC, AC02Formula.size.sumSize]
            rw [sumSize_append]
            omega)
          o1.builder o1.idx o1.valid_get
        exact (o1.seqStep o2).weakenBound (by omega)
      | Sum.inr pos =>
        let litE := if hsig then AC02Formula.var e else AC02Formula.neg (.var e)
        let t' := pos.t1 ++ litE :: pos.t2
        have ht'_mem : t' ∈ xorTerms fsV bBool := by
          cases hsig
          · simpa [litE, t', bC, fsV] using pos.mem_neg_g
          · simpa [litE, t', bC, fsV] using pos.mem_g
        have ht'_d : ∀ y ∈ t', y.depth + 1 ≤ d := fun y hy => by
          obtain ⟨f, hf, hxf | hxf⟩ := xorTerms_mem_elem ht'_mem hy
          · rw [hxf]; have := hfsV_d f hf; omega
          · rw [hxf]; dsimp only [AC02Formula.depth]; have := hfsV_d f hf; omega
        have hlen_t' : t'.length = pfx.length + 1 + sfx.length := by
          have h1 := xorTerms_mem_len ht'_mem; simp only [fsV, List.length_append, List.length_cons] at h1; omega
        have hsz_t' : AC02Formula.size.sumSize pos.t1 + litE.size + AC02Formula.size.sumSize pos.t2 ≤
            AC02Formula.size.sumSize pfx + AC02Formula.size.sumSize sfx + pfx.length + sfx.length + 2 := by
          have hs := xorTerms_sumSize_le ht'_mem
          simp only [t', fsV, List.length_append, List.length_cons, sumSize_append,
            AC02Formula.size.sumSize, AC02Formula.size] at hs
          omega
        have hsz_t : AC02Formula.size.sumSize t.1 ≤
            AC02Formula.size.sumSize pfx + AC02Formula.size.sumSize sfx + pfx.length + sfx.length + 2 := by
          have hs := xorTerms_sumSize_le t.2
          simp only [fsC, List.length_append, List.length_cons, sumSize_append,
            AC02Formula.size.sumSize, AC02Formula.size] at hs
          omega
        have hlit_nx : litE.hasNoXor = true := by dsimp only [litE]; cases hsig <;> rfl
        have hlit_d : litE.depth ≤ d := by
          dsimp only [litE]
          cases hsig
          · simp only [Bool.false_eq_true, ite_false, AC02Formula.depth]
            omega
          · simp only [ite_true, AC02Formula.depth]
            exact Nat.zero_le d
        let op1 := pushPackAndListWith (by omega) t' (t.1 ++ Γ₀) [] 2
          ht'_d hΓ_nx' (fun _ h => by cases h) hΓ_d' (fun _ h => by cases h)
          (by simp only [t', sumSize_append, AC02Formula.size, AC02Formula.size.sumSize]; omega)
          b0
          (fun b1 _ x => by
            by_cases hxl : x.1 = litE
            · exact pushAxStruct x.1 (t.1 ++ Γ₀) [] (by rw [hxl]; exact List.mem_append_right _ hmemΓ)
                (by rw [hxl]; exact hlit_nx)
                hΓ_nx' (fun _ h => by cases h) hΓ_d' (fun _ h => by cases h)
                (by rw [hxl]; dsimp only [litE]; cases hsig <;> simp [AC02Formula.size] <;> omega)
                (by rw [hxl]; dsimp only [litE]
                    simp only [sumSize_append, AC02Formula.size.sumSize]
                    have hl : (if hsig then AC02Formula.var e else AC02Formula.neg (.var e)).size ≤ 2 := by
                      cases hsig <;> simp [AC02Formula.size]
                    omega)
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
              exact pushAxStruct x.1 (t.1 ++ Γ₀) [] (List.mem_append_left _ hx_in_t)
                (ht_nx x.1 hx_in_t) hΓ_nx' (fun _ h => by cases h) hΓ_d' (fun _ h => by cases h)
                (by have := sumSize_mem_le t.1 hx_in_t; omega)
                (by have := sumSize_mem_le t.1 hx_in_t; simp only [sumSize_append, AC02Formula.size.sumSize]
                    omega)
                b1)
        let op2 := pushOrRFind (.andList t') ((xorTerms fsV bBool).map .andList)
          (t.1 ++ Γ₀) [] (List.mem_map_of_mem ht'_mem) hxsV_nx hgoal_d hΓ_d'
          (fun _ h => by cases h)
          (by dsimp only [xorFlat] at hsz_exp; simp only [goalF, fsV, sumSize_append, AC02Formula.size.sumSize]; omega)
          op1.builder op1.idx op1.valid_get
        exact (op1.seqStep op2).weakenBound (by rw [hlen_t']; omega))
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
      b = !(xorBoolList bs) → t ∈ xorTerms fs b → XorMismatch fs bs hlen t
  | [], [], _, _, _, hne, ht => False.elim (by
      dsimp only [xorBoolList] at hne
      subst hne
      simp [xorTerms] at ht)
  | f :: fs, b0 :: bs, hlen, b, [], _, ht => False.elim (by
      simp only [xorTerms, List.mem_append, List.mem_map] at ht
      rcases ht with ⟨_, _, heq⟩ | ⟨_, _, heq⟩ <;> cases heq)
  | f :: fs, b0 :: bs, hlen, b, x :: t', hne, ht =>
      have hlen' : bs.length = fs.length := by simp at hlen; exact hlen
      if hx : x = f then
        match b0 with
        | false => {
            idx := ⟨0, by simp⟩
            isNeg := false
            match_bool := rfl
            mem_t := by simp [hx] }
        | true =>
            have ht' : t' ∈ xorTerms fs (!b) := by
              simp only [xorTerms, List.mem_append, List.mem_map] at ht
              rcases ht with ⟨u, hu, heq⟩ | ⟨u, _, heq⟩
              · cases heq; exact hu
              · cases heq; exact False.elim (formula_ne_neg f hx.symm)
            have hne' : (!b) = !(xorBoolList bs) := by
              dsimp only [xorBoolList] at hne
              rw [Bool.true_xor, Bool.not_not] at hne
              rw [hne]
            let m := findXorMismatch fs bs hlen' (!b) t' hne' ht'
            { idx := ⟨m.idx.1 + 1, by simp [m.idx.2]⟩
              isNeg := m.isNeg
              match_bool := m.match_bool
              mem_t := List.mem_cons_of_mem _ m.mem_t }
      else
        have hxneg : x = .neg f := by
          simp only [xorTerms, List.mem_append, List.mem_map] at ht
          rcases ht with ⟨_, _, heq⟩ | ⟨_, _, heq⟩
          · cases heq; exact False.elim (hx rfl)
          · cases heq; rfl
        match b0 with
        | true => {
            idx := ⟨0, by simp⟩
            isNeg := true
            match_bool := rfl
            mem_t := by simp [hxneg] }
        | false =>
            have ht' : t' ∈ xorTerms fs b := by
              simp only [xorTerms, List.mem_append, List.mem_map] at ht
              rcases ht with ⟨_, _, heq⟩ | ⟨u, hu, heq⟩
              · cases heq; exact False.elim (hx rfl)
              · cases heq; exact hu
            have hne' : b = !(xorBoolList bs) := by
              dsimp only [xorBoolList] at hne
              rw [Bool.false_xor] at hne
              exact hne
            let m := findXorMismatch fs bs hlen' b t' hne' ht'
            { idx := ⟨m.idx.1 + 1, by simp [m.idx.2]⟩
              isNeg := m.isNeg
              match_bool := m.match_bool
              mem_t := List.mem_cons_of_mem _ m.mem_t }

private theorem constTerm_getElem {n : Nat} :
    ∀ (fs : List (AC02Formula n)) (bs : List Bool) (j : Nat)
      (hj : j < fs.length) (hje : bs.length = fs.length) (ct : List (AC02Formula n))
      (hct : ct = constTerm fs bs),
      ct[j]'(by rw [hct, constTerm_length fs bs hje]; exact hj) =
        if bs[j]'(by omega) then fs[j]'hj else .neg (fs[j]'hj)
  | [], _, j, hj, _, _, _ => by cases hj
  | _ :: _, [], _, _, hje, _, _ => by simp at hje
  | _ :: _, _ :: _, 0, _, _, ct, hct => by subst hct; rfl
  | _ :: fs', _ :: bs', j' + 1, hj, hje, ct, hct => by
      subst hct
      simp only [constTerm, List.getElem_cons_succ]
      exact constTerm_getElem fs' bs' j' (Nat.succ_lt_succ_iff.mp hj) (by simp at hje; exact hje)
        (constTerm fs' bs') rfl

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
  have hxs_nx : ∀ x ∈ (xorTerms fs (xorBoolList bs)).map AC02Formula.andList, x.hasNoXor = true := by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
    exact hasNoXor_andList_of u fun y hy => by
      obtain ⟨f, hf, hxf | hxf⟩ := xorTerms_mem_elem hu hy
      · rw [hxf]; exact hfs_nx f hf
      · rw [hxf]; exact hfs_nx f hf
  have hgoal_d : (xorFlat fs (xorBoolList bs)).depth ≤ d :=
    Nat.le_trans
      (xorFlat_depth_le fs (xorBoolList bs) (D := d - 2) fun f hf => by have := hfs_d f hf; omega)
      (by omega)
  have hsz_t : AC02Formula.size.sumSize t ≤ AC02Formula.size.sumSize fs + fs.length :=
    xorTerms_sumSize_le ht_mem
  let fn : Fin fs.length → AC02Formula n := fun k => t[k.1]'(by omega)
  have hcol := pushMapCollectR b fn [] [] 4
    (fun b0 hext k => by
      have hk : k.1 < fs.length := k.2
      have hpr := hidxs k.1 hk
      have hb_ex := List.getElem_mem (l := fs) hk
      have hfk_d : (fs[k.1]'hk).depth + 1 ≤ d := by have := hfs_d _ hb_ex; omega
      have hfk_sz : (fs[k.1]'hk).size ≤ AC02Formula.size.sumSize fs := sumSize_mem_le fs hb_ex
      have htk := constTerm_getElem fs bs k.1 hk hlen t rfl
      dsimp only [fn]
      cases hbk : bs[k.1]'(by omega)
      · have htk' : t[k.1]'(by omega) = .neg (fs[k.1]'hk) := by simpa [t, hbk] using htk
        rw [htk']
        have hi1 : ac0FregeGet (ac0FregeRun [] b0.steps) (idxs[k.1]'(by omega)).1 =
            some ⟨[fs[k.1]'hk], [.const false]⟩ := by
          have h1 := hpr.1
          rw [hbk] at h1
          exact hext.get h1
        let o1 := pushConstFalseL (by omega) b0
        have hi1' : ac0FregeGet (ac0FregeRun [] o1.builder.steps) (idxs[k.1]'(by omega)).1 =
            some ⟨[fs[k.1]'hk], [.const false]⟩ := by
          have hg := ac0FregeRun_mono_get b0.steps o1.extra (idxs[k.1]'(by omega)).1 _ hi1
          rw [← o1.steps_eq] at hg
          exact hg
        let oWk := pushStruct [.const false] [] [.const false, fs[k.1]'hk] []
          (fun _ h => by rcases List.mem_singleton.mp h; exact List.mem_cons_self)
          (fun _ h => by cases h)
          (fun z hz => by
            rcases List.mem_cons.mp hz with rfl | hz'
            · rfl
            · rcases List.mem_singleton.mp hz'; exact hfs_nx _ hb_ex)
          (fun _ h => by cases h)
          (fun z hz => by
            rcases List.mem_cons.mp hz with rfl | hz'
            · exact Nat.zero_le d
            · rcases List.mem_singleton.mp hz'; omega)
          (fun _ h => by cases h)
          (by dsimp only [AC02Formula.size.sumSize, AC02Formula.size]; omega)
          o1.builder o1.idx o1.valid_get
        have hfalse : ac0FregeGet (ac0FregeRun [] oWk.builder.steps) (idxs[k.1]'(by omega)).1 =
            some ⟨[fs[k.1]'hk], [.const false]⟩ := by
          have hg := ac0FregeRun_mono_get o1.builder.steps oWk.extra (idxs[k.1]'(by omega)).1 _ hi1'
          rw [← oWk.steps_eq] at hg
          exact hg
        let oCut := pushCut (.const false) [fs[k.1]'hk] []
          (fun _ h => by rcases List.mem_singleton.mp h; omega) (fun _ h => by cases h)
          (by dsimp only [AC02Formula.size.sumSize]; omega)
          oWk.builder (idxs[k.1]'(by omega)).1 oWk.idx hfalse oWk.valid_get
        let oNr := pushNegR (fs[k.1]'hk) [] [] hfk_d
          (fun _ h => by cases h) (fun _ h => by cases h)
          (by dsimp only [AC02Formula.size, AC02Formula.size.sumSize]; omega)
          oCut.builder oCut.idx oCut.valid_get
        exact (((o1.seqStep oWk).seqStep oCut).seqStep oNr).weakenBound (by omega)
      · have htk' : t[k.1]'(by omega) = fs[k.1]'hk := by simpa [t, hbk] using htk
        rw [htk']
        have hi2 : ac0FregeGet (ac0FregeRun [] b0.steps) (idxs[k.1]'(by omega)).2 =
            some ⟨[.const true], [fs[k.1]'hk]⟩ := by
          have h2 := hpr.2
          rw [hbk] at h2
          exact hext.get h2
        let o1 := pushConstTrueR (by omega) b0
        have hi2' : ac0FregeGet (ac0FregeRun [] o1.builder.steps) (idxs[k.1]'(by omega)).2 =
            some ⟨[.const true], [fs[k.1]'hk]⟩ := by
          have hg := ac0FregeRun_mono_get b0.steps o1.extra (idxs[k.1]'(by omega)).2 _ hi2
          rw [← o1.steps_eq] at hg
          exact hg
        let oWk := pushStruct [] [.const true] [] [.const true, fs[k.1]'hk]
          (fun _ h => by cases h) (fun _ hz => by rcases List.mem_singleton.mp hz; exact List.mem_cons_self)
          (fun _ h => by cases h)
          (fun z hz => by
            rcases List.mem_cons.mp hz with rfl | hz'
            · rfl
            · rcases List.mem_singleton.mp hz'; exact hfs_nx _ hb_ex)
          (fun _ h => by cases h)
          (fun z hz => by
            rcases List.mem_cons.mp hz with rfl | hz'
            · exact Nat.zero_le d
            · rcases List.mem_singleton.mp hz'; omega)
          (by dsimp only [AC02Formula.size.sumSize, AC02Formula.size]; omega)
          o1.builder o1.idx o1.valid_get
        have htrue : ac0FregeGet (ac0FregeRun [] oWk.builder.steps) (idxs[k.1]'(by omega)).2 =
            some ⟨[.const true], [fs[k.1]'hk]⟩ := by
          have hg := ac0FregeRun_mono_get o1.builder.steps oWk.extra (idxs[k.1]'(by omega)).2 _ hi2'
          rw [← oWk.steps_eq] at hg
          exact hg
        let oCut := pushCut (.const true) [] [fs[k.1]'hk]
          (fun _ h => by cases h) (fun _ h => by rcases List.mem_singleton.mp h; omega)
          (by dsimp only [AC02Formula.size.sumSize]; omega)
          oWk.builder oWk.idx (idxs[k.1]'(by omega)).2 oWk.valid_get htrue
        exact ((o1.seqStep oWk).seqStep oCut).weakenBound (by omega))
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
    have hfin_k : fn (fr[k]'hk2) = t[k]'(by omega) := by
      simp [fn, fr]
    rw [hfin_k] at hget
    exact decide_eq_true hget
  have hand_d : (AC0FregeStep.andR idxsR t [] []).sequent.depth ≤ d :=
    seq_depth_le [] [.andList t] (fun _ h => by cases h) fun y hy => by
      rcases List.mem_singleton.mp hy
      dsimp only [AC02Formula.depth]
      have hm : AC02Formula.depth.maxDepth t ≤ d - 2 := by
        refine maxDepth_le_of_all t fun x hx => ?_
        obtain ⟨f, hf, hxf | hxf⟩ := xorTerms_mem_elem ht_mem hx
        · rw [hxf]; have := hfs_d f hf; omega
        · rw [hxf]; dsimp only [AC02Formula.depth]; have := hfs_d f hf; omega
      omega
  have hand_s : (AC0FregeStep.andR idxsR t [] []).sequent.size ≤ maxSz := by
    dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size, AC02Formula.size.sumSize]
    omega
  let oAnd := BOut.ofPush b1 (.andR idxsR t [] []) hand_v hand_d hand_s
  let oOr := pushOrRFind (.andList t) ((xorTerms fs (xorBoolList bs)).map .andList) [] []
    (List.mem_map_of_mem ht_mem) hxs_nx hgoal_d (fun _ h => by cases h) (fun _ h => by cases h)
    (by dsimp only [xorFlat] at hsz; dsimp only [AC02Formula.size.sumSize]; omega)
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
      omega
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
    hfs_nx (fun _ h => by cases h) (fun _ h => by cases h)
    hfs_d (fun _ h => by cases h) (fun _ h => by cases h)
    (fun t ht => by
      have hs := xorTerms_sumSize_le ht
      dsimp only [AC02Formula.size, AC02Formula.size.sumSize]
      omega)
    (by dsimp only [AC02Formula.size.sumSize]; omega)
    b
    (fun b0 hext t => by
      have ht_nx : ∀ y ∈ t.1, y.hasNoXor = true := fun y hy => by
        obtain ⟨f, hf, hxf | hxf⟩ := xorTerms_mem_elem t.2 hy
        · rw [hxf]; exact hfs_nx f hf
        · rw [hxf]; exact hfs_nx f hf
      have ht_d : ∀ y ∈ t.1, y.depth ≤ d := fun y hy => by
        obtain ⟨f, hf, hxf | hxf⟩ := xorTerms_mem_elem t.2 hy
        · rw [hxf]; have := hfs_d f hf; omega
        · rw [hxf]; dsimp only [AC02Formula.depth]; have := hfs_d f hf; omega
      have hsz_t : AC02Formula.size.sumSize t.1 ≤ AC02Formula.size.sumSize fs + fs.length :=
        xorTerms_sumSize_le t.2
      let mm := findXorMismatch fs bs hlen (!(xorBoolList bs)) t.1 rfl t.2
      let k := mm.idx.1
      have hk : k < fs.length := mm.idx.2
      have hfk_mem := List.getElem_mem (l := fs) hk
      have hfk_nx := hfs_nx _ hfk_mem
      have hfk_d : (fs[k]'hk).depth + 1 ≤ d := by have := hfs_d _ hfk_mem; omega
      have hfk_sz : (fs[k]'hk).size ≤ AC02Formula.size.sumSize fs := sumSize_mem_le fs hfk_mem
      have hpr := hidxs k hk
      cases hneg : mm.isNeg
      · have hbk : bs[k]'(by omega) = false := by rw [mm.match_bool, hneg]
        have hf : fs[k]'hk ∈ t.1 := by simpa [hneg] using mm.mem_t
        have hi1 : ac0FregeGet (ac0FregeRun [] b0.steps) (idxs[k]'(by omega)).1 =
            some ⟨[fs[k]'hk], [.const false]⟩ := by
          have h1 := hpr.1; rw [hbk] at h1; exact hext.get h1
        let o1 := pushConstFalseL (by omega) b0
        have hi1' : ac0FregeGet (ac0FregeRun [] o1.builder.steps) (idxs[k]'(by omega)).1 =
            some ⟨[fs[k]'hk], [.const false]⟩ := by
          have hg := ac0FregeRun_mono_get b0.steps o1.extra (idxs[k]'(by omega)).1 _ hi1
          rw [← o1.steps_eq] at hg
          exact hg
        let oWk := pushStruct [.const false] [] [.const false, fs[k]'hk] []
          (fun _ hz => by rcases List.mem_singleton.mp hz; exact List.mem_cons_self)
          (fun _ h => by cases h)
          (fun z hz => by
            rcases List.mem_cons.mp hz with rfl | hz'
            · rfl
            · rcases List.mem_singleton.mp hz'; exact hfk_nx)
          (fun _ h => by cases h)
          (fun z hz => by
            rcases List.mem_cons.mp hz with rfl | hz'
            · exact Nat.zero_le d
            · rcases List.mem_singleton.mp hz'; omega)
          (fun _ h => by cases h)
          (by dsimp only [AC02Formula.size.sumSize, AC02Formula.size]; omega)
          o1.builder o1.idx o1.valid_get
        have hfalse : ac0FregeGet (ac0FregeRun [] oWk.builder.steps) (idxs[k]'(by omega)).1 =
            some ⟨[fs[k]'hk], [.const false]⟩ := by
          have hg := ac0FregeRun_mono_get o1.builder.steps oWk.extra (idxs[k]'(by omega)).1 _ hi1'
          rw [← oWk.steps_eq] at hg
          exact hg
        let oCut := pushCut (.const false) [fs[k]'hk] []
          (fun _ h => by rcases List.mem_singleton.mp h; omega) (fun _ h => by cases h)
          (by dsimp only [AC02Formula.size.sumSize]; omega)
          oWk.builder (idxs[k]'(by omega)).1 oWk.idx hfalse oWk.valid_get
        let oFin := pushStruct [fs[k]'hk] [] (t.1 ++ []) []
          (fun _ hz => by rcases List.mem_singleton.mp hz; exact List.mem_append_left _ hf)
          (fun _ h => by cases h)
          (fun z hz => by rcases List.mem_append.mp hz with h1 | h2; exact ht_nx z h1; cases h2)
          (fun _ h => by cases h)
          (fun z hz => by rcases List.mem_append.mp hz with h1 | h2; exact ht_d z h1; cases h2)
          (fun _ h => by cases h)
          (by simp only [sumSize_append, AC02Formula.size.sumSize]; rw [← hid_len] at hsz_t; omega)
          oCut.builder oCut.idx oCut.valid_get
        exact (((o1.seqStep oWk).seqStep oCut).seqStep oFin).weakenBound (by decide)
      · have hbk : bs[k]'(by omega) = true := by rw [mm.match_bool, hneg]
        have hnf : .neg (fs[k]'hk) ∈ t.1 := by simpa [hneg] using mm.mem_t
        have hi2 : ac0FregeGet (ac0FregeRun [] b0.steps) (idxs[k]'(by omega)).2 =
            some ⟨[.const true], [fs[k]'hk]⟩ := by
          have h2 := hpr.2; rw [hbk] at h2; exact hext.get h2
        let o1 := pushConstTrueR (by omega) b0
        have hi2' : ac0FregeGet (ac0FregeRun [] o1.builder.steps) (idxs[k]'(by omega)).2 =
            some ⟨[.const true], [fs[k]'hk]⟩ := by
          have hg := ac0FregeRun_mono_get b0.steps o1.extra (idxs[k]'(by omega)).2 _ hi2
          rw [← o1.steps_eq] at hg
          exact hg
        let oWk := pushStruct [] [.const true] [] [.const true, fs[k]'hk]
          (fun _ h => by cases h) (fun _ hz => by rcases List.mem_singleton.mp hz; exact List.mem_cons_self)
          (fun _ h => by cases h)
          (fun z hz => by
            rcases List.mem_cons.mp hz with rfl | hz'
            · rfl
            · rcases List.mem_singleton.mp hz'; exact hfk_nx)
          (fun _ h => by cases h)
          (fun z hz => by
            rcases List.mem_cons.mp hz with rfl | hz'
            · exact Nat.zero_le d
            · rcases List.mem_singleton.mp hz'; omega)
          (by dsimp only [AC02Formula.size.sumSize, AC02Formula.size]; omega)
          o1.builder o1.idx o1.valid_get
        have htrue : ac0FregeGet (ac0FregeRun [] oWk.builder.steps) (idxs[k]'(by omega)).2 =
            some ⟨[.const true], [fs[k]'hk]⟩ := by
          have hg := ac0FregeRun_mono_get o1.builder.steps oWk.extra (idxs[k]'(by omega)).2 _ hi2'
          rw [← oWk.steps_eq] at hg
          exact hg
        let oCut := pushCut (.const true) [] [fs[k]'hk]
          (fun _ h => by cases h) (fun _ h => by rcases List.mem_singleton.mp h; omega)
          (by dsimp only [AC02Formula.size.sumSize]; omega)
          oWk.builder oWk.idx (idxs[k]'(by omega)).2 oWk.valid_get htrue
        let oNl := pushNegL (fs[k]'hk) [] [] hfk_d (fun _ h => by cases h) (fun _ h => by cases h)
          (by dsimp only [AC02Formula.size, AC02Formula.size.sumSize]; omega)
          oCut.builder oCut.idx oCut.valid_get
        let oFin := pushStruct [.neg (fs[k]'hk)] [] (t.1 ++ []) []
          (fun _ hz => by rcases List.mem_singleton.mp hz; exact List.mem_append_left _ hnf)
          (fun _ h => by cases h)
          (fun z hz => by rcases List.mem_append.mp hz with h1 | h2; exact ht_nx z h1; cases h2)
          (fun _ h => by cases h)
          (fun z hz => by rcases List.mem_append.mp hz with h1 | h2; exact ht_d z h1; cases h2)
          (fun _ h => by cases h)
          (by simp only [sumSize_append, AC02Formula.size.sumSize]; omega)
          oNl.builder oNl.idx oNl.valid_get
        exact ((((o1.seqStep oWk).seqStep oCut).seqStep oNl).seqStep oFin).weakenBound (by decide))
  refine hElim.weakenBound ?_
  have hl := xorTerms_len_le fs (!(xorBoolList bs))
  have hm := Nat.mul_le_mul hl (by omega : 5 + 2 * fs.length + 1 ≤ 2 * fs.length + 6)
  omega


end PNP.ModularFregeXorFlatCore
