/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.GR20NechiporukLowerBoundsAndModelsCore
import PNP.KarchmerWigderson93NeciporukEDLowerBound

/-!
# Abstract Nečiporuk Lower Bound Method, `ISA_{k,ℓ}`, `ED_n`, & Universal Meta-Barrier (BGMS '16)

This module formalizes Sections 2 and 4 of Paul Beame, Nathan Grosshans, Pierre McKenzie, and
Luc Segoufin, *"Nondeterminism and an abstract formulation of Nečiporuk's lower bound method"*,
*ACM Transactions on Computation Theory (TOCT)* **9**(1), Article 5 (2017,
`doi:10.1145/3013516`; preprint `arXiv:1608.01932v1`, `doi:10.48550/arXiv.1608.01932`),
connecting directly onto the live subfunction and Element Distinctness anchors in
`PNP.GR20NechiporukLowerBoundsAndModelsCore` and `PNP.KarchmerWigderson93NeciporukEDLowerBound`.

## Main Components

1. **Subfunctions, Variable Dependence, & Proof-Checker Bound (`Section 1`, Lemmas 2.1–2.3, 2.7):**
   - Bridges `GR20.subfuncCount` and `KW93.numSubfunctions` (`subfuncCount_eq_kw93_numSubfunctions`).
   - Proves `Lemma 2.1` (`lemma2_1_subfuncCount_le`: `r_V(f) ≤ min (2^(2^|V|)) (2^(n - |V|))`),
     `Proposition 2.2` (`prop2_2_subfuncCount_sdiff_indep`: removing irrelevant variables preserves
     `r_V(f)`), and `Lemma 2.3` (`lemma2_3_enlargement`: domain enlargement preserves `r_V(f)`).
   - Proves repaired **`Lemma 2.7` (`[BGMS16-E5]`)**: for any proof-checker `g : BoolFn (n + δ)` of
     `f(a) = ⋁_{b ∈ {0,1}^δ} g(a, b)`, `r_V(f) ≤ hammingBallVol (r_V(g)) (2^δ) - 1 ≤ r_V(g)^(2^δ)`,
     with strict `<` when `2 ≤ r_V(g)` and `1 ≤ δ`, plus kernel-checked `decide` refutations of
     the paper's unguarded strict `<` at `δ = 0` and `m = 1`.
2. **Hard Functions `ED_n`, `ISA_{k,ℓ}`, & `ISA_n` (`Section 2`, Lemmas 2.4–2.6):**
   - Proves repaired **`Lemma 2.4` (`[BGMS16-E4]`)** directly on `KW93.edBalancedFn k`: for `k ≥ 2`
     (`N = 2^k ≥ 4`), `r_{V_j}(ED_n) = C(N^2, N - 1) + 1 ≥ N^(N - 1)`, together with the `decide`
     refutation at `k = 1` (`r_{V_0}(ED_4) = 4 ≠ C(4, 1) + 1 = 5`).
   - Defines big-endian `binNat`, `isaFn k ℓ` (`ISA_{k,ℓ}` on `k + 2^k * ℓ + 2^ℓ` bits), and the
     complete family `isaFamily n` (`ISA_n` via `hISA`), proving `Lemma 2.5`
     (`r_{V_i}(ISA_{k,ℓ}) = 2^(2^ℓ)`) and `Lemma 2.6` (`p ≥ n / (32 log₂ n)`, `q ≥ n / 16`,
     `r_{V_i}(ISA_n) = 2^q` for all `n ≥ 5`).
3. **Abstract Measure-Independent Nečiporuk Method & Universal Meta-Barrier (`Section 3`,
   Def. 4.1, Lemmas 4.1–4.2):**
   - Defines `ComplexityMeasure`, `IsPartition`, `IsNeciporukFn` (`N^M`), and `neciporukLB` (`N^M_F`).
   - Proves **`Lemma 4.1`** (`lemma4_1_neciporuk_fn_ub`): any doubling-bounded upper bound
     `M(ISA_{k,k}) ≤ g(k)` caps every `b ∈ N^M` by `α · g(log₂ log₂ m) / log₂ m` (`m ≥ 4`).
   - Proves **`Lemma 4.2`** (`lemma4_2_neciporuk_lb_meta_barrier`): any threshold `x₀ ≥ 2^8` and
     majorant `h_M` satisfying (i)–(iv) universally caps `N^M_F(n)` for **every** Boolean function
     family `F` at `α · (4 + h_M(⌊x₀⌋)) · (n / log₂ n) · h_M(2^n)` for all `n ≥ log₂ x₀`.
-/

set_option autoImplicit false

namespace PNP.BGMS16AbstractNeciporukMetaCore

open scoped BigOperators
open PNP.GR20NechiporukLowerBoundsAndModelsCore
  (restrictInput subfunc subfuncSet subfuncCount)
open PNP.KarchmerWigderson93NeciporukEDLowerBound
  (overrideBlock BlockSubfn blockSubfnSet numSubfunctions
   edBlock edBlockBits edBlock_pairwise_disjoint elemDistinctFn elemDistinctFn_eq_true_iff
   edBalancedVars edBalancedFn ed_choose_le_numSubfunctions pow_le_choose_sq
   edCoord edBlockOf edBitOf)

private theorem edBlockOf_edCoord {m k : Nat} (hk : 1 ≤ k) (j : Fin m) (t : Fin k) :
    edBlockOf (edCoord j t) = j := by
  ext
  dsimp only [edBlockOf, edCoord]
  rw [Nat.mul_comm j.val k, Nat.mul_add_div hk, Nat.div_eq_of_lt t.isLt, Nat.add_zero]

private theorem edBitOf_edCoord {m k : Nat} (hk : 1 ≤ k) (j : Fin m) (t : Fin k) :
    edBitOf hk (edCoord j t) = t := by
  ext
  dsimp only [edBitOf, edCoord]
  rw [Nat.mul_comm j.val k, Nat.mul_add_mod, Nat.mod_eq_of_lt t.isLt]

private theorem list_sum_map_finRange {β : Type} [AddCommMonoid β] (p : Nat) (g : Fin p → β) :
    ((List.finRange p).map g).sum = ∑ i : Fin p, g i := by
  rw [← Fin.sum_univ_def]

/-! ## Section 1: Subfunctions, Variable Dependence, & Repaired Proof-Checker Bound -/

/-- An `n`-ary Boolean function `{0,1}^n → {0,1}`. -/
abbrev BoolFn (n : Nat) : Type := (Fin n → Bool) → Bool

/-- Concatenates an `n`-bit vector `a` and a `δ`-bit vector `b` into a `(n + δ)`-bit vector. -/
def appendVec {n δ : Nat} (a : Fin n → Bool) (b : Fin δ → Bool) : Fin (n + δ) → Bool :=
  fun i => if h : i.val < n then a ⟨i.val, h⟩ else b ⟨i.val - n, by omega⟩

/-- Left prefix projection of `appendVec a b` recovers `a`. -/
@[simp] theorem appendVec_castAdd {n δ : Nat} (a : Fin n → Bool) (b : Fin δ → Bool) (i : Fin n) :
    appendVec a b (Fin.castAdd δ i) = a i := by
  simp [appendVec, i.isLt]

/-- Right suffix projection of `appendVec a b` recovers `b`. -/
@[simp] theorem appendVec_natAdd {n δ : Nat} (a : Fin n → Bool) (b : Fin δ → Bool) (j : Fin δ) :
    appendVec a b (Fin.natAdd n j) = b j := by
  have hnot : ¬ (n + j.val < n) := by omega
  simp [appendVec, hnot]

/-- `GR20.subfuncCount` equals `KW93.numSubfunctions` on every Boolean function and block. -/
theorem subfuncCount_eq_kw93_numSubfunctions {n : Nat} (f : BoolFn n) (S : Finset (Fin n)) :
    subfuncCount f S = numSubfunctions f S := by
  unfold subfuncCount subfuncSet numSubfunctions blockSubfnSet
  let proj : ((Fin n → Bool) → Bool) → ((S → Bool) → Bool) :=
    fun g y => g (fun i => if h : i ∈ S then y ⟨i, h⟩ else false)
  have h_img : (Finset.univ.image (subfunc f S)).image proj = Finset.univ.image (BlockSubfn f S) := by
    ext h
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨α, rfl⟩, rfl⟩
      refine ⟨α, ?_⟩
      funext y
      dsimp only [proj, subfunc, BlockSubfn]
      congr 1; funext i
      unfold restrictInput overrideBlock
      by_cases hi : i ∈ S <;> simp [hi]
    · rintro ⟨α, rfl⟩
      refine ⟨subfunc f S α, ⟨α, rfl⟩, ?_⟩
      funext y
      dsimp only [proj, subfunc, BlockSubfn]
      congr 1; funext i
      unfold restrictInput overrideBlock
      by_cases hi : i ∈ S <;> simp [hi]
  have h_inj : Set.InjOn proj (Finset.univ.image (subfunc f S) : Set ((Fin n → Bool) → Bool)) := by
    intro g₁ hg₁ g₂ hg₂ heq
    rcases Finset.mem_image.mp hg₁ with ⟨α₁, _, rfl⟩
    rcases Finset.mem_image.mp hg₂ with ⟨α₂, _, rfl⟩
    funext y
    have hval := congrFun heq (fun i : S => y i.val)
    dsimp only [proj, subfunc] at hval ⊢
    have h1 : restrictInput S α₁ (fun i => if h : i ∈ S then y i else false) =
        restrictInput S α₁ y := by
      funext i; unfold restrictInput; by_cases hi : i ∈ S <;> simp [hi]
    have h2 : restrictInput S α₂ (fun i => if h : i ∈ S then y i else false) =
        restrictInput S α₂ y := by
      funext i; unfold restrictInput; by_cases hi : i ∈ S <;> simp [hi]
    rw [h1, h2] at hval
    exact hval
  rw [← h_img, Finset.card_image_of_injOn h_inj]

/-- Every Boolean function has at least `1` subfunction on any variable block `S`. -/
theorem subfuncCount_pos {n : Nat} (f : BoolFn n) (S : Finset (Fin n)) :
    1 ≤ subfuncCount f S := by
  have hne : (subfuncSet f S).Nonempty :=
    ⟨subfunc f S (fun _ => false), Finset.mem_image.mpr ⟨fun _ => false, Finset.mem_univ _, rfl⟩⟩
  exact Finset.card_pos.mpr hne

/-- **Lemma 2.1 (`lemma2_1_subfuncCount_le`):**
For every `f : BoolFn n` and `V ⊆ Fin n`, `r_V(f) ≤ min (2^(2^|V|)) (2^(n - |V|))`. -/
theorem lemma2_1_subfuncCount_le {n : Nat} (f : BoolFn n) (V : Finset (Fin n)) :
    subfuncCount f V ≤ min (2 ^ (2 ^ V.card)) (2 ^ (n - V.card)) := by
  rw [subfuncCount_eq_kw93_numSubfunctions]
  apply le_min
  · calc numSubfunctions f V
        = (blockSubfnSet f V).card := rfl
      _ ≤ Fintype.card ((V → Bool) → Bool) := Finset.card_le_univ _
      _ = 2 ^ (2 ^ V.card) := by
          simp [Fintype.card_bool]
  · let outSet : Finset (Fin n) := Finset.univ \ V
    have hcard_out : outSet.card = n - V.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    let fromOut : (outSet → Bool) → ((V → Bool) → Bool) := fun ρ y =>
      f (fun i => if h : i ∈ V then y ⟨i, h⟩ else ρ ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩)
    have hsub : blockSubfnSet f V ⊆ Finset.univ.image fromOut := by
      intro g hg
      rcases Finset.mem_image.mp hg with ⟨α, _, rfl⟩
      refine Finset.mem_image.mpr ⟨fun i => α i.val, Finset.mem_univ _, ?_⟩
      funext y
      dsimp only [fromOut, BlockSubfn, overrideBlock]
      rfl
    calc numSubfunctions f V
        ≤ (Finset.univ.image fromOut).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (outSet → Bool)).card := Finset.card_image_le
      _ = 2 ^ (n - V.card) := by
          rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, hcard_out]

/-- `f` depends on variable `i` iff flipping bit `i` changes `f` on some input. -/
def DependsOn {n : Nat} (f : BoolFn n) (i : Fin n) : Prop :=
  ∃ x : Fin n → Bool, f x ≠ f (Function.update x i (!x i))

/-- If `f` depends on no coordinate where `x` and `y` differ, then `f x = f y`. -/
theorem eq_of_not_dependsOn_diff {n : Nat} {f : BoolFn n} {x y : Fin n → Bool}
    (hdiff : ∀ i : Fin n, x i ≠ y i → ¬ DependsOn f i) : f x = f y := by
  classical
  have hgen : ∀ (S : Finset (Fin n)) (u v : Fin n → Bool),
      (∀ i, u i ≠ v i → i ∈ S) →
      (∀ i ∈ S, ¬ DependsOn f i) → f u = f v := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro u v hsub _
      have huv : u = v := by
        funext i
        by_contra hne
        exact Finset.notMem_empty i (hsub i hne)
      rw [huv]
    | @insert a s ha ih =>
      intro u v hsub hnd
      let u' := Function.update u a (v a)
      have hstep : f u = f u' := by
        by_cases heq : u a = v a
        · have : u' = u := by
            funext j; by_cases hja : j = a
            · subst hja; simp [u', heq]
            · simp [u', hja]
          rw [this]
        · have hflip : v a = !u a := by cases hu : u a <;> cases hv : v a <;> simp_all
          have hnd_a : ¬ DependsOn f a := hnd a (Finset.mem_insert_self a s)
          by_contra hne
          apply hnd_a
          refine ⟨u, ?_⟩
          rw [← hflip]
          exact hne
      rw [hstep]
      apply ih u' v
      · intro i hi
        by_cases hia : i = a
        · subst hia; simp [u'] at hi
        · have hne : u i ≠ v i := by simpa [u', hia] using hi
          rcases Finset.mem_insert.mp (hsub i hne) with rfl | hs
          · exact absurd rfl hia
          · exact hs
      · intro i hi
        exact hnd i (Finset.mem_insert_of_mem hi)
  let D : Finset (Fin n) := Finset.univ.filter fun i => x i ≠ y i
  exact hgen D x y (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
    (fun i hi => hdiff i (Finset.mem_filter.mp hi).2)

/-- **Proposition 2.2 (`prop2_2_subfuncCount_sdiff_indep`):**
Removing a subset `W ⊆ V` of variables on which `f` does not depend leaves `r_V(f)` unchanged. -/
theorem prop2_2_subfuncCount_sdiff_indep {n : Nat} (f : BoolFn n) {V W : Finset (Fin n)}
    (hWV : W ⊆ V) (hnd : ∀ i ∈ W, ¬ DependsOn f i) :
    subfuncCount f V = subfuncCount f (V \ W) := by
  unfold subfuncCount subfuncSet
  let ψ : ((Fin n → Bool) → Bool) → ((Fin n → Bool) → Bool) :=
    fun g y => g (fun i => if i ∈ W then false else y i)
  have h_eq_indep : ∀ (α : Fin n → Bool) (y : Fin n → Bool),
      f (restrictInput V α (fun i => if i ∈ W then false else y i)) =
      f (restrictInput (V \ W) α y) := by
    intro α y
    apply eq_of_not_dependsOn_diff
    intro i hne
    have hiW : i ∈ W := by
      by_contra hnotW
      apply hne
      dsimp only [restrictInput]
      by_cases hiV : i ∈ V
      · simp [hiV, hnotW]
      · simp [hiV, Finset.mem_sdiff, hnotW]
    exact hnd i hiW
  have h_img : (Finset.univ.image (subfunc f V)).image ψ = Finset.univ.image (subfunc f (V \ W)) := by
    ext h
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨α, rfl⟩, rfl⟩
      refine ⟨α, ?_⟩
      funext y
      exact (h_eq_indep α y).symm
    · rintro ⟨α, rfl⟩
      refine ⟨subfunc f V α, ⟨α, rfl⟩, ?_⟩
      funext y
      exact h_eq_indep α y
  have h_inj : Set.InjOn ψ (Finset.univ.image (subfunc f V) : Set ((Fin n → Bool) → Bool)) := by
    intro g₁ hg₁ g₂ hg₂ hψ
    rcases Finset.mem_image.mp hg₁ with ⟨α₁, _, rfl⟩
    rcases Finset.mem_image.mp hg₂ with ⟨α₂, _, rfl⟩
    funext y
    have h1 : subfunc f V α₁ y = ψ (subfunc f V α₁) y := by
      dsimp only [ψ, subfunc]
      apply eq_of_not_dependsOn_diff
      intro i hne
      have hiW : i ∈ W := by
        by_contra hnotW
        apply hne
        dsimp only [restrictInput]
        by_cases hiV : i ∈ V <;> simp [hiV, hnotW]
      exact hnd i hiW
    have h2 : subfunc f V α₂ y = ψ (subfunc f V α₂) y := by
      dsimp only [ψ, subfunc]
      apply eq_of_not_dependsOn_diff
      intro i hne
      have hiW : i ∈ W := by
        by_contra hnotW
        apply hne
        dsimp only [restrictInput]
        by_cases hiV : i ∈ V <;> simp [hiV, hnotW]
      exact hnd i hiW
    rw [h1, h2, hψ]
  have _ := hWV
  rw [← h_img, Finset.card_image_of_injOn h_inj]

/-- If `r_V(f) ≥ 3`, then `f` must depend on at least one variable in `V`. -/
theorem exists_dependsOn_of_subfuncCount_ge_three {n : Nat} {f : BoolFn n} {V : Finset (Fin n)}
    (hge : 3 ≤ subfuncCount f V) : ∃ i ∈ V, DependsOn f i := by
  by_contra hall
  push Not at hall
  have heq := prop2_2_subfuncCount_sdiff_indep f (Finset.Subset.refl V) hall
  rw [Finset.sdiff_self] at heq
  have hle := (lemma2_1_subfuncCount_le f ∅).trans (min_le_left _ _)
  simp only [Finset.card_empty, pow_zero, pow_one] at hle
  omega

/-- Enlarging an `n`-ary Boolean function `f` to `n' ≥ n` variables by ignoring indices `≥ n`. -/
def enlargeFn {n n' : Nat} (f : BoolFn n) (hn : n ≤ n') : BoolFn n' :=
  fun x => f (fun i => x (Fin.castLE hn i))

/-- **Lemma 2.3 (`lemma2_3_enlargement`):**
Adding dummy variables beyond `n` preserves `r_V(f)` for every `V ⊆ Fin n`. -/
theorem lemma2_3_enlargement {n n' : Nat} (f : BoolFn n) (hn : n ≤ n') (V : Finset (Fin n)) :
    subfuncCount (enlargeFn f hn) (V.map (Fin.castLEEmb hn)) = subfuncCount f V := by
  rw [subfuncCount_eq_kw93_numSubfunctions, subfuncCount_eq_kw93_numSubfunctions]
  unfold numSubfunctions blockSubfnSet
  let V' := V.map (Fin.castLEEmb hn)
  let eV : V ≃ V' :=
    { toFun := fun ⟨i, hi⟩ => ⟨Fin.castLE hn i, Finset.mem_map.mpr ⟨i, hi, rfl⟩⟩
      invFun := fun ⟨j, hj⟩ =>
        ⟨⟨j.val, by
          rcases Finset.mem_map.mp hj with ⟨i, _, hi⟩
          have : j.val = i.val := congrArg Fin.val hi.symm
          omega⟩,
         by
          rcases Finset.mem_map.mp hj with ⟨i, hi, hij⟩
          have hveq : (⟨j.val, by
            have : j.val = i.val := congrArg Fin.val hij.symm; omega⟩ : Fin n) = i := by
            have hv : j.val = i.val := congrArg Fin.val hij.symm
            exact Fin.ext hv
          rwa [hveq]⟩
      left_inv := fun ⟨i, _⟩ => by ext; rfl
      right_inv := fun ⟨j, _⟩ => by ext; rfl }
  let liftFn : ((V → Bool) → Bool) → ((V' → Bool) → Bool) := fun g y' => g (fun i => y' (eV i))
  have h_inj : Function.Injective liftFn := by
    intro g₁ g₂ h
    funext y
    have hv := congrFun h (fun j => y (eV.symm j))
    simpa [liftFn] using hv
  have h_img : (Finset.univ.image (BlockSubfn f V)).image liftFn =
      Finset.univ.image (BlockSubfn (enlargeFn f hn) V') := by
    ext h
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨α, rfl⟩, rfl⟩
      refine ⟨fun j => if hj : j.val < n then α ⟨j.val, hj⟩ else false, ?_⟩
      funext y'
      dsimp only [liftFn, BlockSubfn, enlargeFn]
      congr 1; funext i
      unfold overrideBlock
      by_cases hi : i ∈ V
      · have hi' : Fin.castLE hn i ∈ V' := Finset.mem_map.mpr ⟨i, hi, rfl⟩
        simp only [hi, hi', ↓reduceDIte]
        rfl
      · have hi' : Fin.castLE hn i ∉ V' := by
          intro hmem
          rcases Finset.mem_map.mp hmem with ⟨k, hk, hki⟩
          have hv : k.val = i.val := congrArg (fun x : Fin n' => x.val) hki
          have hkeq : k = i := Fin.ext hv
          exact hi (hkeq ▸ hk)
        simp only [hi, hi', ↓reduceDIte, Fin.val_castLE, i.isLt]
    · rintro ⟨α', rfl⟩
      refine ⟨BlockSubfn f V (fun i => α' (Fin.castLE hn i)), ⟨fun i => α' (Fin.castLE hn i), rfl⟩, ?_⟩
      funext y'
      dsimp only [liftFn, BlockSubfn, enlargeFn]
      congr 1; funext i
      unfold overrideBlock
      by_cases hi : i ∈ V
      · have hi' : Fin.castLE hn i ∈ V' := Finset.mem_map.mpr ⟨i, hi, rfl⟩
        simp only [hi, hi', ↓reduceDIte]
        rfl
      · have hi' : Fin.castLE hn i ∉ V' := by
          intro hmem
          rcases Finset.mem_map.mp hmem with ⟨k, hk, hki⟩
          have hv : k.val = i.val := congrArg (fun x : Fin n' => x.val) hki
          have hkeq : k = i := Fin.ext hv
          exact hi (hkeq ▸ hk)
        simp only [hi, hi', ↓reduceDIte]
  rw [← h_img, Finset.card_image_of_injective _ h_inj]

/-- Volume `B(m, r) = ∑_{i=0}^r C(m, i)` of the Hamming ball of radius `r` in `{0,1}^m`. -/
def hammingBallVol (m r : Nat) : Nat :=
  ∑ i ∈ Finset.range (r + 1), Nat.choose m i

private theorem mul_choose_succ_eq (n k : Nat) :
    (k + 1) * Nat.choose (n + 1) (k + 1) = (n + 1) * Nat.choose n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => decide
    | succ k' => simp [Nat.choose_eq_zero_of_lt (by omega : 1 < k' + 2)]
  | succ n ih =>
    rw [Nat.choose_succ_succ (n + 1) k]
    cases k with
    | zero =>
      simp only [Nat.zero_add, Nat.one_mul, Nat.choose_zero_right, Nat.choose_one_right]
      omega
    | succ j =>
      have h1 := ih (j + 1)
      have h2 := ih j
      rw [Nat.choose_succ_succ n j] at h2 ⊢
      have h3 : (j + 2) * (n + 1).choose (j + 1) =
          (j + 1) * (n + 1).choose (j + 1) + (n + 1).choose (j + 1) := by ring
      have h4 : (n + 1).choose (j + 1) = n.choose j + n.choose (j + 1) := Nat.choose_succ_succ n j
      linarith

/-- Strict inequality `B(m, r) - 1 < m ^ r` holds whenever `2 ≤ m` and `2 ≤ r`. -/
theorem hammingBallVol_sub_one_lt_pow {m r : Nat} (hm : 2 ≤ m) (hr : 2 ≤ r) :
    hammingBallVol m r - 1 < m ^ r := by
  have hsplit : hammingBallVol m r - 1 = ∑ i ∈ Finset.range r, Nat.choose m (i + 1) := by
    unfold hammingBallVol
    rw [Finset.sum_range_succ']
    simp [Nat.add_comm]
  rw [hsplit]
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hr
  clear hr hsplit
  induction t with
  | zero =>
    simp only [Nat.add_zero, Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add,
      Nat.choose_one_right]
    obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le hm
    have hc2 : 2 * Nat.choose (2 + m') 2 = (2 + m') * (1 + m') := by
      rw [Nat.choose_two_right]
      have hsub : 2 + m' - 1 = 1 + m' := by omega
      rw [hsub]
      have hdvd : 2 ∣ (2 + m') * (1 + m') := by
        simpa [hsub] using (Nat.even_mul_pred_self (2 + m')).two_dvd
      exact Nat.mul_div_cancel' hdvd
    have hlt : 2 * ((2 + m') + Nat.choose (2 + m') 2) < 2 * (2 + m') ^ 2 := by
      rw [mul_add, hc2, pow_two]
      nlinarith
    exact Nat.lt_of_mul_lt_mul_left hlt
  | succ t ih =>
    have hsum : ∑ i ∈ Finset.range (2 + (t + 1)), Nat.choose m (i + 1) =
        ∑ i ∈ Finset.range (2 + t), Nat.choose m (i + 1) + Nat.choose m (2 + t + 1) := by
      rw [show 2 + (t + 1) = (2 + t) + 1 by omega, Finset.sum_range_succ]
    rw [hsum]
    have hhalf : 2 * Nat.choose m (2 + t + 1) ≤ m * Nat.choose m (2 + t) := by
      obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      have habs := mul_choose_succ_eq m' (2 + t)
      have hle : Nat.choose m' (2 + t) ≤ Nat.choose (m' + 1) (2 + t) := by
        have hpos : 2 + t = (1 + t) + 1 := by omega
        rw [hpos, Nat.choose_succ_succ]
        exact Nat.le_add_left _ _
      have hge2 : 2 ≤ 2 + t + 1 := by omega
      have h1 : 2 * Nat.choose (m' + 1) (2 + t + 1) ≤ (2 + t + 1) * Nat.choose (m' + 1) (2 + t + 1) :=
        Nat.mul_le_mul_right _ hge2
      exact le_trans (le_trans h1 (le_of_eq habs)) (Nat.mul_le_mul_left _ hle)
    have hlast : Nat.choose m (2 + t) ≤ ∑ i ∈ Finset.range (2 + t), Nat.choose m (i + 1) := by
      have hmem : 1 + t ∈ Finset.range (2 + t) := Finset.mem_range.mpr (by omega)
      have h := Finset.single_le_sum (f := fun i => Nat.choose m (i + 1))
        (fun _ _ => Nat.zero_le _) hmem
      simpa [show 1 + t + 1 = 2 + t by omega] using h
    have hpow : m ^ (2 + (t + 1)) = m * m ^ (2 + t) := by
      rw [show 2 + (t + 1) = (2 + t) + 1 by omega, pow_succ']
    rw [hpow]
    have hmul : 2 * (∑ i ∈ Finset.range (2 + t), Nat.choose m (i + 1) +
        Nat.choose m (2 + t + 1)) < 2 * (m * m ^ (2 + t)) := by
      have hlt1 : 2 * ∑ i ∈ Finset.range (2 + t), Nat.choose m (i + 1) < 2 * m ^ (2 + t) :=
        Nat.mul_lt_mul_of_pos_left ih (by decide)
      have hle2 : m * Nat.choose m (2 + t) ≤ m * m ^ (2 + t) :=
        Nat.mul_le_mul_left m (le_trans hlast (le_of_lt ih))
      have hle3 : 2 * m ^ (2 + t) ≤ m * m ^ (2 + t) := Nat.mul_le_mul_right _ hm
      linarith
    exact Nat.lt_of_mul_lt_mul_left hmul

/-- Exact `B(m, r) - 1 ≤ m ^ r` for every `m : Nat` and `r ≥ 1` (`[BGMS16-E5]` repair). -/
theorem hammingBallVol_sub_one_le_pow (m r : Nat) (hr : 1 ≤ r) :
    hammingBallVol m r - 1 ≤ m ^ r := by
  by_cases hm0 : m = 0
  · subst hm0
    have hsplit : hammingBallVol 0 r - 1 = ∑ i ∈ Finset.range r, Nat.choose 0 (i + 1) := by
      unfold hammingBallVol; rw [Finset.sum_range_succ']; simp
    rw [hsplit]
    have h0 : ∑ i ∈ Finset.range r, Nat.choose 0 (i + 1) = 0 :=
      Finset.sum_eq_zero fun i _ => Nat.choose_zero_succ i
    rw [h0]; exact Nat.zero_le _
  · by_cases hm1 : m = 1
    · subst hm1
      have hsplit : hammingBallVol 1 r - 1 = ∑ i ∈ Finset.range r, Nat.choose 1 (i + 1) := by
        unfold hammingBallVol; rw [Finset.sum_range_succ']; simp [Nat.add_comm]
      rw [hsplit, one_pow]
      obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
      rw [Finset.sum_range_succ']
      have h0 : ∑ i ∈ Finset.range t, Nat.choose 1 (i + 1 + 1) = 0 :=
        Finset.sum_eq_zero fun i _ => Nat.choose_eq_zero_of_lt (by omega)
      simp [h0]
    · by_cases hr1 : r = 1
      · subst hr1
        unfold hammingBallVol
        simp [Finset.sum_range_succ]
      · exact le_of_lt (hammingBallVol_sub_one_lt_pow (by omega) (by omega))

/-- **`[BGMS16-E5]` Refutation Witness:** BGMS '16 Lemma 2.7's printed strict inequality
`B(m, 2^δ) - 1 < m^(2^δ)` fails at `δ = 0` (`B(2, 1) - 1 = 2 = 2^1`) and at `m = 1`
(`B(1, 2) - 1 = 1 = 1^2`). -/
theorem bgms16_e5_lemma2_7_strict_refutation :
    (hammingBallVol 2 (2 ^ 0) - 1 = 2 ^ (2 ^ 0) ∧ ¬ (hammingBallVol 2 (2 ^ 0) - 1 < 2 ^ (2 ^ 0))) ∧
    (hammingBallVol 1 (2 ^ 1) - 1 = 1 ^ (2 ^ 1) ∧ ¬ (hammingBallVol 1 (2 ^ 1) - 1 < 1 ^ (2 ^ 1))) := by
  decide

/-- Proof-checker existential projection `f(a) = ⋁_{b ∈ {0,1}^δ} g(a, b)`. -/
def existentialProj {n δ : Nat} (g : BoolFn (n + δ)) : BoolFn n :=
  fun a => decide (∃ b : Fin δ → Bool, g (appendVec a b) = true)

/-- **Repaired Lemma 2.7 (`lemma2_7_proof_checker_subfuncCount`, `[BGMS16-E5]`):**
For `g : BoolFn (n + δ)` and `f = existentialProj g`, every block `V ⊆ Fin n` satisfies
`r_V(f) ≤ B(r_{V'}(g), 2^δ) - 1 ≤ r_{V'}(g)^(2^δ)` where `V' = V.map (Fin.castAddEmb δ)`. -/
theorem lemma2_7_proof_checker_subfuncCount {n δ : Nat} (g : BoolFn (n + δ)) (V : Finset (Fin n)) :
    let V' := V.map (Fin.castAddEmb δ)
    subfuncCount (existentialProj g) V ≤ hammingBallVol (subfuncCount g V') (2 ^ δ) - 1 ∧
    subfuncCount (existentialProj g) V ≤ (subfuncCount g V') ^ (2 ^ δ) := by
  classical
  intro V'
  have hle_ball : subfuncCount (existentialProj g) V ≤
      hammingBallVol (subfuncCount g V') (2 ^ δ) - 1 := by
    rw [subfuncCount_eq_kw93_numSubfunctions, subfuncCount_eq_kw93_numSubfunctions]
    unfold numSubfunctions blockSubfnSet
    let SG : Finset ((V' → Bool) → Bool) := Finset.univ.image (BlockSubfn g V')
    let goodSubsets : Finset (Finset ((V' → Bool) → Bool)) :=
      SG.powerset.filter fun T => 1 ≤ T.card ∧ T.card ≤ 2 ^ δ
    let eV : V ≃ V' :=
      { toFun := fun ⟨i, hi⟩ => ⟨Fin.castAdd δ i, Finset.mem_map.mpr ⟨i, hi, rfl⟩⟩
        invFun := fun ⟨j, hj⟩ =>
          ⟨⟨j.val, by
            rcases Finset.mem_map.mp hj with ⟨i, _, hi⟩
            have : j.val = i.val := congrArg Fin.val hi.symm
            omega⟩,
           by
            rcases Finset.mem_map.mp hj with ⟨i, hi, hij⟩
            have hveq : (⟨j.val, by
              have : j.val = i.val := congrArg Fin.val hij.symm; omega⟩ : Fin n) = i := by
              have hv : j.val = i.val := congrArg Fin.val hij.symm
              exact Fin.ext hv
            rwa [hveq]⟩
        left_inv := fun ⟨i, _⟩ => by ext; rfl
        right_inv := fun ⟨j, _⟩ => by ext; rfl }
    let disjoin : Finset ((V' → Bool) → Bool) → ((V → Bool) → Bool) :=
      fun T y => decide (∃ h ∈ T, h (fun j => y (eV.symm j)) = true)
    have hsub : Finset.univ.image (BlockSubfn (existentialProj g) V) ⊆ goodSubsets.image disjoin := by
      intro fsub hfsub
      rcases Finset.mem_image.mp hfsub with ⟨α, _, rfl⟩
      let T : Finset ((V' → Bool) → Bool) :=
        Finset.univ.image (fun b : Fin δ → Bool => BlockSubfn g V' (appendVec α b))
      have hT_sub : T ⊆ SG := by
        intro h hh
        rcases Finset.mem_image.mp hh with ⟨b, _, rfl⟩
        exact Finset.mem_image.mpr ⟨appendVec α b, Finset.mem_univ _, rfl⟩
      have hT_pos : 1 ≤ T.card := by
        apply Finset.card_pos.mpr
        exact ⟨BlockSubfn g V' (appendVec α (fun _ => false)),
          Finset.mem_image.mpr ⟨fun _ => false, Finset.mem_univ _, rfl⟩⟩
      have hT_le : T.card ≤ 2 ^ δ := by
        calc T.card ≤ (Finset.univ : Finset (Fin δ → Bool)).card := Finset.card_image_le
          _ = 2 ^ δ := by simp [Fintype.card_bool]
      refine Finset.mem_image.mpr ⟨T, Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr hT_sub, hT_pos, hT_le⟩, ?_⟩
      funext y
      dsimp only [disjoin, BlockSubfn, existentialProj]
      apply decide_eq_decide.mpr
      have hmatch : ∀ b : Fin δ → Bool,
          overrideBlock V' (appendVec α b) (fun j => y (eV.symm j)) =
          appendVec (overrideBlock V α y) b := by
        intro b; funext j
        by_cases hj : j.val < n
        · let i : Fin n := ⟨j.val, hj⟩
          have hj_eq : j = Fin.castAdd δ i := Fin.ext rfl
          rw [hj_eq, appendVec_castAdd]
          unfold overrideBlock
          by_cases hi : i ∈ V
          · have hi' : Fin.castAdd δ i ∈ V' := Finset.mem_map.mpr ⟨i, hi, rfl⟩
            have heq : eV.symm ⟨Fin.castAdd δ i, hi'⟩ = ⟨i, hi⟩ := by ext; rfl
            simp only [hi, hi', ↓reduceDIte]
            exact congrArg y heq
          · have hi' : Fin.castAdd δ i ∉ V' := by
              intro hm; rcases Finset.mem_map.mp hm with ⟨k, hk, hki⟩
              have hv : k.val = i.val := congrArg (fun x : Fin (n + δ) => x.val) hki
              have hkeq : k = i := Fin.ext hv
              exact hi (hkeq ▸ hk)
            simp only [hi, hi', ↓reduceDIte, appendVec_castAdd]
        · have hj' : j ∉ V' := by
            intro hm; rcases Finset.mem_map.mp hm with ⟨k, _, hkj⟩
            have : j.val = k.val := congrArg Fin.val hkj.symm
            omega
          simp [overrideBlock, hj', appendVec, hj]
      constructor
      · rintro ⟨h, hh, hval⟩
        rcases Finset.mem_image.mp hh with ⟨b, _, rfl⟩
        refine ⟨b, ?_⟩
        rw [← hval]
        dsimp only [BlockSubfn]
        rw [hmatch b]
      · rintro ⟨b, hb⟩
        refine ⟨BlockSubfn g V' (appendVec α b),
          Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩, ?_⟩
        dsimp only [BlockSubfn]
        rw [hmatch b, hb]
    have hcard_good : goodSubsets.card = hammingBallVol SG.card (2 ^ δ) - 1 := by
      have hbi : goodSubsets = (Finset.Icc 1 (2 ^ δ)).biUnion (fun r => SG.powersetCard r) := by
        ext T
        simp only [goodSubsets, Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion,
          Finset.mem_Icc, Finset.mem_powersetCard]
        constructor
        · rintro ⟨hsub, h1, h2⟩; exact ⟨T.card, ⟨h1, h2⟩, hsub, rfl⟩
        · rintro ⟨r, ⟨h1, h2⟩, hsub, rfl⟩; exact ⟨hsub, h1, h2⟩
      rw [hbi, Finset.card_biUnion]
      · have hsum : ∑ r ∈ Finset.Icc 1 (2 ^ δ), (SG.powersetCard r).card =
            ∑ r ∈ Finset.range (2 ^ δ), Nat.choose SG.card (r + 1) := by
          have hIcc : Finset.Icc 1 (2 ^ δ) = (Finset.range (2 ^ δ)).map ⟨Nat.succ, Nat.succ_injective⟩ := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
            constructor
            · intro ⟨h1, h2⟩; exact ⟨x - 1, by omega, by omega⟩
            · rintro ⟨y, hy, rfl⟩; omega
          rw [hIcc, Finset.sum_map]
          exact Finset.sum_congr rfl fun r _ => by simp [Finset.card_powersetCard]
        rw [hsum]
        unfold hammingBallVol
        rw [Finset.sum_range_succ']
        simp [Nat.add_comm]
      · intro r₁ _ r₂ _ hne
        change Disjoint (SG.powersetCard r₁) (SG.powersetCard r₂)
        rw [Finset.disjoint_left]
        intro T h1 h2
        exact hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)
    calc (Finset.univ.image (BlockSubfn (existentialProj g) V)).card
        ≤ (goodSubsets.image disjoin).card := Finset.card_le_card hsub
      _ ≤ goodSubsets.card := Finset.card_image_le
      _ = hammingBallVol SG.card (2 ^ δ) - 1 := hcard_good
  refine ⟨hle_ball, le_trans hle_ball (hammingBallVol_sub_one_le_pow _ _ (Nat.one_le_two_pow))⟩

/-! ## Section 2: Hard Functions `ED_n`, `ISA_{k,ℓ}`, and `ISA_n` (Lemmas 2.4–2.6) -/

/-- Big-endian binary decoding `binNat : (Fin k → Bool) → Nat`, mapping `a` to
`∑_{i < k} a_i * 2^(k - 1 - i)`. -/
def binNat : ∀ {k : Nat}, (Fin k → Bool) → Nat
  | 0, _ => 0
  | k + 1, a => (if a 0 then 2 ^ k else 0) + binNat (fun i : Fin k => a i.succ)

/-- `binNat a < 2 ^ k` for every `k`-bit vector `a`. -/
theorem binNat_lt : ∀ {k : Nat} (a : Fin k → Bool), binNat a < 2 ^ k
  | 0, _ => by simp [binNat]
  | k + 1, a => by
    have ih := binNat_lt (fun i : Fin k => a i.succ)
    have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ']; ring
    simp only [binNat, h2]
    cases a 0 <;> simp <;> omega

/-- Inverse big-endian encoding `natToBits k x : Fin k → Bool` for `x < 2 ^ k`. -/
def natToBits : (k : Nat) → Nat → Fin k → Bool
  | 0, _ => Fin.elim0
  | k + 1, x => Fin.cons (decide (2 ^ k ≤ x % 2 ^ (k + 1))) (natToBits k (x % 2 ^ k))

/-- `binNat (natToBits k x) = x` for every `x < 2 ^ k`. -/
theorem binNat_natToBits : ∀ (k x : Nat), x < 2 ^ k → binNat (natToBits k x) = x
  | 0, x, hx => by simp [binNat]; omega
  | k + 1, x, hx => by
    have hmod_lt : x % 2 ^ k < 2 ^ k := Nat.mod_lt x (by positivity)
    have ih := binNat_natToBits k (x % 2 ^ k) hmod_lt
    have htail : (fun i : Fin k => natToBits (k + 1) x i.succ) = natToBits k (x % 2 ^ k) := by
      funext i; rfl
    simp only [binNat, htail, ih]
    have hxmod : x % 2 ^ (k + 1) = x := Nat.mod_eq_of_lt hx
    change (if decide (2 ^ k ≤ x % 2 ^ (k + 1)) then 2 ^ k else 0) + x % 2 ^ k = x
    rw [hxmod]
    have hdiv : x = 2 ^ k * (x / 2 ^ k) + x % 2 ^ k := (Nat.div_add_mod x (2 ^ k)).symm
    have hq_lt : x / 2 ^ k < 2 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      simpa [pow_succ'] using hx
    by_cases hge : 2 ^ k ≤ x
    · have hq1 : x / 2 ^ k = 1 := by
        have : 1 ≤ x / 2 ^ k := (Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa using hge)
        omega
      rw [hq1, Nat.mul_one] at hdiv
      simp only [decide_eq_true hge, ↓reduceIte]; omega
    · have hq0 : x / 2 ^ k = 0 := Nat.div_eq_of_lt (by omega)
      rw [hq0, Nat.mul_zero, Nat.zero_add] at hdiv
      simp only [decide_eq_false hge, Bool.false_eq_true, ↓reduceIte]; omega

/-- `natToBits k (binNat a) = a` for every `k`-bit vector `a`. -/
theorem natToBits_binNat : ∀ {k : Nat} (a : Fin k → Bool), natToBits k (binNat a) = a
  | 0, a => by funext i; exact Fin.elim0 i
  | k + 1, a => by
    let tail : Fin k → Bool := fun i => a i.succ
    have hlt_tail : binNat tail < 2 ^ k := binNat_lt tail
    have hlt_full : binNat a < 2 ^ (k + 1) := binNat_lt a
    have ih := natToBits_binNat tail
    funext i
    refine Fin.cases ?_ ?_ i
    · simp only [natToBits, Fin.cons_zero, Nat.mod_eq_of_lt hlt_full]
      change decide (2 ^ k ≤ (if a 0 then 2 ^ k else 0) + binNat tail) = a 0
      cases a 0
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, decide_eq_false_iff_not]; omega
      · simp only [↓reduceIte, decide_eq_true_eq]; omega
    · intro j
      simp only [natToBits, Fin.cons_succ]
      have hmod : binNat a % 2 ^ k = binNat tail := by
        change ((if a 0 then 2 ^ k else 0) + binNat tail) % 2 ^ k = binNat tail
        cases a 0
        · simp [Nat.mod_eq_of_lt hlt_tail]
        · simp only [↓reduceIte, Nat.add_mod_left, Nat.mod_eq_of_lt hlt_tail]
      rw [hmod, ih]

private theorem elemDistinct_exact_subfuncs (N d : Nat) (hN : 4 ≤ N) (hd : 1 ≤ d)
    (hNd : N - 1 < 2 ^ d) (j₀ : Fin N) :
    numSubfunctions (elemDistinctFn N d) (edBlock N d j₀) = Nat.choose (2 ^ d) (N - 1) + 1 := by
  classical
  unfold numSubfunctions blockSubfnSet
  let S_all : Finset (Finset (Fin d → Bool)) :=
    Finset.powersetCard (N - 1) (Finset.univ : Finset (Fin d → Bool))
  let decodeY (y : edBlock N d j₀ → Bool) : Fin d → Bool :=
    fun t => y ⟨edCoord j₀ t, Finset.mem_image.mpr ⟨t, Finset.mem_univ t, rfl⟩⟩
  let mkSub : Option (Finset (Fin d → Bool)) → ((edBlock N d j₀ → Bool) → Bool)
    | none => fun _ => false
    | some T => fun y => decide (decodeY y ∉ T)
  let optSet : Finset (Option (Finset (Fin d → Bool))) := insert none (S_all.image some)
  have hcard_opt : optSet.card = Nat.choose (2 ^ d) (N - 1) + 1 := by
    have hnot : none ∉ S_all.image some := by simp
    rw [Finset.card_insert_of_notMem hnot,
      Finset.card_image_of_injective _ (Option.some_injective _)]
    simp [S_all, Finset.card_powersetCard, Fintype.card_bool]
  have hinj : Set.InjOn mkSub (optSet : Set (Option (Finset (Fin d → Bool)))) := by
    intro o₁ ho₁ o₂ ho₂ heq
    have hsome_nc : ∀ T ∈ S_all, ∃ y : edBlock N d j₀ → Bool, decodeY y ∉ T := by
      intro T hT
      have hTcard : T.card = N - 1 := (Finset.mem_powersetCard.mp hT).2
      have huniv : (Finset.univ : Finset (Fin d → Bool)).card = 2 ^ d := by
        simp [Fintype.card_bool]
      have hne : (Finset.univ \ T).Nonempty := by
        apply Finset.card_pos.mp
        rw [Finset.card_sdiff, Finset.inter_univ, huniv, hTcard]; omega
      rcases hne with ⟨w, hw⟩
      refine ⟨fun v => w (edBitOf hd v.val), ?_⟩
      have hdec : decodeY (fun v => w (edBitOf hd v.val)) = w := by
        funext t; simp [decodeY, edBitOf_edCoord hd]
      rw [hdec]; exact (Finset.mem_sdiff.mp hw).2
    cases o₁ with
    | none =>
      cases o₂ with
      | none => rfl
      | some T₂ =>
        have hT₂ : T₂ ∈ S_all := by
          rcases Finset.mem_insert.mp (Finset.mem_coe.mp ho₂) with h | h
          · cases h
          · rcases Finset.mem_image.mp h with ⟨T', hT', h'⟩; cases h'; exact hT'
        rcases hsome_nc T₂ hT₂ with ⟨y, hy⟩
        have hv := congrFun heq y; simp [mkSub, hy] at hv
    | some T₁ =>
      cases o₂ with
      | none =>
        have hT₁ : T₁ ∈ S_all := by
          rcases Finset.mem_insert.mp (Finset.mem_coe.mp ho₁) with h | h
          · cases h
          · rcases Finset.mem_image.mp h with ⟨T', hT', h'⟩; cases h'; exact hT'
        rcases hsome_nc T₁ hT₁ with ⟨y, hy⟩
        have hv := congrFun heq y; simp [mkSub, hy] at hv
      | some T₂ =>
        congr 1; ext w
        let y : edBlock N d j₀ → Bool := fun v => w (edBitOf hd v.val)
        have hdec : decodeY y = w := by funext t; simp [decodeY, y, edBitOf_edCoord hd]
        have hv := congrFun heq y; simp only [mkSub, hdec] at hv
        exact not_iff_not.mp (decide_eq_decide.mp hv)
  have hEq : Finset.univ.image (BlockSubfn (elemDistinctFn N d) (edBlock N d j₀)) =
      optSet.image mkSub := by
    apply Finset.Subset.antisymm
    · intro g hg
      rcases Finset.mem_image.mp hg with ⟨α, _, rfl⟩
      let others : Finset (Fin N) := Finset.univ.erase j₀
      let T : Finset (Fin d → Bool) := others.image (fun i => edBlockBits α i)
      by_cases hdist : ∀ i₁ ∈ others, ∀ i₂ ∈ others, i₁ ≠ i₂ → edBlockBits α i₁ ≠ edBlockBits α i₂
      · have hTcard : T.card = N - 1 := by
          rw [Finset.card_image_of_injOn (fun i₁ h1 i₂ h2 heq => by
            by_contra hne; exact hdist i₁ h1 i₂ h2 hne heq)]
          simp [others]
        have hTmem : T ∈ S_all := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hTcard⟩
        refine Finset.mem_image.mpr ⟨some T, Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨T, hTmem, rfl⟩), ?_⟩
        funext y
        dsimp only [mkSub, BlockSubfn]
        apply Bool.eq_iff_iff.mpr
        rw [decide_eq_true_eq, elemDistinctFn_eq_true_iff]
        let x := overrideBlock (edBlock N d j₀) α y
        have hx_j0 : edBlockBits x j₀ = decodeY y := by
          funext t
          have hm : edCoord j₀ t ∈ edBlock N d j₀ := Finset.mem_image.mpr ⟨t, Finset.mem_univ t, rfl⟩
          simp [edBlockBits, x, overrideBlock, decodeY, hm]
        have hx_other : ∀ i : Fin N, i ≠ j₀ → edBlockBits x i = edBlockBits α i := by
          intro i hi; funext t
          have hnm : edCoord i t ∉ edBlock N d j₀ :=
            Finset.disjoint_left.mp (edBlock_pairwise_disjoint N d hi)
              (Finset.mem_image.mpr ⟨t, Finset.mem_univ t, rfl⟩)
          simp [edBlockBits, x, overrideBlock, hnm]
        constructor
        · intro hnot i₁ i₂ hne
          by_cases h1 : i₁ = j₀
          · subst h1; rw [hx_j0, hx_other i₂ hne.symm]
            intro heq
            exact hnot (Finset.mem_image.mpr ⟨i₂, Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩,
              heq.symm⟩)
          · by_cases h2 : i₂ = j₀
            · subst h2; rw [hx_j0, hx_other i₁ h1]
              intro heq
              exact hnot (Finset.mem_image.mpr ⟨i₁, Finset.mem_erase.mpr ⟨h1, Finset.mem_univ _⟩, heq⟩)
            · rw [hx_other i₁ h1, hx_other i₂ h2]
              exact hdist i₁ (Finset.mem_erase.mpr ⟨h1, Finset.mem_univ _⟩)
                i₂ (Finset.mem_erase.mpr ⟨h2, Finset.mem_univ _⟩) hne
        · intro hall hmem
          rcases Finset.mem_image.mp hmem with ⟨i, hi, heq⟩
          have hine : i ≠ j₀ := (Finset.mem_erase.mp hi).1
          exact hall i j₀ hine (by rw [hx_other i hine, hx_j0, heq])
      · push Not at hdist
        rcases hdist with ⟨i₁, h1, i₂, h2, hne, heq⟩
        refine Finset.mem_image.mpr ⟨none, Finset.mem_insert_self _ _, ?_⟩
        funext y
        dsimp only [mkSub, BlockSubfn]
        symm
        cases hval : elemDistinctFn N d (overrideBlock (edBlock N d j₀) α y) with
        | false => rfl
        | true =>
          exfalso
          have hall := (elemDistinctFn_eq_true_iff _).mp hval
          have hi1 : i₁ ≠ j₀ := (Finset.mem_erase.mp h1).1
          have hi2 : i₂ ≠ j₀ := (Finset.mem_erase.mp h2).1
          have h1eq : edBlockBits (overrideBlock (edBlock N d j₀) α y) i₁ = edBlockBits α i₁ := by
            funext t
            have hnm : edCoord i₁ t ∉ edBlock N d j₀ :=
              Finset.disjoint_left.mp (edBlock_pairwise_disjoint N d hi1)
                (Finset.mem_image.mpr ⟨t, Finset.mem_univ t, rfl⟩)
            simp [edBlockBits, overrideBlock, hnm]
          have h2eq : edBlockBits (overrideBlock (edBlock N d j₀) α y) i₂ = edBlockBits α i₂ := by
            funext t
            have hnm : edCoord i₂ t ∉ edBlock N d j₀ :=
              Finset.disjoint_left.mp (edBlock_pairwise_disjoint N d hi2)
                (Finset.mem_image.mpr ⟨t, Finset.mem_univ t, rfl⟩)
            simp [edBlockBits, overrideBlock, hnm]
          exact hall i₁ i₂ hne (by rw [h1eq, h2eq, heq])
    · intro g hg
      rcases Finset.mem_image.mp hg with ⟨o, ho, rfl⟩
      cases o with
      | none =>
        refine Finset.mem_image.mpr ⟨fun _ => false, Finset.mem_univ _, ?_⟩
        funext y
        dsimp only [mkSub, BlockSubfn]
        have hothers : 1 < (Finset.univ.erase j₀ : Finset (Fin N)).card := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin]
          omega
        rcases Finset.one_lt_card.mp hothers with ⟨i₁, h1, i₂, h2, hne⟩
        have hi1 : i₁ ≠ j₀ := (Finset.mem_erase.mp h1).1
        have hi2 : i₂ ≠ j₀ := (Finset.mem_erase.mp h2).1
        cases hval : elemDistinctFn N d (overrideBlock (edBlock N d j₀) (fun _ => false) y) with
        | false => rfl
        | true =>
          exfalso
          have hall := (elemDistinctFn_eq_true_iff _).mp hval
          have heq12 : edBlockBits (overrideBlock (edBlock N d j₀) (fun _ => false) y) i₁ =
              edBlockBits (overrideBlock (edBlock N d j₀) (fun _ => false) y) i₂ := by
            funext t
            have hnm1 : edCoord i₁ t ∉ edBlock N d j₀ :=
              Finset.disjoint_left.mp (edBlock_pairwise_disjoint N d hi1)
                (Finset.mem_image.mpr ⟨t, Finset.mem_univ t, rfl⟩)
            have hnm2 : edCoord i₂ t ∉ edBlock N d j₀ :=
              Finset.disjoint_left.mp (edBlock_pairwise_disjoint N d hi2)
                (Finset.mem_image.mpr ⟨t, Finset.mem_univ t, rfl⟩)
            simp [edBlockBits, overrideBlock, hnm1, hnm2]
          exact hall i₁ i₂ hne heq12
      | some T =>
        have hT : T ∈ S_all := by
          rcases Finset.mem_insert.mp ho with h | h
          · cases h
          · rcases Finset.mem_image.mp h with ⟨T', hT', h'⟩; cases h'; exact hT'
        have hTcard : T.card = N - 1 := (Finset.mem_powersetCard.mp hT).2
        have hcard_other : Fintype.card {i : Fin N // i ≠ j₀} = N - 1 := by
          rw [Fintype.card_subtype]
          have : (Finset.univ.filter (fun i : Fin N => i ≠ j₀)) = Finset.univ.erase j₀ := by
            ext i; simp
          rw [this, Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin]
        let bij : {i : Fin N // i ≠ j₀} ≃ T :=
          Fintype.equivOfCardEq (by rw [hcard_other, Fintype.card_coe, hTcard])
        let α : Fin (N * d) → Bool := fun v =>
          let i := edBlockOf v
          if hi : i = j₀ then false else (bij ⟨i, hi⟩).val (edBitOf hd v)
        refine Finset.mem_image.mpr ⟨α, Finset.mem_univ _, ?_⟩
        funext y
        dsimp only [mkSub, BlockSubfn]
        apply Bool.eq_iff_iff.mpr
        rw [elemDistinctFn_eq_true_iff, decide_eq_true_eq]
        let x := overrideBlock (edBlock N d j₀) α y
        have hx_j0 : edBlockBits x j₀ = decodeY y := by
          funext t
          have hm : edCoord j₀ t ∈ edBlock N d j₀ := Finset.mem_image.mpr ⟨t, Finset.mem_univ t, rfl⟩
          simp [edBlockBits, x, overrideBlock, decodeY, hm]
        have hx_other : ∀ (i : Fin N) (hi : i ≠ j₀), edBlockBits x i = (bij ⟨i, hi⟩).val := by
          intro i hi; funext t
          have hnm : edCoord i t ∉ edBlock N d j₀ :=
            Finset.disjoint_left.mp (edBlock_pairwise_disjoint N d hi)
              (Finset.mem_image.mpr ⟨t, Finset.mem_univ t, rfl⟩)
          simp [edBlockBits, x, overrideBlock, hnm, α, edBlockOf_edCoord hd, edBitOf_edCoord hd, hi]
        constructor
        · intro hall hmem
          let idx := bij.symm ⟨decodeY y, hmem⟩
          have heq : edBlockBits x j₀ = edBlockBits x idx.val := by
            rw [hx_j0, hx_other idx.val idx.property]
            exact (congrArg Subtype.val (bij.apply_symm_apply ⟨decodeY y, hmem⟩)).symm
          exact hall j₀ idx.val idx.property.symm heq
        · intro hnot i₁ i₂ hne heq
          by_cases h1 : i₁ = j₀
          · subst h1; rw [hx_j0, hx_other i₂ hne.symm] at heq
            exact hnot (heq ▸ (bij ⟨i₂, hne.symm⟩).property)
          · by_cases h2 : i₂ = j₀
            · subst h2; rw [hx_other i₁ h1, hx_j0] at heq
              exact hnot (heq.symm ▸ (bij ⟨i₁, h1⟩).property)
            · rw [hx_other i₁ h1, hx_other i₂ h2] at heq
              exact hne (congrArg Subtype.val (bij.injective (Subtype.ext heq)))
  rw [hEq, Finset.card_image_of_injOn hinj, hcard_opt]

/-- **Repaired Lemma 2.4 (`lemma2_4_ed_subfuncCount_exact`, `[BGMS16-E4]`):**
For `k ≥ 2` (`N = 2 ^ k ≥ 4`), every block `edBlock N (2 * k) j₀` of `ED_n` (`edBalancedFn k`)
has size `2 * k` and **exact** subfunction count `Nat.choose (N ^ 2) (N - 1) + 1 ≥ N ^ (N - 1)`. -/
theorem lemma2_4_ed_subfuncCount_exact (k : Nat) (hk : 2 ≤ k) (j₀ : Fin (2 ^ k)) :
    let N := 2 ^ k
    (edBlock N (2 * k) j₀).card = 2 * k ∧
    subfuncCount (edBalancedFn k) (edBlock N (2 * k) j₀) = Nat.choose (N ^ 2) (N - 1) + 1 ∧
    N ^ (N - 1) ≤ subfuncCount (edBalancedFn k) (edBlock N (2 * k) j₀) := by
  intro N
  have hk1 : 1 ≤ 2 * k := by omega
  have hN4 : 4 ≤ N := by change 2 ^ 2 ≤ 2 ^ k; exact Nat.pow_le_pow_right (by decide) hk
  have h2k : 2 ^ (2 * k) = N ^ 2 := by dsimp only [N]; rw [Nat.mul_comm, Nat.pow_mul]
  have hcard_blk : (edBlock N (2 * k) j₀).card = 2 * k := by
    unfold edBlock
    rw [Finset.card_image_of_injective]
    · simp
    · intro t₁ t₂ h
      have := congrArg (edBitOf hk1) h
      rwa [edBitOf_edCoord hk1, edBitOf_edCoord hk1] at this
  have heq : subfuncCount (edBalancedFn k) (edBlock N (2 * k) j₀) = Nat.choose (N ^ 2) (N - 1) + 1 := by
    change subfuncCount (elemDistinctFn N (2 * k)) (edBlock N (2 * k) j₀) = _
    rw [subfuncCount_eq_kw93_numSubfunctions,
      elemDistinct_exact_subfuncs N (2 * k) hN4 hk1 (by
        rw [h2k]
        have h1 : N - 1 < N := by omega
        have h2 : N ≤ N ^ 2 := by nlinarith
        omega) j₀, h2k]
  refine ⟨hcard_blk, heq, ?_⟩
  rw [heq]
  exact le_trans (pow_le_choose_sq (by omega)) (Nat.le_succ _)

/-- **`[BGMS16-E4]` Refutation Witness:** At `k = 1` (`N = 2`, `n = 4`), there is only `N - 1 = 1`
outside block so the constant-`0` subfunction never arises; `r_{V_0}(ED_4) = 4 ≠ C(4, 1) + 1 = 5`. -/
theorem bgms16_e4_lemma2_4_k1_refutation :
    subfuncCount (edBalancedFn 1) (edBlock 2 2 ⟨0, by decide⟩) = 4 ∧
    Nat.choose ((2 ^ 1) ^ 2) (2 ^ 1 - 1) + 1 = 5 ∧
    subfuncCount (edBalancedFn 1) (edBlock 2 2 ⟨0, by decide⟩) ≠
      Nat.choose ((2 ^ 1) ^ 2) (2 ^ 1 - 1) + 1 := by
  decide

/-- Input bit-length `k + 2^k * ℓ + 2^ℓ` of Indirect Storage Access `ISA_{k,ℓ}`. -/
def isaLen (k ℓ : Nat) : Nat := k + 2 ^ k * ℓ + 2 ^ ℓ

/-- Primary pointer bit index `i < k` inside `Fin (isaLen k ℓ)`. -/
def isaPrimIdx (k ℓ : Nat) (i : Fin k) : Fin (isaLen k ℓ) :=
  ⟨i.val, by
    unfold isaLen
    exact Nat.lt_of_lt_of_le i.isLt (Nat.le_trans (Nat.le_add_right k _) (Nat.le_add_right _ _))⟩

/-- Bit `j < ℓ` of the `p`-th secondary pointer (`p < 2^k`) inside `Fin (isaLen k ℓ)`. -/
def isaSecIdx (k ℓ : Nat) (p : Fin (2 ^ k)) (j : Fin ℓ) : Fin (isaLen k ℓ) :=
  ⟨k + p.val * ℓ + j.val, by
    have hj := j.isLt
    unfold isaLen
    have h1 : p.val * ℓ + j.val < (p.val + 1) * ℓ := by rw [Nat.add_mul, Nat.one_mul]; omega
    have h2 : (p.val + 1) * ℓ ≤ 2 ^ k * ℓ := Nat.mul_le_mul_right ℓ p.isLt
    exact Nat.lt_of_lt_of_le (by omega : k + p.val * ℓ + j.val < k + 2 ^ k * ℓ)
      (Nat.le_add_right _ _)⟩

/-- Data bit index `d < 2^ℓ` inside `Fin (isaLen k ℓ)`. -/
def isaDataIdx (k ℓ : Nat) (d : Fin (2 ^ ℓ)) : Fin (isaLen k ℓ) :=
  ⟨k + 2 ^ k * ℓ + d.val, by unfold isaLen; omega⟩

/-- Primary pointer value `α(a) ∈ Fin (2^k)` decoded from the first `k` bits. -/
def isaPrimVal {k ℓ : Nat} (a : Fin (isaLen k ℓ) → Bool) : Fin (2 ^ k) :=
  ⟨binNat (fun i : Fin k => a (isaPrimIdx k ℓ i)), binNat_lt _⟩

/-- Secondary pointer value `β_p(a) ∈ Fin (2^ℓ)` decoded from the `p`-th secondary block. -/
def isaSecVal {k ℓ : Nat} (a : Fin (isaLen k ℓ) → Bool) (p : Fin (2 ^ k)) : Fin (2 ^ ℓ) :=
  ⟨binNat (fun j : Fin ℓ => a (isaSecIdx k ℓ p j)), binNat_lt _⟩

/-- **Indirect Storage Access `ISA_{k,ℓ}` (BGMS '16 Def. 2.2):**
Reads `Data[β_{α(a)}(a)]` using two-level addressing. -/
def isaFn (k ℓ : Nat) : BoolFn (isaLen k ℓ) :=
  fun a => a (isaDataIdx k ℓ (isaSecVal a (isaPrimVal a)))

/-- Secondary pointer variable block `V_p` (`|V_p| = ℓ`) for `p : Fin (2^k)`. -/
def isaSecBlock (k ℓ : Nat) (p : Fin (2 ^ k)) : Finset (Fin (isaLen k ℓ)) :=
  Finset.univ.image (isaSecIdx k ℓ p)

/-- Remainder block `U` containing the `k` primary pointer bits and `2^ℓ` data bits. -/
def isaRemBlock (k ℓ : Nat) : Finset (Fin (isaLen k ℓ)) :=
  (Finset.univ.image (isaPrimIdx k ℓ)) ∪ (Finset.univ.image (isaDataIdx k ℓ))

/-- Full `(2^k + 1)`-block partition `V_0, ..., V_{2^k - 1}, U` of `Fin (isaLen k ℓ)`. -/
def isaPartBlock (k ℓ : Nat) (i : Fin (2 ^ k + 1)) : Finset (Fin (isaLen k ℓ)) :=
  if h : i.val < 2 ^ k then isaSecBlock k ℓ ⟨i.val, h⟩ else isaRemBlock k ℓ

/-- Injectivity of `isaSecIdx k ℓ` in `(p, j)`. -/
theorem isaSecIdx_injective (k ℓ : Nat) {p₁ p₂ : Fin (2 ^ k)} {j₁ j₂ : Fin ℓ}
    (h : isaSecIdx k ℓ p₁ j₁ = isaSecIdx k ℓ p₂ j₂) : p₁ = p₂ ∧ j₁ = j₂ := by
  have hv : k + p₁.val * ℓ + j₁.val = k + p₂.val * ℓ + j₂.val := congrArg Fin.val h
  have hℓ : 0 < ℓ := Nat.pos_of_ne_zero (fun h0 => by subst h0; exact Fin.elim0 j₁)
  have heq : p₁.val * ℓ + j₁.val = p₂.val * ℓ + j₂.val := by omega
  have hp : p₁.val = p₂.val := by
    have hq1 : (p₁.val * ℓ + j₁.val) / ℓ = p₁.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hℓ, Nat.div_eq_of_lt j₁.isLt, Nat.add_zero]
    have hq2 : (p₂.val * ℓ + j₂.val) / ℓ = p₂.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hℓ, Nat.div_eq_of_lt j₂.isLt, Nat.add_zero]
    rw [← hq1, heq, hq2]
  have hj : j₁.val = j₂.val := by rw [hp] at heq; omega
  exact ⟨Fin.ext hp, Fin.ext hj⟩

/-- `isaSecBlock k ℓ p` has exact cardinality `ℓ`. -/
theorem card_isaSecBlock (k ℓ : Nat) (p : Fin (2 ^ k)) : (isaSecBlock k ℓ p).card = ℓ := by
  unfold isaSecBlock
  rw [Finset.card_image_of_injective]
  · simp
  · intro j₁ j₂ h; exact (isaSecIdx_injective k ℓ h).2

/-- **Lemma 2.5 (`lemma2_5_isa_partition`):**
For every `k, ℓ ≥ 1`, `isaPartBlock k ℓ` partitions `Fin (isaLen k ℓ)` into `2^k` nonempty blocks
`V_p` of size `ℓ` and a nonempty remainder `U`, with `r_{V_p}(ISA_{k,ℓ}) = 2^(2^ℓ)` for all `p`. -/
theorem lemma2_5_isa_partition (k ℓ : Nat) (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) :
    (∀ i : Fin (2 ^ k + 1), (isaPartBlock k ℓ i).Nonempty) ∧
    Pairwise (fun i₁ i₂ : Fin (2 ^ k + 1) => Disjoint (isaPartBlock k ℓ i₁) (isaPartBlock k ℓ i₂)) ∧
    Finset.univ.biUnion (isaPartBlock k ℓ) = Finset.univ ∧
    ∀ p : Fin (2 ^ k), (isaSecBlock k ℓ p).card = ℓ ∧
      subfuncCount (isaFn k ℓ) (isaSecBlock k ℓ p) = 2 ^ (2 ^ ℓ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    unfold isaPartBlock
    by_cases hi : i.val < 2 ^ k
    · simp only [hi, ↓reduceDIte]
      exact ⟨isaSecIdx k ℓ ⟨i.val, hi⟩ ⟨0, hℓ⟩, Finset.mem_image.mpr ⟨⟨0, hℓ⟩, Finset.mem_univ _, rfl⟩⟩
    · simp only [hi, ↓reduceDIte]
      exact ⟨isaPrimIdx k ℓ ⟨0, hk⟩, Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨⟨0, hk⟩, Finset.mem_univ _, rfl⟩)⟩
  · intro i₁ i₂ hne
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    unfold isaPartBlock at hv₁ hv₂
    by_cases h1 : i₁.val < 2 ^ k <;> by_cases h2 : i₂.val < 2 ^ k
    · simp only [h1, ↓reduceDIte] at hv₁
      simp only [h2, ↓reduceDIte] at hv₂
      rcases Finset.mem_image.mp hv₁ with ⟨j₁, _, rfl⟩
      rcases Finset.mem_image.mp hv₂ with ⟨j₂, _, hv⟩
      have hp := (isaSecIdx_injective k ℓ hv.symm).1
      have hval : i₁.val = i₂.val := congrArg (fun x : Fin (2 ^ k) => x.val) hp
      exact hne (Fin.ext hval)
    · simp only [h1, ↓reduceDIte] at hv₁
      simp only [h2, ↓reduceDIte] at hv₂
      rcases Finset.mem_image.mp hv₁ with ⟨j₁, _, rfl⟩
      rcases Finset.mem_union.mp hv₂ with hp | hd
      · rcases Finset.mem_image.mp hp with ⟨a, _, ha⟩
        have := congrArg Fin.val ha; simp [isaPrimIdx, isaSecIdx] at this; omega
      · rcases Finset.mem_image.mp hd with ⟨d, _, hd⟩
        have := congrArg Fin.val hd; simp [isaDataIdx, isaSecIdx] at this
        have hlt : i₁.val * ℓ + j₁.val < 2 ^ k * ℓ := by
          have : i₁.val * ℓ + j₁.val < (i₁.val + 1) * ℓ := by rw [Nat.add_mul, Nat.one_mul]; omega
          have : (i₁.val + 1) * ℓ ≤ 2 ^ k * ℓ := Nat.mul_le_mul_right ℓ h1
          omega
        omega
    · simp only [h1, ↓reduceDIte] at hv₁
      simp only [h2, ↓reduceDIte] at hv₂
      rcases Finset.mem_image.mp hv₂ with ⟨j₂, _, rfl⟩
      rcases Finset.mem_union.mp hv₁ with hp | hd
      · rcases Finset.mem_image.mp hp with ⟨a, _, ha⟩
        have := congrArg Fin.val ha; simp [isaPrimIdx, isaSecIdx] at this; omega
      · rcases Finset.mem_image.mp hd with ⟨d, _, hd⟩
        have := congrArg Fin.val hd; simp [isaDataIdx, isaSecIdx] at this
        have hlt : i₂.val * ℓ + j₂.val < 2 ^ k * ℓ := by
          have : i₂.val * ℓ + j₂.val < (i₂.val + 1) * ℓ := by rw [Nat.add_mul, Nat.one_mul]; omega
          have : (i₂.val + 1) * ℓ ≤ 2 ^ k * ℓ := Nat.mul_le_mul_right ℓ h2
          omega
        omega
    · exact hne (Fin.ext (by omega))
  · ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    by_cases hlt1 : v.val < k
    · refine ⟨⟨2 ^ k, Nat.lt_succ_self _⟩, ?_⟩
      simp only [isaPartBlock, lt_irrefl, ↓reduceDIte, isaRemBlock]
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨v.val, hlt1⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    · by_cases hlt2 : v.val < k + 2 ^ k * ℓ
      · let off := v.val - k
        have hoff : off < 2 ^ k * ℓ := by omega
        have hp : off / ℓ < 2 ^ k := (Nat.div_lt_iff_lt_mul hℓ).mpr hoff
        refine ⟨⟨off / ℓ, by omega⟩, ?_⟩
        simp only [isaPartBlock, hp, ↓reduceDIte, isaSecBlock]
        refine Finset.mem_image.mpr ⟨⟨off % ℓ, Nat.mod_lt off hℓ⟩, Finset.mem_univ _, Fin.ext ?_⟩
        dsimp only [isaSecIdx]
        have hdm := Nat.div_add_mod off ℓ
        rw [Nat.mul_comm] at hdm
        omega
      · refine ⟨⟨2 ^ k, Nat.lt_succ_self _⟩, ?_⟩
        simp only [isaPartBlock, lt_irrefl, ↓reduceDIte, isaRemBlock]
        have hd : v.val - (k + 2 ^ k * ℓ) < 2 ^ ℓ := by
          have := v.isLt; unfold isaLen at this; omega
        exact Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨⟨v.val - (k + 2 ^ k * ℓ), hd⟩, Finset.mem_univ _,
            Fin.ext (by dsimp [isaDataIdx]; omega)⟩)
  · intro p
    refine ⟨card_isaSecBlock k ℓ p, ?_⟩
    apply le_antisymm
    · calc subfuncCount (isaFn k ℓ) (isaSecBlock k ℓ p)
          ≤ 2 ^ (2 ^ (isaSecBlock k ℓ p).card) := (lemma2_1_subfuncCount_le _ _).trans (min_le_left _ _)
        _ = 2 ^ (2 ^ ℓ) := by rw [card_isaSecBlock]
    · -- Every data table `D : Fin (2^ℓ) → Bool` produces a distinct subfunction on `V_p`
      -- when the primary pointer is fixed to `p`.
      let mkOut (D : Fin (2 ^ ℓ) → Bool) : Fin (isaLen k ℓ) → Bool := fun v =>
        if h1 : v.val < k then natToBits k p.val ⟨v.val, h1⟩
        else if h2 : k + 2 ^ k * ℓ ≤ v.val then
          D ⟨v.val - (k + 2 ^ k * ℓ), by have := v.isLt; unfold isaLen at this; omega⟩
        else false
      have hinj : Function.Injective (fun D : Fin (2 ^ ℓ) → Bool =>
          subfunc (isaFn k ℓ) (isaSecBlock k ℓ p) (mkOut D)) := by
        intro D₁ D₂ heq
        funext d
        let y : Fin (isaLen k ℓ) → Bool := fun v =>
          if h1 : k + p.val * ℓ ≤ v.val ∧ v.val < k + p.val * ℓ + ℓ then
            natToBits ℓ d.val ⟨v.val - (k + p.val * ℓ), by omega⟩
          else false
        have hval := congrFun heq y
        have eval_mk : ∀ D : Fin (2 ^ ℓ) → Bool,
            subfunc (isaFn k ℓ) (isaSecBlock k ℓ p) (mkOut D) y = D d := by
          intro D
          dsimp only [subfunc, isaFn]
          let x := restrictInput (isaSecBlock k ℓ p) (mkOut D) y
          have hprim : isaPrimVal x = p := by
            ext
            dsimp only [isaPrimVal]
            have hbits : (fun i : Fin k => x (isaPrimIdx k ℓ i)) = natToBits k p.val := by
              funext i
              have hnot : isaPrimIdx k ℓ i ∉ isaSecBlock k ℓ p := by
                intro hm; rcases Finset.mem_image.mp hm with ⟨j, _, hj⟩
                have := congrArg Fin.val hj; simp [isaPrimIdx, isaSecIdx] at this; omega
              change (if isaPrimIdx k ℓ i ∈ isaSecBlock k ℓ p then y (isaPrimIdx k ℓ i)
                else mkOut D (isaPrimIdx k ℓ i)) = natToBits k p.val i
              simp only [hnot, ↓reduceIte]
              simp only [mkOut, isaPrimIdx, i.isLt, ↓reduceDIte]
            rw [hbits, binNat_natToBits k p.val p.isLt]
          have hsec : isaSecVal x p = d := by
            ext
            dsimp only [isaSecVal]
            have hbits : (fun j : Fin ℓ => x (isaSecIdx k ℓ p j)) = natToBits ℓ d.val := by
              funext j
              have hmem : isaSecIdx k ℓ p j ∈ isaSecBlock k ℓ p :=
                Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
              have hrng : k + p.val * ℓ ≤ (isaSecIdx k ℓ p j).val ∧
                  (isaSecIdx k ℓ p j).val < k + p.val * ℓ + ℓ := by
                simp [isaSecIdx, j.isLt]
              change (if isaSecIdx k ℓ p j ∈ isaSecBlock k ℓ p then y (isaSecIdx k ℓ p j)
                else mkOut D (isaSecIdx k ℓ p j)) = natToBits ℓ d.val j
              simp only [hmem, ↓reduceIte]
              dsimp only [y]
              rw [dite_eq_left_of_eq_true (eq_true hrng)]
              congr 1; ext; simp [isaSecIdx]
            rw [hbits, binNat_natToBits ℓ d.val d.isLt]
          rw [hprim, hsec]
          have hnotd : isaDataIdx k ℓ d ∉ isaSecBlock k ℓ p := by
            intro hm; rcases Finset.mem_image.mp hm with ⟨j, _, hj⟩
            have := congrArg Fin.val hj; simp [isaDataIdx, isaSecIdx] at this
            have hlt : p.val * ℓ + j.val < 2 ^ k * ℓ := by
              have : p.val * ℓ + j.val < (p.val + 1) * ℓ := by rw [Nat.add_mul, Nat.one_mul]; omega
              have : (p.val + 1) * ℓ ≤ 2 ^ k * ℓ := Nat.mul_le_mul_right ℓ p.isLt
              omega
            omega
          have hnot1 : ¬ ((isaDataIdx k ℓ d).val < k) := by simp [isaDataIdx]; omega
          have hge2 : k + 2 ^ k * ℓ ≤ (isaDataIdx k ℓ d).val := by simp [isaDataIdx]
          change (if isaDataIdx k ℓ d ∈ isaSecBlock k ℓ p then y (isaDataIdx k ℓ d)
            else mkOut D (isaDataIdx k ℓ d)) = D d
          simp only [hnotd, ↓reduceIte, mkOut, hnot1, hge2, ↓reduceDIte]
          congr 1; ext; simp [isaDataIdx]
        dsimp only at hval
        rw [eval_mk D₁, eval_mk D₂] at hval
        exact hval
      have hsub : Finset.univ.image (fun D : Fin (2 ^ ℓ) → Bool =>
          subfunc (isaFn k ℓ) (isaSecBlock k ℓ p) (mkOut D)) ⊆ subfuncSet (isaFn k ℓ) (isaSecBlock k ℓ p) := by
        intro g hg
        rcases Finset.mem_image.mp hg with ⟨D, _, rfl⟩
        exact Finset.mem_image.mpr ⟨mkOut D, Finset.mem_univ _, rfl⟩
      calc 2 ^ (2 ^ ℓ)
          = (Finset.univ : Finset (Fin (2 ^ ℓ) → Bool)).card := by
              simp [Fintype.card_bool]
        _ = (Finset.univ.image (fun D : Fin (2 ^ ℓ) → Bool =>
              subfunc (isaFn k ℓ) (isaSecBlock k ℓ p) (mkOut D))).card :=
              (Finset.card_image_of_injective _ hinj).symm
        _ ≤ subfuncCount (isaFn k ℓ) (isaSecBlock k ℓ p) := Finset.card_le_card hsub

/-- Threshold function `h_ISA(m) = m + 2^m * (m + ⌈log₂ m⌉) + 2^(m + ⌈log₂ m⌉)` of BGMS '16 §2.2. -/
def hISA (m : Nat) : Nat := isaLen m (m + Nat.clog 2 m)

/-- `hISA 1 = 5`. -/
@[simp] theorem hISA_one : hISA 1 = 5 := by decide

/-- `hISA` is strictly increasing on `m ≥ 1`. -/
theorem hISA_strictMono {a b : Nat} (ha : 1 ≤ a) (hab : a < b) : hISA a < hISA b := by
  have h1 : 2 ^ a < 2 ^ b := Nat.pow_lt_pow_right (by decide) hab
  have h2 : Nat.clog 2 a ≤ Nat.clog 2 b := Nat.clog_mono_right 2 (le_of_lt hab)
  have h3 : a + Nat.clog 2 a < b + Nat.clog 2 b := by omega
  have h4 : 2 ^ (a + Nat.clog 2 a) < 2 ^ (b + Nat.clog 2 b) := Nat.pow_lt_pow_right (by decide) h3
  have h5 : 2 ^ a * (a + Nat.clog 2 a) ≤ 2 ^ b * (b + Nat.clog 2 b) :=
    Nat.mul_le_mul (le_of_lt h1) (le_of_lt h3)
  have _ := ha
  unfold hISA isaLen
  omega

/-- Key BGMS '16 Lemma 2.6 growth bound: `hISA (k + 1) ≤ 16 * 2^(k + ⌈log₂ k⌉)` for all `k ≥ 1`. -/
theorem hISA_succ_le (k : Nat) (hk : 1 ≤ k) :
    hISA (k + 1) ≤ 16 * 2 ^ (k + Nat.clog 2 k) := by
  set c := Nat.clog 2 k
  have hk_le : k ≤ 2 ^ c := Nat.le_pow_clog (by decide) k
  have hclog_succ : Nat.clog 2 (k + 1) ≤ c + 1 := by
    apply Nat.clog_le_iff_le_pow (by decide) |>.mpr
    rw [pow_succ']
    omega
  have hc_le : c + 2 ≤ 2 * 2 ^ c := by
    have hpow : c < 2 ^ c := Nat.lt_two_pow_self
    omega
  have hsum_le : k + 1 + Nat.clog 2 (k + 1) ≤ 4 * 2 ^ c := by omega
  have hterm1 : k + 1 ≤ 2 ^ (k + c) := by
    have h1 : k + 1 ≤ 2 ^ k := by
      have : k < 2 ^ k := Nat.lt_two_pow_self
      omega
    exact le_trans h1 (Nat.pow_le_pow_right (by decide) (Nat.le_add_right k c))
  have hterm2 : 2 ^ (k + 1) * (k + 1 + Nat.clog 2 (k + 1)) ≤ 8 * 2 ^ (k + c) := by
    calc 2 ^ (k + 1) * (k + 1 + Nat.clog 2 (k + 1))
        ≤ 2 ^ (k + 1) * (4 * 2 ^ c) := Nat.mul_le_mul_left _ hsum_le
      _ = 8 * (2 ^ k * 2 ^ c) := by rw [pow_succ']; ring
      _ = 8 * 2 ^ (k + c) := by rw [Nat.pow_add]
  have hterm3 : 2 ^ (k + 1 + Nat.clog 2 (k + 1)) ≤ 4 * 2 ^ (k + c) := by
    calc 2 ^ (k + 1 + Nat.clog 2 (k + 1))
        ≤ 2 ^ (k + c + 2) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = 4 * 2 ^ (k + c) := by rw [Nat.pow_add]; ring
  unfold hISA isaLen
  omega

/-- Unique positive index `k` with `hISA k ≤ n < hISA (k + 1)` for `n ≥ 5` (and `0` for `n < 5`). -/
def isaIdx (n : Nat) : Nat :=
  if h5 : 5 ≤ n then
    ((Finset.Icc 1 n).filter (fun k => hISA k ≤ n)).max'
      ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, by simpa using h5⟩⟩
  else 0

/-- For every `n ≥ 5`, `k = isaIdx n` satisfies `1 ≤ k`, `hISA k ≤ n`, and `n < hISA (k + 1)`. -/
theorem isaIdx_spec {n : Nat} (hn : 5 ≤ n) :
    1 ≤ isaIdx n ∧ hISA (isaIdx n) ≤ n ∧ n < hISA (isaIdx n + 1) := by
  let S : Finset Nat := (Finset.Icc 1 n).filter (fun k => hISA k ≤ n)
  have hne : S.Nonempty :=
    ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, by simpa using hn⟩⟩
  have hdef : isaIdx n = S.max' hne := by simp [isaIdx, hn, S]
  rw [hdef]
  have hmem := Finset.mem_filter.mp (Finset.max'_mem S hne)
  have hIcc := Finset.mem_Icc.mp hmem.1
  refine ⟨hIcc.1, hmem.2, ?_⟩
  by_contra hle
  push Not at hle
  have hk1_le : S.max' hne + 1 ≤ n := by
    have hlt : S.max' hne + 1 < hISA (S.max' hne + 1) := by
      unfold hISA isaLen
      have : 1 ≤ 2 ^ (S.max' hne + 1 + Nat.clog 2 (S.max' hne + 1)) := Nat.one_le_two_pow
      omega
    omega
  have hmem_succ : S.max' hne + 1 ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hk1_le⟩, hle⟩
  have := Finset.le_max' S _ hmem_succ
  omega

/-- Complete Indirect Storage Access family `ISA = {ISA_n}_{n ∈ ℕ}` (BGMS '16 §2.2). -/
def isaFamily (n : Nat) : BoolFn n :=
  if h5 : 5 ≤ n then
    let k := isaIdx n
    enlargeFn (isaFn k (k + Nat.clog 2 k)) (isaIdx_spec h5).2.1
  else fun _ => false

/-- **Lemma 2.6 (`lemma2_6_isaFamily_partition`):**
For every `n ≥ 5`, there exist `p, q ≥ 1` and a partition of `Fin n` into `p + 1` nonempty blocks
such that the first `p` blocks each have `r_{V_i}(ISA_n) = 2 ^ q`, `n ≤ 16 * q`,
`n ≤ 32 * Nat.log 2 n * p`, and (over `ℝ`) `(n : ℝ) / 16 ≤ q` and
`(n : ℝ) / (32 * Real.logb 2 n) ≤ p`. -/
theorem lemma2_6_isaFamily_partition {n : Nat} (hn : 5 ≤ n) :
    ∃ (p q : Nat) (V : Fin (p + 1) → Finset (Fin n)),
      1 ≤ p ∧ 1 ≤ q ∧
      n ≤ 16 * q ∧
      n ≤ 32 * Nat.log 2 n * p ∧
      (n : ℝ) / 16 ≤ (q : ℝ) ∧
      (n : ℝ) / (32 * Real.logb 2 (n : ℝ)) ≤ (p : ℝ) ∧
      (∀ i : Fin (p + 1), (V i).Nonempty) ∧
      Pairwise (fun i₁ i₂ => Disjoint (V i₁) (V i₂)) ∧
      Finset.univ.biUnion V = Finset.univ ∧
      ∀ i : Fin p, subfuncCount (isaFamily n) (V (Fin.castSucc i)) = 2 ^ q := by
  let k := isaIdx n
  have hspec := isaIdx_spec hn
  have hk1 : 1 ≤ k := hspec.1
  have hle : hISA k ≤ n := hspec.2.1
  have hlt : n < hISA (k + 1) := hspec.2.2
  let ℓ := k + Nat.clog 2 k
  have hℓ1 : 1 ≤ ℓ := by omega
  let p := 2 ^ k
  let q := 2 ^ ℓ
  have hp1 : 1 ≤ p := Nat.one_le_two_pow
  have hq1 : 1 ≤ q := Nat.one_le_two_pow
  have h16q : n ≤ 16 * q := le_trans (le_of_lt hlt) (hISA_succ_le k hk1)
  have hclog_pow : 2 ^ Nat.clog 2 k ≤ 2 * k := by
    by_cases hk2 : k = 1
    · rw [hk2]; decide
    · have hcpos : 1 ≤ Nat.clog 2 k := by
        have := Nat.clog_pos (by decide : 1 < 2) (by omega : 1 < k); omega
      have hprev : 2 ^ (Nat.clog 2 k - 1) < k := Nat.pow_pred_clog_lt_self (by decide) (by omega)
      have heq : 2 ^ Nat.clog 2 k = 2 * 2 ^ (Nat.clog 2 k - 1) := by
        conv_lhs => rw [show Nat.clog 2 k = (Nat.clog 2 k - 1) + 1 by omega, pow_succ']
      omega
  have hq_le : q ≤ 2 * k * p := by
    dsimp only [q, p, ℓ]
    rw [Nat.pow_add]
    calc 2 ^ k * 2 ^ Nat.clog 2 k ≤ 2 ^ k * (2 * k) := Nat.mul_le_mul_left _ hclog_pow
      _ = 2 * k * 2 ^ k := by ring
  have h2k_le_n : 2 ^ k ≤ n := by
    have h1 : 2 ^ k ≤ hISA k := by
      unfold hISA isaLen
      have hmul : 2 ^ k ≤ 2 ^ k * (k + Nat.clog 2 k) := Nat.le_mul_of_pos_right _ (by omega)
      exact Nat.le_trans hmul (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))
    exact le_trans h1 hle
  have hk_le_log : k ≤ Nat.log 2 n :=
    (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)).mpr h2k_le_n
  have h32p : n ≤ 32 * Nat.log 2 n * p := by
    calc n ≤ 16 * q := h16q
      _ ≤ 16 * (2 * k * p) := Nat.mul_le_mul_left 16 hq_le
      _ = 32 * k * p := by ring
      _ ≤ 32 * Nat.log 2 n * p := Nat.mul_le_mul_right p (Nat.mul_le_mul_left 32 hk_le_log)
  have hreal_q : (n : ℝ) / 16 ≤ (q : ℝ) := by
    have hqR : (n : ℝ) ≤ 16 * (q : ℝ) := by exact_mod_cast h16q
    linarith
  have hreal_p : (n : ℝ) / (32 * Real.logb 2 (n : ℝ)) ≤ (p : ℝ) := by
    have hlog_ge : (Nat.log 2 n : ℝ) ≤ Real.logb 2 (n : ℝ) := by
      have hpow : (2 : ℝ) ^ (Nat.log 2 n) ≤ (n : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (Nat.log 2 n) := by positivity
      calc (Nat.log 2 n : ℝ)
          = Real.logb 2 ((2 : ℝ) ^ (Nat.log 2 n)) := by
              rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
        _ ≤ Real.logb 2 (n : ℝ) := Real.logb_le_logb_of_le (by norm_num) hpos hpow
    have hlog_pos : (0 : ℝ) < Real.logb 2 (n : ℝ) := by
      have : (2 : Nat) ≤ Nat.log 2 n :=
        (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)).mpr (by omega : 2 ^ 2 ≤ n)
      have : (2 : ℝ) ≤ (Nat.log 2 n : ℝ) := by exact_mod_cast this
      linarith
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 32 * Real.logb 2 (n : ℝ))]
    have h1 : (n : ℝ) ≤ 32 * (Nat.log 2 n : ℝ) * (p : ℝ) := by exact_mod_cast h32p
    have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
    nlinarith
  -- Construct the partition of `Fin n` by lifting `isaPartBlock k ℓ` and adding the tail `[hISA k, n)`
  -- into the remainder block `V p`.
  have hle' : isaLen k ℓ ≤ n := hle
  let emb := Fin.castLEEmb hle'
  let tailSet : Finset (Fin n) := Finset.univ.filter fun x : Fin n => hISA k ≤ x.val
  let V : Fin (p + 1) → Finset (Fin n) := fun i =>
    if h : i.val < p then (isaSecBlock k ℓ ⟨i.val, h⟩).map emb
    else (isaRemBlock k ℓ).map emb ∪ tailSet
  have hpart := lemma2_5_isa_partition k ℓ hk1 hℓ1
  refine ⟨p, q, V, hp1, hq1, h16q, h32p, hreal_q, hreal_p, ?_, ?_, ?_, ?_⟩
  · intro i
    dsimp only [V]
    by_cases hi : i.val < p
    · simp only [hi, ↓reduceDIte]
      have hne := hpart.1 i
      unfold isaPartBlock at hne
      have hi' : i.val < 2 ^ k := hi
      simp only [hi', ↓reduceDIte] at hne
      exact hne.map (f := emb)
    · simp only [hi, ↓reduceDIte]
      have hne := hpart.1 ⟨p, Nat.lt_succ_self p⟩
      unfold isaPartBlock at hne
      have hi' : ¬ (p < 2 ^ k) := lt_irrefl _
      simp only [hi', ↓reduceDIte] at hne
      exact (hne.map (f := emb)).mono Finset.subset_union_left
  · intro i₁ i₂ hne
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    dsimp only [V] at hv₁ hv₂
    by_cases h1 : i₁.val < p <;> by_cases h2 : i₂.val < p
    · simp only [h1, ↓reduceDIte] at hv₁
      simp only [h2, ↓reduceDIte] at hv₂
      rcases Finset.mem_map.mp hv₁ with ⟨u₁, hu₁, rfl⟩
      rcases Finset.mem_map.mp hv₂ with ⟨u₂, hu₂, heq⟩
      have hu : u₁ = u₂ := emb.injective heq.symm
      subst hu
      have hdisj : Disjoint (isaPartBlock k ℓ i₁) (isaPartBlock k ℓ i₂) := hpart.2.1 hne
      unfold isaPartBlock at hdisj
      have h1' : i₁.val < 2 ^ k := h1
      have h2' : i₂.val < 2 ^ k := h2
      simp only [h1', h2', ↓reduceDIte] at hdisj
      exact Finset.disjoint_left.mp hdisj hu₁ hu₂
    · simp only [h1, ↓reduceDIte] at hv₁
      simp only [h2, ↓reduceDIte] at hv₂
      rcases Finset.mem_map.mp hv₁ with ⟨u₁, hu₁, rfl⟩
      rcases Finset.mem_union.mp hv₂ with hm | ht
      · rcases Finset.mem_map.mp hm with ⟨u₂, hu₂, heq⟩
        have hu : u₁ = u₂ := emb.injective heq.symm
        subst hu
        have hdisj : Disjoint (isaPartBlock k ℓ i₁) (isaPartBlock k ℓ i₂) := hpart.2.1 hne
        unfold isaPartBlock at hdisj
        have h1' : i₁.val < 2 ^ k := h1
        have h2' : ¬ (i₂.val < 2 ^ k) := h2
        simp only [h1', h2', ↓reduceDIte] at hdisj
        exact Finset.disjoint_left.mp hdisj hu₁ hu₂
      · have hge := (Finset.mem_filter.mp ht).2
        have hlt_u : u₁.val < hISA k := u₁.isLt
        have : (emb u₁).val = u₁.val := rfl
        omega
    · simp only [h1, ↓reduceDIte] at hv₁
      simp only [h2, ↓reduceDIte] at hv₂
      rcases Finset.mem_map.mp hv₂ with ⟨u₂, hu₂, rfl⟩
      rcases Finset.mem_union.mp hv₁ with hm | ht
      · rcases Finset.mem_map.mp hm with ⟨u₁, hu₁, heq⟩
        have hu : u₁ = u₂ := emb.injective heq
        subst hu
        have hdisj : Disjoint (isaPartBlock k ℓ i₁) (isaPartBlock k ℓ i₂) := hpart.2.1 hne
        unfold isaPartBlock at hdisj
        have h1' : ¬ (i₁.val < 2 ^ k) := h1
        have h2' : i₂.val < 2 ^ k := h2
        simp only [h1', h2', ↓reduceDIte] at hdisj
        exact Finset.disjoint_left.mp hdisj hu₁ hu₂
      · have hge := (Finset.mem_filter.mp ht).2
        have hlt_u : u₂.val < hISA k := u₂.isLt
        have : (emb u₂).val = u₂.val := rfl
        omega
    · exact hne (Fin.ext (by omega))
  · ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    by_cases hv : v.val < hISA k
    · let u : Fin (isaLen k ℓ) := ⟨v.val, hv⟩
      have hcov : u ∈ Finset.univ.biUnion (isaPartBlock k ℓ) := by rw [hpart.2.2.1]; exact Finset.mem_univ _
      rcases Finset.mem_biUnion.mp hcov with ⟨i, _, hi⟩
      refine ⟨i, ?_⟩
      dsimp only [V]
      by_cases hip : i.val < p
      · simp only [hip, ↓reduceDIte]
        unfold isaPartBlock at hi
        have hip' : i.val < 2 ^ k := hip
        simp only [hip', ↓reduceDIte] at hi
        exact Finset.mem_map.mpr ⟨u, hi, Fin.ext rfl⟩
      · simp only [hip, ↓reduceDIte]
        unfold isaPartBlock at hi
        have hip' : ¬ (i.val < 2 ^ k) := hip
        simp only [hip', ↓reduceDIte] at hi
        exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨u, hi, Fin.ext rfl⟩)
    · refine ⟨⟨p, Nat.lt_succ_self p⟩, ?_⟩
      simp only [V, lt_irrefl, ↓reduceDIte]
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
  · intro i
    have hV : V (Fin.castSucc i) = (isaSecBlock k ℓ i).map (Fin.castLEEmb hle') := by
      simp [V, i.isLt, emb]
    rw [hV]
    have hfam : isaFamily n = enlargeFn (isaFn k ℓ) hle' := by simp [isaFamily, hn, k, ℓ]
    rw [hfam, lemma2_3_enlargement (isaFn k ℓ) hle' (isaSecBlock k ℓ i)]
    exact (hpart.2.2.2 i).2

/-! ## Section 3: Abstract Nečiporuk Method & Universal Meta-Barrier (Def. 4.1, Lemmas 4.1–4.2) -/

/-- **Abstract Complexity Measure on Boolean Functions (BGMS '16 Def. 2.4):**
Any map assigning a non-negative integer cost to every `n`-ary Boolean function. -/
structure ComplexityMeasure where
  -- Cost `M(f) ∈ ℕ` of an `n`-ary Boolean function `f`.
  cost : ∀ {n : Nat}, BoolFn n → Nat

/-- Predicate asserting that `V : Fin p → Finset (Fin n)` is a partition of `Fin n` into
nonempty pairwise-disjoint blocks. -/
def IsPartition {n p : Nat} (V : Fin p → Finset (Fin n)) : Prop :=
  (∀ i : Fin p, (V i).Nonempty) ∧
  Pairwise (fun i j : Fin p => Disjoint (V i) (V j)) ∧
  Finset.univ.biUnion V = Finset.univ

/-- Sum of block cardinalities in any partition of `Fin n` equals `n`. -/
theorem sum_card_of_isPartition {n p : Nat} {V : Fin p → Finset (Fin n)} (hV : IsPartition V) :
    ∑ i : Fin p, (V i).card = n := by
  have hpw : Set.PairwiseDisjoint (Set.univ : Set (Fin p)) V := fun i _ j _ hij => hV.2.1 hij
  calc ∑ i : Fin p, (V i).card
      = (Finset.univ.biUnion V).card :=
          (Finset.card_biUnion fun i _ j _ hij => hpw (Set.mem_univ i) (Set.mem_univ j) hij).symm
    _ = (Finset.univ : Finset (Fin n)).card := by rw [hV.2.2]
    _ = n := Finset.card_fin n

/-- **Abstract Nečiporuk Bounding Function (`IsNeciporukFn M b`, BGMS '16 Def. 4.1):**
A function `b : ℕ → ℕ` non-decreasing on `ℕ_{>0}` such that for every `n`, every `f : BoolFn n`,
and every partition `V` of `Fin n`, `∑ i, b (r_{V_i}(f)) ≤ M.cost f`. -/
def IsNeciporukFn (M : ComplexityMeasure) (b : Nat → Nat) : Prop :=
  MonotoneOn b {m : Nat | 1 ≤ m} ∧
  ∀ {n p : Nat} (f : BoolFn n) (V : Fin p → Finset (Fin n)),
    IsPartition V → ∑ i : Fin p, b (subfuncCount f (V i)) ≤ M.cost f

/-- The zero function is a Nečiporuk bounding function for every complexity measure `M`. -/
theorem isNeciporukFn_zero (M : ComplexityMeasure) : IsNeciporukFn M (fun _ => 0) :=
  ⟨fun _ _ _ _ _ => le_rfl, fun _ _ _ => by simp⟩

/-- Set of all lower-bound values `∑ i, b(r_{V_i}(f))` achievable by the abstract Nečiporuk method
for `f` under complexity measure `M`. -/
def neciporukAchievableSet (M : ComplexityMeasure) {n : Nat} (f : BoolFn n) : Set Nat :=
  {L : Nat | ∃ (b : Nat → Nat) (p : Nat) (V : Fin p → Finset (Fin n)),
    IsNeciporukFn M b ∧ IsPartition V ∧ L = ∑ i : Fin p, b (subfuncCount f (V i))}

/-- `neciporukAchievableSet M f` is always nonempty (`0` is achieved by `b ≡ 0`). -/
theorem neciporukAchievableSet_nonempty (M : ComplexityMeasure) {n : Nat} (f : BoolFn n) :
    (neciporukAchievableSet M f).Nonempty := by
  cases n with
  | zero =>
    refine ⟨0, fun _ => 0, 0, Fin.elim0, isNeciporukFn_zero M, ?_, by simp⟩
    refine ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_⟩
    ext x; exact Fin.elim0 x
  | succ m =>
    refine ⟨0, fun _ => 0, 1, fun _ => Finset.univ, isNeciporukFn_zero M, ?_, by simp⟩
    refine ⟨fun _ => ⟨⟨0, Nat.succ_pos m⟩, Finset.mem_univ _⟩,
      fun i j hij => absurd (Subsingleton.elim i j) hij, ?_⟩
    ext x; simp

/-- `neciporukAchievableSet M f` is bounded above by `M.cost f`. -/
theorem neciporukAchievableSet_bddAbove (M : ComplexityMeasure) {n : Nat} (f : BoolFn n) :
    BddAbove (neciporukAchievableSet M f) := by
  refine ⟨M.cost f, ?_⟩
  rintro L ⟨b, p, V, hb, hV, rfl⟩
  exact hb.2 f V hV

/-- **Best Nečiporuk Lower Bound `N^M(f)` (BGMS '16 Eq. 4.2):**
Maximum over all `b ∈ N^M` and all partitions `V` of `Fin n` of `∑ i, b (r_{V_i}(f))`. -/
noncomputable def neciporukLB (M : ComplexityMeasure) {n : Nat} (f : BoolFn n) : Nat :=
  sSup (neciporukAchievableSet M f)

/-- Every Nečiporuk sum `∑ i, b(r_{V_i}(f))` is at most `neciporukLB M f`. -/
theorem sum_le_neciporukLB {M : ComplexityMeasure} {n p : Nat} {f : BoolFn n}
    {b : Nat → Nat} {V : Fin p → Finset (Fin n)} (hb : IsNeciporukFn M b) (hV : IsPartition V) :
    ∑ i : Fin p, b (subfuncCount f (V i)) ≤ neciporukLB M f :=
  le_csSup (neciporukAchievableSet_bddAbove M f) ⟨b, p, V, hb, hV, rfl⟩

/-- `neciporukLB M f ≤ M.cost f` for every Boolean function `f`. -/
theorem neciporukLB_le_cost (M : ComplexityMeasure) {n : Nat} (f : BoolFn n) :
    neciporukLB M f ≤ M.cost f := by
  refine csSup_le (neciporukAchievableSet_nonempty M f) ?_
  rintro L ⟨b, p, V, hb, hV, rfl⟩
  exact hb.2 f V hV

/-- Upper bound criterion for `neciporukLB M f` over `ℝ`. -/
theorem neciporukLB_le_real {M : ComplexityMeasure} {n : Nat} {f : BoolFn n} {B : ℝ}
    (hB : ∀ (b : Nat → Nat) (p : Nat) (V : Fin p → Finset (Fin n)),
      IsNeciporukFn M b → IsPartition V →
      ((∑ i : Fin p, b (subfuncCount f (V i)) : Nat) : ℝ) ≤ B) :
    (neciporukLB M f : ℝ) ≤ B := by
  have hmem : neciporukLB M f ∈ neciporukAchievableSet M f :=
    Nat.sSup_mem (neciporukAchievableSet_nonempty M f) (neciporukAchievableSet_bddAbove M f)
  rcases hmem with ⟨b, p, V, hb, hV, heq⟩
  rw [heq]
  exact hB b p V hb hV

/-- **Lemma 4.1 (`lemma4_1_neciporuk_fn_ub`, BGMS '16 Universal Nečiporuk Function Ceiling):**
Let `M` be any complexity measure and `g : ℝ → ℝ` be non-decreasing on `[1, ∞)` with
`M(ISA_{k,k}) ≤ g(k)` and `g(k + 1) ≤ α * g(k)` for all `k ≥ 1`. Then every `b ∈ N^M` satisfies
`b(m) ≤ α * g(log₂ log₂ m) / log₂ m` for all `m ≥ 4`. -/
theorem lemma4_1_neciporuk_fn_ub (M : ComplexityMeasure) (g : ℝ → ℝ) (α : ℝ)
    (hα : 0 < α)
    (hg_mono : MonotoneOn g (Set.Ici (1 : ℝ)))
    (hg_isa : ∀ k : Nat, 1 ≤ k → (M.cost (isaFn k k) : ℝ) ≤ g (k : ℝ))
    (hg_dbl : ∀ k : Nat, 1 ≤ k → g ((k + 1 : Nat) : ℝ) ≤ α * g (k : ℝ))
    {b : Nat → Nat} (hb : IsNeciporukFn M b) {m : Nat} (hm : 4 ≤ m) :
    (b m : ℝ) ≤ α * g (Real.logb 2 (Real.logb 2 (m : ℝ))) / Real.logb 2 (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hlogm_ge2 : (2 : ℝ) ≤ Real.logb 2 (m : ℝ) := by
    have h4 : (2 : ℝ) ^ (2 : Nat) ≤ (m : ℝ) := by exact_mod_cast hm
    calc (2 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (2 : Nat)) := by
            rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]; norm_num
      _ ≤ Real.logb 2 (m : ℝ) := Real.logb_le_logb_of_le (by norm_num) (by positivity) h4
  have hlogm_pos : (0 : ℝ) < Real.logb 2 (m : ℝ) := by linarith
  have hnlog_ge2 : 2 ≤ Nat.log 2 m :=
    (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)).mpr hm
  let k : Nat := Nat.log 2 (Nat.log 2 m)
  have hk1 : 1 ≤ k := (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)).mpr hnlog_ge2
  have h2k_le_nlog : 2 ^ k ≤ Nat.log 2 m := Nat.pow_log_le_self 2 (by omega)
  have hnlog_lt : Nat.log 2 m < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) _
  have hm_lt_pow : m < 2 ^ (2 ^ (k + 1)) := by
    have h1 : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by decide) m
    have h2 : Nat.log 2 m + 1 ≤ 2 ^ (k + 1) := hnlog_lt
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) h2)
  have hlogm_le_2k1 : Real.logb 2 (m : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
    have hm_le : (m : ℝ) ≤ (2 : ℝ) ^ (2 ^ (k + 1)) := by exact_mod_cast le_of_lt hm_lt_pow
    calc Real.logb 2 (m : ℝ)
        ≤ Real.logb 2 ((2 : ℝ) ^ (2 ^ (k + 1))) :=
            Real.logb_le_logb_of_le (by norm_num) hm_pos hm_le
      _ = ((2 ^ (k + 1) : Nat) : ℝ) := by
            rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
      _ = (2 : ℝ) ^ (k + 1) := by push_cast; rfl
  have hk_le_loglog : (k : ℝ) ≤ Real.logb 2 (Real.logb 2 (m : ℝ)) := by
    have h2k_le_logm : (2 : ℝ) ^ k ≤ Real.logb 2 (m : ℝ) := by
      have hpow : (2 : ℝ) ^ (2 ^ k) ≤ (m : ℝ) := by
        have h1 : 2 ^ (2 ^ k) ≤ 2 ^ (Nat.log 2 m) := Nat.pow_le_pow_right (by decide) h2k_le_nlog
        have h2 : 2 ^ (Nat.log 2 m) ≤ m := Nat.pow_log_le_self 2 (by omega)
        exact_mod_cast le_trans h1 h2
      calc (2 : ℝ) ^ k
          = ((2 ^ k : Nat) : ℝ) := by push_cast; rfl
        _ = Real.logb 2 ((2 : ℝ) ^ (2 ^ k)) := by
            rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
        _ ≤ Real.logb 2 (m : ℝ) := Real.logb_le_logb_of_le (by norm_num) (by positivity) hpow
    calc (k : ℝ) = Real.logb 2 ((2 : ℝ) ^ k) := by
            rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
      _ ≤ Real.logb 2 (Real.logb 2 (m : ℝ)) :=
            Real.logb_le_logb_of_le (by norm_num) (by positivity) h2k_le_logm
  -- Apply `IsNeciporukFn M b` to the Lemma 2.5 partition of `ISA_{k+1, k+1}`.
  have hpart := lemma2_5_isa_partition (k + 1) (k + 1) (by omega) (by omega)
  have hP : IsPartition (isaPartBlock (k + 1) (k + 1)) := ⟨hpart.1, hpart.2.1, hpart.2.2.1⟩
  have hsum_le : ∑ i : Fin (2 ^ (k + 1) + 1),
      b (subfuncCount (isaFn (k + 1) (k + 1)) (isaPartBlock (k + 1) (k + 1) i)) ≤
      M.cost (isaFn (k + 1) (k + 1)) := hb.2 _ _ hP
  have hsum_split : 2 ^ (k + 1) * b (2 ^ (2 ^ (k + 1))) ≤
      ∑ i : Fin (2 ^ (k + 1) + 1),
        b (subfuncCount (isaFn (k + 1) (k + 1)) (isaPartBlock (k + 1) (k + 1) i)) := by
    rw [Fin.sum_univ_castSucc]
    have hsec : ∑ i : Fin (2 ^ (k + 1)),
        b (subfuncCount (isaFn (k + 1) (k + 1)) (isaPartBlock (k + 1) (k + 1) (Fin.castSucc i))) =
        2 ^ (k + 1) * b (2 ^ (2 ^ (k + 1))) := by
      have heq : ∀ i : Fin (2 ^ (k + 1)),
          b (subfuncCount (isaFn (k + 1) (k + 1)) (isaPartBlock (k + 1) (k + 1) (Fin.castSucc i))) =
          b (2 ^ (2 ^ (k + 1))) := by
        intro i
        have hblk : isaPartBlock (k + 1) (k + 1) (Fin.castSucc i) = isaSecBlock (k + 1) (k + 1) i := by
          simp [isaPartBlock, i.isLt]
        rw [hblk, (hpart.2.2.2 i).2]
      simp [heq]
    omega
  have hbm_le : b m ≤ b (2 ^ (2 ^ (k + 1))) :=
    hb.1 (by omega : 1 ≤ m) (Nat.one_le_two_pow) (le_of_lt hm_lt_pow)
  have hprod_nat : 2 ^ (k + 1) * b m ≤ M.cost (isaFn (k + 1) (k + 1)) :=
    le_trans (Nat.mul_le_mul_left _ hbm_le) (le_trans hsum_split hsum_le)
  have hprod_real : (2 : ℝ) ^ (k + 1) * (b m : ℝ) ≤ g ((k + 1 : Nat) : ℝ) := by
    have h1 : ((2 ^ (k + 1) * b m : Nat) : ℝ) ≤ (M.cost (isaFn (k + 1) (k + 1)) : ℝ) := by
      exact_mod_cast hprod_nat
    push_cast at h1
    exact le_trans h1 (hg_isa (k + 1) (by omega))
  have hg_step : g ((k + 1 : Nat) : ℝ) ≤ α * g (Real.logb 2 (Real.logb 2 (m : ℝ))) := by
    have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have hgm : g (k : ℝ) ≤ g (Real.logb 2 (Real.logb 2 (m : ℝ))) :=
      hg_mono hkR (le_trans hkR hk_le_loglog) hk_le_loglog
    exact le_trans (hg_dbl k hk1) (mul_le_mul_of_nonneg_left hgm (le_of_lt hα))
  rw [le_div_iff₀ hlogm_pos]
  calc (b m : ℝ) * Real.logb 2 (m : ℝ)
      ≤ (b m : ℝ) * (2 : ℝ) ^ (k + 1) :=
          mul_le_mul_of_nonneg_left hlogm_le_2k1 (Nat.cast_nonneg _)
    _ = (2 : ℝ) ^ (k + 1) * (b m : ℝ) := by ring
    _ ≤ g ((k + 1 : Nat) : ℝ) := hprod_real
    _ ≤ α * g (Real.logb 2 (Real.logb 2 (m : ℝ))) := hg_step

private theorem two_pow_le_sub_of_ge8 {n : Nat} (hn : 8 ≤ n) {v : Nat}
    (hv : (v : ℝ) ≤ Real.logb 2 (n : ℝ) - 1) :
    (2 : ℝ) ^ (2 ^ v) ≤ (2 : ℝ) ^ (n - v) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h2v_le : (2 : ℝ) ^ v ≤ (n : ℝ) / 2 := by
    have h1 : (2 : ℝ) ^ (v : ℝ) ≤ (2 : ℝ) ^ (Real.logb 2 (n : ℝ) - 1) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hv
    rw [Real.rpow_natCast] at h1
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_logb (by norm_num) (by norm_num) hn_pos,
      Real.rpow_one] at h1
    exact h1
  have hlog_le_half : Real.logb 2 (n : ℝ) - 1 ≤ (n : ℝ) / 2 := by
    have hn_le_2 : (n : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / 2 + 1) := by
      -- Since `n ≥ 8`, `2 * n ≤ 2 ^ (n / 2 + 2)` in `ℕ`, wait: `n ≤ 2 ^ (n / 2)` for `n ≥ 4`!
      have hnat : n ≤ 2 ^ (n / 2) := by
        have hgen : ∀ k : Nat, 2 ≤ k → 2 * k + 1 ≤ 2 ^ k + 2 ^ k := by
          intro k hk
          induction k with
          | zero => omega
          | succ m ih =>
            by_cases hm2 : 2 ≤ m
            · have := ih hm2; rw [pow_succ']; omega
            · have hm1 : m = 1 := by omega
              subst hm1; decide
        have hge2 : 2 ≤ n / 2 := by omega
        have hstep := hgen (n / 2) hge2
        have hhalf : n ≤ 2 * (n / 2) + 1 := by omega
        have : n ≤ 2 ^ (n / 2 + 1) := by rw [pow_succ']; omega
        -- Actually check `n = 8`: `2^(8/2) = 16 ≥ 8`, `n = 9`: `2^4 = 16 ≥ 9`!
        have hgen2 : ∀ k : Nat, 4 ≤ k → 2 * k + 1 ≤ 2 ^ k := by
          intro k hk
          induction k with
          | zero => omega
          | succ m ih =>
            by_cases hm4 : 4 ≤ m
            · have := ih hm4; rw [pow_succ']; omega
            · have hm3 : m = 3 := by omega
              subst hm3; decide
        exact le_trans hhalf (hgen2 (n / 2) (by omega))
      have hreal : (n : ℝ) ≤ (2 : ℝ) ^ (n / 2 : Nat) := by exact_mod_cast hnat
      have hexp : ((n / 2 : Nat) : ℝ) ≤ (n : ℝ) / 2 + 1 := by
        have : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
        have : (2 : ℝ) * ((n / 2 : Nat) : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
        linarith
      calc (n : ℝ) ≤ (2 : ℝ) ^ ((n / 2 : Nat) : ℝ) := by rw [Real.rpow_natCast]; exact hreal
        _ ≤ (2 : ℝ) ^ ((n : ℝ) / 2 + 1) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hn_pos hn_le_2
    rw [Real.logb_rpow (by norm_num) (by norm_num)] at hlog
    linarith
  have hv_le_n : v ≤ n := by
    have : (v : ℝ) ≤ (n : ℝ) := by linarith
    exact_mod_cast this
  have h2v_nat : 2 ^ v ≤ n - v := by
    have : ((2 ^ v : Nat) : ℝ) ≤ ((n - v : Nat) : ℝ) := by
      rw [Nat.cast_sub hv_le_n]
      push_cast
      linarith
    exact_mod_cast this
  exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) h2v_nat

/-- **Lemma 4.2 (`lemma4_2_neciporuk_lb_meta_barrier`, BGMS '16 Universal Meta-Barrier):**
For any complexity measure `M`, threshold `x₀ ≥ 2 ^ 8`, constant `α > 0`, and non-negative
majorant `h : ℝ → ℝ` on `[4, ∞)` satisfying:
- (i) `h` is non-decreasing on `[x₀, ∞)`;
- (ii) `log₂ x ≤ h(2^x)` for all `x ≥ log₂ x₀`;
- (iii) `h(2^(2^v)) + h(2^(2^v')) ≤ h(2^(2^(v + v')))` whenever `2^(2^v), 2^(2^v') ≥ x₀`;
- (iv) `b(m) ≤ α * h(m)` for all `b ∈ N^M` and `m ≥ 4`,
every `n`-ary Boolean function `f` with `n ≥ log₂ x₀` satisfies
`N^M(f) ≤ α * (4 + h(⌊x₀⌋₊)) * (n / log₂ n) * h(2^n)`. -/
theorem lemma4_2_neciporuk_lb_meta_barrier (M : ComplexityMeasure) (h : ℝ → ℝ) (x₀ α : ℝ)
    (hx₀ : (2 : ℝ) ^ (8 : Nat) ≤ x₀) (hα : 0 < α)
    (hh_nonneg : ∀ x : ℝ, 4 ≤ x → 0 ≤ h x)
    (hh_mono : MonotoneOn h (Set.Ici x₀))
    (hh_log : ∀ x : ℝ, Real.logb 2 x₀ ≤ x → Real.logb 2 x ≤ h ((2 : ℝ) ^ x))
    (hh_super : ∀ v v' : Nat, 1 ≤ v → 1 ≤ v' →
      x₀ ≤ (2 : ℝ) ^ (2 ^ v) → x₀ ≤ (2 : ℝ) ^ (2 ^ v') →
      h ((2 : ℝ) ^ (2 ^ v)) + h ((2 : ℝ) ^ (2 ^ v')) ≤ h ((2 : ℝ) ^ (2 ^ (v + v'))))
    (hb_ub : ∀ b : Nat → Nat, IsNeciporukFn M b → ∀ m : Nat, 4 ≤ m → (b m : ℝ) ≤ α * h (m : ℝ))
    {n : Nat} (hn_log : Real.logb 2 x₀ ≤ (n : ℝ)) (f : BoolFn n) :
    (neciporukLB M f : ℝ) ≤
      α * (4 + h ((Nat.floor x₀ : Nat) : ℝ)) * ((n : ℝ) / Real.logb 2 (n : ℝ)) * h ((2 : ℝ) ^ n) := by
  have hx₀_pos : (0 : ℝ) < x₀ := by linarith [show (0 : ℝ) < (2 : ℝ) ^ (8 : Nat) by positivity]
  have hlogx0_ge8 : (8 : ℝ) ≤ Real.logb 2 x₀ := by
    calc (8 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (8 : Nat)) := by
            rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]; norm_num
      _ ≤ Real.logb 2 x₀ := Real.logb_le_logb_of_le (by norm_num) (by positivity) hx₀
  have hn8 : 8 ≤ n := by
    have : (8 : ℝ) ≤ (n : ℝ) := le_trans hlogx0_ge8 hn_log
    exact_mod_cast this
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogn_ge3 : (3 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    have h8 : (2 : ℝ) ^ (3 : Nat) ≤ (n : ℝ) := by exact_mod_cast hn8
    calc (3 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (3 : Nat)) := by
            rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]; norm_num
      _ ≤ Real.logb 2 (n : ℝ) := Real.logb_le_logb_of_le (by norm_num) (by positivity) h8
  have hlogn_pos : (0 : ℝ) < Real.logb 2 (n : ℝ) := by linarith
  have hfloor_ge4 : 4 ≤ Nat.floor x₀ := by
    have : (256 : Nat) ≤ Nat.floor x₀ := Nat.le_floor (by norm_num at hx₀ ⊢; exact hx₀)
    omega
  have hh_floor_nonneg : 0 ≤ h ((Nat.floor x₀ : Nat) : ℝ) :=
    hh_nonneg _ (by exact_mod_cast hfloor_ge4)
  have h2n_ge_x0 : x₀ ≤ (2 : ℝ) ^ n := by
    calc x₀ = (2 : ℝ) ^ (Real.logb 2 x₀) := (Real.rpow_logb (by norm_num) (by norm_num) hx₀_pos).symm
      _ ≤ (2 : ℝ) ^ (n : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hn_log
      _ = (2 : ℝ) ^ n := Real.rpow_natCast 2 n
  have hh_2n_ge_logn : Real.logb 2 (n : ℝ) ≤ h ((2 : ℝ) ^ n) := by
    have := hh_log (n : ℝ) hn_log
    rwa [Real.rpow_natCast] at this
  have hh_2n_nonneg : 0 ≤ h ((2 : ℝ) ^ n) := le_trans (le_of_lt hlogn_pos) hh_2n_ge_logn
  -- Define BGMS '16's block-size upper bound `h'_n(v)` on `v : Nat`.
  let h' : Nat → ℝ := fun v =>
    if x₀ ≤ min ((2 : ℝ) ^ (2 ^ v)) ((2 : ℝ) ^ (n - v)) then
      α * min (h ((2 : ℝ) ^ (2 ^ v))) (h ((2 : ℝ) ^ (n - v)))
    else α * h ((Nat.floor x₀ : Nat) : ℝ)
  -- Claim 4.3: if `v ≤ log₂ n - 1` and `2^(2^v) ≥ x₀`, then `h'(v) = α * h(2^(2^v))`.
  have hclaim : ∀ v : Nat, (v : ℝ) ≤ Real.logb 2 (n : ℝ) - 1 → x₀ ≤ (2 : ℝ) ^ (2 ^ v) →
      h' v = α * h ((2 : ℝ) ^ (2 ^ v)) := by
    intro v hv hge
    have hle := two_pow_le_sub_of_ge8 hn8 hv
    have hmin : min ((2 : ℝ) ^ (2 ^ v)) ((2 : ℝ) ^ (n - v)) = (2 : ℝ) ^ (2 ^ v) := min_eq_left hle
    have hmono : h ((2 : ℝ) ^ (2 ^ v)) ≤ h ((2 : ℝ) ^ (n - v)) :=
      hh_mono hge (le_trans hge hle) hle
    simp only [h', hmin, hge, ↓reduceIte, min_eq_left hmono]
  -- Prove by strong induction on `L.length` that any positive composition `L` of `n` satisfies
  -- `L.map h' |>.sum ≤ α * (4 + h ⌊x₀⌋) * (n / log₂ n) * h(2^n)`.
  have hlist_ub : ∀ (k : Nat) (L : List Nat), L.length = k →
      (∀ v ∈ L, 1 ≤ v) → L.sum = n →
      (L.map h').sum ≤
        α * (4 + h ((Nat.floor x₀ : Nat) : ℝ)) * ((n : ℝ) / Real.logb 2 (n : ℝ)) * h ((2 : ℝ) ^ n) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro L hlen hpos hsum
      let isSmallGood : Nat → Prop := fun v =>
        x₀ ≤ min ((2 : ℝ) ^ (2 ^ v)) ((2 : ℝ) ^ (n - v)) ∧ (v : ℝ) ≤ (Real.logb 2 (n : ℝ) - 1) / 2
      classical
      by_cases htwo : ∃ (i j : Fin L.length), i < j ∧ isSmallGood (L.get i) ∧ isSmallGood (L.get j)
      · rcases htwo with ⟨i, j, hij, hi, hj⟩
        let a := L.get i
        let bval := L.get j
        have ha1 : 1 ≤ a := hpos a (List.get_mem L i)
        have hb1 : 1 ≤ bval := hpos bval (List.get_mem L j)
        have ha_ge : x₀ ≤ (2 : ℝ) ^ (2 ^ a) := le_trans hi.1 (min_le_left _ _)
        have hb_ge : x₀ ≤ (2 : ℝ) ^ (2 ^ bval) := le_trans hj.1 (min_le_left _ _)
        have hab_le : ((a + bval : Nat) : ℝ) ≤ Real.logb 2 (n : ℝ) - 1 := by
          push_cast; linarith [hi.2, hj.2]
        have ha_le : (a : ℝ) ≤ Real.logb 2 (n : ℝ) - 1 := by
          have h1 : (a : ℝ) + (bval : ℝ) ≤ Real.logb 2 (n : ℝ) - 1 := by
            simpa [Nat.cast_add] using hab_le
          have h2 : (0 : ℝ) ≤ (bval : ℝ) := Nat.cast_nonneg bval
          linarith
        have hb_le : (bval : ℝ) ≤ Real.logb 2 (n : ℝ) - 1 := by
          have h1 : (a : ℝ) + (bval : ℝ) ≤ Real.logb 2 (n : ℝ) - 1 := by
            simpa [Nat.cast_add] using hab_le
          have h2 : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
          linarith
        have hab_ge : x₀ ≤ (2 : ℝ) ^ (2 ^ (a + bval)) :=
          le_trans ha_ge (by
            exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2)
              (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.le_add_right a bval)))
        have hmerge_le : h' a + h' bval ≤ h' (a + bval) := by
          rw [hclaim a ha_le ha_ge, hclaim bval hb_le hb_ge, hclaim (a + bval) hab_le hab_ge,
            ← mul_add]
          exact mul_le_mul_of_nonneg_left (hh_super a bval ha1 hb1 ha_ge hb_ge) (le_of_lt hα)
        -- Build merged list `L'` of length `L.length - 1` by combining indices `i` and `j`.
        let others : List (Fin L.length) := (List.finRange L.length).filter (fun idx => idx ≠ i ∧ idx ≠ j)
        let L' : List Nat := (a + bval) :: others.map (fun idx => L.get idx)
        have hfin_sum : ∀ {β : Type} [AddCommMonoid β] (g : Fin L.length → β),
            ((List.finRange L.length).map g).sum =
              g i + g j + (others.map g).sum := by
          intro β _ g
          have h1 : ((List.finRange L.length).map g).sum = ∑ idx : Fin L.length, g idx :=
            list_sum_map_finRange L.length g
          rw [h1]
          have h2 : (others.map g).sum =
              ∑ idx ∈ (Finset.univ.erase j).erase i, g idx := by
            have hnodup : others.Nodup := (List.nodup_finRange L.length).filter _
            rw [← List.sum_toFinset _ hnodup]
            congr 1; ext idx
            simp only [List.mem_toFinset, others, List.mem_filter, List.mem_finRange, true_and,
              decide_eq_true_eq, Finset.mem_erase, Finset.mem_univ, and_true]
          rw [h2]
          have hi_mem : i ∈ Finset.univ.erase j :=
            Finset.mem_erase.mpr ⟨ne_of_lt hij, Finset.mem_univ i⟩
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
            ← Finset.add_sum_erase _ _ hi_mem]
          abel
        have hL_eq : L = (List.finRange L.length).map (fun idx => L.get idx) := by
          refine List.ext_getElem (by simp) fun t ht1 ht2 => ?_
          simp
        have hL'_sum : L'.sum = n := by
          have hs := hfin_sum (fun idx => L.get idx)
          rw [← hL_eq, hsum] at hs
          dsimp only [L', a, bval]
          simp only [List.sum_cons]
          omega
        have hL'_len : L'.length < k := by
          have hcard : others.length + 2 = L.length := by
            have hnodup : others.Nodup := (List.nodup_finRange L.length).filter _
            have hset : others.toFinset = (Finset.univ.erase j).erase i := by
              ext idx
              simp only [List.mem_toFinset, others, List.mem_filter, List.mem_finRange, true_and,
                decide_eq_true_eq, Finset.mem_erase, Finset.mem_univ, and_true]
            have hlen_o : others.length = others.toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
            rw [hlen_o, hset]
            have hi_mem : i ∈ Finset.univ.erase j :=
              Finset.mem_erase.mpr ⟨ne_of_lt hij, Finset.mem_univ i⟩
            rw [Finset.card_erase_of_mem hi_mem, Finset.card_erase_of_mem (Finset.mem_univ j),
              Finset.card_univ, Fintype.card_fin]
            have h2le : 2 ≤ L.length := by have := j.isLt; have := hij; omega
            omega
          dsimp only [L']
          simp only [List.length_cons, List.length_map]
          omega
        have hL'_pos : ∀ v ∈ L', 1 ≤ v := by
          intro v hv
          rcases List.mem_cons.mp hv with rfl | hv'
          · omega
          · rcases List.mem_map.mp hv' with ⟨idx, _, rfl⟩
            exact hpos _ (List.get_mem L idx)
        have hL_map_le : (L.map h').sum ≤ (L'.map h').sum := by
          have h1 : (L.map h').sum = ((List.finRange L.length).map (fun idx => h' (L.get idx))).sum := by
            conv_lhs => rw [hL_eq, List.map_map]
            rfl
          rw [h1, hfin_sum (fun idx => h' (L.get idx))]
          dsimp only [L']
          simp only [List.map_cons, List.sum_cons, List.map_map]
          change h' a + h' bval + (others.map (fun idx => h' (L.get idx))).sum ≤
            h' (a + bval) + (others.map (h' ∘ fun idx => L.get idx)).sum
          have heq_tail : others.map (h' ∘ fun idx => L.get idx) =
              others.map (fun idx => h' (L.get idx)) := rfl
          rw [heq_tail]
          linarith
        exact le_trans hL_map_le (ih L'.length hL'_len L' rfl hL'_pos hL'_sum)
      · -- At most ONE index in `L` satisfies `isSmallGood`.
        have hmap_sum : (L.map h').sum = ∑ idx : Fin L.length, h' (L.get idx) := by
          have hL_eq : L = (List.finRange L.length).map (fun idx => L.get idx) := by
            refine List.ext_getElem (by simp) fun t ht1 ht2 => ?_; simp
          conv_lhs => rw [hL_eq, List.map_map]
          exact list_sum_map_finRange L.length (fun idx => h' (L.get idx))
        have hsum_fin : ∑ idx : Fin L.length, L.get idx = n := by
          have hL_eq : L = (List.finRange L.length).map (fun idx => L.get idx) := by
            refine List.ext_getElem (by simp) fun t ht1 ht2 => ?_; simp
          rw [← hsum]
          conv_rhs => rw [hL_eq]
          exact (list_sum_map_finRange L.length (fun idx => L.get idx)).symm
        let S_small : Finset (Fin L.length) := Finset.univ.filter (fun idx => isSmallGood (L.get idx))
        let S_big : Finset (Fin L.length) :=
          Finset.univ.filter (fun idx =>
            x₀ ≤ min ((2 : ℝ) ^ (2 ^ L.get idx)) ((2 : ℝ) ^ (n - L.get idx)) ∧
            ¬ ((L.get idx : ℝ) ≤ (Real.logb 2 (n : ℝ) - 1) / 2))
        let S_tiny : Finset (Fin L.length) :=
          Finset.univ.filter (fun idx =>
            ¬ (x₀ ≤ min ((2 : ℝ) ^ (2 ^ L.get idx)) ((2 : ℝ) ^ (n - L.get idx))))
        have hS_small_card : S_small.card ≤ 1 := by
          by_contra hgt
          have h1lt : 1 < S_small.card := by omega
          rcases Finset.one_lt_card.mp h1lt with ⟨i, hi, j, hj, hne⟩
          have hi' := (Finset.mem_filter.mp hi).2
          have hj' := (Finset.mem_filter.mp hj).2
          rcases lt_or_gt_of_ne hne with hlt | hgt'
          · exact htwo ⟨i, j, hlt, hi', hj'⟩
          · exact htwo ⟨j, i, hgt', hj', hi'⟩
        have hpart_fin : ∑ idx : Fin L.length, h' (L.get idx) =
            (∑ idx ∈ S_small, h' (L.get idx)) +
            (∑ idx ∈ S_big, h' (L.get idx)) +
            (∑ idx ∈ S_tiny, h' (L.get idx)) := by
          have hd12 : Disjoint S_small S_big := by
            rw [Finset.disjoint_filter]; intro idx _ h1 h2; exact h2.2 h1.2
          have hd12_3 : Disjoint (S_small ∪ S_big) S_tiny := by
            rw [Finset.disjoint_left]
            intro idx h12 h3
            have h3' := (Finset.mem_filter.mp h3).2
            rcases Finset.mem_union.mp h12 with h1 | h2
            · exact h3' (Finset.mem_filter.mp h1).2.1
            · exact h3' (Finset.mem_filter.mp h2).2.1
          have huniv : S_small ∪ S_big ∪ S_tiny = Finset.univ := by
            ext idx
            simp only [Finset.mem_union, S_small, S_big, S_tiny, Finset.mem_filter,
              Finset.mem_univ, true_and, iff_true, isSmallGood]
            by_cases h1 : x₀ ≤ min ((2 : ℝ) ^ (2 ^ L.get idx)) ((2 : ℝ) ^ (n - L.get idx))
            · by_cases h2 : (L.get idx : ℝ) ≤ (Real.logb 2 (n : ℝ) - 1) / 2
              · left; left; exact ⟨h1, h2⟩
              · left; right; exact ⟨h1, h2⟩
            · right; exact h1
          rw [← huniv, Finset.sum_union hd12_3, Finset.sum_union hd12]
        -- Bound each of the three sums:
        have hterm_ge_x0 : ∀ idx : Fin L.length,
            x₀ ≤ min ((2 : ℝ) ^ (2 ^ L.get idx)) ((2 : ℝ) ^ (n - L.get idx)) →
            h' (L.get idx) ≤ α * h ((2 : ℝ) ^ n) := by
          intro idx hmin
          simp only [h', hmin, ↓reduceIte]
          apply mul_le_mul_of_nonneg_left _ (le_of_lt hα)
          have hsub_ge : x₀ ≤ (2 : ℝ) ^ (n - L.get idx) := le_trans hmin (min_le_right _ _)
          have hsub_le : (2 : ℝ) ^ (n - L.get idx) ≤ (2 : ℝ) ^ n := by
            exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.sub_le n _)
          exact le_trans (min_le_right _ _) (hh_mono hsub_ge h2n_ge_x0 hsub_le)
        have hsum_small : ∑ idx ∈ S_small, h' (L.get idx) ≤ α * h ((2 : ℝ) ^ n) := by
          calc ∑ idx ∈ S_small, h' (L.get idx)
              ≤ ∑ _idx ∈ S_small, (α * h ((2 : ℝ) ^ n)) :=
                  Finset.sum_le_sum fun idx hi => hterm_ge_x0 idx (Finset.mem_filter.mp hi).2.1
            _ = (S_small.card : ℝ) * (α * h ((2 : ℝ) ^ n)) := by simp
            _ ≤ 1 * (α * h ((2 : ℝ) ^ n)) := by
                  apply mul_le_mul_of_nonneg_right (by exact_mod_cast hS_small_card)
                  exact mul_nonneg (le_of_lt hα) hh_2n_nonneg
            _ = α * h ((2 : ℝ) ^ n) := one_mul _
        have hS_big_card : (S_big.card : ℝ) ≤ 3 * (n : ℝ) / Real.logb 2 (n : ℝ) := by
          have hsum_big : (S_big.card : ℝ) * ((Real.logb 2 (n : ℝ) - 1) / 2) ≤ (n : ℝ) := by
            have h1 : (S_big.card : ℝ) * ((Real.logb 2 (n : ℝ) - 1) / 2) ≤
                ∑ idx ∈ S_big, (L.get idx : ℝ) := by
              calc (S_big.card : ℝ) * ((Real.logb 2 (n : ℝ) - 1) / 2)
                  = ∑ _idx ∈ S_big, ((Real.logb 2 (n : ℝ) - 1) / 2) := by simp
                _ ≤ ∑ idx ∈ S_big, (L.get idx : ℝ) := Finset.sum_le_sum fun idx hi => by
                      have := (Finset.mem_filter.mp hi).2.2
                      linarith
            have h2 : (∑ idx ∈ S_big, (L.get idx : ℝ)) ≤ (n : ℝ) := by
              rw [← Nat.cast_sum]
              have : ∑ idx ∈ S_big, L.get idx ≤ ∑ idx : Fin L.length, L.get idx :=
                Finset.sum_le_sum_of_subset (Finset.subset_univ _)
              rw [hsum_fin] at this
              exact_mod_cast this
            exact le_trans h1 h2
          rw [le_div_iff₀ hlogn_pos]
          -- Since `log₂ n ≥ 3`, `2 * log₂ n ≤ 3 * (log₂ n - 1)`.
          nlinarith
        have hsum_big : ∑ idx ∈ S_big, h' (L.get idx) ≤
            (3 * (n : ℝ) / Real.logb 2 (n : ℝ)) * (α * h ((2 : ℝ) ^ n)) := by
          calc ∑ idx ∈ S_big, h' (L.get idx)
              ≤ ∑ _idx ∈ S_big, (α * h ((2 : ℝ) ^ n)) :=
                  Finset.sum_le_sum fun idx hi => hterm_ge_x0 idx (Finset.mem_filter.mp hi).2.1
            _ = (S_big.card : ℝ) * (α * h ((2 : ℝ) ^ n)) := by simp
            _ ≤ (3 * (n : ℝ) / Real.logb 2 (n : ℝ)) * (α * h ((2 : ℝ) ^ n)) :=
                  mul_le_mul_of_nonneg_right hS_big_card (mul_nonneg (le_of_lt hα) hh_2n_nonneg)
        have hS_tiny_card : S_tiny.card ≤ n := by
          calc S_tiny.card = ∑ _idx ∈ S_tiny, 1 := by simp
            _ ≤ ∑ idx ∈ S_tiny, L.get idx :=
                Finset.sum_le_sum fun idx _ => hpos _ (List.get_mem L idx)
            _ ≤ ∑ idx : Fin L.length, L.get idx := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
            _ = n := hsum_fin
        have hsum_tiny : ∑ idx ∈ S_tiny, h' (L.get idx) ≤
            (n : ℝ) * (α * h ((Nat.floor x₀ : Nat) : ℝ)) := by
          have heq : ∑ idx ∈ S_tiny, h' (L.get idx) =
              (S_tiny.card : ℝ) * (α * h ((Nat.floor x₀ : Nat) : ℝ)) := by
            have : ∀ idx ∈ S_tiny, h' (L.get idx) = α * h ((Nat.floor x₀ : Nat) : ℝ) := by
              intro idx hi
              have hnot := (Finset.mem_filter.mp hi).2
              dsimp only [h']
              simp only [hnot, ↓reduceIte]
            rw [Finset.sum_congr rfl this]
            simp
          rw [heq]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hS_tiny_card)
            (mul_nonneg (le_of_lt hα) hh_floor_nonneg)
        have hlogn_le_n : Real.logb 2 (n : ℝ) ≤ (n : ℝ) := by
          have h1 : (n : ℝ) ≤ (2 : ℝ) ^ n := by
            exact_mod_cast le_of_lt (Nat.lt_two_pow_self (n := n))
          have h2 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hn_pos h1
          rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at h2
        have h1_le_nlog : (1 : ℝ) ≤ (n : ℝ) / Real.logb 2 (n : ℝ) :=
          (one_le_div hlogn_pos).mpr hlogn_le_n
        have h1_le_hlog : (1 : ℝ) ≤ h ((2 : ℝ) ^ n) / Real.logb 2 (n : ℝ) :=
          (one_le_div hlogn_pos).mpr hh_2n_ge_logn
        have hterm1 : α * h ((2 : ℝ) ^ n) ≤
            ((n : ℝ) / Real.logb 2 (n : ℝ)) * (α * h ((2 : ℝ) ^ n)) := by
          simpa using mul_le_mul_of_nonneg_right h1_le_nlog (mul_nonneg (le_of_lt hα) hh_2n_nonneg)
        have hterm3 : (n : ℝ) * (α * h ((Nat.floor x₀ : Nat) : ℝ)) ≤
            (h ((2 : ℝ) ^ n) / Real.logb 2 (n : ℝ)) * ((n : ℝ) * (α * h ((Nat.floor x₀ : Nat) : ℝ))) := by
          simpa using mul_le_mul_of_nonneg_right h1_le_hlog
            (mul_nonneg (Nat.cast_nonneg n) (mul_nonneg (le_of_lt hα) hh_floor_nonneg))
        rw [hmap_sum, hpart_fin]
        calc (∑ idx ∈ S_small, h' (L.get idx)) + (∑ idx ∈ S_big, h' (L.get idx)) +
              (∑ idx ∈ S_tiny, h' (L.get idx))
            ≤ α * h ((2 : ℝ) ^ n) +
              (3 * (n : ℝ) / Real.logb 2 (n : ℝ)) * (α * h ((2 : ℝ) ^ n)) +
              (n : ℝ) * (α * h ((Nat.floor x₀ : Nat) : ℝ)) := by linarith
          _ ≤ ((n : ℝ) / Real.logb 2 (n : ℝ)) * (α * h ((2 : ℝ) ^ n)) +
              (3 * (n : ℝ) / Real.logb 2 (n : ℝ)) * (α * h ((2 : ℝ) ^ n)) +
              (h ((2 : ℝ) ^ n) / Real.logb 2 (n : ℝ)) *
                ((n : ℝ) * (α * h ((Nat.floor x₀ : Nat) : ℝ))) := by linarith
          _ = α * (4 + h ((Nat.floor x₀ : Nat) : ℝ)) *
                ((n : ℝ) / Real.logb 2 (n : ℝ)) * h ((2 : ℝ) ^ n) := by ring
  -- Now apply `neciporukLB_le_real` using `b(r_{V_i}(f)) ≤ h'(|V_i|)`.
  apply neciporukLB_le_real
  intro b p V hb hV
  have hblock_le : ∀ i : Fin p, (b (subfuncCount f (V i)) : ℝ) ≤ h' (V i).card := by
    intro i
    let m_cap : Nat := min (2 ^ (2 ^ (V i).card)) (2 ^ (n - (V i).card))
    have hrm_le : subfuncCount f (V i) ≤ m_cap := lemma2_1_subfuncCount_le f (V i)
    have hbm_le : b (subfuncCount f (V i)) ≤ b m_cap :=
      hb.1 (subfuncCount_pos f (V i)) (le_trans (subfuncCount_pos f (V i)) hrm_le) hrm_le
    have hbm_real : (b (subfuncCount f (V i)) : ℝ) ≤ (b m_cap : ℝ) := by exact_mod_cast hbm_le
    have hm_cast : (m_cap : ℝ) = min ((2 : ℝ) ^ (2 ^ (V i).card)) ((2 : ℝ) ^ (n - (V i).card)) := by
      dsimp only [m_cap]
      rw [Nat.cast_min]
      push_cast
      rfl
    dsimp only [h']
    by_cases hge : x₀ ≤ min ((2 : ℝ) ^ (2 ^ (V i).card)) ((2 : ℝ) ^ (n - (V i).card))
    · simp only [hge, ↓reduceIte]
      have hm4 : 4 ≤ m_cap := by
        have : (4 : ℝ) ≤ (m_cap : ℝ) := by rw [hm_cast]; linarith [show (4 : ℝ) ≤ (2 : ℝ) ^ (8 : Nat) by norm_num]
        exact_mod_cast this
      have h1 := hb_ub b hb m_cap hm4
      rw [hm_cast] at h1
      have hmin_eq : h (min ((2 : ℝ) ^ (2 ^ (V i).card)) ((2 : ℝ) ^ (n - (V i).card))) =
          min (h ((2 : ℝ) ^ (2 ^ (V i).card))) (h ((2 : ℝ) ^ (n - (V i).card))) := by
        rcases le_total ((2 : ℝ) ^ (2 ^ (V i).card)) ((2 : ℝ) ^ (n - (V i).card)) with hle | hle
        · rw [min_eq_left hle, min_eq_left (hh_mono (by rwa [min_eq_left hle] at hge)
            (le_trans (by rwa [min_eq_left hle] at hge) hle) hle)]
        · rw [min_eq_right hle, min_eq_right (hh_mono (by rwa [min_eq_right hle] at hge)
            (le_trans (by rwa [min_eq_right hle] at hge) hle) hle)]
      rw [hmin_eq] at h1
      exact le_trans hbm_real h1
    · simp only [hge, ↓reduceIte]
      have hm_lt : (m_cap : ℝ) < x₀ := by rw [hm_cast]; exact lt_of_not_ge hge
      have hm_le_fl : m_cap ≤ Nat.floor x₀ := Nat.le_floor (le_of_lt hm_lt)
      have hbm_fl : b m_cap ≤ b (Nat.floor x₀) :=
        hb.1 (le_trans (subfuncCount_pos f (V i)) hrm_le)
          (Nat.le_trans (by decide : 1 ≤ 4) hfloor_ge4) hm_le_fl
      exact le_trans hbm_real (le_trans (by exact_mod_cast hbm_fl) (hb_ub b hb (Nat.floor x₀) hfloor_ge4))
  let L : List Nat := (List.finRange p).map (fun i => (V i).card)
  have hL_pos : ∀ v ∈ L, 1 ≤ v := by
    intro v hv
    rcases List.mem_map.mp hv with ⟨i, _, rfl⟩
    exact Finset.card_pos.mpr (hV.1 i)
  have hL_sum : L.sum = n := by
    dsimp only [L]
    rw [list_sum_map_finRange]
    exact sum_card_of_isPartition hV
  have hsum_cast : ((∑ i : Fin p, b (subfuncCount f (V i)) : Nat) : ℝ) ≤ (L.map h').sum := by
    rw [Nat.cast_sum]
    have hLmap : (L.map h').sum = ∑ i : Fin p, h' (V i).card := by
      dsimp only [L]
      rw [List.map_map]
      exact list_sum_map_finRange p (fun i => h' (V i).card)
    rw [hLmap]
    exact Finset.sum_le_sum fun i _ => hblock_le i
  exact le_trans hsum_cast (hlist_ub L.length L rfl hL_pos hL_sum)

/-! ## Section 4: Zero-Calculus Real/Logarithm Helpers & `[BGMS16-E2]` Threshold Refutation -/

/-- Base-2 logarithm of a natural power of `2`. -/
theorem logb_two_pow_nat (k : Nat) : Real.logb 2 ((2 : ℝ) ^ k) = (k : ℝ) := by
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]

/-- Base-2 logarithm of a real power of `2`. -/
theorem logb_two_rpow (x : ℝ) : Real.logb 2 ((2 : ℝ) ^ x) = x := by
  rw [Real.logb_rpow (by norm_num) (by norm_num)]

/-- Exponential form `(2 : ℝ) ^ x = Real.exp (x * Real.log 2)`. -/
theorem two_rpow_eq_exp (x : ℝ) : (2 : ℝ) ^ x = Real.exp (x * Real.log 2) := by
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]

/-- Lower bound on `log₂ x` from `(2 : ℝ) ^ k ≤ x`. -/
theorem logb_ge_of_pow_le {k : Nat} {x : ℝ} (h : (2 : ℝ) ^ k ≤ x) :
    (k : ℝ) ≤ Real.logb 2 x :=
  (logb_two_pow_nat k).symm ▸ Real.logb_le_logb_of_le (by norm_num) (by positivity) h

/-- Upper bound on `log₂ x` from `0 < x` and `x ≤ (2 : ℝ) ^ k`. -/
theorem logb_le_of_le_pow {k : Nat} {x : ℝ} (hx : 0 < x) (h : x ≤ (2 : ℝ) ^ k) :
    Real.logb 2 x ≤ (k : ℝ) :=
  (logb_two_pow_nat k) ▸ Real.logb_le_logb_of_le (by norm_num) hx h

/-- Lower bound on `log₂ x` from a real-exponent power `(2 : ℝ) ^ k ≤ x`. -/
theorem logb_ge_of_rpow_le {k x : ℝ} (h : (2 : ℝ) ^ k ≤ x) : k ≤ Real.logb 2 x :=
  (logb_two_rpow k).symm ▸ Real.logb_le_logb_of_le (by norm_num) (by positivity) h

/-- Upper bound on `log₂ x` from `0 < x` and a real-exponent power `x ≤ (2 : ℝ) ^ k`. -/
theorem logb_le_of_le_rpow {k x : ℝ} (hx : 0 < x) (h : x ≤ (2 : ℝ) ^ k) :
    Real.logb 2 x ≤ k :=
  (logb_two_rpow k) ▸ Real.logb_le_logb_of_le (by norm_num) hx h

/-- Exact value `log₂ 8 = 3`. -/
theorem logb_two_eight : Real.logb 2 8 = 3 := by
  rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : Nat) by norm_num, logb_two_pow_nat]; norm_num

/-- Exact value `log₂ 16 = 4`. -/
theorem logb_two_sixteen : Real.logb 2 16 = 4 := by
  rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : Nat) by norm_num, logb_two_pow_nat]; norm_num

/-- Zero-calculus sublinear bound `log₂ x ≤ 3 * x ^ (1 / 4)` for all `x ≥ 1`. -/
theorem logb_le_three_rpow_quarter {x : ℝ} (hx : 1 ≤ x) :
    Real.logb 2 x ≤ 3 * x ^ (1 / 4 : ℝ) := by
  have hx0 : 0 < x := by linarith
  let w : ℝ := Real.logb 2 x / 4
  have hw0 : 0 ≤ w := div_nonneg (Real.logb_nonneg (by norm_num) hx) (by norm_num)
  have hxq : x ^ (1 / 4 : ℝ) = (2 : ℝ) ^ w := by
    conv_lhs => rw [← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) hx0]
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; dsimp [w]; ring
  have hlog2 : (69 / 100 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  rw [hxq, show Real.logb 2 x = 4 * w by dsimp [w]; ring]
  by_cases hw1 : w ≤ 1
  · rw [two_rpow_eq_exp]; have := Real.add_one_le_exp (w * Real.log 2); nlinarith
  · push Not at hw1
    have h2w : (2 : ℝ) ^ w = 2 * Real.exp ((w - 1) * Real.log 2) := by
      rw [two_rpow_eq_exp, show w * Real.log 2 = Real.log 2 + (w - 1) * Real.log 2 by ring,
        Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    rw [h2w]; have := Real.add_one_le_exp ((w - 1) * Real.log 2); nlinarith

/-- Two complexity measures with identical costs induce identical `neciporukLB` values. -/
theorem neciporukLB_eq_of_cost_eq {M₁ M₂ : ComplexityMeasure}
    (h : ∀ {n : Nat} (f : BoolFn n), M₁.cost f = M₂.cost f) {n : Nat} (f : BoolFn n) :
    neciporukLB M₁ f = neciporukLB M₂ f := by
  unfold neciporukLB neciporukAchievableSet
  have hfn : ∀ b, IsNeciporukFn M₁ b ↔ IsNeciporukFn M₂ b := fun b => by simp [IsNeciporukFn, h]
  congr 1; ext L; simp [hfn]

/-- Exact `log₂` and `log₂ log₂` range bounds on `4 ≤ m ≤ 16`. -/
theorem logb_bounds_on_4_16 {m : Nat} (hm4 : 4 ≤ m) (hm16 : m ≤ 16) :
    (2 : ℝ) ≤ Real.logb 2 (m : ℝ) ∧ Real.logb 2 (m : ℝ) ≤ 4 ∧
    (1 : ℝ) ≤ Real.logb 2 (Real.logb 2 (m : ℝ)) ∧ Real.logb 2 (Real.logb 2 (m : ℝ)) ≤ 2 := by
  have h1 : (2 : ℝ) ≤ Real.logb 2 (m : ℝ) :=
    logb_ge_of_rpow_le (k := 2) (by norm_num; exact hm4)
  have h2 : Real.logb 2 (m : ℝ) ≤ 4 :=
    logb_le_of_le_rpow (k := 4) (x := (m : ℝ)) (by exact_mod_cast (by omega : 0 < m))
      (by norm_num; exact hm16)
  have h3 : (1 : ℝ) ≤ Real.logb 2 (Real.logb 2 (m : ℝ)) :=
    logb_ge_of_rpow_le (k := 1) (by norm_num; exact h1)
  have h4 : Real.logb 2 (Real.logb 2 (m : ℝ)) ≤ 2 :=
    logb_le_of_le_rpow (k := 2) (by linarith) (by norm_num; exact h2)
  exact ⟨h1, h2, h3, h4⟩

/-- Elementary zero-calculus monotonicity: `t ↦ 2^t / t` is non-decreasing on `[2, ∞)`. -/
theorem two_pow_div_mono_of_ge_two {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    (2 : ℝ) ^ a / a ≤ (2 : ℝ) ^ b / b := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hu : 0 ≤ b - a := by linarith
  have hstep1 : b / a ≤ 1 + (b - a) / 2 := by rw [div_le_iff₀ ha0]; nlinarith
  have hstep2 : 1 + (b - a) / 2 ≤ (2 : ℝ) ^ (b - a) := by
    rw [two_rpow_eq_exp]
    have hmul : (b - a) / 2 ≤ (b - a) * Real.log 2 := by nlinarith
    linarith [Real.add_one_le_exp ((b - a) * Real.log 2)]
  have hba : b / a ≤ (2 : ℝ) ^ b / (2 : ℝ) ^ a := by
    rw [← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]; exact le_trans hstep1 hstep2
  have h2a_pos : (0 : ℝ) < (2 : ℝ) ^ a := by positivity
  rw [div_le_div_iff₀ ha0 hb0]
  rw [div_le_div_iff₀ ha0 h2a_pos] at hba
  linarith

/-- Elementary zero-calculus convexity bound: `2^t / t ≤ 2` for all `t ∈ [1, 2]`. -/
theorem two_pow_div_le_two_of_mem_Icc {t : ℝ} (ht1 : 1 ≤ t) (ht2 : t ≤ 2) :
    (2 : ℝ) ^ t / t ≤ 2 := by
  have ht0 : 0 < t := by linarith
  rw [div_le_iff₀ ht0]
  let s : ℝ := t - 1
  have hs0 : 0 ≤ s := by dsimp [s]; linarith
  have hs1 : 0 ≤ 1 - s := by dsimp [s]; linarith
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (Real.log 2)) hs1 hs0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one,
    Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hconv
  have h2t : (2 : ℝ) ^ t = 2 * Real.exp (s * Real.log 2) := by
    rw [two_rpow_eq_exp]
    have : t * Real.log 2 = Real.log 2 + s * Real.log 2 := by dsimp [s]; ring
    rw [this, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  rw [h2t]; dsimp [s] at hconv; linarith

/-- Elementary zero-calculus monotonicity: `t ↦ 2^(2t) / t` is non-decreasing on `[1, ∞)`. -/
theorem two_pow_two_mul_div_mono {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (2 : ℝ) ^ (2 * a) / a ≤ (2 : ℝ) ^ (2 * b) / b := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hu : 0 ≤ b - a := by linarith
  have hstep1 : b / a ≤ 1 + (b - a) := by rw [div_le_iff₀ ha0]; nlinarith
  have hstep2 : 1 + (b - a) ≤ (2 : ℝ) ^ (2 * (b - a)) := by
    rw [two_rpow_eq_exp]
    have hmul : b - a ≤ 2 * (b - a) * Real.log 2 := by nlinarith
    linarith [Real.add_one_le_exp (2 * (b - a) * Real.log 2)]
  have hba : b / a ≤ (2 : ℝ) ^ (2 * b) / (2 : ℝ) ^ (2 * a) := by
    rw [← Real.rpow_sub (by norm_num : (0 : ℝ) < 2), show 2 * b - 2 * a = 2 * (b - a) by ring]
    exact le_trans hstep1 hstep2
  have h2a_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * a) := by positivity
  rw [div_le_div_iff₀ ha0 hb0]
  rw [div_le_div_iff₀ ha0 h2a_pos] at hba
  linarith

/-- Elementary quadratic-vs-exponential bound: `y ^ 2 ≤ 5 * 2 ^ y` for all `y ≥ 0`. -/
theorem sq_le_five_two_rpow {y : ℝ} (hy : 0 ≤ y) : y ^ 2 ≤ 5 * (2 : ℝ) ^ y := by
  rw [two_rpow_eq_exp]
  have hlog2 : (69 / 100 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hu : 0 ≤ y * Real.log 2 := mul_nonneg hy (by linarith)
  have hexp := Real.quadratic_le_exp_of_nonneg hu
  have hsq : (69 / 100 : ℝ) ^ 2 * y ^ 2 ≤ (y * Real.log 2) ^ 2 := by
    have : (69 / 100 : ℝ) * y ≤ y * Real.log 2 := by nlinarith
    nlinarith
  nlinarith

/-- **`[BGMS16-E2]` Core Inequality:** For every real `x ≥ 16`, `log₂ x ≤ √x`. -/
theorem logb_le_sqrt_of_ge16 {x : ℝ} (hx : 16 ≤ x) : Real.logb 2 x ≤ Real.sqrt x := by
  have hx0 : 0 < x := by linarith
  let u := Real.logb 2 x
  have hu4 : 4 ≤ u := logb_ge_of_pow_le (k := 4) (by norm_num; exact hx)
  have hx_eq : x = (2 : ℝ) ^ u := (Real.rpow_logb (by norm_num) (by norm_num) hx0).symm
  have hsqrt : Real.sqrt x = (2 : ℝ) ^ (u / 2) := by
    rw [Real.sqrt_eq_rpow, hx_eq, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; ring_nf
  rw [hsqrt]; change u ≤ (2 : ℝ) ^ (u / 2)
  let t := u - 4
  have ht0 : 0 ≤ t := by dsimp [t]; linarith
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h2u : (2 : ℝ) ^ (u / 2) = 4 * Real.exp ((t / 2) * Real.log 2) := by
    rw [two_rpow_eq_exp,
      show (u / 2) * Real.log 2 = 2 * Real.log 2 + (t / 2) * Real.log 2 by dsimp [t]; ring,
      Real.exp_add]
    have h4 : Real.exp (2 * Real.log 2) = 4 := by
      rw [show 2 * Real.log 2 = Real.log 4 by
        rw [show (4 : ℝ) = 2 ^ (2 : Nat) by norm_num, Real.log_pow]; ring,
        Real.exp_log (by norm_num)]
    rw [h4]
  rw [h2u]
  have hexp := Real.add_one_le_exp ((t / 2) * Real.log 2)
  have hmul : t / 4 ≤ (t / 2) * Real.log 2 := by nlinarith
  dsimp [t] at hmul hexp ⊢; linarith

/-- **`[BGMS16-E2]` Refutation of `x₀ = 2^8` in BGMS '16 Theorem 6.4:**
At both `x = 8 = log₂(2^8)` and `x = 15 < 16`, `√x < log₂ x`, proving that Lemma 4.2 (ii)
fails for `h(x) = √(log₂ x)` at `x₀ = 2^8` and genuinely requires `x₀ ≥ 2^{16}`. -/
theorem bgms16_e2_thm6_4_x0_refutations :
    Real.sqrt 8 < Real.logb 2 8 ∧ Real.sqrt 15 < Real.logb 2 15 := by
  constructor
  · rw [logb_two_eight]
    have hsq : (Real.sqrt 8) ^ 2 < (3 : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 8]
  · have h1 : Real.sqrt 15 < (39 / 10 : ℝ) := by
      have hsq : (Real.sqrt 15) ^ 2 < (39 / 10 : ℝ) ^ 2 := by
        rw [Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 15]
    have h2 : (39 / 10 : ℝ) < Real.logb 2 15 := by
      have hpow : ((2 : ℝ) ^ (39 / 10 : ℝ)) ^ (10 : Nat) < (15 : ℝ) ^ (10 : Nat) := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          show (39 / 10 : ℝ) * (10 : Nat) = (39 : Nat) by norm_num, Real.rpow_natCast]
        norm_num
      have hlt : (2 : ℝ) ^ (39 / 10 : ℝ) < 15 := by
        by_contra hge; push Not at hge
        have : (15 : ℝ) ^ (10 : Nat) ≤ ((2 : ℝ) ^ (39 / 10 : ℝ)) ^ (10 : Nat) :=
          pow_le_pow_left₀ (by norm_num) hge 10
        linarith
      calc (39 / 10 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (39 / 10 : ℝ)) := (logb_two_rpow _).symm
        _ < Real.logb 2 15 := Real.logb_lt_logb (by norm_num) (by positivity) hlt
    exact lt_trans h1 h2

end PNP.BGMS16AbstractNeciporukMetaCore

