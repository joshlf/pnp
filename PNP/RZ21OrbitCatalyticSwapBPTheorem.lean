/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.ZMod.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.RZ21SemigroupPreorderDualityCore
import PNP.RZ21FarkasAmortizedDualityTheorem
import PNP.Raz92SubmodularMeasureCore
import PNP.GR20NechiporukLowerBoundsAndModelsCore
import PNP.KMPS25CollapsingCatalyticClassesTheorem

/-!
# Hypercube Orbit Symmetrization & Catalytic Swap-Gate Branching Programs (`TR21-035 Rev 1` §5)

This module formalizes Section 5 (and Theorem 1.4) of Robert Robere and Jeroen Zuiddam,
*"Amortized Circuit Complexity, Formal Complexity Measures, and Catalytic Algorithms"*,
ECCC Report TR21-035, Revision 1 (October 18, 2021, `https://eccc.weizmann.ac.il/report/2021/035/`),
FOCS 2021 (`https://doi.org/10.1109/focs52979.2021.00079`), including the verified repairs
`[RZ21-E1..E4]`:

1. **Hypercube Orbit Group Action & Multiset Partition (`Section 1`, Lemma 5.4, Theorem 5.5,
   `[RZ21-E1]`, `[RZ21-E4]`):**
   - Formalizes `shiftFn`, subgroup orbits `orbT f T` and `orbSet f`, proves exact
     stabilizer-uniform multiset partitioning **`Lemma 5.4`** (`orb_restrict_sum`) and **`[RZ21-E1]`**
     (replacing the false `|f⁻¹(b)| = u |f₁⁻¹(b)|` claim with `c_b(f) := |{h ∈ Orb(f) : h(0^n) = b}|`),
     and proves **`Theorem 5.5`** (`[RZ21-E4]`): `∑_{g ∈ Orb(f)} μ(g) ≤ 2 |Orb(f)| (D_avg(f) + 2)`,
     using **`Lemma 5.2`** from `PNP.RZ21FarkasAmortizedDualityTheorem`.
2. **Submodular XOR Bound, Span Closure, & ANF Degree (`Section 2`, Theorem 5.7, Lemma 5.8,
   `[RZ21-E3]`):**
   - Fixes the `XNOR` typo (`[RZ21-E3]`), guards `f ≠ 0 ∧ f ≠ 1`, proves Klein-four orbit partition
     **`Theorem 5.7`**, proves **`Lemma 5.8`** (`1 ∈ spanF2 (Orb f)` for `f ≠ 0`), and bounds
     `|spanF2 (Orb f)| ≤ 2 ^ (∑_{k ≤ d} n.choose k)` via `ℤ₂` Möbius inversion (`anfDeg`).
3. **Constructive `m`-Catalytic Swap-Gate Branching Programs (`Section 3`, Lemma 5.12,
   Theorem 5.13, Theorem 1.4, `[RZ21-E1]`, `[RZ21-E2]`):**
   - Defines `SwapGate`, `SwapNet`, and `SwapProg` with reversibility, XOR-invariance, and input
     evaluation, constructs `spanSwapBP` (`Lemma 5.12`) and the paired `m`-catalytic branching program
     `catalyticSwapBP` (`Theorem 5.13` / `Theorem 1.4`, `[RZ21-E2]`): `f = 0` uses direct `1`-copy
     `0`-edge guard, and `f ≠ 0` uses `6` copies (`P₁ = B ; σ_{¬f} ; rev(B)` feeding two separate
     `rev(P₁)` copies on `L`/`R` outputs) with `m ≤ 2^(∑_{k ≤ d} n.choose k - 1)`, total edges
     `≤ 24 * m * n ≤ 12 * |H| * n`, and explicit slice compilation to `GR20.DetBP`.
-/

set_option autoImplicit false

namespace PNP.RZ21OrbitCatalyticSwapBPTheorem

open scoped BigOperators
open PNP.RZ21SemigroupPreorderDualityCore
open PNP.RZ21FarkasAmortizedDualityTheorem
open PNP.Raz92SubmodularMeasureCore
  (BoolFn fnZero fnOne fnVar fnLit fnNot fnNot_fnNot fnOr fnAnd fnXor flipBit flipBit_flipBit
   SubmodularMeasure)

attribute [local instance 10000] Fintype.decidablePiFintype

/-! ## Section 1: Hypercube Orbit Action, Multiset Partition (`Lemma 5.4`, `[RZ21-E1]`), & `Thm 5.5` -/

/-- Hypercube symmetry group `Π_{[n]}` action `shiftFn f s x := f(x ⊕ s)`. -/
def shiftFn {n : Nat} (f : BoolFn n) (s : Fin n → Bool) : BoolFn n :=
  fun x => f (fun j => xor (x j) (s j))

/-- Composition law `shiftFn (shiftFn f s₁) s₂ = shiftFn f (s₁ ⊕ s₂)`. -/
theorem shiftFn_shiftFn {n : Nat} (f : BoolFn n) (s₁ s₂ : Fin n → Bool) :
    shiftFn (shiftFn f s₁) s₂ = shiftFn f (fun j => xor (s₁ j) (s₂ j)) := by
  funext x
  simp only [shiftFn]
  congr 1
  ext j
  cases x j <;> cases s₁ j <;> cases s₂ j <;> rfl

/-- Identity element `0^n` fixes `f` under `shiftFn`. -/
@[simp] theorem shiftFn_zero {n : Nat} (f : BoolFn n) :
    shiftFn f (fun _ => false) = f := by
  funext x; simp [shiftFn]

/-- Standard basis vector `e_i` negates input coordinate `i`. -/
def basisVec {n : Nat} (i : Fin n) : Fin n → Bool :=
  fun j => decide (j = i)

/-- `shiftFn f (basisVec i)` equals `negInput f i`. -/
theorem shiftFn_basisVec {n : Nat} (f : BoolFn n) (i : Fin n) :
    shiftFn f (basisVec i) = negInput f i := by
  funext x
  simp only [shiftFn, negInput, basisVec, flipBit]
  congr 1
  ext j
  by_cases hj : j = i
  · subst hj; simp [Function.update_self]
  · simp [hj]

/-- Commutativity of `shiftFn · s` and `negInput · i`. -/
theorem shiftFn_negInput_comm {n : Nat} (f : BoolFn n) (s : Fin n → Bool) (i : Fin n) :
    shiftFn (negInput f i) s = negInput (shiftFn f s) i := by
  rw [← shiftFn_basisVec, ← shiftFn_basisVec, shiftFn_shiftFn, shiftFn_shiftFn]
  congr 1
  funext j
  exact Bool.xor_comm (basisVec i j) (s j)

/-- Subset of `Fin n → Bool` supported inside coordinate subset `T : Finset (Fin n)`. -/
def maskT {n : Nat} (T : Finset (Fin n)) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun s => ∀ j : Fin n, j ∉ T → s j = false

/-- Subgroup orbit `Orb_T(f) := {shiftFn f s : s ∈ maskT T}`. -/
def orbT {n : Nat} (f : BoolFn n) (T : Finset (Fin n)) : Finset (BoolFn n) :=
  (maskT T).image (shiftFn f)

/-- Full hypercube orbit `Orb(f) := {shiftFn f s : s ∈ Finset.univ}` (`Definition 5.3`). -/
def orbSet {n : Nat} (f : BoolFn n) : Finset (BoolFn n) :=
  Finset.univ.image (shiftFn f)

/-- Membership in `orbSet f` via `shiftFn`. -/
theorem mem_orbSet_iff {n : Nat} (f g : BoolFn n) :
    g ∈ orbSet f ↔ ∃ s : Fin n → Bool, shiftFn f s = g := by
  simp [orbSet]

/-- `f ∈ orbSet f`. -/
theorem mem_orbSet_self {n : Nat} (f : BoolFn n) : f ∈ orbSet f :=
  (mem_orbSet_iff f f).mpr ⟨fun _ => false, shiftFn_zero f⟩

/-- `orbSet` equals `orbT Finset.univ`. -/
theorem orbSet_eq_orbT_univ {n : Nat} (f : BoolFn n) : orbSet f = orbT f Finset.univ := by
  ext g
  simp [orbSet, orbT, maskT]

/-- `orbSet f` is closed under `shiftFn · s` and hence under `negInput · i`. -/
theorem shiftFn_mem_orbSet {n : Nat} {f g : BoolFn n} (hg : g ∈ orbSet f) (s : Fin n → Bool) :
    shiftFn g s ∈ orbSet f := by
  obtain ⟨s₀, rfl⟩ := (mem_orbSet_iff f g).mp hg
  rw [shiftFn_shiftFn]
  exact (mem_orbSet_iff f _).mpr ⟨_, rfl⟩

/-- `negInput g i ∈ orbSet f` whenever `g ∈ orbSet f`. -/
theorem negInput_mem_orbSet {n : Nat} {f g : BoolFn n} (hg : g ∈ orbSet f) (i : Fin n) :
    negInput g i ∈ orbSet f := by
  rw [← shiftFn_basisVec]
  exact shiftFn_mem_orbSet hg _

/-- Orbits under `shiftFn` partition `BoolFn n`: if `g ∈ orbSet f`, then `orbSet g = orbSet f`. -/
theorem orbSet_eq_of_mem {n : Nat} {f g : BoolFn n} (hg : g ∈ orbSet f) : orbSet g = orbSet f := by
  obtain ⟨s₀, rfl⟩ := (mem_orbSet_iff f g).mp hg
  ext h
  simp only [mem_orbSet_iff, shiftFn_shiftFn]
  constructor
  · rintro ⟨s, rfl⟩; exact ⟨_, rfl⟩
  · rintro ⟨s, rfl⟩
    refine ⟨fun j => xor (s₀ j) (s j), ?_⟩
    congr 1; ext j; dsimp only; cases s₀ j <;> cases s j <;> rfl

/-- Orbit-size invariance under `negInput`. -/
theorem orbSet_negInput {n : Nat} (f : BoolFn n) (i : Fin n) :
    orbSet (negInput f i) = orbSet f :=
  orbSet_eq_of_mem (negInput_mem_orbSet (mem_orbSet_self f) i)

/-- Every `g ∈ orbSet f` has identical `dAvg`. -/
theorem dAvg_mem_orbSet {n : Nat} {f g : BoolFn n} (hg : g ∈ orbSet f) : dAvg g = dAvg f := by
  obtain ⟨s, rfl⟩ := (mem_orbSet_iff f g).mp hg
  have hshift_list : ∀ (l : List (Fin n)) (u : Fin n → Bool) (h : BoolFn n),
      dAvg (shiftFn h fun j => if j ∈ l then u j else false) = dAvg h := by
    intro l
    induction l with
    | nil => intro u h; simp
    | @cons a rest ih =>
        intro u h
        by_cases ha : a ∈ rest
        · have heq : (fun j => if j ∈ a :: rest then u j else false) =
              (fun j => if j ∈ rest then u j else false) := by
            funext j; by_cases hj : j = a
            · subst hj; simp [ha]
            · simp [List.mem_cons, hj]
          rw [heq]; exact ih u h
        · by_cases hua : u a = true
          · have hsplit : (fun j => if j ∈ a :: rest then u j else false) =
                fun j => xor (if j ∈ rest then u j else false) (basisVec a j) := by
              funext j; by_cases hj : j = a
              · subst hj; simp [ha, hua, basisVec]
              · simp [List.mem_cons, hj, basisVec]
            rw [hsplit, ← shiftFn_shiftFn, shiftFn_basisVec, dAvg_negInput]
            exact ih u h
          · have huf : u a = false := Bool.eq_false_iff.mpr hua
            have heq : (fun j => if j ∈ a :: rest then u j else false) =
                (fun j => if j ∈ rest then u j else false) := by
              funext j; by_cases hj : j = a
              · subst hj; simp [huf]
              · simp [List.mem_cons, hj]
            rw [heq]; exact ih u h
  have hfin := hshift_list (Finset.univ : Finset (Fin n)).toList s f
  have heq : (fun j => if j ∈ (Finset.univ : Finset (Fin n)).toList then s j else false) = s := by
    funext j; simp
  rwa [heq] at hfin

/-- `maskT T` cardinality equals `2 ^ T.card` (`0 < (maskT T).card`). -/
theorem maskT_card_pos {n : Nat} (T : Finset (Fin n)) : 0 < (maskT T).card := by
  refine Finset.card_pos.mpr ⟨fun _ => false, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ => rfl⟩⟩

/-- Every subgroup fiber `{s ∈ maskT T | shiftFn f s = g}` for `g ∈ orbT f T` has identical size,
so `(orbT f T).card ∣ (maskT T).card` and every `g` occurs uniformly `u = |maskT T| / |orbT f T|`
times in `(maskT T).toList.map (shiftFn f)`. -/
theorem orbT_uniform_fibers {n : Nat} (f : BoolFn n) (T : Finset (Fin n)) :
    let u := (maskT T).card / (orbT f T).card
    (maskT T).card = u * (orbT f T).card ∧
    0 < u ∧
    ∀ g : BoolFn n,
      ((maskT T).toList.map (shiftFn f)).count g = if g ∈ orbT f T then u else 0 := by
  let stab := (maskT T).filter fun s => shiftFn f s = f
  have hfiber : ∀ g ∈ orbT f T, ((maskT T).filter fun s => shiftFn f s = g).card = stab.card := by
    intro g hg
    obtain ⟨s₀, hs₀m, rfl⟩ := Finset.mem_image.mp hg
    have hs₀_out : ∀ j ∉ T, s₀ j = false := (Finset.mem_filter.mp hs₀m).2
    refine Finset.card_bij (fun s _ => fun j => xor (s j) (s₀ j)) ?_ ?_ ?_
    · intro s hs
      obtain ⟨hsm, hseq⟩ := Finset.mem_filter.mp hs
      have hs_out : ∀ j ∉ T, s j = false := (Finset.mem_filter.mp hsm).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj => ?_⟩, ?_⟩
      · simp [hs_out j hj, hs₀_out j hj]
      · rw [← shiftFn_shiftFn, hseq, shiftFn_shiftFn]
        have hz : (fun j => xor (s₀ j) (s₀ j)) = fun _ => false := by
          funext j; cases s₀ j <;> rfl
        rw [hz, shiftFn_zero]
    · intro s₁ _ s₂ _ heq
      ext j
      have hj := congrFun heq j
      cases h1 : s₁ j <;> cases h2 : s₂ j <;> cases h0 : s₀ j <;> simp_all
    · intro t ht
      obtain ⟨htm, hteq⟩ := Finset.mem_filter.mp ht
      have ht_out : ∀ j ∉ T, t j = false := (Finset.mem_filter.mp htm).2
      refine ⟨fun j => xor (t j) (s₀ j), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, fun j hj => by simp [ht_out j hj, hs₀_out j hj]⟩, ?_⟩, ?_⟩
      · rw [← shiftFn_shiftFn, hteq]
      · funext j; dsimp only; cases t j <;> cases s₀ j <;> rfl
  have hsum : (maskT T).card = (orbT f T).card * stab.card := by
    have hfw := Finset.card_eq_sum_card_fiberwise (f := shiftFn f) (s := maskT T) (t := orbT f T)
      (fun s hs => Finset.mem_image_of_mem _ hs)
    rw [hfw, Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul]
  have hpos_m : 0 < (maskT T).card := maskT_card_pos T
  have horb_pos : 0 < (orbT f T).card := by
    by_contra h0
    have hz : (orbT f T).card = 0 := by omega
    rw [hz, zero_mul] at hsum
    omega
  have hstab_pos : 0 < stab.card := by
    by_contra h0
    have hz : stab.card = 0 := by omega
    rw [hz, mul_zero] at hsum
    omega
  have hu_eq : (maskT T).card / (orbT f T).card = stab.card := by
    rw [hsum, Nat.mul_div_cancel_left _ horb_pos]
  refine ⟨?_, ?_, ?_⟩
  · rw [hu_eq, Nat.mul_comm, hsum]
  · rw [hu_eq]; exact hstab_pos
  · intro g
    have hcount_sum : ∀ (l : List (Fin n → Bool)),
        (l.map (shiftFn f)).count g = (l.map fun s => if shiftFn f s = g then 1 else 0).sum := by
      intro l
      induction l with
      | nil => simp
      | @cons a rest ih =>
          simp only [List.map_cons, List.count_cons, List.sum_cons, beq_iff_eq]
          by_cases h : shiftFn f a = g
          · simp [h, ih]; omega
          · simp [h, ih]
    have hcard_list : ((maskT T).toList.map fun s => if shiftFn f s = g then 1 else 0).sum =
        ((maskT T).filter fun s => shiftFn f s = g).card := by
      have hm : (((maskT T).toList.map fun s => if shiftFn f s = g then (1 : Nat) else 0).sum) =
          (((maskT T).val.map fun s => if shiftFn f s = g then (1 : Nat) else 0).sum) := by
        rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
      rw [hm, ← Finset.sum_eq_multiset_sum, Finset.card_filter]
    rw [hcount_sum, hcard_list]
    by_cases hg : g ∈ orbT f T
    · simp [hg, hfiber g hg, hu_eq]
    · simp only [hg, ↓reduceIte]
      apply Finset.card_eq_zero.mpr
      refine Finset.eq_empty_iff_forall_notMem.mpr fun s hs => ?_
      obtain ⟨hsm, rfl⟩ := Finset.mem_filter.mp hs
      exact hg (Finset.mem_image_of_mem _ hsm)

/-- Restricting a shifted function at coordinate `i` commutes up to flipping `b` by `s i`. -/
theorem restrictBit_shiftFn {n : Nat} (f : BoolFn n) (i : Fin n) (s : Fin n → Bool) (b : Bool) :
    restrictBit (shiftFn f s) i b =
      shiftFn (restrictBit f i (xor b (s i))) (Function.update s i false) := by
  funext x
  simp only [restrictBit, shiftFn]
  congr 1
  ext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [Function.update_of_ne hj]

/-- If `negInput g i = g`, clearing coordinate `i` of shift `s` leaves `shiftFn g s` unchanged. -/
theorem shiftFn_update_eq {n : Nat} {g : BoolFn n} {i : Fin n} (hg : negInput g i = g)
    (s : Fin n → Bool) :
    shiftFn g (Function.update s i false) = shiftFn g s := by
  funext x
  simp only [shiftFn]
  by_cases hsi : s i = false
  · congr 1; ext j; by_cases hj : j = i
    · subst hj; simp [hsi]
    · simp [Function.update_of_ne hj]
  · have hst : s i = true := Bool.eq_true_of_not_eq_false hsi
    have hg' := congrFun hg (fun j => xor (x j) ((Function.update s i false) j))
    dsimp only [negInput] at hg'
    rw [← hg']
    congr 1; ext j; by_cases hj : j = i
    · subst hj; simp [flipBit, hst]
    · simp [flipBit, Function.update_of_ne hj]

/-- Restriction to `i ← b` makes `orbT` over `univ.erase i` equal to the full `orbSet`. -/
theorem orbT_restrictBit_eq_orbSet {n : Nat} (f : BoolFn n) (i : Fin n) (b : Bool) :
    orbT (restrictBit f i b) (Finset.univ.erase i) = orbSet (restrictBit f i b) := by
  ext g
  simp only [orbT, orbSet, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨s, _, rfl⟩; exact ⟨s, rfl⟩
  · rintro ⟨s, rfl⟩
    refine ⟨Function.update s i false, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj => ?_⟩, ?_⟩
    · have hji : j = i := by
        by_contra hne; exact hj (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)
      subst hji; simp
    · exact shiftFn_update_eq (negInput_restrictBit f i b) s

/-- Image of `orbT f (univ.erase i)` under `restrictBit · i b` equals `orbSet (restrictBit f i b)`
and has uniform fiber size. -/
theorem orbT_restrict_uniform_fibers {n : Nat} (f : BoolFn n) (i : Fin n) (b : Bool) :
    let U := (Finset.univ : Finset (Fin n)).erase i
    let rho : BoolFn n → BoolFn n := fun g => restrictBit g i b
    let u := (orbT f U).card / (orbSet (rho f)).card
    (orbT f U).image rho = orbSet (rho f) ∧
    (orbT f U).card = u * (orbSet (rho f)).card ∧
    0 < u ∧
    ∀ k ∈ orbSet (rho f), ((orbT f U).filter fun g => rho g = k).card = u := by
  intro U rho u
  have hρ_shift : ∀ (h : BoolFn n) (s : Fin n → Bool), s ∈ maskT U →
      rho (shiftFn h s) = shiftFn (rho h) s := by
    intro h s hs
    have hsi : s i = false := (Finset.mem_filter.mp hs).2 i (Finset.notMem_erase i _)
    have hupd : Function.update s i false = s := by
      ext j; by_cases hj : j = i
      · subst hj; simp [hsi]
      · simp [Function.update_of_ne hj]
    dsimp only [rho]
    rw [restrictBit_shiftFn, hsi, Bool.xor_false, hupd]
  have himg : (orbT f U).image rho = orbSet (rho f) := by
    rw [← orbT_restrictBit_eq_orbSet f i b]
    ext k
    simp only [orbT, Finset.mem_image]
    constructor
    · rintro ⟨g, ⟨s, hs, rfl⟩, rfl⟩
      exact ⟨s, hs, (hρ_shift f s hs).symm⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨shiftFn f s, ⟨s, hs, rfl⟩, hρ_shift f s hs⟩
  let stab := (orbT f U).filter fun g => rho g = rho f
  have hfiber : ∀ k ∈ orbSet (rho f), ((orbT f U).filter fun g => rho g = k).card = stab.card := by
    intro k hk
    rw [← orbT_restrictBit_eq_orbSet f i b] at hk
    obtain ⟨s₀, hs₀m, rfl⟩ := Finset.mem_image.mp hk
    have hs₀_orb : ∀ g ∈ orbT f U, shiftFn g s₀ ∈ orbT f U := by
      intro g hg
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hg
      rw [shiftFn_shiftFn]
      refine Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj => ?_⟩, rfl⟩
      have h1 := (Finset.mem_filter.mp hs).2 j hj
      have h2 := (Finset.mem_filter.mp hs₀m).2 j hj
      simp [h1, h2]
    refine Finset.card_bij (fun g _ => shiftFn g s₀) ?_ ?_ ?_
    · intro g hg
      obtain ⟨hgm, hgeq⟩ := Finset.mem_filter.mp hg
      refine Finset.mem_filter.mpr ⟨hs₀_orb g hgm, ?_⟩
      · rw [hρ_shift g s₀ hs₀m, hgeq, shiftFn_shiftFn]
        have hz : (fun j => xor (s₀ j) (s₀ j)) = fun _ => false := by
          funext j; cases s₀ j <;> rfl
        rw [hz, shiftFn_zero]
    · intro g₁ _ g₂ _ heq
      have := congrArg (fun q => shiftFn q s₀) heq
      rw [shiftFn_shiftFn, shiftFn_shiftFn] at this
      have hz : (fun j => xor (s₀ j) (s₀ j)) = fun _ => false := by
        funext j; cases s₀ j <;> rfl
      simpa [hz, shiftFn_zero] using this
    · intro g hg
      obtain ⟨hgm, hgeq⟩ := Finset.mem_filter.mp hg
      refine ⟨shiftFn g s₀, Finset.mem_filter.mpr ⟨hs₀_orb g hgm, ?_⟩, ?_⟩
      · rw [hρ_shift g s₀ hs₀m, hgeq]
      · rw [shiftFn_shiftFn]
        have hz : (fun j => xor (s₀ j) (s₀ j)) = fun _ => false := by
          funext j; cases s₀ j <;> rfl
        rw [hz, shiftFn_zero]
  have hsum : (orbT f U).card = (orbSet (rho f)).card * stab.card := by
    have hfw := Finset.card_eq_sum_card_fiberwise (f := rho) (s := orbT f U) (t := orbSet (rho f))
      fun g hg => himg ▸ Finset.mem_image_of_mem _ hg
    rw [hfw, Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul]
  have horb_pos : 0 < (orbT f U).card := by
    refine Finset.card_pos.mpr ⟨f, Finset.mem_image.mpr ⟨fun _ => false,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ => rfl⟩, shiftFn_zero f⟩⟩
  have hset_pos : 0 < (orbSet (rho f)).card := Finset.card_pos.mpr ⟨rho f, mem_orbSet_self _⟩
  have hstab_pos : 0 < stab.card := by
    refine Finset.card_pos.mpr ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨fun _ => false,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ => rfl⟩, shiftFn_zero f⟩, rfl⟩⟩
  have hu_eq : u = stab.card := by
    dsimp only [u]; rw [hsum, Nat.mul_div_cancel_left _ hset_pos]
  refine ⟨himg, ?_, ?_, ?_⟩
  · rw [hu_eq, Nat.mul_comm, hsum]
  · rw [hu_eq]; exact hstab_pos
  · intro k hk; rw [hu_eq]; exact hfiber k hk

/-- Dichotomy characterization: `orbSet f₀ = orbSet f₁` iff `negInput f i ∈ orbT f U`,
equivalently `orbT f U = orbSet f`. -/
theorem orbSet_restrict_eq_iff {n : Nat} (f : BoolFn n) (i : Fin n) :
    let U := (Finset.univ : Finset (Fin n)).erase i
    let f₀ := restrictBit f i false
    let f₁ := restrictBit f i true
    (orbSet f₀ = orbSet f₁ ↔ negInput f i ∈ orbT f U) ∧
    (negInput f i ∈ orbT f U ↔ orbT f U = orbSet f) := by
  intro U f₀ f₁
  have h1 : orbSet f₀ = orbSet f₁ ↔ negInput f i ∈ orbT f U := by
    constructor
    · intro heq
      have hf1 : f₁ ∈ orbSet f₀ := heq ▸ mem_orbSet_self f₁
      rw [← orbT_restrictBit_eq_orbSet f i false] at hf1
      obtain ⟨t, ht, htf⟩ := Finset.mem_image.mp hf1
      have hti : t i = false := (Finset.mem_filter.mp ht).2 i (Finset.notMem_erase i _)
      refine Finset.mem_image.mpr ⟨t, ht, ?_⟩
      funext x
      have hx1 : shiftFn f₀ t x = f₁ x := congrFun htf x
      have hx2 : shiftFn f₀ t (fun j => xor (x j) (t j)) = f₁ (fun j => xor (x j) (t j)) :=
        congrFun htf _
      cases hxi : x i
      · have hupd1 : Function.update (fun j => xor (x j) (t j)) i false =
            fun j => xor (x j) (t j) := by
          ext j; by_cases hj : j = i
          · subst hj; simp [hxi, hti]
          · simp [Function.update_of_ne hj]
        have hupd2 : flipBit x i = Function.update x i true := by
          ext j; by_cases hj : j = i
          · subst hj; simp [flipBit, hxi]
          · simp [flipBit, Function.update_of_ne hj]
        change f (fun j => xor (x j) (t j)) = f (flipBit x i)
        rw [hupd2, ← hupd1]
        exact hx1
      · have hcancel : (fun j => xor (xor (x j) (t j)) (t j)) = x := by
          funext j; cases x j <;> cases t j <;> rfl
        simp only [shiftFn, hcancel] at hx2
        have hupd1 : Function.update (fun j => xor (x j) (t j)) i true =
            fun j => xor (x j) (t j) := by
          ext j; by_cases hj : j = i
          · subst hj; simp [hxi, hti]
          · simp [Function.update_of_ne hj]
        have hupd2 : flipBit x i = Function.update x i false := by
          ext j; by_cases hj : j = i
          · subst hj; simp [flipBit, hxi]
          · simp [flipBit, Function.update_of_ne hj]
        change f (fun j => xor (x j) (t j)) = f (flipBit x i)
        rw [hupd2, ← hupd1]
        exact hx2.symm
    · intro hmem
      obtain ⟨t, ht, htf⟩ := Finset.mem_image.mp hmem
      have hti : t i = false := (Finset.mem_filter.mp ht).2 i (Finset.notMem_erase i _)
      have hupd : Function.update t i false = t := by
        ext j; by_cases hj : j = i
        · subst hj; simp [hti]
        · simp [Function.update_of_ne hj]
      have hres := congrArg (fun q => restrictBit q i false) htf
      rw [restrictBit_shiftFn, hti, Bool.xor_false, hupd, restrictBit_negInput] at hres
      exact (orbSet_eq_of_mem ((mem_orbSet_iff f₀ f₁).mpr ⟨t, hres⟩)).symm
  have h2 : negInput f i ∈ orbT f U ↔ orbT f U = orbSet f := by
    constructor
    · intro hmem
      obtain ⟨t₀, ht₀, ht₀_eq⟩ := Finset.mem_image.mp hmem
      ext g
      simp only [orbT, mem_orbSet_iff, Finset.mem_image]
      constructor
      · rintro ⟨s, _, rfl⟩; exact ⟨s, rfl⟩
      · rintro ⟨s, rfl⟩
        by_cases hsi : s i = false
        · refine ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj => ?_⟩, rfl⟩
          have hji : j = i := by
            by_contra hne; exact hj (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)
          subst hji; exact hsi
        · have hst : s i = true := Bool.eq_true_of_not_eq_false hsi
          let s' := Function.update s i false
          have hs'_mem : s' ∈ maskT U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj => by
            have hji : j = i := by
              by_contra hne; exact hj (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)
            subst hji; simp [s']⟩
          have hsplit : s = fun j => xor (basisVec i j) (s' j) := by
            funext j; by_cases hj : j = i
            · subst hj; simp [s', basisVec, hst]
            · simp [s', basisVec, hj]
          refine ⟨fun j => xor (t₀ j) (s' j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj => by
            have h1 := (Finset.mem_filter.mp ht₀).2 j hj
            have h2 := (Finset.mem_filter.mp hs'_mem).2 j hj
            simp [h1, h2]⟩, ?_⟩
          rw [← shiftFn_shiftFn, ht₀_eq, ← shiftFn_basisVec, shiftFn_shiftFn, ← hsplit]
    · intro heq
      rw [heq]
      exact negInput_mem_orbSet (mem_orbSet_self f) i
  exact ⟨h1, h2⟩

/-- When `orbSet f₀ ≠ orbSet f₁`, `orbSet f` is the disjoint union of `orbT f U` and its
`negInput · i` coset, each of size `|orbSet f| / 2`. -/
theorem orbSet_disjoint_split {n : Nat} (f : BoolFn n) (i : Fin n)
    (hne : orbSet (restrictBit f i false) ≠ orbSet (restrictBit f i true)) :
    let U := (Finset.univ : Finset (Fin n)).erase i
    Disjoint (orbT f U) (orbT (negInput f i) U) ∧
    orbSet f = orbT f U ∪ orbT (negInput f i) U ∧
    (orbT (negInput f i) U).card = (orbT f U).card ∧
    (orbSet f).card = 2 * (orbT f U).card := by
  intro U
  have hnot : negInput f i ∉ orbT f U := by
    intro hmem
    exact hne ((orbSet_restrict_eq_iff f i).1.mpr hmem)
  have hcoset : orbT (negInput f i) U = (orbT f U).image (fun g => negInput g i) := by
    ext g
    simp only [orbT, Finset.mem_image]
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨shiftFn f s, ⟨s, hs, rfl⟩, (shiftFn_negInput_comm f s i).symm⟩
    · rintro ⟨h, ⟨s, hs, rfl⟩, rfl⟩
      exact ⟨s, hs, shiftFn_negInput_comm f s i⟩
  have hdisj : Disjoint (orbT f U) (orbT (negInput f i) U) := by
    rw [Finset.disjoint_left]
    intro g hg1 hg2
    obtain ⟨s₁, hs₁, rfl⟩ := Finset.mem_image.mp hg1
    obtain ⟨s₂, hs₂, heq⟩ := Finset.mem_image.mp hg2
    have hshift := congrArg (fun q => shiftFn q s₂) heq
    rw [shiftFn_shiftFn, shiftFn_shiftFn] at hshift
    have hz : (fun j => xor (s₂ j) (s₂ j)) = fun _ => false := by
      funext j; cases s₂ j <;> rfl
    rw [hz, shiftFn_zero] at hshift
    apply hnot
    refine Finset.mem_image.mpr ⟨fun j => xor (s₁ j) (s₂ j),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj => by
        simp [(Finset.mem_filter.mp hs₁).2 j hj, (Finset.mem_filter.mp hs₂).2 j hj]⟩,
      hshift.symm⟩
  have hunion : orbSet f = orbT f U ∪ orbT (negInput f i) U := by
    ext g
    simp only [Finset.mem_union, mem_orbSet_iff, orbT, Finset.mem_image]
    constructor
    · rintro ⟨s, rfl⟩
      by_cases hsi : s i = false
      · left; refine ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj => ?_⟩, rfl⟩
        have hji : j = i := by
          by_contra hne'; exact hj (Finset.mem_erase.mpr ⟨hne', Finset.mem_univ _⟩)
        subst hji; exact hsi
      · have hst : s i = true := Bool.eq_true_of_not_eq_false hsi
        right
        let s' := Function.update s i false
        refine ⟨s', Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj => ?_⟩, ?_⟩
        · have hji : j = i := by
            by_contra hne'; exact hj (Finset.mem_erase.mpr ⟨hne', Finset.mem_univ _⟩)
          subst hji; simp [s']
        · rw [← shiftFn_basisVec, shiftFn_shiftFn]
          congr 1; funext j; by_cases hj : j = i
          · subst hj; simp [s', basisVec, hst]
          · simp [s', basisVec, hj]
    · rintro (⟨s, _, rfl⟩ | ⟨s, _, rfl⟩)
      · exact ⟨s, rfl⟩
      · rw [← shiftFn_basisVec, shiftFn_shiftFn]; exact ⟨_, rfl⟩
  have hcard_eq : (orbT (negInput f i) U).card = (orbT f U).card := by
    rw [hcoset, Finset.card_image_of_injective _ (negInput_injective i)]
  have hcard_tot : (orbSet f).card = 2 * (orbT f U).card := by
    rw [hunion, Finset.card_union_of_disjoint hdisj, hcard_eq]; ring
  exact ⟨hdisj, hunion, hcard_eq, hcard_tot⟩

/-- Fiber sum identity: summing `φ (ρ g)` over `g ∈ orbT h U` equals `u * ∑ k ∈ orbSet (ρ h), φ k`. -/
theorem sum_orbT_restrictBit {n : Nat} {α : Type*} [AddCommMonoid α]
    (f : BoolFn n) (i : Fin n) (b : Bool) (φ : BoolFn n → α) :
    let U := (Finset.univ : Finset (Fin n)).erase i
    let rho : BoolFn n → BoolFn n := fun g => restrictBit g i b
    let u := (orbT f U).card / (orbSet (rho f)).card
    ∑ g ∈ orbT f U, φ (rho g) = u • ∑ k ∈ orbSet (rho f), φ k := by
  intro U rho u
  obtain ⟨himg, _, _, hfib⟩ := orbT_restrict_uniform_fibers f i b
  have hfw := Finset.sum_fiberwise_of_maps_to (s := orbT f U) (t := orbSet (rho f))
    (g := rho) (fun g hg => himg ▸ Finset.mem_image_of_mem _ hg) (fun g => φ (rho g))
  rw [← hfw]
  have heq : ∀ k ∈ orbSet (rho f),
      (∑ g ∈ (orbT f U).filter (fun g => rho g = k), φ (rho g)) = u • φ k := by
    intro k hk
    have hcon : (∑ g ∈ (orbT f U).filter (fun g => rho g = k), φ (rho g)) =
        ∑ _g ∈ (orbT f U).filter (fun g => rho g = k), φ k := by
      refine Finset.sum_congr rfl fun g hg => ?_
      rw [(Finset.mem_filter.mp hg).2]
    rw [hcon, Finset.sum_const, hfib k hk]
  rw [Finset.sum_congr rfl heq, Finset.smul_sum]

/-- **Lemma 5.4 (Orbit Restriction Sum Partition, Exact Nat Copy Counts):**
Decomposes `∑ h ∈ orbSet f, φ (restrictBit h i b)` cleanly into `u * ∑ g ∈ orbSet f₁, φ g`
in Case 1 (`orbSet f₀ = orbSet f₁`) or `u₀ * ∑_{Orb f₀} φ + u₁ * ∑_{Orb f₁} φ` in Case 2. -/
theorem orb_restrict_sum {n : Nat} (f : BoolFn n) (i : Fin n) :
    let f₀ := restrictBit f i false
    let f₁ := restrictBit f i true
    (orbSet f₀ = orbSet f₁ ∧
      let u := (orbSet f).card / (orbSet f₁).card
      0 < u ∧
      (orbSet f).card = u * (orbSet f₀).card ∧
      (orbSet f).card = u * (orbSet f₁).card ∧
      (∀ (φ : BoolFn n → Nat),
        (∑ h ∈ orbSet f, φ (restrictBit h i false) = u * ∑ g ∈ orbSet f₁, φ g) ∧
        (∑ h ∈ orbSet f, φ (restrictBit h i true) = u * ∑ g ∈ orbSet f₁, φ g)) ∧
      (∀ (φ : BoolFn n → ℝ),
        (∑ h ∈ orbSet f, φ (restrictBit h i false) = (u : ℝ) * ∑ g ∈ orbSet f₁, φ g) ∧
        (∑ h ∈ orbSet f, φ (restrictBit h i true) = (u : ℝ) * ∑ g ∈ orbSet f₁, φ g))) ∨
    (orbSet f₀ ≠ orbSet f₁ ∧
      let u₀ := (orbSet f).card / (2 * (orbSet f₀).card)
      let u₁ := (orbSet f).card / (2 * (orbSet f₁).card)
      0 < u₀ ∧ 0 < u₁ ∧
      (orbSet f).card = 2 * u₀ * (orbSet f₀).card ∧
      (orbSet f).card = 2 * u₁ * (orbSet f₁).card ∧
      (∀ (φ : BoolFn n → Nat),
        (∑ h ∈ orbSet f, φ (restrictBit h i false) =
          u₀ * ∑ g ∈ orbSet f₀, φ g + u₁ * ∑ g ∈ orbSet f₁, φ g) ∧
        (∑ h ∈ orbSet f, φ (restrictBit h i true) =
          u₁ * ∑ g ∈ orbSet f₁, φ g + u₀ * ∑ g ∈ orbSet f₀, φ g)) ∧
      (∀ (φ : BoolFn n → ℝ),
        (∑ h ∈ orbSet f, φ (restrictBit h i false) =
          (u₀ : ℝ) * ∑ g ∈ orbSet f₀, φ g + (u₁ : ℝ) * ∑ g ∈ orbSet f₁, φ g) ∧
        (∑ h ∈ orbSet f, φ (restrictBit h i true) =
          (u₁ : ℝ) * ∑ g ∈ orbSet f₁, φ g + (u₀ : ℝ) * ∑ g ∈ orbSet f₀, φ g))) := by
  let f₀ := restrictBit f i false
  let f₁ := restrictBit f i true
  let U := (Finset.univ : Finset (Fin n)).erase i
  by_cases hcase : orbSet f₀ = orbSet f₁
  · left
    have hU : orbT f U = orbSet f := (orbSet_restrict_eq_iff f i).2.mp
      ((orbSet_restrict_eq_iff f i).1.mp hcase)
    obtain ⟨_, hcard1, hpos1, _⟩ := orbT_restrict_uniform_fibers f i true
    obtain ⟨_, hcard0, _, _⟩ := orbT_restrict_uniform_fibers f i false
    dsimp only at hcard1 hpos1 hcard0
    rw [hU] at hcard1 hpos1 hcard0
    refine ⟨hcase, hpos1, ?_, hcard1, fun φ => ?_, fun φ => ?_⟩
    · exact hcard1.trans (congrArg (fun S : Finset (BoolFn n) => _ * S.card) hcase.symm)
    · have s0 := sum_orbT_restrictBit f i false φ
      have s1 := sum_orbT_restrictBit f i true φ
      dsimp only at s0 s1
      rw [hU, hcase] at s0
      rw [hU] at s1
      simpa [nsmul_eq_mul] using ⟨s0, s1⟩
    · have s0 := sum_orbT_restrictBit f i false φ
      have s1 := sum_orbT_restrictBit f i true φ
      dsimp only at s0 s1
      rw [hU, hcase] at s0
      rw [hU] at s1
      rw [nsmul_eq_mul] at s0 s1
      exact ⟨s0, s1⟩
  · right
    obtain ⟨hdisj, hunion, _, hcard_tot⟩ := orbSet_disjoint_split f i hcase
    obtain ⟨_, hcard0, hpos0, _⟩ := orbT_restrict_uniform_fibers f i false
    obtain ⟨_, hcard1, hpos1, _⟩ := orbT_restrict_uniform_fibers f i true
    dsimp only at hcard0 hpos0 hcard1 hpos1
    have hcoset : orbT (negInput f i) U = (orbT f U).image (fun g => negInput g i) := by
      ext g; simp only [orbT, Finset.mem_image]
      constructor
      · rintro ⟨s, hs, rfl⟩; exact ⟨shiftFn f s, ⟨s, hs, rfl⟩, (shiftFn_negInput_comm f s i).symm⟩
      · rintro ⟨h, ⟨s, hs, rfl⟩, rfl⟩; exact ⟨s, hs, shiftFn_negInput_comm f s i⟩
    have hu0_eq : (orbSet f).card / (2 * (orbSet f₀).card) = (orbT f U).card / (orbSet f₀).card := by
      rw [hcard_tot, Nat.mul_div_mul_left _ _ (by omega)]
    have hu1_eq : (orbSet f).card / (2 * (orbSet f₁).card) = (orbT f U).card / (orbSet f₁).card := by
      rw [hcard_tot, Nat.mul_div_mul_left _ _ (by omega)]
    refine ⟨hcase, hu0_eq ▸ hpos0, hu1_eq ▸ hpos1, ?_, ?_, fun φ => ?_, fun φ => ?_⟩
    · have hc0 : (orbT f U).card = ((orbT f U).card / (orbSet f₀).card) * (orbSet f₀).card := hcard0
      rw [hu0_eq, hcard_tot]
      exact (congrArg (2 * ·) hc0).trans (by ring)
    · have hc1 : (orbT f U).card = ((orbT f U).card / (orbSet f₁).card) * (orbSet f₁).card := hcard1
      rw [hu1_eq, hcard_tot]
      exact (congrArg (2 * ·) hc1).trans (by ring)
    · have s0 := sum_orbT_restrictBit f i false φ
      have s1 := sum_orbT_restrictBit f i true φ
      dsimp only at s0 s1
      rw [← hu0_eq] at s0
      rw [← hu1_eq] at s1
      have hflip0 : (∑ h ∈ orbT f U, φ (restrictBit (negInput h i) i false)) =
          ∑ h ∈ orbT f U, φ (restrictBit h i true) := by
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [restrictBit_negInput]; rfl
      have hflip1 : (∑ h ∈ orbT f U, φ (restrictBit (negInput h i) i true)) =
          ∑ h ∈ orbT f U, φ (restrictBit h i false) := by
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [restrictBit_negInput]; rfl
      constructor
      · conv_lhs =>
          rw [hunion, Finset.sum_union hdisj, hcoset,
            Finset.sum_image (fun a _ b _ h => negInput_injective i h)]
        rw [hflip0, s0, s1]
        dsimp only [f₀, f₁]
        simp only [smul_eq_mul]
      · conv_lhs =>
          rw [hunion, Finset.sum_union hdisj, hcoset,
            Finset.sum_image (fun a _ b _ h => negInput_injective i h)]
        rw [hflip1, s0, s1]
        dsimp only [f₀, f₁]
        simp only [smul_eq_mul]
    · have s0 := sum_orbT_restrictBit f i false φ
      have s1 := sum_orbT_restrictBit f i true φ
      dsimp only at s0 s1
      rw [← hu0_eq] at s0
      rw [← hu1_eq] at s1
      have hflip0 : (∑ h ∈ orbT f U, φ (restrictBit (negInput h i) i false)) =
          ∑ h ∈ orbT f U, φ (restrictBit h i true) := by
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [restrictBit_negInput]; rfl
      have hflip1 : (∑ h ∈ orbT f U, φ (restrictBit (negInput h i) i true)) =
          ∑ h ∈ orbT f U, φ (restrictBit h i false) := by
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [restrictBit_negInput]; rfl
      constructor
      · conv_lhs =>
          rw [hunion, Finset.sum_union hdisj, hcoset,
            Finset.sum_image (fun a _ b _ h => negInput_injective i h)]
        rw [hflip0, s0, s1]
        dsimp only [f₀, f₁]
        simp only [nsmul_eq_mul]
      · conv_lhs =>
          rw [hunion, Finset.sum_union hdisj, hcoset,
            Finset.sum_image (fun a _ b _ h => negInput_injective i h)]
        rw [hflip1, s0, s1]
        dsimp only [f₀, f₁]
        simp only [nsmul_eq_mul]

/-- **`[RZ21-E1]` Orbit-Fiber Start-Bit Invariant `c_b(f) := |{h ∈ Orb(f) : h(0^n) = b}|`:**
Replaces the false `|f⁻¹(b)| = u * |f₁⁻¹(b)|` claim in Lemma 5.12. -/
def orbFiberCount {n : Nat} (f : BoolFn n) (b : Bool) : Nat :=
  ((orbSet f).filter fun h => h (fun _ => false) = b).card

/-- **`[RZ21-E1]` Recurrence for `orbFiberCount`:**
In Case 1 (`Orb(f₀) = Orb(f₁)`), `c_b(f) = u * c_b(f₁)`; in Case 2, `c_b(f) = u₀ c_b(f₀) + u₁ c_b(f₁)`. -/
theorem orbFiberCount_split {n : Nat} (f : BoolFn n) (i : Fin n) (b : Bool) :
    let f₀ := restrictBit f i false
    let f₁ := restrictBit f i true
    (orbSet f₀ = orbSet f₁ ∧
      orbFiberCount f b = ((orbSet f).card / (orbSet f₁).card) * orbFiberCount f₁ b) ∨
    (orbSet f₀ ≠ orbSet f₁ ∧
      orbFiberCount f b =
        ((orbSet f).card / (2 * (orbSet f₀).card)) * orbFiberCount f₀ b +
        ((orbSet f).card / (2 * (orbSet f₁).card)) * orbFiberCount f₁ b) := by
  let φ : BoolFn n → Nat := fun g => if g (fun _ => false) = b then 1 else 0
  have hfib_sum : ∀ g : BoolFn n, orbFiberCount g b = ∑ h ∈ orbSet g, φ h := fun g => by
    simp only [orbFiberCount, Finset.card_filter, φ]
  have hres0 : ∀ h : BoolFn n, (restrictBit h i false) (fun _ => false) = h (fun _ => false) := by
    intro h; simp only [restrictBit]
    congr 1; ext j; by_cases hj : j = i <;> simp [hj]
  have hsum_eq : (∑ h ∈ orbSet f, φ (restrictBit h i false)) = orbFiberCount f b := by
    rw [hfib_sum f]
    refine Finset.sum_congr rfl fun h _ => ?_
    simp [φ, hres0]
  rcases orb_restrict_sum f i with ⟨heq, _, _, _, hnat, _⟩ | ⟨hne, _, _, _, _, hnat, _⟩
  · left
    refine ⟨heq, ?_⟩
    rw [← hsum_eq, (hnat φ).1, hfib_sum]
  · right
    refine ⟨hne, ?_⟩
    rw [← hsum_eq, (hnat φ).1, hfib_sum, hfib_sum]

/-- Concrete `n = 2` counterexample demonstrating `[RZ21-E1]`: for `f = x₀ ⊕ x₁`,
`|f⁻¹(true)| = 2 ≠ 1 = u * |f₁⁻¹(true)|`, whereas `orbFiberCount f true = 1 = u * orbFiberCount f₁ true`. -/
theorem rz21_e1_parity2_counterexample :
    let f : BoolFn 2 := fnXor (fnVar ⟨0, by decide⟩) (fnVar ⟨1, by decide⟩)
    let f₁ := restrictBit f ⟨0, by decide⟩ true
    ((Finset.univ.filter fun x : Fin 2 → Bool => f x = true).card = 2) ∧
    ((Finset.univ.filter fun x : Fin 2 → Bool => f₁ x = true).card = 2) ∧
    ((orbSet f).card = 2) ∧ ((orbSet f₁).card = 2) ∧
    (orbFiberCount f true = 1 ∧ orbFiberCount f₁ true = 1) := by
  decide

/-- **Theorem 5.5 (`[RZ21-E4]` Explicit `+ 2` Constant):**
For every `n ≥ 1`, every branching program formal measure `μ : BPMeasure n` (without needing
symmetry), and every `f : BoolFn n`, `∑ g ∈ Orb(f), μ.val g ≤ 2 * |Orb(f)| * (D_avg(f) + 2)`. -/
theorem orbSet_bpMeasure_le {n : Nat} (hn : 1 ≤ n) (μ : BPMeasure n) (f : BoolFn n) :
    ∑ g ∈ orbSet f, μ.val g ≤ 2 * ((orbSet f).card : ℝ) * (dAvg f + 2) := by
  have hconst_orb : ∀ c : BoolFn n, (c = fnZero n ∨ c = fnOne n) → orbSet c = {c} := by
    intro c hc
    ext q; simp only [mem_orbSet_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨s, rfl⟩; funext x; rcases hc with rfl | rfl <;> rfl
    · rintro rfl; exact ⟨fun _ => false, shiftFn_zero _⟩
  have hconst_bd : ∀ c : BoolFn n, (c = fnZero n ∨ c = fnOne n) → dAvg c = 0 →
      ∑ h ∈ orbSet c, μ.val h ≤ 2 * ((orbSet c).card : ℝ) * (dAvg c + 2) := by
    intro c hc hd0
    rw [hd0]
    rcases hc with rfl | rfl
    · have ho : orbSet (fnZero n) = {fnZero n} := hconst_orb _ (Or.inl rfl)
      rw [ho, Finset.sum_singleton, Finset.card_singleton]
      norm_num; exact (bpMeasure_const_le_four hn μ).1
    · have ho : orbSet (fnOne n) = {fnOne n} := hconst_orb _ (Or.inr rfl)
      rw [ho, Finset.sum_singleton, Finset.card_singleton]
      norm_num; exact (bpMeasure_const_le_four hn μ).2
  have hind : ∀ (k : Nat) (S : Finset (Fin n)) (g : BoolFn n),
      S.card ≤ k → DependsOnlyOn g S →
      ∑ h ∈ orbSet g, μ.val h ≤ 2 * ((orbSet g).card : ℝ) * (dAvg g + 2) := by
    intro k
    induction k with
    | zero =>
        intro S g hk hdep
        have hS0 : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
        subst hS0
        have hc := eq_const_of_dependsOnlyOn_empty hdep
        have hd0 : dAvg g = 0 := by
          rcases dAvg_split_on hdep with ⟨_, _, hd⟩ | ⟨i, hi, _⟩
          · exact hd
          · exact absurd hi (Finset.notMem_empty i)
        exact hconst_bd g hc hd0
    | succ k ih =>
        intro S g hk hdep
        rcases dAvg_split_on hdep with ⟨hc, _, hd0⟩ | ⟨i, hiS, _, hdep0, hdep1, _, hd_eq⟩
        · exact hconst_bd g hc hd0
        · have hk' : (S.erase i).card ≤ k := by
            have := Finset.card_erase_lt_of_mem hiS; omega
          let g₀ := restrictBit g i false
          let g₁ := restrictBit g i true
          have ih0 := ih (S.erase i) g₀ hk' hdep0
          have ih1 := ih (S.erase i) g₁ hk' hdep1
          have hdouble : 2 * (∑ h ∈ orbSet g, μ.val h) =
              ∑ h ∈ orbSet g, (μ.val h + μ.val (negInput h i)) := by
            have hinv : ∑ h ∈ orbSet g, μ.val (negInput h i) = ∑ h ∈ orbSet g, μ.val h := by
              refine Finset.sum_bij (fun h _ => negInput h i) ?_ ?_ ?_ ?_
              · intro h hh; exact negInput_mem_orbSet hh i
              · intro h₁ _ h₂ _ heq; exact negInput_injective i heq
              · intro h hh; exact ⟨negInput h i, negInput_mem_orbSet hh i, negInput_negInput h i⟩
              · intro _ _; rfl
            rw [Finset.sum_add_distrib, hinv]; ring
          have hpair_sum : ∑ h ∈ orbSet g, (μ.val h + μ.val (negInput h i)) ≤
              ∑ h ∈ orbSet g, μ.val (restrictBit h i false) +
              ∑ h ∈ orbSet g, μ.val (restrictBit h i true) +
              4 * ((orbSet g).card : ℝ) := by
            have hpt : ∀ h ∈ orbSet g, μ.val h + μ.val (negInput h i) ≤
                μ.val (restrictBit h i false) + μ.val (restrictBit h i true) + 4 :=
              fun h _ => bpMeasure_pair_negInput_le μ h i
            calc ∑ h ∈ orbSet g, (μ.val h + μ.val (negInput h i))
                ≤ ∑ h ∈ orbSet g, (μ.val (restrictBit h i false) +
                    μ.val (restrictBit h i true) + 4) := Finset.sum_le_sum hpt
              _ = _ := by
                  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
                  ring
          rcases orb_restrict_sum g i with
            ⟨heq01, _, _, hcard1, _, hreal⟩ | ⟨_, _, _, hcard0, hcard1, _, hreal⟩
          · have hreal_eq := hreal μ.val
            have hd01 : dAvg g₀ = dAvg g₁ := dAvg_mem_orbSet (heq01 ▸ mem_orbSet_self g₀)
            have hcard1R : ((orbSet g).card : ℝ) =
                (((orbSet g).card / (orbSet g₁).card : Nat) : ℝ) * ((orbSet g₁).card : ℝ) := by
              exact_mod_cast hcard1
            rw [hd01] at hd_eq
            have h1 : 2 * (∑ h ∈ orbSet g, μ.val h) ≤ 4 * ((orbSet g).card : ℝ) * (dAvg g₁ + 3) := by
              have hle := hdouble ▸ hpair_sum
              rw [hreal_eq.1, hreal_eq.2] at hle
              have hmul : 2 * (((orbSet g).card / (orbSet g₁).card : Nat) : ℝ) *
                  (2 * ((orbSet g₁).card : ℝ) * (dAvg g₁ + 2)) =
                  4 * ((orbSet g).card : ℝ) * (dAvg g₁ + 2) := by
                calc 2 * (((orbSet g).card / (orbSet g₁).card : Nat) : ℝ) *
                      (2 * ((orbSet g₁).card : ℝ) * (dAvg g₁ + 2))
                    = 4 * ((((orbSet g).card / (orbSet g₁).card : Nat) : ℝ) *
                        ((orbSet g₁).card : ℝ)) * (dAvg g₁ + 2) := by ring
                  _ = 4 * ((orbSet g).card : ℝ) * (dAvg g₁ + 2) := by rw [← hcard1R]
              have hu_nn : (0 : ℝ) ≤ (((orbSet g).card / (orbSet g₁).card : Nat) : ℝ) :=
                Nat.cast_nonneg _
              nlinarith
            rw [hd_eq]; linarith
          · have hreal_eq := hreal μ.val
            have hcard0R : ((orbSet g).card : ℝ) =
                2 * (((orbSet g).card / (2 * (orbSet g₀).card) : Nat) : ℝ) *
                  ((orbSet g₀).card : ℝ) := by exact_mod_cast hcard0
            have hcard1R : ((orbSet g).card : ℝ) =
                2 * (((orbSet g).card / (2 * (orbSet g₁).card) : Nat) : ℝ) *
                  ((orbSet g₁).card : ℝ) := by exact_mod_cast hcard1
            have hle := hdouble ▸ hpair_sum
            rw [hreal_eq.1, hreal_eq.2] at hle
            have hm0 : 2 * (((orbSet g).card / (2 * (orbSet g₀).card) : Nat) : ℝ) *
                ((orbSet g₀).card : ℝ) = ((orbSet g).card : ℝ) := hcard0R.symm
            have hm1 : 2 * (((orbSet g).card / (2 * (orbSet g₁).card) : Nat) : ℝ) *
                ((orbSet g₁).card : ℝ) = ((orbSet g).card : ℝ) := hcard1R.symm
            have h0_nn : (0 : ℝ) ≤ (((orbSet g).card / (2 * (orbSet g₀).card) : Nat) : ℝ) :=
              Nat.cast_nonneg _
            have h1_nn : (0 : ℝ) ≤ (((orbSet g).card / (2 * (orbSet g₁).card) : Nat) : ℝ) :=
              Nat.cast_nonneg _
            have hbd0 : (((orbSet g).card / (2 * (orbSet g₀).card) : Nat) : ℝ) * ∑ h ∈ orbSet g₀, μ.val h ≤
                (((orbSet g).card / (2 * (orbSet g₀).card) : Nat) : ℝ) *
                  (2 * ((orbSet g₀).card : ℝ) * (dAvg g₀ + 2)) := mul_le_mul_of_nonneg_left ih0 h0_nn
            have hbd1 : (((orbSet g).card / (2 * (orbSet g₁).card) : Nat) : ℝ) * ∑ h ∈ orbSet g₁, μ.val h ≤
                (((orbSet g).card / (2 * (orbSet g₁).card) : Nat) : ℝ) *
                  (2 * ((orbSet g₁).card : ℝ) * (dAvg g₁ + 2)) := mul_le_mul_of_nonneg_left ih1 h1_nn
            have hprod0 : (((orbSet g).card / (2 * (orbSet g₀).card) : Nat) : ℝ) *
                (2 * ((orbSet g₀).card : ℝ) * (dAvg g₀ + 2)) =
                ((orbSet g).card : ℝ) * (dAvg g₀ + 2) := by
              calc (((orbSet g).card / (2 * (orbSet g₀).card) : Nat) : ℝ) *
                    (2 * ((orbSet g₀).card : ℝ) * (dAvg g₀ + 2))
                  = (2 * (((orbSet g).card / (2 * (orbSet g₀).card) : Nat) : ℝ) *
                      ((orbSet g₀).card : ℝ)) * (dAvg g₀ + 2) := by ring
                _ = ((orbSet g).card : ℝ) * (dAvg g₀ + 2) := by rw [← hcard0R]
            have hprod1 : (((orbSet g).card / (2 * (orbSet g₁).card) : Nat) : ℝ) *
                (2 * ((orbSet g₁).card : ℝ) * (dAvg g₁ + 2)) =
                ((orbSet g).card : ℝ) * (dAvg g₁ + 2) := by
              calc (((orbSet g).card / (2 * (orbSet g₁).card) : Nat) : ℝ) *
                    (2 * ((orbSet g₁).card : ℝ) * (dAvg g₁ + 2))
                  = (2 * (((orbSet g).card / (2 * (orbSet g₁).card) : Nat) : ℝ) *
                      ((orbSet g₁).card : ℝ)) * (dAvg g₁ + 2) := by ring
                _ = ((orbSet g).card : ℝ) * (dAvg g₁ + 2) := by rw [← hcard1R]
            rw [hd_eq]; linarith
  exact hind n Finset.univ f (by simp) (dependsOnlyOn_univ f)

/-! ## Section 2: XOR Orbit Partition (`Theorem 5.7`, `[RZ21-E3]`), Span (`Lemma 5.8`), & ANF Bound -/

/-- **Lemma 5.6 (Unique XOR Complement):**
For any `f g : BoolFn n`, `h := fnXor g f` is the unique Boolean function satisfying `fnXor h f = g`. -/
theorem unique_xor_complement {n : Nat} (f g : BoolFn n) :
    ∃! h : BoolFn n, fnXor h f = g := by
  refine ⟨fnXor g f, ?_, fun h' hh => ?_⟩
  · funext x; simp [fnXor]
  · funext x
    have hx := congrFun hh x
    simp only [fnXor] at hx ⊢
    cases a : h' x <;> cases b : f x <;> cases c : g x <;> simp_all

/-- **`[RZ21-E3]` Repair (`XOR` vs `XNOR`):** `(¬x ∧ y) ∨ (x ∧ ¬y)` equals `x ⊕ y` for all `x, y`. -/
theorem xor_eq_disj_conj_neg (x y : Bool) : ((!x && y) || (x && !y)) = xor x y := by
  cases x <;> cases y <;> rfl

/-- Four-element Klein-four `ℤ₂ × ℤ₂` block `{g, ¬g, g ⊕ f, ¬(g ⊕ f)}` generated by `fnNot` and `⊕ f`. -/
def kleinBlock {n : Nat} (f g : BoolFn n) : Finset (BoolFn n) :=
  {g, fnNot g, fnXor g f, fnNot (fnXor g f)}

private theorem fnXor_ne_left_of_ne_zero {n : Nat} {f : BoolFn n} (hf0 : f ≠ fnZero n)
    (g : BoolFn n) : g ≠ fnXor g f := fun h => hf0 <| funext fun x => by
  have hx := congrFun h x; simp only [fnXor, fnZero] at hx ⊢; revert hx; cases g x <;> cases f x <;> decide

private theorem fnXor_ne_not_of_ne_one {n : Nat} {f : BoolFn n} (hf1 : f ≠ fnOne n)
    (g : BoolFn n) : g ≠ fnNot (fnXor g f) := fun h => hf1 <| funext fun x => by
  have hx := congrFun h x; simp only [fnNot, fnXor, fnOne] at hx ⊢; revert hx; cases g x <;> cases f x <;> decide

private theorem fnNot_ne_fnXor_of_ne_one {n : Nat} {f : BoolFn n} (hf1 : f ≠ fnOne n)
    (g : BoolFn n) : fnNot g ≠ fnXor g f := fun h => hf1 <| funext fun x => by
  have hx := congrFun h x; simp only [fnNot, fnXor, fnOne] at hx ⊢; revert hx; cases g x <;> cases f x <;> decide

private theorem fnNot_ne_not_fnXor_of_ne_zero {n : Nat} {f : BoolFn n} (hf0 : f ≠ fnZero n)
    (g : BoolFn n) : fnNot g ≠ fnNot (fnXor g f) := fun h => hf0 <| funext fun x => by
  have hx := congrFun h x; simp only [fnNot, fnXor, fnZero] at hx ⊢; revert hx; cases g x <;> cases f x <;> decide

private theorem fn_ne_fnNot {n : Nat} (g : BoolFn n) : g ≠ fnNot g := fun h => by
  have := congrFun h (fun _ => false); simp [fnNot] at this

/-- When `f ≠ fnZero n` and `f ≠ fnOne n`, every Klein-four block has exact cardinality `4`. -/
theorem kleinBlock_card {n : Nat} {f : BoolFn n} (hf0 : f ≠ fnZero n) (hf1 : f ≠ fnOne n)
    (g : BoolFn n) : (kleinBlock f g).card = 4 := by
  rw [kleinBlock, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [fn_ne_fnNot (fnXor g f)]
  · simp [fnNot_ne_fnXor_of_ne_one hf1 g, fnNot_ne_not_fnXor_of_ne_zero hf0 g]
  · simp [fn_ne_fnNot g, fnXor_ne_left_of_ne_zero hf0 g, fnXor_ne_not_of_ne_one hf1 g]

/-- Sum bound across one `4`-element Klein-four block for any `CCMeasure n`. -/
theorem ccMeasure_kleinBlock_ge {n : Nat} (μ : CCMeasure n) (f g : BoolFn n) :
    μ.val f ≤ ∑ h ∈ kleinBlock f g, μ.val h := by
  have h1 : ∀ a b : BoolFn n, μ.val (fnAnd a b) ≤ μ.val a + μ.val b := fun a b => by
    linarith [μ.submod a b, μ.nonneg (fnOr a b)]
  have h2 : ∀ a b : BoolFn n, μ.val (fnOr a b) ≤ μ.val a + μ.val b := fun a b => by
    linarith [μ.submod a b, μ.nonneg (fnAnd a b)]
  have hsub2 : ∀ c : BoolFn n, μ.val g + μ.val (fnNot g) ≤ ∑ h ∈ kleinBlock c g, μ.val h := fun c => by
    have hsub : {g, fnNot g} ⊆ kleinBlock c g := fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [kleinBlock]
    have hs := Finset.sum_le_sum_of_subset_of_nonneg hsub fun h _ _ => μ.nonneg h
    rwa [Finset.sum_pair (fn_ne_fnNot g)] at hs
  by_cases hf0 : f = fnZero n
  · subst hf0
    have hx : fnZero n = fnAnd g (fnNot g) := by funext x; simp [fnZero, fnAnd, fnNot]
    have hbd := h1 g (fnNot g); rw [← hx] at hbd; linarith [hsub2 (fnZero n)]
  · by_cases hf1 : f = fnOne n
    · subst hf1
      have hx : fnOne n = fnOr g (fnNot g) := by funext x; simp [fnOne, fnOr, fnNot]
      have hbd := h2 g (fnNot g); rw [← hx] at hbd; linarith [hsub2 (fnOne n)]
    · have hfxor : f = fnOr (fnAnd (fnNot g) (fnXor g f)) (fnAnd g (fnNot (fnXor g f))) := by
        funext x; simp only [fnOr, fnAnd, fnNot, fnXor]; rw [xor_eq_disj_conj_neg]
        cases g x <;> cases f x <;> rfl
      have hle4 : μ.val f ≤ μ.val g + μ.val (fnNot g) + μ.val (fnXor g f) + μ.val (fnNot (fnXor g f)) := by
        conv_lhs => rw [hfxor]
        linarith [h2 (fnAnd (fnNot g) (fnXor g f)) (fnAnd g (fnNot (fnXor g f))),
          h1 (fnNot g) (fnXor g f), h1 g (fnNot (fnXor g f))]
      rw [kleinBlock, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
      · linarith
      · simp [fn_ne_fnNot (fnXor g f)]
      · simp [fnNot_ne_fnXor_of_ne_one hf1 g, fnNot_ne_not_fnXor_of_ne_zero hf0 g]
      · simp [fn_ne_fnNot g, fnXor_ne_left_of_ne_zero hf0 g, fnXor_ne_not_of_ne_one hf1 g]

/-- **Theorem 5.7 (`[RZ21-E3]` Repair + Orbit Partition):**
For any `n ≥ 1`, `f ∉ {fnZero n, fnOne n}`, any `H : Finset (BoolFn n)` closed under `⊕ f`,
`shiftFn`, and `fnNot`, and any comparator measure `μ : CCMeasure n`,
`(|H| : ℝ) * μ.val f ≤ 8 * ∑ g ∈ orbs, |Orb(g)| * (D_avg(g) + 2)` for any orbit partition of `H`. -/
theorem ccMeasure_xor_orbit_le {n : Nat} (hn : 1 ≤ n) (μ : CCMeasure n) {f : BoolFn n}
    (hf0 : f ≠ fnZero n) (hf1 : f ≠ fnOne n) (H : Finset (BoolFn n))
    (hH_xor : ∀ g ∈ H, fnXor g f ∈ H) (hH_not : ∀ g ∈ H, fnNot g ∈ H)
    (hH_shift : ∀ g ∈ H, ∀ s : Fin n → Bool, shiftFn g s ∈ H) :
    ((H.card : ℝ) * μ.val f ≤ 4 * ∑ h ∈ H, μ.val h) ∧
    (∀ reps : Finset (BoolFn n),
      (∀ r ∈ reps, r ∈ H) →
      (∀ h ∈ H, ∃! r ∈ reps, h ∈ orbSet r) →
      (H.card : ℝ) * μ.val f ≤ 8 * ∑ r ∈ reps, ((orbSet r).card : ℝ) * (dAvg r + 2)) := by
  have hclosed : ∀ g ∈ H, kleinBlock f g ⊆ H := by
    intro g hg h hh
    simp only [kleinBlock, Finset.mem_insert, Finset.mem_singleton] at hh
    rcases hh with rfl | rfl | rfl | rfl
    · exact hg
    · exact hH_not g hg
    · exact hH_xor g hg
    · exact hH_not _ (hH_xor g hg)
  have hk_not : ∀ g h : BoolFn n, h ∈ kleinBlock f g → fnNot h ∈ kleinBlock f g := by
    intro g h hh
    simp only [kleinBlock, Finset.mem_insert, Finset.mem_singleton] at hh ⊢
    rcases hh with rfl | rfl | rfl | rfl
    · right; left; rfl
    · left; exact fnNot_fnNot g
    · right; right; right; rfl
    · right; right; left; exact fnNot_fnNot (fnXor g f)
  have hk_xor : ∀ g h : BoolFn n, h ∈ kleinBlock f g → fnXor h f ∈ kleinBlock f g := by
    intro g h hh
    simp only [kleinBlock, Finset.mem_insert, Finset.mem_singleton] at hh ⊢
    rcases hh with rfl | rfl | rfl | rfl
    · right; right; left; rfl
    · right; right; right; funext w; simp [fnNot, fnXor]
    · left; funext w; simp [fnXor]
    · right; left; funext w; simp [fnNot, fnXor]
  have hk_sub : ∀ a b : BoolFn n, a ∈ kleinBlock f b → kleinBlock f a ⊆ kleinBlock f b := by
    intro a b hab z hz
    simp only [kleinBlock, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact hab
    · exact hk_not b a hab
    · exact hk_xor b a hab
    · exact hk_not b _ (hk_xor b a hab)
  have hk_eq : ∀ g y : BoolFn n, y ∈ kleinBlock f g → kleinBlock f y = kleinBlock f g := by
    intro g y hy
    have hsym : g ∈ kleinBlock f y := by
      simp only [kleinBlock, Finset.mem_insert, Finset.mem_singleton] at hy ⊢
      rcases hy with rfl | rfl | rfl | rfl
      · left; rfl
      · right; left; exact (fnNot_fnNot g).symm
      · right; right; left; funext w; simp [fnXor]
      · right; right; right; funext w; simp [fnNot, fnXor]
    exact Finset.Subset.antisymm (hk_sub y g hy) (hk_sub g y hsym)
  have hpart : ∀ g₁ ∈ H, ∀ g₂ ∈ H,
      kleinBlock f g₁ = kleinBlock f g₂ ∨ Disjoint (kleinBlock f g₁) (kleinBlock f g₂) := by
    intro g₁ _ g₂ _
    by_cases hov : ∃ x, x ∈ kleinBlock f g₁ ∧ x ∈ kleinBlock f g₂
    · left; obtain ⟨x, hx1, hx2⟩ := hov; exact (hk_eq g₁ x hx1).symm.trans (hk_eq g₂ x hx2)
    · right; rw [Finset.disjoint_left]; intro x hx1 hx2; exact hov ⟨x, hx1, hx2⟩
  let blocks : Finset (Finset (BoolFn n)) := H.image (kleinBlock f)
  have hH_eq_biUnion : H = blocks.biUnion id := by
    ext x
    simp only [blocks, Finset.mem_biUnion, Finset.mem_image, id_eq]
    constructor
    · intro hx; exact ⟨kleinBlock f x, ⟨x, hx, rfl⟩, by simp [kleinBlock]⟩
    · rintro ⟨B, ⟨g, hg, rfl⟩, hx⟩; exact hclosed g hg hx
  have hdisj_b : (blocks : Set (Finset (BoolFn n))).PairwiseDisjoint id := by
    rintro B₁ hB₁ B₂ hB₂ hne
    obtain ⟨g₁, hg₁, rfl⟩ := Finset.mem_image.mp hB₁
    obtain ⟨g₂, hg₂, rfl⟩ := Finset.mem_image.mp hB₂
    rcases hpart g₁ hg₁ g₂ hg₂ with heq | hd
    · exact absurd heq hne
    · exact hd
  have hcard_H : H.card = ∑ B ∈ blocks, B.card := by
    conv_lhs => rw [hH_eq_biUnion]
    exact Finset.card_biUnion hdisj_b
  have hblock_card : ∀ B ∈ blocks, B.card = 4 := by
    intro B hB
    obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hB
    exact kleinBlock_card hf0 hf1 g
  have hcard_blocks : H.card = 4 * blocks.card := by
    rw [hcard_H, Finset.sum_congr rfl hblock_card, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  have hsum_H : ∑ h ∈ H, μ.val h = ∑ B ∈ blocks, ∑ h ∈ B, μ.val h := by
    conv_lhs => rw [hH_eq_biUnion]
    exact Finset.sum_biUnion hdisj_b
  have hsum_ge : (blocks.card : ℝ) * μ.val f ≤ ∑ h ∈ H, μ.val h := by
    rw [hsum_H]
    have hpt : ∀ B ∈ blocks, μ.val f ≤ ∑ h ∈ B, μ.val h := by
      intro B hB
      obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hB
      exact ccMeasure_kleinBlock_ge μ f g
    calc (blocks.card : ℝ) * μ.val f = ∑ _B ∈ blocks, μ.val f := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ B ∈ blocks, ∑ h ∈ B, μ.val h := Finset.sum_le_sum hpt
  have hcardR : (H.card : ℝ) = 4 * (blocks.card : ℝ) := by exact_mod_cast hcard_blocks
  have hmain1 : (H.card : ℝ) * μ.val f ≤ 4 * ∑ h ∈ H, μ.val h := by
    rw [hcardR]; linarith
  refine ⟨hmain1, fun reps hreps_sub huniq => ?_⟩
  have hH_orb : H = reps.biUnion orbSet := by
    ext h
    simp only [Finset.mem_biUnion]
    constructor
    · intro hh
      obtain ⟨r, hr1, hr2⟩ := (huniq h hh).exists
      exact ⟨r, hr1, hr2⟩
    · rintro ⟨r, hr, hhr⟩
      obtain ⟨s, rfl⟩ := (mem_orbSet_iff r h).mp hhr
      exact hH_shift r (hreps_sub r hr) s
  have hdisj_orb : (reps : Set (BoolFn n)).PairwiseDisjoint orbSet := by
    rintro r₁ hr₁ r₂ hr₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro h hh1 hh2
    have hhH : h ∈ H := by
      rw [hH_orb]; exact Finset.mem_biUnion.mpr ⟨r₁, hr₁, hh1⟩
    have u1 := (huniq h hhH).unique ⟨hr₁, hh1⟩ ⟨hr₂, hh2⟩
    exact hne u1
  have hsum_orb : ∑ h ∈ H, μ.val h = ∑ r ∈ reps, ∑ h ∈ orbSet r, μ.val h := by
    conv_lhs => rw [hH_orb]
    exact Finset.sum_biUnion hdisj_orb
  have horb_ub : ∑ r ∈ reps, ∑ h ∈ orbSet r, μ.val h ≤
      ∑ r ∈ reps, 2 * ((orbSet r).card : ℝ) * (dAvg r + 2) :=
    Finset.sum_le_sum fun r _ => orbSet_bpMeasure_le hn μ.toBPMeasure r
  have hfact : (∑ r ∈ reps, 2 * ((orbSet r).card : ℝ) * (dAvg r + 2)) =
      2 * ∑ r ∈ reps, ((orbSet r).card : ℝ) * (dAvg r + 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => by ring
  linarith [hmain1, hsum_orb ▸ horb_ub, hfact]

/-- Corollary of Theorem 5.7 specialized to `SubmodularMeasure n`. -/
theorem submodular_xor_orbit_le {n : Nat} (hn : 1 ≤ n) (μ : SubmodularMeasure n) {f : BoolFn n}
    (hf0 : f ≠ fnZero n) (hf1 : f ≠ fnOne n) (H : Finset (BoolFn n))
    (hH_xor : ∀ g ∈ H, fnXor g f ∈ H) (hH_not : ∀ g ∈ H, fnNot g ∈ H)
    (hH_shift : ∀ g ∈ H, ∀ s : Fin n → Bool, shiftFn g s ∈ H) :
    ∀ reps : Finset (BoolFn n),
      (∀ r ∈ reps, r ∈ H) →
      (∀ h ∈ H, ∃! r ∈ reps, h ∈ orbSet r) →
      (H.card : ℝ) * μ.val f ≤ 8 * ∑ r ∈ reps, ((orbSet r).card : ℝ) * (dAvg r + 2) :=
  (ccMeasure_xor_orbit_le hn (submodularToCCMeasure μ) hf0 hf1 H hH_xor hH_not hH_shift).2

/-- Embed `Bool` into `ZMod 2`: `false ↦ 0`, `true ↦ 1`. -/
def boolToZ2 (b : Bool) : ZMod 2 := if b then 1 else 0

/-- `boolToZ2 false = 0`. -/
@[simp] theorem boolToZ2_false : boolToZ2 false = 0 := rfl
/-- `boolToZ2 true = 1`. -/
@[simp] theorem boolToZ2_true : boolToZ2 true = 1 := rfl

/-- `boolToZ2` maps Boolean `xor` to addition in `ZMod 2`. -/
@[simp] theorem boolToZ2_xor (a b : Bool) : boolToZ2 (xor a b) = boolToZ2 a + boolToZ2 b := by
  cases a <;> cases b <;> decide

/-- `boolToZ2 (decide (z = 1)) = z` for every `z : ZMod 2`. -/
@[simp] theorem boolToZ2_decide_eq_one (z : ZMod 2) : boolToZ2 (decide (z = 1)) = z := by
  fin_cases z <;> rfl

/-- `boolToZ2` is injective. -/
theorem boolToZ2_injective : Function.Injective boolToZ2 := by
  intro a b h; cases a <;> cases b <;> simp_all [boolToZ2]

/-- Pointwise `𝔽₂`-sum of a finite subset `T : Finset (BoolFn n)`. -/
def xorSet {n : Nat} (T : Finset (BoolFn n)) : BoolFn n :=
  fun x => decide ((∑ g ∈ T, boolToZ2 (g x)) = 1)

/-- Empty `xorSet` is `fnZero n`. -/
@[simp] theorem xorSet_empty (n : Nat) : xorSet (∅ : Finset (BoolFn n)) = fnZero n := by
  funext x; simp [xorSet, fnZero]

/-- Singleton `xorSet {g}` is `g`. -/
@[simp] theorem xorSet_singleton {n : Nat} (g : BoolFn n) : xorSet {g} = g := by
  funext x; simp [xorSet]
  cases g x <;> decide

/-- `xorSet` converts symmetric difference to `fnXor`. -/
theorem fnXor_xorSet {n : Nat} (A B : Finset (BoolFn n)) :
    fnXor (xorSet A) (xorSet B) = xorSet (symmDiff A B) := by
  apply funext; intro x
  apply boolToZ2_injective
  simp only [fnXor, xorSet, boolToZ2_xor, boolToZ2_decide_eq_one]
  have hdecomp : ∀ S : Finset (BoolFn n),
      (∑ g ∈ S, boolToZ2 (g x)) =
        (∑ g ∈ S \ (A ∩ B), boolToZ2 (g x)) + ∑ g ∈ S ∩ (A ∩ B), boolToZ2 (g x) := fun S => by
    have hsd : (∑ g ∈ S \ (S ∩ (A ∩ B)), boolToZ2 (g x)) +
        ∑ g ∈ S ∩ (A ∩ B), boolToZ2 (g x) = ∑ g ∈ S, boolToZ2 (g x) :=
      Finset.sum_sdiff Finset.inter_subset_left
    have hs_eq : S \ (S ∩ (A ∩ B)) = S \ (A ∩ B) := by
      ext g; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
    rw [hs_eq] at hsd
    exact hsd.symm
  have h1 := hdecomp A
  have h2 := hdecomp B
  have hi1 : A ∩ (A ∩ B) = A ∩ B := Finset.inter_eq_right.mpr Finset.inter_subset_left
  have hi2 : B ∩ (A ∩ B) = A ∩ B := Finset.inter_eq_right.mpr Finset.inter_subset_right
  have hu : symmDiff A B = (A \ (A ∩ B)) ∪ (B \ (A ∩ B)) := by
    ext g; simp only [symmDiff_def, Finset.sup_eq_union, Finset.mem_union, Finset.mem_sdiff,
      Finset.mem_inter]; tauto
  have hdj : Disjoint (A \ (A ∩ B)) (B \ (A ∩ B)) := by
    rw [Finset.disjoint_left]; intro g hg1 hg2
    simp only [Finset.mem_sdiff, Finset.mem_inter] at hg1 hg2; tauto
  rw [hu, Finset.sum_union hdj]
  rw [hi1] at h1; rw [hi2] at h2
  rw [h1, h2]
  have h2z : ∀ z : ZMod 2, z + z = 0 := fun z => by fin_cases z <;> decide
  calc (∑ g ∈ A \ (A ∩ B), boolToZ2 (g x)) + (∑ g ∈ A ∩ B, boolToZ2 (g x)) +
        ((∑ g ∈ B \ (A ∩ B), boolToZ2 (g x)) + (∑ g ∈ A ∩ B, boolToZ2 (g x)))
      = (∑ g ∈ A \ (A ∩ B), boolToZ2 (g x)) + (∑ g ∈ B \ (A ∩ B), boolToZ2 (g x)) +
        (∑ g ∈ A ∩ B, (boolToZ2 (g x) + boolToZ2 (g x))) := by
          rw [Finset.sum_add_distrib]; ring
    _ = (∑ g ∈ A \ (A ∩ B), boolToZ2 (g x)) + (∑ g ∈ B \ (A ∩ B), boolToZ2 (g x)) + 0 := by
          congr 1; exact Finset.sum_eq_zero fun g _ => h2z _
    _ = _ := by rw [add_zero]

/-- `shiftFn (xorSet T) s` equals `xorSet (T.image (fun g => shiftFn g s))`. -/
theorem shiftFn_xorSet {n : Nat} (T : Finset (BoolFn n)) (s : Fin n → Bool) :
    shiftFn (xorSet T) s = xorSet (T.image fun g => shiftFn g s) := by
  funext x
  apply boolToZ2_injective
  simp only [shiftFn, xorSet, boolToZ2_decide_eq_one]
  symm
  refine Finset.sum_image fun a _ b _ heq => ?_
  have := congrArg (fun q => shiftFn q s) heq
  rw [shiftFn_shiftFn, shiftFn_shiftFn] at this
  have hz : (fun j => xor (s j) (s j)) = fun _ => false := by funext j; cases s j <;> rfl
  simpa [hz, shiftFn_zero] using this

/-- `𝔽₂`-linear span of a finite family `S : Finset (BoolFn n)`. -/
def spanF2 {n : Nat} (S : Finset (BoolFn n)) : Finset (BoolFn n) :=
  S.powerset.image xorSet

/-- Basic closure properties of `spanF2 S`. -/
theorem subset_spanF2 {n : Nat} (S : Finset (BoolFn n)) : S ⊆ spanF2 S := fun g hg =>
  Finset.mem_image.mpr ⟨{g}, Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hg),
    xorSet_singleton g⟩

/-- Empty subset yields `fnZero n` under `spanF2`. -/
theorem zero_mem_spanF2 {n : Nat} (S : Finset (BoolFn n)) : fnZero n ∈ spanF2 S :=
  Finset.mem_image.mpr ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _), xorSet_empty n⟩

/-- `spanF2 S` is closed under pointwise `fnXor`. -/
theorem fnXor_mem_spanF2 {n : Nat} {S : Finset (BoolFn n)} {a b : BoolFn n}
    (ha : a ∈ spanF2 S) (hb : b ∈ spanF2 S) : fnXor a b ∈ spanF2 S := by
  obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hb
  rw [fnXor_xorSet]
  exact Finset.mem_image.mpr ⟨symmDiff A B, Finset.mem_powerset.mpr fun g hg => by
    simp only [symmDiff_def, Finset.sup_eq_union, Finset.mem_union, Finset.mem_sdiff] at hg
    rcases hg with ⟨hgA, _⟩ | ⟨hgB, _⟩
    · exact Finset.mem_powerset.mp hA hgA
    · exact Finset.mem_powerset.mp hB hgB, rfl⟩

/-- Monotonicity of `spanF2` with respect to `⊆`. -/
theorem spanF2_mono {n : Nat} {S₁ S₂ : Finset (BoolFn n)} (hsub : S₁ ⊆ S₂) :
    spanF2 S₁ ⊆ spanF2 S₂ := by
  intro g hg
  obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hg
  exact Finset.mem_image.mpr ⟨A, Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hA).trans hsub), rfl⟩

/-- `spanF2 (orbSet f)` is closed under `shiftFn`, `negInput`, and `fnXor · f`. -/
theorem spanOrb_shift_closed {n : Nat} {f g : BoolFn n} (hg : g ∈ spanF2 (orbSet f))
    (s : Fin n → Bool) : shiftFn g s ∈ spanF2 (orbSet f) := by
  obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hg
  rw [shiftFn_xorSet]
  exact Finset.mem_image.mpr ⟨_, Finset.mem_powerset.mpr fun h hh => by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hh
    exact shiftFn_mem_orbSet (Finset.mem_powerset.mp hT ha) s, rfl⟩

/-- `spanF2 (orbSet f)` is closed under single-variable negation `negInput`. -/
theorem spanOrb_negInput_closed {n : Nat} {f g : BoolFn n} (hg : g ∈ spanF2 (orbSet f))
    (i : Fin n) : negInput g i ∈ spanF2 (orbSet f) := by
  rw [← shiftFn_basisVec]; exact spanOrb_shift_closed hg _

private theorem xorSet_mem_spanF2_of_forall {n : Nat} {S : Finset (BoolFn n)} :
    ∀ (T : Finset (BoolFn n)), (∀ a ∈ T, a ∈ spanF2 S) → xorSet T ∈ spanF2 S := by
  intro T
  induction T using Finset.induction_on with
  | empty => intro _; rw [xorSet_empty]; exact zero_mem_spanF2 S
  | @insert a A ha ih =>
      intro hsub
      have ha_mem := hsub a (Finset.mem_insert_self a A)
      have hA_mem := ih fun x hx => hsub x (Finset.mem_insert_of_mem hx)
      have hu : insert a A = symmDiff {a} A := by
        ext z
        simp only [symmDiff_def, Finset.sup_eq_union, Finset.mem_union, Finset.mem_sdiff,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (rfl | hzA)
          · left; exact ⟨rfl, ha⟩
          · right; exact ⟨hzA, fun h => ha (h ▸ hzA)⟩
        · rintro (⟨rfl, _⟩ | ⟨hzA, _⟩)
          · left; rfl
          · right; exact hzA
      rw [hu, ← fnXor_xorSet, xorSet_singleton]
      exact fnXor_mem_spanF2 ha_mem hA_mem

/-- **Lemma 5.8:** For every `f ≠ fnZero n`, `fnOne n ∈ spanF2 (orbSet f)`, and hence
`spanF2 (orbSet f)` is closed under `fnXor · f`, `shiftFn`, and `fnNot`. -/
theorem one_mem_spanOrb {n : Nat} {f : BoolFn n} (hf0 : f ≠ fnZero n) :
    fnOne n ∈ spanF2 (orbSet f) := by
  have hind : ∀ (k : Nat) (S : Finset (Fin n)) (g : BoolFn n),
      S.card ≤ k → DependsOnlyOn g S → g ≠ fnZero n → fnOne n ∈ spanF2 (orbSet g) := by
    intro k
    induction k with
    | zero =>
        intro S g hk hdep hg0
        have hS0 : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
        subst hS0
        rcases eq_const_of_dependsOnlyOn_empty hdep with rfl | rfl
        · exact absurd rfl hg0
        · exact subset_spanF2 (orbSet (fnOne n)) (mem_orbSet_self (fnOne n))
    | succ k ih =>
        intro S g hk hdep hg0
        rcases dAvg_split_on hdep with ⟨hc, _, _⟩ | ⟨i, hiS, hne, _, _, _, _⟩
        · rcases hc with rfl | rfl
          · exact absurd rfl hg0
          · exact subset_spanF2 (orbSet (fnOne n)) (mem_orbSet_self (fnOne n))
        · let q := fnXor g (negInput g i)
          have hq0 : q ≠ fnZero n := fun h => hne <| by
            funext x; have hx := congrFun h x
            simp only [q, fnXor, fnZero] at hx
            cases h1 : g x <;> cases h2 : negInput g i x <;> simp_all
          have hq_mem : q ∈ spanF2 (orbSet g) := fnXor_mem_spanF2
            (subset_spanF2 _ (mem_orbSet_self g))
            (subset_spanF2 _ (negInput_mem_orbSet (mem_orbSet_self g) i))
          have hq_dep : DependsOnlyOn q (S.erase i) := by
            intro j hj
            by_cases hji : j = i
            · subst hji; funext x; simp [q, negInput, fnXor, Bool.xor_comm]
            · have hjS : j ∉ S := fun h => hj (Finset.mem_erase.mpr ⟨hji, h⟩)
              funext x
              have h1 := congrFun (hdep j hjS) x
              have h2 := congrFun (hdep j hjS) (flipBit x i)
              simp only [negInput, q, fnXor] at h1 h2 ⊢
              have hcomm : flipBit (flipBit x j) i = flipBit (flipBit x i) j := by
                ext m; by_cases hm : m = i
                · subst hm; simp [flipBit, Function.update_of_ne (Ne.symm hji)]
                · by_cases hmj : m = j
                  · subst hmj; simp [flipBit, Function.update_of_ne hji]
                  · simp [flipBit, Function.update_of_ne hm, Function.update_of_ne hmj]
              rw [h1, hcomm, h2]
          have hkq : (S.erase i).card ≤ k := by
            have := Finset.card_erase_lt_of_mem hiS; omega
          have ih_q := ih (S.erase i) q hkq hq_dep hq0
          have hsub : spanF2 (orbSet q) ⊆ spanF2 (orbSet g) := by
            intro h hh
            obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hh
            refine xorSet_mem_spanF2_of_forall T fun a ha => ?_
            obtain ⟨s, rfl⟩ := (mem_orbSet_iff q a).mp (Finset.mem_powerset.mp hT ha)
            exact spanOrb_shift_closed hq_mem s
          exact hsub ih_q
  exact hind n Finset.univ f (by simp) (dependsOnlyOn_univ f) hf0

/-- `spanF2 (orbSet f)` is closed under pointwise complement `fnNot` when `f ≠ fnZero n`. -/
theorem spanOrb_fnNot_closed {n : Nat} {f g : BoolFn n} (hf0 : f ≠ fnZero n)
    (hg : g ∈ spanF2 (orbSet f)) : fnNot g ∈ spanF2 (orbSet f) := by
  have heq : fnNot g = fnXor g (fnOne n) := by funext x; simp [fnNot, fnXor, fnOne]
  rw [heq]
  exact fnXor_mem_spanF2 hg (one_mem_spanOrb hf0)

/-- Exact half-size balance of `spanF2 (orbSet f)` on any input `x` (`f ≠ fnZero n`). -/
theorem spanOrb_even_half {n : Nat} {f : BoolFn n} (hf0 : f ≠ fnZero n) (x : Fin n → Bool) :
    let H := spanF2 (orbSet f)
    let H1 := H.filter fun g => g x = true
    let H0 := H.filter fun g => g x = false
    H1.card = H0.card ∧ H.card = 2 * H1.card ∧ 0 < H1.card := by
  intro H H1 H0
  have hbij : H1.card = H0.card := Finset.card_bij (fun g _ => fnNot g)
    (fun g hg => Finset.mem_filter.mpr
      ⟨spanOrb_fnNot_closed hf0 (Finset.mem_filter.mp hg).1,
        by simp [fnNot, (Finset.mem_filter.mp hg).2]⟩)
    (fun _ _ _ _ heq => by simpa using congrArg fnNot heq)
    (fun g hg => ⟨fnNot g, Finset.mem_filter.mpr
      ⟨spanOrb_fnNot_closed hf0 (Finset.mem_filter.mp hg).1,
        by simp [fnNot, (Finset.mem_filter.mp hg).2]⟩, fnNot_fnNot g⟩)
  have hdisj : Disjoint H1 H0 := Finset.disjoint_filter.mpr fun g _ h1 h2 => by simp_all
  have hunion : H = H1 ∪ H0 := by
    ext g; simp only [H1, H0, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun hg => by cases hx : g x <;> [right; left] <;> exact ⟨hg, rfl⟩,
      fun h => h.elim And.left And.left⟩
  have hcard : H.card = 2 * H1.card := by
    rw [hunion, Finset.card_union_of_disjoint hdisj, hbij]; ring
  exact ⟨hbij, hcard, Finset.card_pos.mpr ⟨fnOne n, Finset.mem_filter.mpr ⟨one_mem_spanOrb hf0, rfl⟩⟩⟩

/-- Monomial `∏_{i ∈ S} x_i` over `ZMod 2`. -/
def monomZ2 {n : Nat} (S : Finset (Fin n)) (x : Fin n → Bool) : ZMod 2 :=
  ∏ i ∈ S, boolToZ2 (x i)

/-- Indicator input vector of `A : Finset (Fin n)`. -/
def indVec {n : Nat} (A : Finset (Fin n)) : Fin n → Bool :=
  fun i => decide (i ∈ A)

/-- Support set `{i | x i = true}` of `x : Fin n → Bool`. -/
def suppVec {n : Nat} (x : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i => x i = true

/-- Indicator vector of support set recovers `x`. -/
@[simp] theorem indVec_suppVec {n : Nat} (x : Fin n → Bool) : indVec (suppVec x) = x := by
  funext i; simp [indVec, suppVec]

/-- Monomial `S` evaluated on indicator vector of `A` equals `1` iff `S ⊆ A`. -/
@[simp] theorem monomZ2_indVec {n : Nat} (S A : Finset (Fin n)) :
    monomZ2 S (indVec A) = if S ⊆ A then 1 else 0 := by
  by_cases hsub : S ⊆ A
  · simp only [hsub, ↓reduceIte]
    refine Finset.prod_eq_one fun i hi => ?_
    simp [indVec, hsub hi]
  · simp only [hsub, ↓reduceIte]
    obtain ⟨i, hiS, hiA⟩ := Finset.not_subset.mp hsub
    refine Finset.prod_eq_zero hiS ?_
    simp [indVec, hiA]

/-- `𝔽₂` Möbius-inversion ANF coefficient of `f` on monomial `S`. -/
def anfCoeff {n : Nat} (f : BoolFn n) (S : Finset (Fin n)) : ZMod 2 :=
  ∑ A ∈ S.powerset, boolToZ2 (f (indVec A))

/-- Exact `𝔽₂` polynomial reconstruction `f(x) = ∑_S anfCoeff f S * monomZ2 S x`. -/
theorem anf_reconstruct {n : Nat} (f : BoolFn n) (x : Fin n → Bool) :
    boolToZ2 (f x) = ∑ S : Finset (Fin n), anfCoeff f S * monomZ2 S x := by
  let B := suppVec x
  have hx : x = indVec B := (indVec_suppVec x).symm
  rw [hx]
  have h1 : (∑ S : Finset (Fin n), anfCoeff f S * monomZ2 S (indVec B)) =
      ∑ S ∈ B.powerset, anfCoeff f S := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin n) => S ⊆ B)]
    have hrest : (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => ¬ S ⊆ B),
        anfCoeff f S * monomZ2 S (indVec B)) = 0 :=
      Finset.sum_eq_zero fun S hS => by simp [monomZ2_indVec, (Finset.mem_filter.mp hS).2]
    rw [hrest, add_zero, show Finset.univ.filter (fun S : Finset (Fin n) => S ⊆ B) = B.powerset by ext; simp]
    exact Finset.sum_congr rfl fun S hS => by simp [monomZ2_indVec, Finset.mem_powerset.mp hS]
  rw [h1]
  have h2 : (∑ S ∈ B.powerset, anfCoeff f S) =
      ∑ S ∈ B.powerset, ∑ A ∈ B.powerset, if A ⊆ S then boolToZ2 (f (indVec A)) else 0 :=
    Finset.sum_congr rfl fun S hS => by
      dsimp only [anfCoeff]
      rw [← Finset.sum_filter (s := B.powerset) (p := fun A => A ⊆ S)]
      congr 1; ext A; simp only [Finset.mem_powerset, Finset.mem_filter]
      exact ⟨fun h => ⟨h.trans (Finset.mem_powerset.mp hS), h⟩, And.right⟩
  rw [h2, Finset.sum_comm]
  have h3 : (∑ A ∈ B.powerset, ∑ S ∈ B.powerset,
        if A ⊆ S then boolToZ2 (f (indVec A)) else 0) =
      ∑ A ∈ B.powerset, if A = B then boolToZ2 (f (indVec B)) else 0 := by
    refine Finset.sum_congr rfl fun A hA => ?_
    have hAB : A ⊆ B := Finset.mem_powerset.mp hA
    have hbij : (B.powerset.filter fun S => A ⊆ S).card = 2 ^ (B \ A).card := by
      rw [← Finset.card_powerset (B \ A)]
      refine Finset.card_bij (fun S _ => S \ A)
        (fun S hS => Finset.mem_powerset.mpr
          (Finset.sdiff_subset_sdiff (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1) le_rfl))
        (fun S₁ h₁ S₂ h₂ heq => by
          rw [← Finset.sdiff_union_of_subset (Finset.mem_filter.mp h₁).2,
            ← Finset.sdiff_union_of_subset (Finset.mem_filter.mp h₂).2, heq])
        (fun T hT => by
          have hTB : T ⊆ B \ A := Finset.mem_powerset.mp hT
          refine ⟨T ∪ A, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
            (Finset.union_subset (hTB.trans Finset.sdiff_subset) hAB), Finset.subset_union_right⟩, ?_⟩
          ext z; simp only [Finset.mem_sdiff, Finset.mem_union]
          exact ⟨fun ⟨h, hzA⟩ => h.resolve_right hzA,
            fun hz => ⟨Or.inl hz, (Finset.mem_sdiff.mp (hTB hz)).2⟩⟩)
    have hsum_in : (∑ S ∈ B.powerset, if A ⊆ S then boolToZ2 (f (indVec A)) else 0) =
        ((B.powerset.filter fun S => A ⊆ S).card : ZMod 2) * boolToZ2 (f (indVec A)) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hsum_in, hbij]
    by_cases hEq : A = B
    · subst hEq; simp
    · have hne0 : (B \ A).card ≠ 0 := fun h => hEq <| by
        have h0 := Finset.card_eq_zero.mp h
        exact Finset.Subset.antisymm hAB (Finset.sdiff_eq_empty_iff_subset.mp h0)
      have hpow : ((2 ^ (B \ A).card : Nat) : ZMod 2) = 0 := by
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hne0
        rw [hk, Nat.pow_succ]; push_cast
        have hz : (2 : ZMod 2) = 0 := by decide
        simp [hz]
      rw [hpow, zero_mul]
      simp [hEq]
  rw [h3, Finset.sum_ite_eq']
  simp

/-- Uniqueness of `𝔽₂` ANF polynomial coefficients. -/
theorem anf_unique {n : Nat} (c₁ c₂ : Finset (Fin n) → ZMod 2)
    (heq : ∀ x : Fin n → Bool, (∑ S : Finset (Fin n), c₁ S * monomZ2 S x) =
      ∑ S : Finset (Fin n), c₂ S * monomZ2 S x) :
    c₁ = c₂ := by
  have hind : ∀ (k : Nat) (S : Finset (Fin n)), S.card ≤ k → c₁ S = c₂ S := by
    intro k
    induction k with
    | zero =>
        intro S hk
        have hS : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
        subst hS
        have h0 := heq (indVec ∅)
        have hfilt : ∀ c : Finset (Fin n) → ZMod 2,
            (∑ T : Finset (Fin n), c T * monomZ2 T (indVec ∅)) = c ∅ := fun c => by
          rw [Finset.sum_eq_single ∅]
          · simp
          · intro T _ hT
            have hns : ¬ T ⊆ ∅ := fun h => hT (Finset.subset_empty.mp h)
            simp [monomZ2_indVec, hns]
          · intro h; exact absurd (Finset.mem_univ ∅) h
        simpa [hfilt] using h0
    | succ k ih =>
        intro S hk
        have hS := heq (indVec S)
        have hred : ∀ c : Finset (Fin n) → ZMod 2,
            (∑ T : Finset (Fin n), c T * monomZ2 T (indVec S)) =
              c S + ∑ T ∈ S.powerset.erase S, c T := fun c => by
          have hsub : (∑ T : Finset (Fin n), c T * monomZ2 T (indVec S)) = ∑ T ∈ S.powerset, c T := by
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun T : Finset (Fin n) => T ⊆ S)]
            have h0 : (∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => ¬ T ⊆ S),
                c T * monomZ2 T (indVec S)) = 0 :=
              Finset.sum_eq_zero fun T hT => by simp [monomZ2_indVec, (Finset.mem_filter.mp hT).2]
            rw [h0, add_zero, show Finset.univ.filter (fun T : Finset (Fin n) => T ⊆ S) = S.powerset by ext; simp]
            exact Finset.sum_congr rfl fun T hT => by simp [monomZ2_indVec, Finset.mem_powerset.mp hT]
          rw [hsub, ← Finset.add_sum_erase _ _ (Finset.mem_powerset_self S)]
        rw [hred c₁, hred c₂] at hS
        have hrest : (∑ T ∈ S.powerset.erase S, c₁ T) = ∑ T ∈ S.powerset.erase S, c₂ T :=
          Finset.sum_congr rfl fun T hT => ih T (by
            have hlt := Finset.card_lt_card
              ((Finset.mem_powerset.mp (Finset.mem_erase.mp hT).2).ssubset_of_ne
                (Finset.mem_erase.mp hT).1)
            omega)
        rw [hrest] at hS
        exact add_right_cancel hS
  exact funext fun S => hind n S (by
    calc S.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ S
      _ = n := Fintype.card_fin n)

/-- Algebraic Normal Form (`𝔽₂`-polynomial) degree `deg₂(f)`. -/
def anfDeg {n : Nat} (f : BoolFn n) : Nat :=
  ((Finset.univ : Finset (Finset (Fin n))).filter fun S => anfCoeff f S ≠ 0).sup Finset.card

/-- Any ANF coefficient strictly above `anfDeg f` vanishes. -/
theorem anfCoeff_eq_zero_of_lt {n : Nat} {f : BoolFn n} {S : Finset (Fin n)}
    (h : anfDeg f < S.card) : anfCoeff f S = 0 := by
  by_contra hne
  have hle : S.card ≤ anfDeg f :=
    Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
  omega

/-- `anfDeg (fnXor g h) ≤ max (anfDeg g) (anfDeg h)`. -/
theorem anfDeg_fnXor_le {n : Nat} (g h : BoolFn n) :
    anfDeg (fnXor g h) ≤ max (anfDeg g) (anfDeg h) := by
  apply Finset.sup_le
  intro S hS
  have hne := (Finset.mem_filter.mp hS).2
  have hc : anfCoeff (fnXor g h) S = anfCoeff g S + anfCoeff h S := by
    simp only [anfCoeff, fnXor, boolToZ2_xor, Finset.sum_add_distrib]
  rw [hc] at hne
  by_contra hgt
  have h1 := anfCoeff_eq_zero_of_lt (by omega : anfDeg g < S.card)
  have h2 := anfCoeff_eq_zero_of_lt (by omega : anfDeg h < S.card)
  simp [h1, h2] at hne

/-- `anfDeg (negInput f i) ≤ anfDeg f` (input bit negation is affine, preserving `𝔽₂` degree). -/
theorem anfDeg_negInput_le {n : Nat} (f : BoolFn n) (i : Fin n) :
    anfDeg (negInput f i) ≤ anfDeg f := by
  let c' : Finset (Fin n) → ZMod 2 := fun S =>
    if i ∈ S then anfCoeff f S else anfCoeff f S + anfCoeff f (insert i S)
  have hmon : ∀ (S : Finset (Fin n)) (x : Fin n → Bool),
      anfCoeff f S * monomZ2 S (flipBit x i) =
      if i ∈ S then
        anfCoeff f S * monomZ2 (S.erase i) x + anfCoeff f S * monomZ2 S x
      else anfCoeff f S * monomZ2 S x := by
    intro S x
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceIte]
      have hprod : monomZ2 S (flipBit x i) = monomZ2 (S.erase i) x + monomZ2 S x := by
        dsimp only [monomZ2]
        rw [← Finset.mul_prod_erase S _ hi, ← Finset.mul_prod_erase S _ hi]
        have hfl : (∏ j ∈ S.erase i, boolToZ2 (flipBit x i j)) =
            ∏ j ∈ S.erase i, boolToZ2 (x j) := Finset.prod_congr rfl fun j hj => by
          simp [flipBit, Function.update_of_ne (Finset.mem_erase.mp hj).1]
        have hb : boolToZ2 (flipBit x i i) = 1 + boolToZ2 (x i) := by
          simp only [flipBit, Function.update_self]; cases x i <;> decide
        rw [hfl, hb]; ring
      rw [hprod]; ring
    · simp only [hi, ↓reduceIte]
      congr 1; refine Finset.prod_congr rfl fun j hj => ?_
      have hji : j ≠ i := fun h => hi (h ▸ hj)
      simp [flipBit, Function.update_of_ne hji]
  have heq_fn : ∀ x : Fin n → Bool,
      (∑ S : Finset (Fin n), anfCoeff (negInput f i) S * monomZ2 S x) =
      ∑ S : Finset (Fin n), c' S * monomZ2 S x := by
    intro x
    rw [← anf_reconstruct (negInput f i) x]
    change boolToZ2 (f (flipBit x i)) = _
    rw [anf_reconstruct f (flipBit x i)]
    have hs1 : (∑ S : Finset (Fin n), anfCoeff f S * monomZ2 S (flipBit x i)) =
        (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S),
          anfCoeff f S * monomZ2 (S.erase i) x) +
        (∑ S : Finset (Fin n), anfCoeff f S * monomZ2 S x) := by
      have hcon : (∑ S : Finset (Fin n), anfCoeff f S * monomZ2 S (flipBit x i)) =
          ∑ S : Finset (Fin n),
            ((if i ∈ S then anfCoeff f S * monomZ2 (S.erase i) x else 0) +
              anfCoeff f S * monomZ2 S x) := by
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [hmon S x]; split_ifs <;> ring
      rw [hcon, Finset.sum_add_distrib, Finset.sum_filter]
    have hbij : (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S),
          anfCoeff f S * monomZ2 (S.erase i) x) =
        ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => i ∉ T),
          anfCoeff f (insert i T) * monomZ2 T x := by
      refine Finset.sum_bij (fun S _ => S.erase i)
        (fun S _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase i S⟩)
        (fun S₁ h₁ S₂ h₂ heq => by
          rw [← Finset.insert_erase (Finset.mem_filter.mp h₁).2,
            ← Finset.insert_erase (Finset.mem_filter.mp h₂).2, heq])
        (fun T hT => ⟨insert i T, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Finset.mem_insert_self i T⟩,
          Finset.erase_insert (Finset.mem_filter.mp hT).2⟩)
        (fun S hS => by rw [Finset.insert_erase (Finset.mem_filter.mp hS).2])
    rw [hs1, hbij, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    dsimp only [c']
    by_cases hi : i ∈ S
    · simp [hi]
    · simp [hi]; ring
  have hcoeff := anf_unique _ _ heq_fn
  apply Finset.sup_le
  intro S hS
  have hne := (Finset.mem_filter.mp hS).2
  rw [hcoeff] at hne
  by_contra hgt
  dsimp only [c'] at hne
  have h1 : anfCoeff f S = 0 := anfCoeff_eq_zero_of_lt (by omega)
  by_cases hi : i ∈ S
  · simp [hi, h1] at hne
  · have h2 : anfCoeff f (insert i S) = 0 := by
      apply anfCoeff_eq_zero_of_lt
      have hcard : (insert i S).card = S.card + 1 := Finset.card_insert_of_notMem hi
      omega
    simp [hi, h1, h2] at hne

/-- **Span Size Bound via ANF Degree:** Every function in `spanF2 (orbSet f)` has ANF degree
`≤ anfDeg f`, so `|(spanF2 (orbSet f))| ≤ 2 ^ (∑ k ≤ anfDeg f, n.choose k)` (`Theorem 5.13`). -/
theorem spanOrb_anfDeg_and_card {n : Nat} (f : BoolFn n) :
    (∀ g ∈ spanF2 (orbSet f), anfDeg g ≤ anfDeg f) ∧
    (spanF2 (orbSet f)).card ≤ 2 ^ (∑ k ∈ Finset.range (anfDeg f + 1), n.choose k) := by
  have horb : ∀ h ∈ orbSet f, anfDeg h ≤ anfDeg f := by
    intro h hh
    obtain ⟨s, rfl⟩ := (mem_orbSet_iff f h).mp hh
    have hlist : ∀ (l : List (Fin n)) (u : Fin n → Bool) (q : BoolFn n),
        anfDeg (shiftFn q fun j => if j ∈ l then u j else false) ≤ anfDeg q := by
      intro l
      induction l with
      | nil => intro u q; simp
      | @cons a rest ih =>
          intro u q
          by_cases ha : a ∈ rest
          · have heq : (fun j => if j ∈ a :: rest then u j else false) =
                (fun j => if j ∈ rest then u j else false) := by
              funext j; by_cases hj : j = a <;> simp [hj, ha]
            rw [heq]; exact ih u q
          · by_cases hua : u a = true
            · have hsplit : (fun j => if j ∈ a :: rest then u j else false) =
                  fun j => xor (if j ∈ rest then u j else false) (basisVec a j) := by
                funext j; by_cases hj : j = a
                · subst hj; simp [ha, hua, basisVec]
                · simp [List.mem_cons, hj, basisVec]
              rw [hsplit, ← shiftFn_shiftFn, shiftFn_basisVec]
              exact (anfDeg_negInput_le _ a).trans (ih u q)
            · have huf : u a = false := Bool.eq_false_iff.mpr hua
              have heq : (fun j => if j ∈ a :: rest then u j else false) =
                  (fun j => if j ∈ rest then u j else false) := by
                funext j; by_cases hj : j = a
                · subst hj; simp [huf]
                · simp [List.mem_cons, hj]
              rw [heq]; exact ih u q
    have hf := hlist (Finset.univ : Finset (Fin n)).toList s f
    simpa using hf
  have hspan_aux : ∀ (T : Finset (BoolFn n)),
      (∀ h ∈ T, anfDeg h ≤ anfDeg f) → anfDeg (xorSet T) ≤ anfDeg f := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
        intro _
        rw [xorSet_empty]
        have hc0 : anfCoeff (fnZero n) = 0 := by
          apply anf_unique _ _ fun x => ?_
          rw [← anf_reconstruct]
          simp [fnZero]
        have hd0 : anfDeg (fnZero n) = 0 := by simp [anfDeg, hc0]
        rw [hd0]; exact Nat.zero_le _
    | @insert a A ha ih =>
        intro hT_sub
        have hu : insert a A = symmDiff {a} A := by
          ext z
          simp only [symmDiff_def, Finset.sup_eq_union, Finset.mem_union, Finset.mem_sdiff,
            Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro (rfl | hzA)
            · left; exact ⟨rfl, ha⟩
            · right; exact ⟨hzA, fun h => ha (h ▸ hzA)⟩
          · rintro (⟨rfl, _⟩ | ⟨hzA, _⟩)
            · left; rfl
            · right; exact hzA
        rw [hu, ← fnXor_xorSet, xorSet_singleton]
        exact (anfDeg_fnXor_le _ _).trans (max_le (hT_sub a (Finset.mem_insert_self a A))
          (ih fun h hh => hT_sub h (Finset.mem_insert_of_mem hh)))
  have hspan : ∀ g ∈ spanF2 (orbSet f), anfDeg g ≤ anfDeg f := by
    intro g hg
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hg
    exact hspan_aux T fun h hh => horb h (Finset.mem_powerset.mp hT hh)
  refine ⟨hspan, ?_⟩
  let D := (Finset.univ : Finset (Finset (Fin n))).filter fun S => S.card ≤ anfDeg f
  let phi : BoolFn n → (D → ZMod 2) := fun g s => anfCoeff g s.1
  have hinj : ∀ g₁ ∈ spanF2 (orbSet f), ∀ g₂ ∈ spanF2 (orbSet f),
      phi g₁ = phi g₂ → g₁ = g₂ := by
    intro g₁ hg₁ g₂ hg₂ heq
    funext x
    apply boolToZ2_injective
    rw [anf_reconstruct g₁ x, anf_reconstruct g₂ x]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hS : S.card ≤ anfDeg f
    · have := congrFun heq ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩⟩
      dsimp only [phi] at this
      rw [this]
    · have h1' : anfDeg g₁ < S.card := lt_of_le_of_lt (hspan g₁ hg₁) (by omega)
      have h2' : anfDeg g₂ < S.card := lt_of_le_of_lt (hspan g₂ hg₂) (by omega)
      rw [anfCoeff_eq_zero_of_lt h1', anfCoeff_eq_zero_of_lt h2']
  have hle_dom : (spanF2 (orbSet f)).card ≤ Fintype.card (D → ZMod 2) := by
    have hinj' : ((spanF2 (orbSet f)).image phi).card = (spanF2 (orbSet f)).card :=
      Finset.card_image_of_injOn fun a ha b hb h => hinj a ha b hb h
    rw [← hinj']
    exact Finset.card_le_univ _
  have hD_card : D.card = ∑ k ∈ Finset.range (anfDeg f + 1), n.choose k := by
    have hfw := Finset.card_eq_sum_card_fiberwise (f := Finset.card) (s := D)
      (t := Finset.range (anfDeg f + 1)) fun S hS =>
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hS).2)
    rw [hfw]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_le : k ≤ anfDeg f := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hflt : (D.filter fun S => S.card = k) = Finset.powersetCard k (Finset.univ : Finset (Fin n)) := by
      ext S
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
        Finset.subset_univ]
      constructor
      · rintro ⟨_, rfl⟩; rfl
      · intro heq; rw [heq]; exact ⟨hk_le, rfl⟩
    rw [hflt, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  calc (spanF2 (orbSet f)).card
      ≤ Fintype.card (D → ZMod 2) := hle_dom
    _ = (Fintype.card (ZMod 2)) ^ Fintype.card D := Fintype.card_fun
    _ = 2 ^ D.card := by simp [ZMod.card]
    _ = 2 ^ (∑ k ∈ Finset.range (anfDeg f + 1), n.choose k) := by rw [hD_card]

/-! ## Section 3: Swap-Gate Branching Programs (`Lemma 5.12`, `[RZ21-E2]` `Theorem 5.13`, `DetBP`) -/

/-- Reversible controlled swap gate (`Definition 5.11`): queries `var : Fin n` and swaps distinct
wires `w₁ ≠ w₂` of `Fin W` iff `x var = true` (`4` branching-program edges per gate). -/
structure SwapGate (n W : Nat) where
  -- First wire endpoint.
  w₁ : Fin W
  -- Second wire endpoint (distinct from `w₁`).
  w₂ : Fin W
  -- Input coordinate queried by this gate.
  var : Fin n
  -- Wire endpoints must be distinct.
  hne : w₁ ≠ w₂
  deriving DecidableEq

/-- Wire permutation realized by `g : SwapGate n W` on assignment `x`. -/
def SwapGate.perm {n W : Nat} (g : SwapGate n W) (x : Fin n → Bool) : Equiv.Perm (Fin W) :=
  if x g.var then Equiv.swap g.w₁ g.w₂ else Equiv.refl _

/-- Every `SwapGate` permutation is an involution (`symm = self`). -/
@[simp] theorem SwapGate.perm_symm {n W : Nat} (g : SwapGate n W) (x : Fin n → Bool) :
    (g.perm x).symm = g.perm x := by
  dsimp only [SwapGate.perm]
  split_ifs
  · exact Equiv.symm_swap g.w₁ g.w₂
  · rfl

/-- Target wire after one `SwapGate` transition on bit `b : Bool`. -/
def SwapGate.stepBit {n W : Nat} (g : SwapGate n W) (b : Bool) (w : Fin W) : Fin W :=
  if b then Equiv.swap g.w₁ g.w₂ w else w

/-- Evaluating `g.stepBit` on bit `x g.var` coincides with `g.perm x`. -/
theorem SwapGate.stepBit_eq_perm {n W : Nat} (g : SwapGate n W) (x : Fin n → Bool) (w : Fin W) :
    g.stepBit (x g.var) w = g.perm x w := by
  dsimp only [SwapGate.stepBit, SwapGate.perm]; split_ifs <;> rfl

/-- Layered sequence of `SwapGate`s over `W` wires (`4 * P.size` BP edges). -/
structure SwapProg (n W : Nat) where
  -- Ordered sequence of controlled swap gates executed front-to-back.
  gates : List (SwapGate n W)

/-- Number of swap gates in `P`. -/
def SwapProg.size {n W : Nat} (P : SwapProg n W) : Nat := P.gates.length

/-- Number of branching-program edges (`4` per swap gate). -/
def SwapProg.edges {n W : Nat} (P : SwapProg n W) : Nat := 4 * P.size

/-- Empty swap program. -/
def SwapProg.empty (n W : Nat) : SwapProg n W := ⟨[]⟩

/-- Concatenate two swap programs over the same wire count `W`. -/
def SwapProg.append {n W : Nat} (P₁ P₂ : SwapProg n W) : SwapProg n W := ⟨P₁.gates ++ P₂.gates⟩

/-- Gate count of `P₁.append P₂`. -/
theorem SwapProg.size_append {n W : Nat} (P₁ P₂ : SwapProg n W) :
    (P₁.append P₂).size = P₁.size + P₂.size := List.length_append

/-- Wire permutation realized by a gate list on assignment `x`. -/
def swapListPerm {n W : Nat} : List (SwapGate n W) → (Fin n → Bool) → Equiv.Perm (Fin W)
  | [], _ => Equiv.refl _
  | g :: rest, x => (g.perm x).trans (swapListPerm rest x)

/-- Wire permutation realized by `P : SwapProg n W` on input `x`. -/
def SwapProg.perm {n W : Nat} (P : SwapProg n W) (x : Fin n → Bool) : Equiv.Perm (Fin W) :=
  swapListPerm P.gates x

/-- Empty gate list realizes the identity wire permutation. -/
@[simp] theorem swapListPerm_nil {n W : Nat} (x : Fin n → Bool) :
    swapListPerm ([] : List (SwapGate n W)) x = Equiv.refl _ := rfl

/-- Cons step for `swapListPerm`. -/
@[simp] theorem swapListPerm_cons {n W : Nat} (g : SwapGate n W) (rest : List (SwapGate n W))
    (x : Fin n → Bool) :
    swapListPerm (g :: rest) x = (g.perm x).trans (swapListPerm rest x) := rfl

/-- Concatenating gate lists composes their wire permutations. -/
theorem swapListPerm_append {n W : Nat} (l₁ l₂ : List (SwapGate n W)) (x : Fin n → Bool) :
    swapListPerm (l₁ ++ l₂) x = (swapListPerm l₁ x).trans (swapListPerm l₂ x) := by
  induction l₁ with
  | nil => simp
  | cons g rest ih => simp [ih, Equiv.trans_assoc]

/-- Appending swap programs composes their permutations. -/
theorem SwapProg.perm_append {n W : Nat} (P₁ P₂ : SwapProg n W) (x : Fin n → Bool) :
    (P₁.append P₂).perm x = (P₁.perm x).trans (P₂.perm x) :=
  swapListPerm_append P₁.gates P₂.gates x

/-- Reversed swap-gate program `rev(P)` (`P.gates.reverse`). -/
def SwapProg.rev {n W : Nat} (P : SwapProg n W) : SwapProg n W := ⟨P.gates.reverse⟩

/-- Reversing a swap program preserves its gate count. -/
@[simp] theorem SwapProg.size_rev {n W : Nat} (P : SwapProg n W) :
    P.rev.size = P.size := List.length_reverse

/-- **Reversibility:** `rev(P)` computes the exact inverse permutation `(P.perm x).symm`. -/
theorem SwapProg.perm_rev {n W : Nat} (P : SwapProg n W) (x : Fin n → Bool) :
    P.rev.perm x = (P.perm x).symm := by
  have hrev : ∀ l : List (SwapGate n W), swapListPerm l.reverse x = (swapListPerm l x).symm := by
    intro l
    induction l with
    | nil => simp
    | cons g rest ih =>
        rw [List.reverse_cons, swapListPerm_append, ih]
        have hg : swapListPerm [g] x = g.perm x := by simp [swapListPerm]
        rw [hg, swapListPerm_cons, Equiv.symm_trans, SwapGate.perm_symm]
  exact hrev P.gates

/-- State vector output of `P : SwapProg n W` on input `x` and start bits `v : Fin W → Bool`. -/
def SwapProg.evalState {n W : Nat} (P : SwapProg n W) (x : Fin n → Bool)
    (v : Fin W → Bool) : Fin W → Bool :=
  fun w => v ((P.perm x).symm w)

/-- Evaluating `P.evalState` at image wire `P.perm x w` yields initial bit `v w`. -/
theorem SwapProg.evalState_perm {n W : Nat} (P : SwapProg n W) (x : Fin n → Bool)
    (v : Fin W → Bool) (w : Fin W) : P.evalState x v (P.perm x w) = v w := by
  simp [SwapProg.evalState]

/-- State evaluation composes across `SwapProg.append`. -/
theorem SwapProg.evalState_append {n W : Nat} (P₁ P₂ : SwapProg n W) (x : Fin n → Bool)
    (v : Fin W → Bool) :
    (P₁.append P₂).evalState x v = P₂.evalState x (P₁.evalState x v) := by
  funext w; simp [SwapProg.evalState, SwapProg.perm_append]

/-- **Reversibility on states:** `(P.append P.rev).evalState x v = v`. -/
theorem SwapProg.evalState_rev {n W : Nat} (P : SwapProg n W) (x : Fin n → Bool)
    (v : Fin W → Bool) : P.rev.evalState x (P.evalState x v) = v := by
  funext w; simp [SwapProg.evalState, SwapProg.perm_rev]

/-- **XOR-Invariance (`Definition 5.11`):** XORing a constant bit `b` across all wires commutes
with any `SwapProg`. -/
theorem SwapProg.evalState_xor_const {n W : Nat} (P : SwapProg n W) (x : Fin n → Bool)
    (b : Bool) (v : Fin W → Bool) :
    P.evalState x (fun w => xor b (v w)) = fun w => xor b (P.evalState x v w) := rfl

/-- Embed a `SwapGate n W₀` along a wire injection `e : Fin W₀ ↪ Fin W`. -/
def SwapGate.embed {n W₀ W : Nat} (e : Fin W₀ ↪ Fin W) (g : SwapGate n W₀) : SwapGate n W where
  w₁ := e g.w₁
  w₂ := e g.w₂
  var := g.var
  hne := fun h => g.hne (e.injective h)

/-- Embed a `SwapProg n W₀` along `e : Fin W₀ ↪ Fin W`. -/
def SwapProg.embed {n W₀ W : Nat} (e : Fin W₀ ↪ Fin W) (P : SwapProg n W₀) : SwapProg n W :=
  ⟨P.gates.map (SwapGate.embed e)⟩

/-- Embedding preserves swap-program size. -/
@[simp] theorem SwapProg.size_embed {n W₀ W : Nat} (e : Fin W₀ ↪ Fin W) (P : SwapProg n W₀) :
    (P.embed e).size = P.size := List.length_map _

/-- An embedded `SwapGate` acts equivariantly on wires in the range of `e`. -/
theorem SwapGate.perm_embed_apply {n W₀ W : Nat} (e : Fin W₀ ↪ Fin W) (g : SwapGate n W₀)
    (x : Fin n → Bool) (w : Fin W₀) :
    (g.embed e).perm x (e w) = e (g.perm x w) := by
  dsimp only [SwapGate.perm, SwapGate.embed]
  split_ifs
  · by_cases h1 : w = g.w₁
    · subst h1; simp
    · by_cases h2 : w = g.w₂
      · subst h2; simp
      · simp [Equiv.swap_apply_of_ne_of_ne h1 h2,
          Equiv.swap_apply_of_ne_of_ne (fun h => h1 (e.injective h)) (fun h => h2 (e.injective h))]
  · rfl

/-- An embedded `SwapGate` fixes wires outside the range of `e`. -/
theorem SwapGate.perm_embed_out {n W₀ W : Nat} (e : Fin W₀ ↪ Fin W) (g : SwapGate n W₀)
    (x : Fin n → Bool) {u : Fin W} (hu : ∀ w : Fin W₀, e w ≠ u) :
    (g.embed e).perm x u = u := by
  dsimp only [SwapGate.perm, SwapGate.embed]
  split_ifs
  · exact Equiv.swap_apply_of_ne_of_ne (hu g.w₁).symm (hu g.w₂).symm
  · rfl

/-- An embedded `SwapProg` acts equivariantly on wires in the range of `e`. -/
theorem SwapProg.perm_embed_apply {n W₀ W : Nat} (e : Fin W₀ ↪ Fin W) (P : SwapProg n W₀)
    (x : Fin n → Bool) (w : Fin W₀) :
    (P.embed e).perm x (e w) = e (P.perm x w) := by
  have hl : ∀ (l : List (SwapGate n W₀)) (w : Fin W₀),
      swapListPerm (l.map (SwapGate.embed e)) x (e w) = e (swapListPerm l x w) := by
    intro l
    induction l with
    | nil => intro w; simp
    | cons g rest ih =>
        intro w
        simp only [List.map_cons, swapListPerm_cons, Equiv.trans_apply]
        rw [SwapGate.perm_embed_apply, ih]
  exact hl P.gates w

/-- An embedded `SwapProg` fixes wires outside the range of `e`. -/
theorem SwapProg.perm_embed_out {n W₀ W : Nat} (e : Fin W₀ ↪ Fin W) (P : SwapProg n W₀)
    (x : Fin n → Bool) {u : Fin W} (hu : ∀ w : Fin W₀, e w ≠ u) :
    (P.embed e).perm x u = u := by
  have hl : ∀ l : List (SwapGate n W₀), swapListPerm (l.map (SwapGate.embed e)) x u = u := by
    intro l
    induction l with
    | nil => simp
    | cons g rest ih =>
        simp only [List.map_cons, swapListPerm_cons, Equiv.trans_apply]
        rw [SwapGate.perm_embed_out e g x hu, ih]
  exact hl P.gates

/-- State evaluation on an embedded copy pulls back through `e`. -/
theorem SwapProg.evalState_embed_apply {n W₀ W : Nat} (e : Fin W₀ ↪ Fin W) (P : SwapProg n W₀)
    (x : Fin n → Bool) (v : Fin W → Bool) (w : Fin W₀) :
    (P.embed e).evalState x v (e w) = P.evalState x (fun r => v (e r)) w := by
  dsimp only [SwapProg.evalState]
  have h1 : (P.embed e).perm x (e ((P.perm x).symm w)) = e w := by
    rw [SwapProg.perm_embed_apply, Equiv.apply_symm_apply]
  have h2 : ((P.embed e).perm x).symm (e w) = e ((P.perm x).symm w) :=
    ((P.embed e).perm x).symm_apply_eq.mpr h1.symm
  rw [h2]

/-- State evaluation leaves wires outside `e` unchanged. -/
theorem SwapProg.evalState_embed_out {n W₀ W : Nat} (e : Fin W₀ ↪ Fin W) (P : SwapProg n W₀)
    (x : Fin n → Bool) (v : Fin W → Bool) {u : Fin W} (hu : ∀ w : Fin W₀, e w ≠ u) :
    (P.embed e).evalState x v u = v u := by
  dsimp only [SwapProg.evalState]
  have h2 : ((P.embed e).perm x).symm u = u :=
    ((P.embed e).perm x).symm_apply_eq.mpr (SwapProg.perm_embed_out e P x hu).symm
  rw [h2]

/-- Wire embedding for `j : Fin u` inside `Fin (u * W₀)`. -/
def copyEmb (u W₀ : Nat) (j : Fin u) : Fin W₀ ↪ Fin (u * W₀) where
  toFun r := finProdFinEquiv (j, r)
  inj' _ _ h := (Prod.ext_iff.mp (finProdFinEquiv.injective h)).2

/-- Run `u` parallel disjoint copies of `P₀ : SwapProg n W₀` on `Fin (u * W₀)` wires. -/
def embedCopies {n : Nat} (u W₀ : Nat) (P₀ : SwapProg n W₀) : SwapProg n (u * W₀) :=
  ⟨(List.finRange u).flatMap fun j => (P₀.embed (copyEmb u W₀ j)).gates⟩

/-- Gate count of `embedCopies u W₀ P₀`. -/
theorem size_embedCopies {n : Nat} (u W₀ : Nat) (P₀ : SwapProg n W₀) :
    (embedCopies u W₀ P₀).size = u * P₀.size := by
  dsimp only [embedCopies, SwapProg.size]
  rw [List.length_flatMap]
  have hmap : ((List.finRange u).map fun j => (P₀.embed (copyEmb u W₀ j)).gates.length) =
      List.replicate u P₀.gates.length := by
    apply List.ext_getElem
    · simp
    · intro k hk1 _
      simp [SwapProg.embed]
  rw [hmap, List.sum_replicate, smul_eq_mul]

/-- State evaluation of `embedCopies` runs independent copies on each block. -/
theorem evalState_embedCopies {n : Nat} (u W₀ : Nat) (P₀ : SwapProg n W₀)
    (x : Fin n → Bool) (v : Fin (u * W₀) → Bool) (idx : Fin (u * W₀)) :
    (embedCopies u W₀ P₀).evalState x v idx =
      let pr := finProdFinEquiv.symm idx
      P₀.evalState x (fun r => v (finProdFinEquiv (pr.1, r))) pr.2 := by
  have hlist : ∀ (js : List (Fin u)), js.Nodup → ∀ (v₀ : Fin (u * W₀) → Bool)
      (j : Fin u) (r : Fin W₀),
      (SwapProg.mk (js.flatMap fun k => (P₀.embed (copyEmb u W₀ k)).gates)).evalState x v₀
        (copyEmb u W₀ j r) =
      if j ∈ js then P₀.evalState x (fun r' => v₀ (copyEmb u W₀ j r')) r
      else v₀ (copyEmb u W₀ j r) := by
    intro js
    induction js with
    | nil => intro _ v₀ j r; simp [SwapProg.evalState, SwapProg.perm]
    | @cons a rest ih =>
        intro hnd v₀ j r
        obtain ⟨ha_not, hrest_nd⟩ := List.nodup_cons.mp hnd
        have hstep : SwapProg.mk ((a :: rest).flatMap fun k => (P₀.embed (copyEmb u W₀ k)).gates) =
            (P₀.embed (copyEmb u W₀ a)).append
              ⟨rest.flatMap fun k => (P₀.embed (copyEmb u W₀ k)).gates⟩ := rfl
        rw [hstep, SwapProg.evalState_append]
        by_cases hj : j = a
        · subst hj
          simp only [List.mem_cons, true_or, ↓reduceIte]
          have hout := ih hrest_nd ((P₀.embed (copyEmb u W₀ j)).evalState x v₀) j r
          simp only [ha_not, ↓reduceIte] at hout
          rw [hout, SwapProg.evalState_embed_apply]
        · have hstep1 : ∀ r' : Fin W₀,
              (P₀.embed (copyEmb u W₀ a)).evalState x v₀ (copyEmb u W₀ j r') =
                v₀ (copyEmb u W₀ j r') := fun r' =>
            SwapProg.evalState_embed_out (copyEmb u W₀ a) P₀ x v₀ fun w h =>
              hj (Prod.ext_iff.mp (finProdFinEquiv.injective h)).1.symm
          have ih' := ih hrest_nd ((P₀.embed (copyEmb u W₀ a)).evalState x v₀) j r
          simp only [List.mem_cons, hj, false_or]
          split_ifs at ih' ⊢ with hjr
          · rw [ih']; congr 1; funext r'; exact hstep1 r'
          · rw [ih', hstep1 r]
  have hspec := hlist (List.finRange u) (List.nodup_finRange u) v
    (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
  have heq : copyEmb u W₀ (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2 = idx :=
    finProdFinEquiv.apply_symm_apply idx
  simp only [List.mem_finRange, ↓reduceIte, heq] at hspec
  exact hspec

/-- Left sum-wire embedding `Fin W₀ ↪ Fin (W₀ + W₁)`. -/
def inlEmb (W₀ W₁ : Nat) : Fin W₀ ↪ Fin (W₀ + W₁) :=
  Function.Embedding.inl.trans finSumFinEquiv.toEmbedding

/-- Right sum-wire embedding `Fin W₁ ↪ Fin (W₀ + W₁)`. -/
def inrEmb (W₀ W₁ : Nat) : Fin W₁ ↪ Fin (W₀ + W₁) :=
  Function.Embedding.inr.trans finSumFinEquiv.toEmbedding

/-- Left embedding applies `Sum.inl`. -/
@[simp] theorem inlEmb_apply {W₀ W₁ : Nat} (w : Fin W₀) :
    inlEmb W₀ W₁ w = finSumFinEquiv (Sum.inl w) := rfl

/-- Right embedding applies `Sum.inr`. -/
@[simp] theorem inrEmb_apply {W₀ W₁ : Nat} (w : Fin W₁) :
    inrEmb W₀ W₁ w = finSumFinEquiv (Sum.inr w) := rfl

/-- Direct sum of two swap programs `P₀ : SwapProg n W₀` and `P₁ : SwapProg n W₁` on `W₀ + W₁` wires. -/
def sumSwapProg {n W₀ W₁ : Nat} (P₀ : SwapProg n W₀) (P₁ : SwapProg n W₁) :
    SwapProg n (W₀ + W₁) :=
  (P₀.embed (inlEmb W₀ W₁)).append (P₁.embed (inrEmb W₀ W₁))

/-- Gate count of `sumSwapProg P₀ P₁`. -/
theorem size_sumSwapProg {n W₀ W₁ : Nat} (P₀ : SwapProg n W₀) (P₁ : SwapProg n W₁) :
    (sumSwapProg P₀ P₁).size = P₀.size + P₁.size := by
  simp [sumSwapProg, SwapProg.size_append]

/-- Disjoint sum evaluation decomposes into `P₀` on left wires and `P₁` on right wires. -/
theorem evalState_sumSwapProg {n W₀ W₁ : Nat} (P₀ : SwapProg n W₀) (P₁ : SwapProg n W₁)
    (x : Fin n → Bool) (v : Fin (W₀ + W₁) → Bool) :
    (∀ w₀ : Fin W₀, (sumSwapProg P₀ P₁).evalState x v (finSumFinEquiv (Sum.inl w₀)) =
      P₀.evalState x (fun r => v (finSumFinEquiv (Sum.inl r))) w₀) ∧
    (∀ w₁ : Fin W₁, (sumSwapProg P₀ P₁).evalState x v (finSumFinEquiv (Sum.inr w₁)) =
      P₁.evalState x (fun r => v (finSumFinEquiv (Sum.inr r))) w₁) := by
  dsimp only [sumSwapProg]
  constructor
  · intro w₀
    rw [SwapProg.evalState_append]
    have h1 := SwapProg.evalState_embed_out (inrEmb W₀ W₁) P₁ x
      ((P₀.embed (inlEmb W₀ W₁)).evalState x v) (u := inlEmb W₀ W₁ w₀) fun w h => by
        rw [inrEmb_apply, inlEmb_apply] at h
        have := finSumFinEquiv.injective h; cases this
    rw [inlEmb_apply] at h1
    rw [h1]
    exact SwapProg.evalState_embed_apply (inlEmb W₀ W₁) P₀ x v w₀
  · intro w₁
    rw [SwapProg.evalState_append, ← inrEmb_apply w₁, SwapProg.evalState_embed_apply]
    congr 1; funext r
    exact SwapProg.evalState_embed_out (inlEmb W₀ W₁) P₀ x v
      (u := inrEmb W₀ W₁ r) fun w h => by
        rw [inlEmb_apply, inrEmb_apply] at h
        have := finSumFinEquiv.injective h; cases this

private theorem getElem_eq_of_eq {α : Type*} {l : List α} {i j : Nat}
    (hi : i < l.length) (hj : j < l.length) (h : i = j) : l[i] = l[j] := by
  subst h; rfl

private theorem list_getElem_succ {α : Type*} (a : α) (l : List α) {k : Nat}
    (hk : k < l.length) :
    getElem (a :: l) (k + 1) (Nat.succ_lt_succ hk) = l[k] := rfl

/-- Construct a `Fin` index equivalence from any `List.Perm L₁ L₂`. -/
private theorem list_perm_finEquiv {α : Type*} :
    ∀ {L₁ L₂ : List α}, L₁.Perm L₂ →
      ∃ e : Fin L₁.length ≃ Fin L₂.length, ∀ i : Fin L₁.length, L₂[e i] = L₁[i]
  | [], [], .nil => ⟨Equiv.refl _, fun i => Fin.elim0 i⟩
  | a :: l₁, _ :: l₂, .cons _ hp => by
      obtain ⟨e, he⟩ := list_perm_finEquiv hp
      have hlen : l₁.length = l₂.length := hp.length_eq
      refine ⟨{
        toFun := fun i => if h0 : i.1 = 0 then ⟨0, Nat.succ_pos _⟩
          else ⟨(e ⟨i.1 - 1, by have := i.isLt; simp only [List.length_cons] at this; omega⟩).1 + 1,
            Nat.succ_lt_succ (e _).isLt⟩
        invFun := fun j => if h0 : j.1 = 0 then ⟨0, Nat.succ_pos _⟩
          else ⟨(e.symm ⟨j.1 - 1, by
              have := j.isLt; simp only [List.length_cons] at this; omega⟩).1 + 1,
            Nat.succ_lt_succ (e.symm _).isLt⟩
        left_inv := fun i => by
          ext; by_cases h0 : i.1 = 0 <;> simp [h0]; omega
        right_inv := fun j => by
          ext; by_cases h0 : j.1 = 0 <;> simp [h0]; omega
      }, fun i => ?_⟩
      by_cases h0 : i.1 = 0
      · have hi : i = ⟨0, Nat.succ_pos l₁.length⟩ := Fin.ext h0
        subst hi; rfl
      · have hi1 : (i.1 - 1) + 1 = i.1 := by omega
        have hk : i.1 - 1 < l₁.length := by have := i.isLt; simp at this; omega
        have hl2 : (e ⟨i.1 - 1, hk⟩).1 + 1 < (a :: l₂).length := by
          simp [Nat.succ_lt_succ (e ⟨i.1 - 1, hk⟩).isLt]
        have hs : ((if h : i.1 = 0 then (⟨0, Nat.succ_pos l₂.length⟩ : Fin (a :: l₂).length)
            else ⟨(e ⟨i.1 - 1, by have := i.isLt; simp at this; omega⟩).1 + 1,
              Nat.succ_lt_succ (e _).isLt⟩)).1 =
            (e ⟨i.1 - 1, hk⟩).1 + 1 := by simp [h0]
        exact (@getElem_eq_of_eq _ (a :: l₂) _ _ (by simp [h0]) hl2 hs).trans
          ((list_getElem_succ a l₂ (e ⟨i.1 - 1, hk⟩).isLt).trans
            ((he ⟨i.1 - 1, hk⟩).trans
              ((list_getElem_succ a l₁ hk).symm.trans
                (getElem_eq_of_eq (Nat.succ_lt_succ hk) i.isLt hi1))))
  | a :: b :: l, _ :: _ :: _, .swap _ _ _ => by
      let sw : Equiv.Perm (Fin (a :: b :: l).length) :=
        Equiv.swap ⟨0, Nat.succ_pos _⟩ ⟨1, Nat.succ_lt_succ (Nat.succ_pos _)⟩
      refine ⟨{
        toFun := fun i => ⟨(sw i).1, (sw i).isLt⟩
        invFun := fun i => ⟨(sw.symm i).1, (sw.symm i).isLt⟩
        left_inv := fun i => Fin.ext (congrArg Fin.val (sw.symm_apply_apply i))
        right_inv := fun i => Fin.ext (congrArg Fin.val (sw.apply_symm_apply i))
      }, fun i => ?_⟩
      rcases i with ⟨_ | _ | k, hk⟩
      · exact getElem_eq_of_eq _ (by simp) (congrArg Fin.val (Equiv.swap_apply_left _ _))
      · exact getElem_eq_of_eq _ (by simp) (congrArg Fin.val (Equiv.swap_apply_right _ _))
      · have hne0 : (⟨k + 2, hk⟩ : Fin (a :: b :: l).length) ≠ ⟨0, Nat.succ_pos _⟩ :=
          fun h => by have := congrArg Fin.val h; simp at this
        have hne1 : (⟨k + 2, hk⟩ : Fin (a :: b :: l).length) ≠
            ⟨1, Nat.succ_lt_succ (Nat.succ_pos _)⟩ :=
          fun h => by have := congrArg Fin.val h; simp at this
        exact getElem_eq_of_eq _ (by simpa using hk)
          (congrArg Fin.val (Equiv.swap_apply_of_ne_of_ne hne0 hne1))
  | _, _, .trans h₁₂ h₂₃ => by
      obtain ⟨e₁, he₁⟩ := list_perm_finEquiv h₁₂
      obtain ⟨e₂, he₂⟩ := list_perm_finEquiv h₂₃
      exact ⟨e₁.trans e₂, fun i => (he₂ (e₁ i)).trans (he₁ i)⟩

/-- Helper converting `(s.toList.map f).count a` into a `Finset.sum` over `s`. -/
private theorem list_count_map_eq_sum_finset {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (f : α → β) (a : β) :
    (s.toList.map f).count a = ∑ x ∈ s, (if f x = a then 1 else 0) := by
  have hsum : ∀ l : List α, (l.map f).count a = (l.map fun x => if f x = a then 1 else 0).sum := by
    intro l; induction l with
    | nil => simp
    | cons h t ih =>
        simp only [List.map_cons, List.count_cons, List.sum_cons, beq_iff_eq]
        by_cases ha : f h = a <;> (simp [ha, ih]; try omega)
  have hm : (s.toList.map fun x => if f x = a then (1 : Nat) else 0).sum =
      (s.val.map fun x => if f x = a then (1 : Nat) else 0).sum := by
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  rw [hsum, hm, ← Finset.sum_eq_multiset_sum]

/-- Partition any finite set carrying a fixed-point-free involution `τ` into disjoint `2`-element
ordered pairs `(a, τ a)`. -/
private theorem involution_pairs {α : Type*} [DecidableEq α] :
    ∀ (k : Nat) (S : Finset α) (τ : α → α), S.card ≤ k →
      (∀ a ∈ S, τ a ∈ S ∧ τ a ≠ a ∧ τ (τ a) = a) →
      ∃ ps : List (α × α),
        2 * ps.length = S.card ∧
        (ps.flatMap fun p => [p.1, p.2]).Perm S.toList ∧
        ∀ p ∈ ps, p.2 = τ p.1
  | 0, S, _, hk, _ => by
      have hS : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
      subst hS; exact ⟨[], by simp⟩
  | k + 1, S, τ, hk, hτ => by
      by_cases hne : S = ∅
      · subst hne; exact ⟨[], by simp⟩
      · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        obtain ⟨hta, hne_a, hinv_a⟩ := hτ a ha
        let S' := (S.erase a).erase (τ a)
        have hS'_card : S'.card + 2 = S.card := by
          have h1 : τ a ∈ S.erase a := Finset.mem_erase.mpr ⟨hne_a, hta⟩
          have h2 := Finset.card_erase_add_one h1
          have h3 := Finset.card_erase_add_one ha
          dsimp only [S']; omega
        have hτ' : ∀ x ∈ S', τ x ∈ S' ∧ τ x ≠ x ∧ τ (τ x) = x := fun x hx => by
          have hx1 := Finset.mem_erase.mp hx
          have hx2 := Finset.mem_erase.mp hx1.2
          obtain ⟨htx, hne_x, hinv_x⟩ := hτ x hx2.2
          refine ⟨Finset.mem_erase.mpr ⟨fun h => hx2.1 (by rw [← hinv_x, h, hinv_a]),
            Finset.mem_erase.mpr ⟨fun h => hx1.1 (by rw [← hinv_x, h]), htx⟩⟩, hne_x, hinv_x⟩
        obtain ⟨ps', hlen', hperm', hpair'⟩ := involution_pairs k S' τ (by omega) hτ'
        refine ⟨(a, τ a) :: ps', by simp [← hS'_card]; omega, ?_, fun p hp => ?_⟩
        · rw [List.flatMap_cons]
          have hnodup_l : (a :: τ a :: (ps'.flatMap fun p => [p.1, p.2])).Nodup := by
            refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_,
              hperm'.nodup_iff.mpr (Finset.nodup_toList S')⟩⟩
            · simp only [List.mem_cons, hne_a.symm, false_or]
              intro h; exact (Finset.mem_erase.mp ((Finset.mem_erase.mp
                (Finset.mem_toList.mp (hperm'.mem_iff.mp h))).2)).1 rfl
            · intro h; exact (Finset.mem_erase.mp (Finset.mem_toList.mp (hperm'.mem_iff.mp h))).1 rfl
          refine (List.perm_ext_iff_of_nodup hnodup_l (Finset.nodup_toList S)).mpr fun z => ?_
          simp only [List.mem_cons, Finset.mem_toList, hperm'.mem_iff]
          exact ⟨by rintro (rfl | rfl | hz) <;>
              [exact ha; exact hta; exact (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).2],
            fun hz => if hza : z = a then Or.inl hza else if hzt : z = τ a then Or.inr (Or.inl hzt)
              else Or.inr (Or.inr (Finset.mem_erase.mpr ⟨hzt, Finset.mem_erase.mpr ⟨hza, hz⟩⟩))⟩
        · rcases List.mem_cons.mp hp with rfl | hp'
          · rfl
          · exact hpair' p hp'

/-- Paired swap-gate layer on `Fin (P * 2)` wires (using `embedCopies` on `[⟨0, 1, i⟩]`). -/
private def pairedSwapLayer {n : Nat} (P : Nat) (i : Fin n) : SwapProg n (P * 2) :=
  embedCopies P 2 ⟨[⟨⟨0, by decide⟩, ⟨1, by decide⟩, i, by decide⟩]⟩

private theorem size_pairedSwapLayer {n : Nat} (P : Nat) (i : Fin n) :
    (pairedSwapLayer P i).size = P := by
  rw [pairedSwapLayer, size_embedCopies]; simp [SwapProg.size]

private theorem evalState_pairedSwapLayer {n : Nat} (P : Nat) (i : Fin n) (x : Fin n → Bool)
    (v : Fin (P * 2) → Bool) (j : Fin P) :
    ((pairedSwapLayer P i).evalState x v (finProdFinEquiv (j, ⟨0, by decide⟩)) =
      if x i then v (finProdFinEquiv (j, ⟨1, by decide⟩))
      else v (finProdFinEquiv (j, ⟨0, by decide⟩))) ∧
    ((pairedSwapLayer P i).evalState x v (finProdFinEquiv (j, ⟨1, by decide⟩)) =
      if x i then v (finProdFinEquiv (j, ⟨0, by decide⟩))
      else v (finProdFinEquiv (j, ⟨1, by decide⟩))) := by
  dsimp only [pairedSwapLayer]
  have h0 := evalState_embedCopies P 2 ⟨[⟨⟨0, by decide⟩, ⟨1, by decide⟩, i, by decide⟩]⟩ x v
    (finProdFinEquiv (j, ⟨0, by decide⟩))
  have h1 := evalState_embedCopies P 2 ⟨[⟨⟨0, by decide⟩, ⟨1, by decide⟩, i, by decide⟩]⟩ x v
    (finProdFinEquiv (j, ⟨1, by decide⟩))
  simp only [Equiv.symm_apply_apply] at h0 h1
  constructor
  · rw [h0]; cases hx : x i <;>
    simp [SwapProg.evalState, SwapProg.perm, SwapGate.perm, hx, Equiv.swap_apply_left]
  · rw [h1]; cases hx : x i <;>
    simp [SwapProg.evalState, SwapProg.perm, SwapGate.perm, hx, Equiv.swap_apply_right]

private theorem flatMap_pair_length {α : Type*} (ps : List (α × α)) :
    (ps.flatMap fun p => [p.1, p.2]).length = ps.length * 2 := by
  induction ps with
  | nil => rfl
  | cons _ _ ih => simp [ih]; omega

private theorem flatMap_pair_getElem {α : Type*} :
    ∀ (ps : List (α × α)) (j : Fin ps.length),
      let L := ps.flatMap fun p => [p.1, p.2]
      L[2 * j.1]'(by have := j.isLt; rw [flatMap_pair_length]; omega) = ps[j.1].1 ∧
      L[2 * j.1 + 1]'(by have := j.isLt; rw [flatMap_pair_length]; omega) = ps[j].2
  | [], j => Fin.elim0 j
  | p :: rest, j => by
      have hlen := flatMap_pair_length rest
      have hlen2 := flatMap_pair_length (p :: rest)
      refine ⟨?_, ?_⟩
      · rcases j with ⟨_ | k, hk⟩
        · rfl
        · have ih := flatMap_pair_getElem rest ⟨k, by simp at hk; omega⟩
          have hb1 : 2 * (k + 1) < ((p :: rest).flatMap fun q => [q.1, q.2]).length := by
            rw [hlen2]; simp at hk; omega
          have hb2 : 2 * k + 2 < (p.1 :: p.2 :: rest.flatMap fun q => [q.1, q.2]).length := by
            simp [hlen]; simp at hk; omega
          exact (getElem_eq_of_eq hb1 hb2 (by omega)).trans ih.1
      · rcases j with ⟨_ | k, hk⟩
        · rfl
        · have ih := flatMap_pair_getElem rest ⟨k, by simp at hk; omega⟩
          have hb1 : 2 * (k + 1) + 1 < ((p :: rest).flatMap fun q => [q.1, q.2]).length := by
            rw [hlen2]; simp at hk; omega
          have hb2 : 2 * k + 1 + 2 < (p.1 :: p.2 :: rest.flatMap fun q => [q.1, q.2]).length := by
            simp [hlen]; simp at hk; omega
          exact (getElem_eq_of_eq hb1 hb2 (by omega)).trans ih.2

private theorem finRange_rep_count {α : Type*} [DecidableEq α] {u W : Nat} {S : Finset α}
    (lbl : Fin W ≃ S) (a : α) :
    ((List.finRange (u * W)).map fun idx => (lbl (finProdFinEquiv.symm idx).2).1).count a =
      u * ∑ k ∈ S, if k = a then 1 else 0 := by
  have hc : ∀ (l : List (Fin (u * W))) (q : Fin (u * W) → α),
      (l.map q).count a = (l.map fun x => if q x = a then 1 else 0).sum := fun l q => by
    induction l with
    | nil => simp
    | cons z zs ih =>
        simp only [List.map_cons, List.count_cons, List.sum_cons, beq_iff_eq]
        by_cases hz : q z = a
        · simp [hz, ih]; omega
        · simp [hz, ih]
  rw [hc, ← Fin.sum_univ_def, Fintype.sum_equiv finProdFinEquiv.symm
    (fun idx => if (lbl (finProdFinEquiv.symm idx).2).1 = a then 1 else 0)
    (fun p : Fin u × Fin W => if (lbl p.2).1 = a then 1 else 0) (fun _ => rfl),
    Fintype.sum_prod_type]
  have hin : ∀ _ : Fin u, (∑ r : Fin W, if (lbl r).1 = a then 1 else 0) =
      ∑ k ∈ S, if k = a then 1 else 0 := fun _ => by
    rw [Fintype.sum_equiv lbl _ (fun k : S => if k.1 = a then 1 else 0) fun _ => rfl]
    rw [Finset.univ_eq_attach, Finset.sum_attach S (fun k => if k = a then 1 else 0)]
  rw [Finset.sum_congr rfl fun x _ => hin x, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]

private noncomputable def finsetToEquiv {α : Type*} [DecidableEq α] (s : Finset α) :
    Fin s.toList.length ≃ s :=
  Equiv.ofBijective (fun k => ⟨s.toList[k], Finset.mem_toList.mp (List.getElem_mem k.isLt)⟩)
    ⟨fun k₁ k₂ h => Fin.ext ((List.Nodup.getElem_inj_iff (Finset.nodup_toList s)).mp
        (congrArg Subtype.val h)),
     fun ⟨a, ha⟩ => by
        obtain ⟨k, hk, heq⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr ha)
        exact ⟨⟨k, hk⟩, Subtype.ext heq⟩⟩

private theorem orbSet_lbl_of_pairs {n Ph : Nat} {g : BoolFn n} {i : Fin n}
    (ps : List (BoolFn n × BoolFn n)) (hps_len : ps.length = Ph)
    (hps_perm : (ps.flatMap fun p => [p.1, p.2]).Perm (orbSet g).toList)
    (hps_pair : ∀ p ∈ ps, p.2 = negInput p.1 i) :
    ∃ lbl : Fin (Ph * 2) ≃ orbSet g,
      (∀ w : Fin (Ph * 2),
        (lbl w).1 = getElem (ps.flatMap fun p => [p.1, p.2]) w.1 (by
          rw [flatMap_pair_length, hps_len]; exact w.isLt)) ∧
      (∀ j : Fin Ph,
        (lbl (finProdFinEquiv (j, ⟨1, by decide⟩))).1 =
          negInput (lbl (finProdFinEquiv (j, ⟨0, by decide⟩))).1 i) := by
  let L_pair := ps.flatMap fun p => [p.1, p.2]
  have hL_len : L_pair.length = Ph * 2 := by rw [flatMap_pair_length, hps_len]
  obtain ⟨e_orb, he_orb⟩ := list_perm_finEquiv hps_perm
  let lbl : Fin (Ph * 2) ≃ orbSet g :=
    ((Fin.castOrderIso hL_len.symm).toEquiv.trans e_orb).trans (finsetToEquiv (orbSet g))
  have hlbl_eq : ∀ w : Fin (Ph * 2),
      (lbl w).1 = L_pair[w.1]'(by rw [hL_len]; exact w.isLt) := fun w => by
    dsimp only [lbl, finsetToEquiv, Equiv.trans_apply, Equiv.ofBijective_apply]
    exact he_orb ⟨w.1, by change w.1 < L_pair.length; rw [hL_len]; exact w.isLt⟩
  refine ⟨lbl, hlbl_eq, fun j => ?_⟩
  rw [hlbl_eq, hlbl_eq]
  have hfg := flatMap_pair_getElem ps ⟨j.1, by omega⟩
  have hj0 : (finProdFinEquiv (j, (⟨0, by decide⟩ : Fin 2))).1 = 2 * j.1 := by
    simp [finProdFinEquiv, Nat.mul_comm]
  have hj1 : (finProdFinEquiv (j, (⟨1, by decide⟩ : Fin 2))).1 = 2 * j.1 + 1 := by
    simp [finProdFinEquiv, Nat.mul_comm]; omega
  exact (getElem_eq_of_eq _ _ hj1).trans <| hfg.2.trans <|
    (hps_pair ps[j.1] (List.getElem_mem _)).trans <|
    congrArg (fun q => negInput q i) ((getElem_eq_of_eq _ _ hj0).trans hfg.1).symm

private theorem combine_pair_eval {n P_half : Nat} {f : BoolFn n} (i : Fin n)
    (lbl : Fin (P_half * 2) ≃ orbSet f)
    (hpairs : ∀ j : Fin P_half,
      (lbl (finProdFinEquiv (j, ⟨1, by decide⟩))).1 =
        negInput (lbl (finProdFinEquiv (j, ⟨0, by decide⟩))).1 i)
    (P_pre : SwapProg n (P_half * 2))
    (hpre : ∀ x : Fin n → Bool,
      P_pre.evalState x (fun w => (lbl w).1 (fun _ => false)) =
        fun w => restrictBit (lbl w).1 i false x) :
    let P := P_pre.append (pairedSwapLayer P_half i)
    P.size = P_pre.size + P_half ∧
    ∀ x : Fin n → Bool,
      P.evalState x (fun w => (lbl w).1 (fun _ => false)) = fun w => (lbl w).1 x := by
  intro P
  refine ⟨by simp [P, SwapProg.size_append, size_pairedSwapLayer], fun x => ?_⟩
  funext w
  let pr := finProdFinEquiv.symm w
  have hw : w = finProdFinEquiv pr := (finProdFinEquiv.apply_symm_apply w).symm
  rw [hw]
  dsimp only [P]
  rw [SwapProg.evalState_append, hpre x]
  rcases pr with ⟨j, r⟩
  have hsw := evalState_pairedSwapLayer P_half i x (fun u => restrictBit (lbl u).1 i false x) j
  have hne : (lbl (finProdFinEquiv (j, ⟨1, by decide⟩))).1 =
      negInput (lbl (finProdFinEquiv (j, ⟨0, by decide⟩))).1 i := hpairs j
  have hres1 : restrictBit (lbl (finProdFinEquiv (j, ⟨1, by decide⟩))).1 i false =
      restrictBit (lbl (finProdFinEquiv (j, ⟨0, by decide⟩))).1 i true := by
    rw [hne, restrictBit_negInput]; rfl
  have hres0 : restrictBit (lbl (finProdFinEquiv (j, ⟨0, by decide⟩))).1 i false =
      restrictBit (lbl (finProdFinEquiv (j, ⟨1, by decide⟩))).1 i true := by
    have h0 : (lbl (finProdFinEquiv (j, ⟨0, by decide⟩))).1 =
        negInput (lbl (finProdFinEquiv (j, ⟨1, by decide⟩))).1 i := by
      rw [hne, negInput_negInput]
    rw [h0, restrictBit_negInput]; rfl
  have hf_val : ∀ (g : BoolFn n),
      (if x i then restrictBit g i true x else restrictBit g i false x) = g x := fun g => by
    cases hx : x i
    · have h : Function.update x i false = x := by rw [← hx, Function.update_eq_self]
      simp [restrictBit, h]
    · have h : Function.update x i true = x := by rw [← hx, Function.update_eq_self]
      simp [restrictBit, h]
  fin_cases r
  · rw [hsw.1, hres1]; exact hf_val _
  · rw [hsw.2, hres0]; exact hf_val _

/-- **Lemma 5.12 (`[RZ21-E1]` Constructive Orbit Swap-Gate BP):**
For every `f : BoolFn n`, there exists a `(orbSet f).card`-wire swap-gate branching program `P`
with start bijection `lbl : Fin (orbSet f).card ≃ orbSet f` (`orbFiberCount f true` start-`1`
wires and `orbFiberCount f false` start-`0` wires) evaluating all of `orbSet f` simultaneously
with `2^n * P.edges = 2 * |Orb(f)| * minDepthSum f` (`P.edges ≤ 2 * |Orb(f)| * n`). -/
theorem orbSwapBP_exists {n : Nat} (f : BoolFn n) :
    ∃ (P : SwapProg n (orbSet f).card) (lbl : Fin (orbSet f).card ≃ orbSet f),
      (2 ^ n * P.edges = 2 * (orbSet f).card * minDepthSum f) ∧
      (P.edges ≤ 2 * (orbSet f).card * n) ∧
      (∀ x : Fin n → Bool,
        P.evalState x (fun w => (lbl w).1 (fun _ => false)) = fun w => (lbl w).1 x) := by
  have hconst_case : ∀ {g : BoolFn n}, (g = fnZero n ∨ g = fnOne n) → minDepthSum g = 0 →
      ∃ (P : SwapProg n (orbSet g).card) (lbl : Fin (orbSet g).card ≃ orbSet g),
        (2 ^ n * P.edges = 2 * (orbSet g).card * minDepthSum g) ∧
        (∀ x : Fin n → Bool,
          P.evalState x (fun w => (lbl w).1 (fun _ => false)) = fun w => (lbl w).1 x) := by
    intro g hc hmd
    have horb1 : orbSet g = {g} := by
      ext q; simp only [mem_orbSet_iff, Finset.mem_singleton]
      exact ⟨by rintro ⟨_, rfl⟩; funext x; rcases hc with rfl | rfl <;> rfl,
        by rintro rfl; exact ⟨fun _ => false, shiftFn_zero _⟩⟩
    have hcard1 : (orbSet g).card = 1 := by rw [horb1, Finset.card_singleton]
    refine ⟨SwapProg.empty n _, Equiv.ofBijective (fun _ => ⟨g, mem_orbSet_self g⟩)
      ⟨fun a b _ => Fin.ext (by omega), fun ⟨y, hy⟩ => ⟨⟨0, by omega⟩, Subtype.ext <| by
        rw [horb1, Finset.mem_singleton] at hy; exact hy.symm⟩⟩,
      by simp [SwapProg.empty, SwapProg.edges, SwapProg.size, hmd],
      fun x => funext fun w => by
        dsimp only [SwapProg.evalState, SwapProg.empty, SwapProg.perm, swapListPerm_nil]
        rcases hc with rfl | rfl <;> rfl⟩
  have hind : ∀ (k : Nat) (S : Finset (Fin n)) (g : BoolFn n),
      S.card ≤ k → DependsOnlyOn g S →
      ∃ (P : SwapProg n (orbSet g).card) (lbl : Fin (orbSet g).card ≃ orbSet g),
        (2 ^ n * P.edges = 2 * (orbSet g).card * minDepthSum g) ∧
        (∀ x : Fin n → Bool,
          P.evalState x (fun w => (lbl w).1 (fun _ => false)) = fun w => (lbl w).1 x) := by
    intro k
    induction k with
    | zero =>
        intro S g hk hdep
        have hS0 : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
        subst hS0
        have hmd : minDepthSum g = 0 := by
          rcases dAvg_split_on hdep with ⟨_, hm, _⟩ | ⟨i, hi, _⟩
          · exact hm
          · exact absurd hi (Finset.notMem_empty i)
        exact hconst_case (eq_const_of_dependsOnlyOn_empty hdep) hmd
    | succ k ih =>
        intro S g hk hdep
        rcases dAvg_split_on hdep with ⟨hc, hm0, _⟩ | ⟨i, hiS, hne, hdep0, hdep1, hnat, _⟩
        · exact hconst_case hc hm0
        · have hk' : (S.erase i).card ≤ k := by have := Finset.card_erase_lt_of_mem hiS; omega
          let g₀ := restrictBit g i false
          let g₁ := restrictBit g i true
          have hres0_zero : ∀ h : BoolFn n, (restrictBit h i false) (fun _ => false) =
              h (fun _ => false) := fun h => by
            simp only [restrictBit]; congr 1; ext j; by_cases hj : j = i <;> simp [hj]
          rcases orb_restrict_sum g i with
            ⟨heq01, hu_pos, _, hcard1, hnat_sum, _⟩ |
            ⟨hne01, hu0_pos, hu1_pos, hcard0, hcard1, _, _⟩
          · obtain ⟨P₁, lbl₁, h1_edge, h1_eval⟩ := ih (S.erase i) g₁ hk' hdep1
            have htau : ∀ h ∈ orbSet g, negInput h i ∈ orbSet g ∧
                negInput h i ≠ h ∧ negInput (negInput h i) i = h := fun h hh => by
              refine ⟨negInput_mem_orbSet hh i, ?_, negInput_negInput h i⟩
              intro heq
              obtain ⟨s, rfl⟩ := (mem_orbSet_iff g h).mp hh
              have hinv := congrArg (fun q => shiftFn q s) heq
              rw [← shiftFn_negInput_comm, shiftFn_shiftFn, shiftFn_shiftFn] at hinv
              have hz : (fun j => xor (s j) (s j)) = fun _ => false := by
                funext j; cases s j <;> rfl
              simp only [hz, shiftFn_zero] at hinv
              exact hne hinv
            obtain ⟨ps, hps_len, hps_perm, hps_pair⟩ :=
              involution_pairs (orbSet g).card (orbSet g) (fun h => negInput h i) le_rfl htau
            let L_pair := ps.flatMap fun p => [p.1, p.2]
            let Ph := ps.length
            have hPh2 : Ph * 2 = (orbSet g).card := by omega
            obtain ⟨lbl_Ph, hlbl_eq, hpairs_Ph⟩ := orbSet_lbl_of_pairs ps rfl hps_perm hps_pair
            let u := (orbSet g).card / (orbSet g₁).card
            let L_res := L_pair.map (fun h => restrictBit h i false)
            let L_rep := (List.finRange (u * (orbSet g₁).card)).map
              fun idx => (lbl₁ (finProdFinEquiv.symm idx).2).1
            have hperm_res : L_res.Perm L_rep := by
              rw [List.perm_iff_count]; intro a
              have h1 : L_res.count a = ((orbSet g).toList.map fun h => restrictBit h i false).count a := by
                dsimp only [L_res, L_pair]
                exact (hps_perm.map _).count_eq a
              rw [h1, list_count_map_eq_sum_finset, (hnat_sum fun x => if x = a then 1 else 0).1,
                finRange_rep_count]
            obtain ⟨e_rep, he_rep⟩ := list_perm_finEquiv hperm_res
            have hlen_res : L_res.length = Ph * 2 := by
              simp only [L_res, L_pair, List.length_map, flatMap_pair_length]; rfl
            have hlen_rep : L_rep.length = u * (orbSet g₁).card := by simp [L_rep]
            let σ : Fin (Ph * 2) ≃ Fin (u * (orbSet g₁).card) :=
              ((Fin.castOrderIso hlen_res.symm).toEquiv.trans e_rep).trans
                (Fin.castOrderIso hlen_rep).toEquiv
            have hσ : ∀ w : Fin (Ph * 2),
                (lbl₁ (finProdFinEquiv.symm (σ w)).2).1 = restrictBit (lbl_Ph w).1 i false := fun w => by
              have hw_rep := he_rep ((Fin.castOrderIso hlen_res.symm).toEquiv w)
              have hidx_eq : ((Fin.castOrderIso hlen_res.symm).toEquiv w).1 = w.1 := rfl
              have hL : L_res[((Fin.castOrderIso hlen_res.symm).toEquiv w).1]'(by
                  rw [hidx_eq, hlen_res]; exact w.isLt) = restrictBit (lbl_Ph w).1 i false := by
                rw [getElem_eq_of_eq _ (by rw [hlen_res]; exact w.isLt) hidx_eq]
                simp only [L_res, List.getElem_map]
                rw [hlbl_eq]
              have hrep_at : L_rep[(e_rep ((Fin.castOrderIso hlen_res.symm).toEquiv w)).1]'((e_rep _).isLt) =
                  (lbl₁ (finProdFinEquiv.symm (σ w)).2).1 := by
                simp only [L_rep, List.getElem_map, List.getElem_finRange]; rfl
              exact hrep_at.symm.trans (hw_rep.trans hL)
            let P_pre : SwapProg n (Ph * 2) := (embedCopies u (orbSet g₁).card P₁).embed σ.symm.toEmbedding
            have hpre_eval : ∀ x : Fin n → Bool,
                P_pre.evalState x (fun w => (lbl_Ph w).1 (fun _ => false)) =
                  fun w => restrictBit (lbl_Ph w).1 i false x := by
              intro x; funext w
              conv_lhs => rw [(σ.symm_apply_apply w).symm]
              dsimp only [P_pre]
              change (SwapProg.embed σ.symm.toEmbedding (embedCopies u (orbSet g₁).card P₁)).evalState x
                  (fun w => (lbl_Ph w).1 (fun _ => false)) (σ.symm.toEmbedding (σ w)) = _
              rw [SwapProg.evalState_embed_apply]
              simp only [Equiv.coe_toEmbedding]
              rw [evalState_embedCopies]; dsimp only
              have hinit_eq : (fun r : Fin (orbSet g₁).card =>
                  (lbl_Ph (σ.symm (finProdFinEquiv ((finProdFinEquiv.symm (σ w)).1, r)))).1
                    (fun _ => false)) = fun r => (lbl₁ r).1 (fun _ => false) := by
                funext r
                rw [← hres0_zero (lbl_Ph _).1, ← hσ (σ.symm _), σ.apply_symm_apply]
                simp [Equiv.symm_apply_apply]
              rw [hinit_eq, h1_eval x]
              exact congrFun (hσ w) x
            obtain ⟨hcmb_sz, hcmb_ev⟩ := combine_pair_eval i lbl_Ph hpairs_Ph P_pre hpre_eval
            let eqv_fin : Fin (Ph * 2) ≃ Fin (orbSet g).card := (Fin.castOrderIso hPh2).toEquiv
            refine ⟨((P_pre.append (pairedSwapLayer Ph i)).embed eqv_fin.toEmbedding),
              eqv_fin.symm.trans lbl_Ph, ?_, ?_⟩
            · have hsz : ((P_pre.append (pairedSwapLayer Ph i)).embed eqv_fin.toEmbedding).size =
                  u * P₁.size + Ph := by
                rw [SwapProg.size_embed, hcmb_sz]
                dsimp only [P_pre, Ph]; simp [SwapProg.size_embed, size_embedCopies]
              have h_dAvg : dAvg g₀ = dAvg g₁ := dAvg_mem_orbSet (heq01 ▸ mem_orbSet_self g₀)
              have hmin_eq : minDepthSum g₀ = minDepthSum g₁ := by
                unfold dAvg at h_dAvg
                have h2n_ne : (2 ^ n : ℝ) ≠ 0 := by positivity
                have hm : (minDepthSum g₀ : ℝ) = (minDepthSum g₁ : ℝ) := by
                  linarith [mul_right_cancel₀ h2n_ne ((div_eq_div_iff h2n_ne h2n_ne).mp h_dAvg)]
                exact_mod_cast hm
              have hmin_f : minDepthSum g = minDepthSum g₁ + 2 ^ n := by
                change 2 * minDepthSum g = minDepthSum g₀ + minDepthSum g₁ + 2 * 2 ^ n at hnat; omega
              simp only [SwapProg.edges, hsz]; rw [hmin_f]
              have hu_mul : (orbSet g).card = u * (orbSet g₁).card := hcard1
              have h1e : 2 ^ n * (4 * P₁.size) = 2 * (orbSet g₁).card * minDepthSum g₁ := h1_edge
              calc 2 ^ n * (4 * (u * P₁.size + Ph))
                  = u * (2 ^ n * (4 * P₁.size)) + 2 ^ n * (2 * (2 * Ph)) := by ring
                _ = u * (2 * (orbSet g₁).card * minDepthSum g₁) + 2 ^ n * (2 * (orbSet g).card) := by
                    rw [h1e, Nat.mul_comm 2 Ph, hPh2]
                _ = 2 * (u * (orbSet g₁).card) * minDepthSum g₁ + 2 * (orbSet g).card * 2 ^ n := by ring
                _ = 2 * (orbSet g).card * (minDepthSum g₁ + 2 ^ n) := by rw [← hu_mul]; ring
            · intro x; funext w
              conv_lhs => rw [(eqv_fin.apply_symm_apply w).symm]
              change (SwapProg.embed eqv_fin.toEmbedding (P_pre.append (pairedSwapLayer Ph i))).evalState x
                  (fun w => ((eqv_fin.symm.trans lbl_Ph) w).1 (fun _ => false))
                  (eqv_fin.toEmbedding (eqv_fin.symm w)) = _
              rw [SwapProg.evalState_embed_apply]
              have hinit_eq : (fun r : Fin (Ph * 2) =>
                  ((eqv_fin.symm.trans lbl_Ph) (eqv_fin.toEmbedding r)).1 (fun _ => false)) =
                  fun r => (lbl_Ph r).1 (fun _ => false) := by funext r; simp
              rw [hinit_eq, hcmb_ev x]; simp
          · obtain ⟨P₀, lbl₀, h0_edge, h0_eval⟩ := ih (S.erase i) g₀ hk' hdep0
            obtain ⟨P₁, lbl₁, h1_edge, h1_eval⟩ := ih (S.erase i) g₁ hk' hdep1
            let U := (Finset.univ : Finset (Fin n)).erase i
            let H₀ := orbT g U
            let Ph := H₀.card
            have hdisj := orbSet_disjoint_split g i hne01
            have hPh2 : Ph * 2 = (orbSet g).card := by
              dsimp only [Ph, H₀, U]; linarith [hdisj.2.2.2]
            let ps := H₀.toList.map fun h => (h, negInput h i)
            have hps_len : ps.length = Ph := by dsimp only [Ph]; simp [ps]
            let L_pair := ps.flatMap fun p => [p.1, p.2]
            have hperm_pair : L_pair.Perm (orbSet g).toList := by
              have hnodup_l : L_pair.Nodup := by
                have hnd_u := Finset.nodup_toList H₀
                have hflat_eq : ∀ l : List (BoolFn n), l.Nodup → (∀ h ∈ l, h ∈ H₀) →
                    ((l.map fun h => (h, negInput h i)).flatMap (fun p => [p.1, p.2])).Nodup := by
                  intro l
                  induction l with
                  | nil => intro _ _; simp
                  | cons a rest ih_l =>
                      intro hnd hsub
                      obtain ⟨ha, hr⟩ := List.nodup_cons.mp hnd
                      simp only [List.map_cons, List.flatMap_cons, List.cons_append, List.nil_append,
                        List.nodup_cons]
                      have hr_sub : ∀ h ∈ rest, h ∈ H₀ := fun h hh => hsub h (List.mem_cons_of_mem _ hh)
                      have hmem_rest : ∀ z, z ∈ (rest.map fun h => (h, negInput h i)).flatMap
                          (fun p => [p.1, p.2]) → (∃ w ∈ rest, z = w ∨ z = negInput w i) := by
                        intro z hz; simp only [List.mem_flatMap, List.mem_map] at hz
                        obtain ⟨p, ⟨w, hw, rfl⟩, hzp⟩ := hz
                        rcases List.mem_cons.mp hzp with rfl | hzp'
                        · exact ⟨z, hw, Or.inl rfl⟩
                        · rw [List.mem_singleton] at hzp'; exact ⟨w, hw, Or.inr hzp'⟩
                      have hshift_mem : ∀ w ∈ H₀, negInput w i ∈ orbT (negInput g i) U := fun w hw => by
                        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hw
                        exact Finset.mem_image.mpr ⟨s, hs, shiftFn_negInput_comm g s i⟩
                      refine ⟨fun hm => ?_, fun hm => ?_, ih_l hr hr_sub⟩
                      · rcases List.mem_cons.mp hm with heq | hm'
                        · exact (Finset.disjoint_left.mp hdisj.1) (hsub a List.mem_cons_self)
                            (heq ▸ hshift_mem a (hsub a List.mem_cons_self))
                        · obtain ⟨w, hw, rfl | heq⟩ := hmem_rest _ hm'
                          · exact ha hw
                          · exact (Finset.disjoint_left.mp hdisj.1) (hsub a List.mem_cons_self)
                              (heq ▸ hshift_mem w (hr_sub w hw))
                      · obtain ⟨w, hw, heq | heq⟩ := hmem_rest _ hm
                        · exact (Finset.disjoint_left.mp hdisj.1) (hr_sub w hw)
                            (heq ▸ hshift_mem a (hsub a List.mem_cons_self))
                        · exact ha (negInput_injective i heq ▸ hw)
                exact hflat_eq H₀.toList hnd_u fun h hh => Finset.mem_toList.mp hh
              refine (List.perm_ext_iff_of_nodup hnodup_l (Finset.nodup_toList (orbSet g))).mpr fun z => ?_
              simp only [L_pair, ps, List.mem_flatMap, List.mem_map, Finset.mem_toList,
                List.mem_cons, List.not_mem_nil, or_false, hdisj.2.1, Finset.mem_union]
              constructor
              · rintro ⟨_, ⟨h, hh, rfl⟩, rfl | rfl⟩
                · left; exact hh
                · right
                  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hh
                  exact Finset.mem_image.mpr ⟨s, hs, shiftFn_negInput_comm g s i⟩
              · rintro (hz | hz)
                · exact ⟨_, ⟨z, hz, rfl⟩, Or.inl rfl⟩
                · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hz
                  exact ⟨_, ⟨shiftFn g s, Finset.mem_image.mpr ⟨s, hs, rfl⟩, rfl⟩,
                    Or.inr (shiftFn_negInput_comm g s i)⟩
            have hps_pair : ∀ p ∈ ps, p.2 = negInput p.1 i := fun p hp => by
              obtain ⟨h, _, rfl⟩ := List.mem_map.mp hp; rfl
            obtain ⟨lbl_Ph, hlbl_eq, hpairs_Ph⟩ := orbSet_lbl_of_pairs ps hps_len hperm_pair hps_pair
            let u₀ := (orbSet g).card / (2 * (orbSet g₀).card)
            let u₁ := (orbSet g).card / (2 * (orbSet g₁).card)
            have hu0_card : u₀ * (orbSet g₀).card = Ph := by
              have h20 : 2 * (u₀ * (orbSet g₀).card) = 2 * Ph := by
                rw [← mul_assoc, ← hcard0, ← hPh2, Nat.mul_comm]
              omega
            have hu1_card : u₁ * (orbSet g₁).card = Ph := by
              have h21 : 2 * (u₁ * (orbSet g₁).card) = 2 * Ph := by
                rw [← mul_assoc, ← hcard1, ← hPh2, Nat.mul_comm]
              omega
            have hfib_rep : ∀ (b : Bool) (W_b : Nat) (lbl_b : Fin W_b ≃ orbSet (restrictBit g i b))
                (u_b : Nat) (hu_b : u_b * W_b = Ph),
                (H₀.toList.map fun h => restrictBit h i b).Perm
                  ((List.finRange (u_b * W_b)).map fun idx => (lbl_b (finProdFinEquiv.symm idx).2).1) := by
              intro b W_b lbl_b u_b hu_b
              rw [List.perm_iff_count]; intro a
              rw [list_count_map_eq_sum_finset]
              have hsum_t := sum_orbT_restrictBit g i b (fun x : BoolFn n => if x = a then 1 else 0)
              dsimp only at hsum_t
              have hu_eq_b : (orbT g U).card / (orbSet (restrictBit g i b)).card = u_b := by
                have hlen_w : W_b = (orbSet (restrictBit g i b)).card := by
                  simpa using Fintype.card_congr lbl_b
                have hpos_b : 0 < (orbSet (restrictBit g i b)).card :=
                  Finset.card_pos.mpr ⟨_, mem_orbSet_self _⟩
                apply Nat.eq_of_mul_eq_mul_right hpos_b
                have hdiv := (orbT_restrict_uniform_fibers g i b).2.1
                dsimp only at hdiv
                rw [← hdiv]
                change H₀.card = u_b * (orbSet (restrictBit g i b)).card
                rw [← hlen_w, hu_b]
              rw [hu_eq_b] at hsum_t
              simp only [smul_eq_mul] at hsum_t
              rw [hsum_t, finRange_rep_count]
            obtain ⟨e0, he0⟩ := list_perm_finEquiv (hfib_rep false _ lbl₀ u₀ hu0_card)
            obtain ⟨e1, he1⟩ := list_perm_finEquiv (hfib_rep true _ lbl₁ u₁ hu1_card)
            let L0 := H₀.toList.map fun h => restrictBit h i false
            let L1 := H₀.toList.map fun h => restrictBit h i true
            have hL0_len : L0.length = Ph := by simp [L0, H₀, Ph, Finset.length_toList]
            have hL1_len : L1.length = Ph := by simp [L1, H₀, Ph, Finset.length_toList]
            let σ₀ : Fin Ph ≃ Fin (u₀ * (orbSet g₀).card) :=
              ((Fin.castOrderIso hL0_len.symm).toEquiv.trans e0).trans (Fin.castOrderIso (by simp)).toEquiv
            let σ₁ : Fin Ph ≃ Fin (u₁ * (orbSet g₁).card) :=
              ((Fin.castOrderIso hL1_len.symm).toEquiv.trans e1).trans (Fin.castOrderIso (by simp)).toEquiv
            have hσ0 : ∀ j : Fin Ph,
                (lbl₀ (finProdFinEquiv.symm (σ₀ j)).2).1 =
                  restrictBit (lbl_Ph (finProdFinEquiv (j, ⟨0, by decide⟩))).1 i false := fun j => by
              have hw_r := he0 ((Fin.castOrderIso hL0_len.symm).toEquiv j)
              have hj_pair : (lbl_Ph (finProdFinEquiv (j, ⟨0, by decide⟩))).1 =
                  H₀.toList[j.1]'(by simp only [Finset.length_toList]; exact j.isLt) := by
                rw [hlbl_eq]
                have hfg := flatMap_pair_getElem ps ⟨j.1, hps_len.symm ▸ j.isLt⟩
                have hj0 : (finProdFinEquiv (j, (⟨0, by decide⟩ : Fin 2))).1 = 2 * j.1 := by
                  simp [finProdFinEquiv, Nat.mul_comm]
                exact (getElem_eq_of_eq _ _ hj0).trans <| hfg.1.trans (by simp [ps])
              let k0 := e0 ((Fin.castOrderIso hL0_len.symm).toEquiv j)
              have h2_eq : (finProdFinEquiv.symm (σ₀ j)).2 =
                  (finProdFinEquiv.symm ⟨k0.1, by
                    simpa only [List.length_map, List.length_finRange] using k0.isLt⟩).2 := by
                dsimp only [σ₀, k0]; ext; simp [finProdFinEquiv]; rfl
              rw [hj_pair, h2_eq]; simpa [L0, k0] using hw_r
            have hσ1 : ∀ j : Fin Ph,
                (lbl₁ (finProdFinEquiv.symm (σ₁ j)).2).1 =
                  restrictBit (lbl_Ph (finProdFinEquiv (j, ⟨1, by decide⟩))).1 i false := fun j => by
              have hw_r := he1 ((Fin.castOrderIso hL1_len.symm).toEquiv j)
              have hj_pair : restrictBit (lbl_Ph (finProdFinEquiv (j, ⟨1, by decide⟩))).1 i false =
                  restrictBit (H₀.toList[j.1]'(by simp only [Finset.length_toList]; exact j.isLt)) i true := by
                rw [hpairs_Ph j, restrictBit_negInput, hlbl_eq]
                have hfg := flatMap_pair_getElem ps ⟨j.1, hps_len.symm ▸ j.isLt⟩
                have hj0 : (finProdFinEquiv (j, (⟨0, by decide⟩ : Fin 2))).1 = 2 * j.1 := by
                  simp [finProdFinEquiv, Nat.mul_comm]
                exact congrArg (fun q => restrictBit q i true)
                  ((getElem_eq_of_eq _ _ hj0).trans <| hfg.1.trans (by simp [ps]))
              let k1 := e1 ((Fin.castOrderIso hL1_len.symm).toEquiv j)
              have h2_eq : (finProdFinEquiv.symm (σ₁ j)).2 =
                  (finProdFinEquiv.symm ⟨k1.1, by
                    simpa only [List.length_map, List.length_finRange] using k1.isLt⟩).2 := by
                dsimp only [σ₁, k1]; ext; simp [finProdFinEquiv]; rfl
              rw [hj_pair, h2_eq]; simpa [L1, k1] using hw_r
            let eqv_sum :
                Fin Ph × Fin 2 ≃ Fin (u₀ * (orbSet g₀).card) ⊕ Fin (u₁ * (orbSet g₁).card) :=
              { toFun := fun ⟨j, r⟩ => if r.1 = 0 then Sum.inl (σ₀ j) else Sum.inr (σ₁ j)
                invFun := fun s => match s with
                  | Sum.inl k => (σ₀.symm k, ⟨0, by decide⟩)
                  | Sum.inr k => (σ₁.symm k, ⟨1, by decide⟩)
                left_inv := fun ⟨j, r⟩ => by fin_cases r <;> simp
                right_inv := fun s => by rcases s with k | k <;> simp }
            let eqv_LR : Fin (Ph * 2) ≃ Fin (u₀ * (orbSet g₀).card + u₁ * (orbSet g₁).card) :=
              (finProdFinEquiv.symm.trans eqv_sum).trans finSumFinEquiv
            let P_sum := sumSwapProg (embedCopies u₀ (orbSet g₀).card P₀)
              (embedCopies u₁ (orbSet g₁).card P₁)
            let P_pre : SwapProg n (Ph * 2) := P_sum.embed eqv_LR.symm.toEmbedding
            have hpre_eval : ∀ x : Fin n → Bool,
                P_pre.evalState x (fun w => (lbl_Ph w).1 (fun _ => false)) =
                  fun w => restrictBit (lbl_Ph w).1 i false x := by
              intro x; funext w
              conv_lhs => rw [(eqv_LR.symm_apply_apply w).symm]
              dsimp only [P_pre]
              change (SwapProg.embed eqv_LR.symm.toEmbedding P_sum).evalState x
                  (fun w => (lbl_Ph w).1 (fun _ => false)) (eqv_LR.symm.toEmbedding (eqv_LR w)) = _
              rw [SwapProg.evalState_embed_apply]; simp only [Equiv.coe_toEmbedding]
              rcases pr : finProdFinEquiv.symm w with ⟨j, r⟩
              have hw_pr : w = finProdFinEquiv (j, r) := by rw [← pr, finProdFinEquiv.apply_symm_apply]
              fin_cases r
              · have heqv0 : eqv_LR w = finSumFinEquiv (Sum.inl (σ₀ j)) := by
                  simp [eqv_LR, eqv_sum, hw_pr]
                rw [heqv0, (evalState_sumSwapProg _ _ _ _).1, evalState_embedCopies]; dsimp only
                have hinit : (fun r' => (lbl_Ph (eqv_LR.symm (finSumFinEquiv (Sum.inl
                    (finProdFinEquiv ((finProdFinEquiv.symm (σ₀ j)).1, r')))))).1 (fun _ => false)) =
                    fun r' => (lbl₀ r').1 (fun _ => false) := by
                  funext r'
                  have heqv_back : eqv_LR.symm (finSumFinEquiv (Sum.inl
                      (finProdFinEquiv ((finProdFinEquiv.symm (σ₀ j)).1, r')))) =
                      finProdFinEquiv (σ₀.symm (finProdFinEquiv ((finProdFinEquiv.symm (σ₀ j)).1, r')),
                        ⟨0, by decide⟩) := by simp [eqv_LR, eqv_sum]
                  rw [heqv_back, ← hres0_zero (lbl_Ph _).1, ← hσ0]
                  simp [Equiv.symm_apply_apply]
                rw [hinit, h0_eval x]; simpa [hw_pr] using congrFun (hσ0 j) x
              · have heqv1 : eqv_LR w = finSumFinEquiv (Sum.inr (σ₁ j)) := by
                  simp [eqv_LR, eqv_sum, hw_pr]
                rw [heqv1, (evalState_sumSwapProg _ _ _ _).2, evalState_embedCopies]; dsimp only
                have hinit : (fun r' => (lbl_Ph (eqv_LR.symm (finSumFinEquiv (Sum.inr
                    (finProdFinEquiv ((finProdFinEquiv.symm (σ₁ j)).1, r')))))).1 (fun _ => false)) =
                    fun r' => (lbl₁ r').1 (fun _ => false) := by
                  funext r'
                  have heqv_back : eqv_LR.symm (finSumFinEquiv (Sum.inr
                      (finProdFinEquiv ((finProdFinEquiv.symm (σ₁ j)).1, r')))) =
                      finProdFinEquiv (σ₁.symm (finProdFinEquiv ((finProdFinEquiv.symm (σ₁ j)).1, r')),
                        ⟨1, by decide⟩) := by simp [eqv_LR, eqv_sum]
                  rw [heqv_back, ← hres0_zero (lbl_Ph _).1, ← hσ1]
                  simp [Equiv.symm_apply_apply]
                rw [hinit, h1_eval x]; simpa [hw_pr] using congrFun (hσ1 j) x
            obtain ⟨hcmb_sz, hcmb_ev⟩ := combine_pair_eval i lbl_Ph hpairs_Ph P_pre hpre_eval
            let eqv_fin : Fin (Ph * 2) ≃ Fin (orbSet g).card := (Fin.castOrderIso hPh2).toEquiv
            refine ⟨((P_pre.append (pairedSwapLayer Ph i)).embed eqv_fin.toEmbedding),
              eqv_fin.symm.trans lbl_Ph, ?_, ?_⟩
            · have hsz : ((P_pre.append (pairedSwapLayer Ph i)).embed eqv_fin.toEmbedding).size =
                  u₀ * P₀.size + u₁ * P₁.size + Ph := by
                rw [SwapProg.size_embed, hcmb_sz]
                dsimp only [P_pre, P_sum]; simp [SwapProg.size_embed, size_sumSwapProg, size_embedCopies]
              simp only [SwapProg.edges, hsz]
              have h0m : (orbSet g).card = 2 * u₀ * (orbSet g₀).card := hcard0
              have h1m : (orbSet g).card = 2 * u₁ * (orbSet g₁).card := hcard1
              have h0e : 2 ^ n * (4 * P₀.size) = 2 * (orbSet g₀).card * minDepthSum g₀ := h0_edge
              have h1e : 2 ^ n * (4 * P₁.size) = 2 * (orbSet g₁).card * minDepthSum g₁ := h1_edge
              calc 2 ^ n * (4 * (u₀ * P₀.size + u₁ * P₁.size + Ph))
                  = u₀ * (2 ^ n * (4 * P₀.size)) + u₁ * (2 ^ n * (4 * P₁.size)) +
                      2 ^ n * (2 * (2 * Ph)) := by ring
                _ = u₀ * (2 * (orbSet g₀).card * minDepthSum g₀) +
                      u₁ * (2 * (orbSet g₁).card * minDepthSum g₁) +
                      2 ^ n * (2 * (orbSet g).card) := by rw [h0e, h1e, Nat.mul_comm 2 Ph, hPh2]
                _ = (2 * u₀ * (orbSet g₀).card) * minDepthSum g₀ +
                      (2 * u₁ * (orbSet g₁).card) * minDepthSum g₁ + (orbSet g).card * (2 * 2 ^ n) := by ring
                _ = (orbSet g).card * (minDepthSum g₀ + minDepthSum g₁ + 2 * 2 ^ n) := by
                    rw [← h0m, ← h1m]; ring
                _ = 2 * (orbSet g).card * minDepthSum g := by rw [← hnat]; ring
            · intro x; funext w
              conv_lhs => rw [(eqv_fin.apply_symm_apply w).symm]
              change (SwapProg.embed eqv_fin.toEmbedding (P_pre.append (pairedSwapLayer Ph i))).evalState x
                  (fun w => ((eqv_fin.symm.trans lbl_Ph) w).1 (fun _ => false))
                  (eqv_fin.toEmbedding (eqv_fin.symm w)) = _
              rw [SwapProg.evalState_embed_apply]
              have hinit_eq : (fun r : Fin (Ph * 2) =>
                  ((eqv_fin.symm.trans lbl_Ph) (eqv_fin.toEmbedding r)).1 (fun _ => false)) =
                  fun r => (lbl_Ph r).1 (fun _ => false) := by funext r; simp
              rw [hinit_eq, hcmb_ev x]; simp
  obtain ⟨P, lbl, hedge, hev⟩ := hind n Finset.univ f (by simp) (dependsOnlyOn_univ f)
  have hmd_le : minDepthSum f ≤ n * 2 ^ n := by
    simpa [minDepthSum] using (minDepthSumOn_spec (dependsOnlyOn_univ f)).2
  have hle_edge : P.edges ≤ 2 * (orbSet f).card * n := by
    nlinarith [hedge, Nat.mul_le_mul_left (2 * (orbSet f).card) hmd_le, (Nat.one_le_two_pow : 0 < 2 ^ n)]
  exact ⟨P, lbl, hedge, hle_edge, hev⟩

/-- Construct `SwapProg` across an arbitrary `Nodup` list of disjoint orbits inside `H`. -/
private theorem stitch_orbs_swapBP {n : Nat} :
    ∀ (os : List (Finset (BoolFn n))), os.Nodup →
      (∀ O ∈ os, ∃ r : BoolFn n, O = orbSet r) →
      (os.toFinset : Set (Finset (BoolFn n))).PairwiseDisjoint id →
      ∃ (P : SwapProg n (os.toFinset.biUnion id).card)
        (lbl : Fin (os.toFinset.biUnion id).card ≃ os.toFinset.biUnion id),
        (P.edges ≤ 2 * (os.toFinset.biUnion id).card * n) ∧
        (∀ x : Fin n → Bool,
          P.evalState x (fun w => (lbl w).1 (fun _ => false)) = fun w => (lbl w).1 x)
  | [], _, _, _ =>
      ⟨SwapProg.empty n 0, Equiv.ofBijective (fun w => Fin.elim0 w)
        ⟨fun w => Fin.elim0 w, fun ⟨x, hx⟩ => by simp at hx⟩,
        by simp [SwapProg.empty, SwapProg.edges, SwapProg.size],
        fun _ => funext fun w => Fin.elim0 w⟩
  | O :: rest, hnd, horb, hpw => by
      obtain ⟨ha_not, hrest_nd⟩ := List.nodup_cons.mp hnd
      obtain ⟨r, rfl⟩ := horb O List.mem_cons_self
      obtain ⟨P₁, lbl₁, _, h1_edge, h1_ev⟩ := orbSwapBP_exists r
      obtain ⟨P₂, lbl₂, h2_edge, h2_ev⟩ := stitch_orbs_swapBP rest hrest_nd
        (fun Q hQ => horb Q (List.mem_cons_of_mem _ hQ))
        fun Q₁ hQ₁ Q₂ hQ₂ hne =>
          hpw (List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp hQ₁)))
            (List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp hQ₂))) hne
      have hdisj : Disjoint (orbSet r) (rest.toFinset.biUnion id) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        obtain ⟨Q, hQ, hxQ⟩ := Finset.mem_biUnion.mp hx2
        have hne : orbSet r ≠ Q := fun h => ha_not (h ▸ List.mem_toFinset.mp hQ)
        exact Finset.disjoint_left.mp
          (hpw (List.mem_toFinset.mpr List.mem_cons_self)
            (List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp hQ))) hne) hx1 hxQ
      have hunion : (orbSet r :: rest).toFinset.biUnion id = orbSet r ∪ rest.toFinset.biUnion id := by
        ext x; simp [Finset.mem_biUnion]
      have hcard_sum : ((orbSet r :: rest).toFinset.biUnion id).card =
          (orbSet r).card + (rest.toFinset.biUnion id).card := by
        rw [hunion, Finset.card_union_of_disjoint hdisj]
      let eqv_set : (orbSet r ⊕ rest.toFinset.biUnion id) ≃ (orbSet r :: rest).toFinset.biUnion id :=
        { toFun := Sum.elim (fun p => ⟨p.1, hunion ▸ Finset.mem_union_left _ p.2⟩)
            (fun p => ⟨p.1, hunion ▸ Finset.mem_union_right _ p.2⟩)
          invFun := fun ⟨x, hx⟩ => if hx1 : x ∈ orbSet r then Sum.inl ⟨x, hx1⟩
            else Sum.inr ⟨x, (Finset.mem_union.mp (hunion ▸ hx)).resolve_left hx1⟩
          left_inv := fun s => by
            rcases s with ⟨x, hx⟩ | ⟨x, hx⟩
            · simp [hx]
            · simp [Finset.disjoint_right.mp hdisj hx]
          right_inv := fun ⟨x, hx⟩ => by by_cases hx1 : x ∈ orbSet r <;> simp [hx1] }
      let eqv_w : Fin ((orbSet r).card + (rest.toFinset.biUnion id).card) ≃
          Fin ((orbSet r :: rest).toFinset.biUnion id).card :=
        (Fin.castOrderIso hcard_sum.symm).toEquiv
      let lbl : Fin ((orbSet r :: rest).toFinset.biUnion id).card ≃
          (orbSet r :: rest).toFinset.biUnion id :=
        ((eqv_w.symm.trans finSumFinEquiv.symm).trans (lbl₁.sumCongr lbl₂)).trans eqv_set
      refine ⟨(sumSwapProg P₁ P₂).embed eqv_w.toEmbedding, lbl, ?_, ?_⟩
      · rw [SwapProg.edges, SwapProg.size_embed, size_sumSwapProg, hcard_sum]
        have he : 4 * (P₁.size + P₂.size) = P₁.edges + P₂.edges := by simp [SwapProg.edges]; ring
        rw [he, Nat.mul_add, Nat.add_mul]
        exact Nat.add_le_add h1_edge h2_edge
      · intro x; funext w
        have hw : w = eqv_w (eqv_w.symm w) := (eqv_w.apply_symm_apply w).symm
        conv_lhs => rw [hw]
        change (SwapProg.embed eqv_w.toEmbedding (sumSwapProg P₁ P₂)).evalState x
            (fun w => (lbl w).1 (fun _ => false)) (eqv_w.toEmbedding (eqv_w.symm w)) = _
        rw [SwapProg.evalState_embed_apply]; simp only [Equiv.coe_toEmbedding]
        rcases hs : finSumFinEquiv.symm (eqv_w.symm w) with w₁ | w₂
        · have hwe : eqv_w.symm w = finSumFinEquiv (Sum.inl w₁) := by
            rw [← hs, Equiv.apply_symm_apply]
          rw [hwe, (evalState_sumSwapProg _ _ _ _).1]
          have hinit : (fun w0 : Fin (orbSet r).card =>
              (lbl (eqv_w (finSumFinEquiv (Sum.inl w0)))).1 (fun _ => false)) =
              fun w0 => (lbl₁ w0).1 (fun _ => false) := by
            funext w0; simp [lbl, eqv_set]
          rw [hinit, h1_ev x]; simp [lbl, eqv_set, hwe]
        · have hwe : eqv_w.symm w = finSumFinEquiv (Sum.inr w₂) := by
            rw [← hs, Equiv.apply_symm_apply]
          rw [hwe, (evalState_sumSwapProg _ _ _ _).2]
          have hinit : (fun w0 : Fin (rest.toFinset.biUnion id).card =>
              (lbl (eqv_w (finSumFinEquiv (Sum.inr w0)))).1 (fun _ => false)) =
              fun w0 => (lbl₂ w0).1 (fun _ => false) := by
            funext w0; simp [lbl, eqv_set]
          rw [hinit, h2_ev x]; simp [lbl, eqv_set, hwe]

/-- Construct the span swap-gate branching program `B` for `spanF2 (orbSet f)` (`f ≠ fnZero n`)
with `|H| = 2 * C`, wires `0 .. C - 1` starting at `true`, and `C .. 2*C - 1` starting at `false`. -/
theorem spanSwapBP_exists {n : Nat} {f : BoolFn n} (hf0 : f ≠ fnZero n) :
    ∃ (C : Nat) (B : SwapProg n (2 * C)) (lbl : Fin (2 * C) ≃ spanF2 (orbSet f)),
      0 < C ∧ (spanF2 (orbSet f)).card = 2 * C ∧
      B.edges ≤ 4 * C * n ∧
      (∀ w : Fin (2 * C), (lbl w).1 (fun _ => false) = decide (w.1 < C)) ∧
      (∀ x : Fin n → Bool,
        B.evalState x (fun w => decide (w.1 < C)) = fun w => (lbl w).1 x) := by
  let H := spanF2 (orbSet f)
  let H1 := H.filter fun h => h (fun _ => false) = true
  let H0 := H.filter fun h => h (fun _ => false) = false
  obtain ⟨h10, hcard2, hpos⟩ := spanOrb_even_half hf0 (fun _ => false)
  let C := H1.card
  let orbs := H.image orbSet
  have htoFin : orbs.toList.toFinset = orbs := by ext z; simp
  have horb_eq : orbs.toList.toFinset.biUnion id = H := by
    rw [htoFin]
    ext g; simp only [orbs, Finset.mem_biUnion, Finset.mem_image, id_eq]
    constructor
    · rintro ⟨_, ⟨h, hh, rfl⟩, gh⟩
      obtain ⟨s, rfl⟩ := (mem_orbSet_iff h g).mp gh
      exact spanOrb_shift_closed hh s
    · intro hg; exact ⟨orbSet g, ⟨g, hg, rfl⟩, mem_orbSet_self g⟩
  have horb_rep : ∀ O ∈ orbs.toList, ∃ r : BoolFn n, O = orbSet r := fun O hO => by
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_toList.mp hO)
    exact ⟨r, rfl⟩
  have hpw : (orbs.toList.toFinset : Set (Finset (BoolFn n))).PairwiseDisjoint id := by
    rw [htoFin]
    rintro O₁ hO₁ O₂ hO₂ hne
    obtain ⟨r₁, _, rfl⟩ := Finset.mem_image.mp hO₁
    obtain ⟨r₂, _, rfl⟩ := Finset.mem_image.mp hO₂
    change Disjoint (orbSet r₁) (orbSet r₂)
    rw [Finset.disjoint_left]
    intro g hg1 hg2
    exact hne ((orbSet_eq_of_mem hg1).symm.trans (orbSet_eq_of_mem hg2))
  obtain ⟨P₀, lbl₀, hedge, heval⟩ :=
    stitch_orbs_swapBP orbs.toList (Finset.nodup_toList orbs) horb_rep hpw
  let eqv1 := finsetToEquiv H1
  let eqv0 := finsetToEquiv H0
  have hH1_len : H1.toList.length = C := Finset.length_toList H1
  have hH0_len : H0.toList.length = C := by rw [Finset.length_toList, ← h10]
  have hsum_C : C + C = 2 * C := by omega
  let eqv_split : Fin (2 * C) ≃ H :=
    ((Fin.castOrderIso hsum_C.symm).toEquiv.trans finSumFinEquiv.symm).trans
      ((Fin.castOrderIso hH1_len.symm).toEquiv.sumCongr (Fin.castOrderIso hH0_len.symm).toEquiv |>.trans
        (eqv1.sumCongr eqv0) |>.trans
        { toFun := Sum.elim (fun p => ⟨p.1, (Finset.mem_filter.mp p.2).1⟩)
            (fun p => ⟨p.1, (Finset.mem_filter.mp p.2).1⟩)
          invFun := fun ⟨x, hx⟩ => if h0 : x (fun _ => false) = true then
            Sum.inl ⟨x, Finset.mem_filter.mpr ⟨hx, h0⟩⟩
            else Sum.inr ⟨x, Finset.mem_filter.mpr ⟨hx, Bool.eq_false_iff.mpr h0⟩⟩
          left_inv := fun s => by
            rcases s with ⟨x, hx⟩ | ⟨x, hx⟩
            · simp [(Finset.mem_filter.mp hx).2]
            · simp [(Finset.mem_filter.mp hx).2]
          right_inv := fun ⟨x, hx⟩ => by by_cases h0 : x (fun _ => false) = true <;> simp [h0] })
  have hcast_w : (orbs.toList.toFinset.biUnion id).card = 2 * C := by rw [horb_eq]; exact hcard2
  let eqv_H : (orbs.toList.toFinset.biUnion id) ≃ H :=
    { toFun := fun ⟨x, hx⟩ => ⟨x, horb_eq ▸ hx⟩
      invFun := fun ⟨x, hx⟩ => ⟨x, horb_eq.symm ▸ hx⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  let σ : Fin (orbs.toList.toFinset.biUnion id).card ≃ Fin (2 * C) :=
    (lbl₀.trans eqv_H).trans eqv_split.symm
  refine ⟨C, P₀.embed σ.toEmbedding, eqv_split, hpos, hcard2, ?_, ?_, ?_⟩
  · simp only [SwapProg.edges, SwapProg.size_embed]
    calc 4 * P₀.size ≤ 2 * (orbs.toList.toFinset.biUnion id).card * n := hedge
      _ = 4 * C * n := by rw [hcast_w]; ring
  · intro w
    by_cases hw : w.1 < C
    · have hwe : finSumFinEquiv.symm ((Fin.castOrderIso hsum_C.symm).toEquiv w) =
          Sum.inl ⟨w.1, hw⟩ := by
        rw [Equiv.symm_apply_eq]; ext; simp [Fin.castOrderIso, finSumFinEquiv]
      dsimp only [eqv_split, Equiv.trans_apply]; rw [hwe]
      have hf := (Finset.mem_filter.mp
        (eqv1 ((Fin.castOrderIso hH1_len.symm).toEquiv ⟨w.1, hw⟩)).2).2
      simpa [hw] using hf
    · have hwe : finSumFinEquiv.symm ((Fin.castOrderIso hsum_C.symm).toEquiv w) =
          Sum.inr ⟨w.1 - C, by omega⟩ := by
        rw [Equiv.symm_apply_eq]; ext; simp [Fin.castOrderIso, finSumFinEquiv]; omega
      dsimp only [eqv_split, Equiv.trans_apply]; rw [hwe]
      have hf := (Finset.mem_filter.mp
        (eqv0 ((Fin.castOrderIso hH0_len.symm).toEquiv ⟨w.1 - C, by omega⟩)).2).2
      simpa [hw] using hf
  · intro x; funext w
    have hw : w = σ (σ.symm w) := (σ.apply_symm_apply w).symm
    conv_lhs => rw [hw]
    change (SwapProg.embed σ.toEmbedding P₀).evalState x (fun w => decide (w.1 < C))
        (σ.toEmbedding (σ.symm w)) = _
    rw [SwapProg.evalState_embed_apply]; simp only [Equiv.coe_toEmbedding]
    have hinit : (fun r => decide ((σ r).1 < C)) = fun r => (lbl₀ r).1 (fun _ => false) := by
      funext r
      have hsub : ((eqv_split (σ r)).1 : BoolFn n) (fun _ => false) = decide ((σ r).1 < C) := by
        by_cases hlt : (σ r).1 < C
        · have hwe : finSumFinEquiv.symm ((Fin.castOrderIso hsum_C.symm).toEquiv (σ r)) =
              Sum.inl ⟨(σ r).1, hlt⟩ := by
            rw [Equiv.symm_apply_eq]; ext; simp [Fin.castOrderIso, finSumFinEquiv]
          dsimp only [eqv_split, Equiv.trans_apply]; rw [hwe]
          have hf := (Finset.mem_filter.mp
            (eqv1 ((Fin.castOrderIso hH1_len.symm).toEquiv ⟨(σ r).1, hlt⟩)).2).2
          simpa [hlt] using hf
        · have hwe : finSumFinEquiv.symm ((Fin.castOrderIso hsum_C.symm).toEquiv (σ r)) =
              Sum.inr ⟨(σ r).1 - C, by omega⟩ := by
            rw [Equiv.symm_apply_eq]; ext; simp [Fin.castOrderIso, finSumFinEquiv]; omega
          dsimp only [eqv_split, Equiv.trans_apply]; rw [hwe]
          have hf := (Finset.mem_filter.mp
            (eqv0 ((Fin.castOrderIso hH0_len.symm).toEquiv ⟨(σ r).1 - C, by omega⟩)).2).2
          simpa [hlt] using hf
      rw [← hsub]; simp [σ, eqv_H]
    rw [hinit, heval x]
    have hl : (lbl₀ (σ.symm w)).1 = (eqv_split w).1 := by
      have h1 : (eqv_H (lbl₀ (σ.symm w))).1 = (eqv_split (σ (σ.symm w))).1 := by
        change (eqv_H (lbl₀ (σ.symm w))).1 = (eqv_split ((lbl₀.trans eqv_H |>.trans eqv_split.symm)
          (σ.symm w))).1
        simp
      rw [σ.apply_symm_apply] at h1
      exact h1
    exact congrFun hl x

/-- **`[RZ21-E2]` Explicit Paired `m`-Catalytic Swap-Gate Branching Program (`Definition 5.9`):**
Encodes `P₁ = stage1a ; midPerm ; stage1b` (`a_1..a_C` on `< m`, `r_1..r_C` on `≥ m`) wired into
separate reversed copies `P₂` (on `< m`) and `P₃` (on `≥ m`). -/
structure CatSwapBP (n m : Nat) where
  -- Number of auxiliary reject-branch wires (`C` for `f ≠ 0`, `1` for `f = 0`).
  auxWires : Nat
  -- Stage 1 forward swap program `B`.
  stage1a : SwapProg n (m + auxWires)
  -- Fixed wire renaming `σ_{¬f}` between `B` and `rev(B)`.
  midPerm : Equiv.Perm (Fin (m + auxWires))
  -- Stage 1 reverse swap program `rev(B)`.
  stage1b : SwapProg n (m + auxWires)
  -- Stage 2 forward half (`P₂ = rev(P₁)` on accept wires `< m`).
  stage2a : SwapProg n (m + auxWires)
  -- Fixed wire renaming in `P₂`.
  midPerm2 : Equiv.Perm (Fin (m + auxWires))
  -- Stage 2 reverse half.
  stage2b : SwapProg n (m + auxWires)
  -- Stage 3 forward half (`P₃ = rev(P₁)` on reject wires `≥ m`).
  stage3a : SwapProg n (m + auxWires)
  -- Fixed wire renaming in `P₃`.
  midPerm3 : Equiv.Perm (Fin (m + auxWires))
  -- Stage 3 reverse half.
  stage3b : SwapProg n (m + auxWires)

/-- Total edges of `P : CatSwapBP n m` (`4` BP edges per swap gate across all `6` copies). -/
def CatSwapBP.totalEdges {n m : Nat} (P : CatSwapBP n m) : Nat :=
  P.stage1a.edges + P.stage1b.edges + P.stage2a.edges + P.stage2b.edges +
    P.stage3a.edges + P.stage3b.edges

/-- Phase-1 output wire permutation of `P : CatSwapBP n m`. -/
def CatSwapBP.perm1 {n m : Nat} (P : CatSwapBP n m) (x : Fin n → Bool) :
    Equiv.Perm (Fin (m + P.auxWires)) :=
  (P.stage1a.perm x).trans (P.midPerm.trans (P.stage1b.perm x))

/-- Deterministic paired catalytic outcome `(accepted, outputWire)` starting at `j : Fin m`. -/
def CatSwapBP.run {n m : Nat} (P : CatSwapBP n m) (x : Fin n → Bool) (j : Fin m) :
    Bool × Fin (m + P.auxWires) :=
  let w₁ := P.perm1 x ⟨j.1, by omega⟩
  if w₁.1 < m then
    (true, ((P.stage2a.perm x).trans (P.midPerm2.trans (P.stage2b.perm x))) w₁)
  else
    (false, ((P.stage3a.perm x).trans (P.midPerm3.trans (P.stage3b.perm x))) w₁)

/-- Exact pairing predicate: `∀ x j, P.run x j = (f x, ⟨j.1, _⟩)`. -/
def CatSwapBP.Computes {n m : Nat} (P : CatSwapBP n m) (f : BoolFn n) : Prop :=
  ∀ (x : Fin n → Bool) (j : Fin m), P.run x j = (f x, ⟨j.1, by omega⟩)

/-- **Theorem 5.13 & Theorem 1.4 (`[RZ21-E2]`):** Every Boolean function `f : BoolFn n` of
ANF degree `d = anfDeg f` admits an explicit paired `m`-catalytic swap-gate BP with `1 ≤ m`,
`m ≤ 2 ^ (∑ k ≤ d, n.choose k - 1)`, and `totalEdges ≤ 24 * m * n ≤ 12 * |(spanF2 (orbSet f))| * n`. -/
theorem rz21_theorem_5_13 {n : Nat} (f : BoolFn n) :
    ∃ (m : Nat) (P : CatSwapBP n m),
      1 ≤ m ∧
      m ≤ 2 ^ ((∑ k ∈ Finset.range (anfDeg f + 1), n.choose k) - 1) ∧
      P.totalEdges ≤ 24 * m * n ∧
      P.totalEdges ≤ 12 * (spanF2 (orbSet f)).card * n ∧
      P.Computes f := by
  by_cases hf0 : f = fnZero n
  · subst hf0
    refine ⟨1, {
      auxWires := 1
      stage1a := SwapProg.empty n 2, midPerm := Equiv.swap ⟨0, by decide⟩ ⟨1, by decide⟩
      stage1b := SwapProg.empty n 2
      stage2a := SwapProg.empty n 2, midPerm2 := Equiv.swap ⟨0, by decide⟩ ⟨1, by decide⟩
      stage2b := SwapProg.empty n 2
      stage3a := SwapProg.empty n 2, midPerm3 := Equiv.swap ⟨0, by decide⟩ ⟨1, by decide⟩
      stage3b := SwapProg.empty n 2
    }, le_rfl, Nat.one_le_two_pow, by simp [CatSwapBP.totalEdges, SwapProg.empty, SwapProg.edges, SwapProg.size],
      by simp [CatSwapBP.totalEdges, SwapProg.empty, SwapProg.edges, SwapProg.size], fun x j => by
        fin_cases j
        simp [CatSwapBP.run, CatSwapBP.perm1, SwapProg.empty, SwapProg.perm, fnZero]⟩
  · obtain ⟨C, B, lbl, hC_pos, hcard2, hedge, hinit, hev⟩ := spanSwapBP_exists hf0
    let H := spanF2 (orbSet f)
    have hf_H : f ∈ H := subset_spanF2 (orbSet f) (mem_orbSet_self f)
    have hnf_H : fnNot f ∈ H := spanOrb_fnNot_closed hf0 hf_H
    let σ : Equiv.Perm (Fin (C + C)) :=
      let s1 : Equiv.Perm (Fin (2 * C)) :=
        { toFun := fun w => lbl.symm ⟨fnXor (lbl w).1 (fnNot f), fnXor_mem_spanF2 (lbl w).2 hnf_H⟩
          invFun := fun w => lbl.symm ⟨fnXor (lbl w).1 (fnNot f), fnXor_mem_spanF2 (lbl w).2 hnf_H⟩
          left_inv := fun w => by apply lbl.injective; ext x; simp [fnXor]
          right_inv := fun w => by apply lbl.injective; ext x; simp [fnXor] }
      (Fin.castOrderIso (by omega)).toEquiv.symm.trans (s1.trans (Fin.castOrderIso (by omega)).toEquiv)
    let eqvC : Fin (C + C) ≃ Fin (2 * C) := (Fin.castOrderIso (by omega)).toEquiv
    let B' : SwapProg n (C + C) := B.embed eqvC.symm.toEmbedding
    let P : CatSwapBP n C :=
      { auxWires := C
        stage1a := B', midPerm := σ, stage1b := B'.rev
        stage2a := B', midPerm2 := σ, stage2b := B'.rev
        stage3a := B', midPerm3 := σ, stage3b := B'.rev }
    have hσ_symm : σ.symm = σ := by ext w; simp [σ]
    have hrev1 : ∀ x, (P.perm1 x).symm = P.perm1 x := fun x => by
      dsimp only [CatSwapBP.perm1, P]
      rw [Equiv.symm_trans, Equiv.symm_trans, SwapProg.perm_rev, hσ_symm, Equiv.symm_symm,
        Equiv.trans_assoc]
    have hacc : ∀ (x : Fin n → Bool) (j : Fin C),
        decide ((P.perm1 x ⟨j.1, by omega⟩).1 < C) = f x := fun x j => by
      let init_vec : Fin (C + C) → Bool := fun w => decide (w.1 < C)
      have h_out : ∀ w : Fin (C + C),
          init_vec ((P.perm1 x).symm w) = xor ((fnNot f) x) (init_vec w) := fun w => by
        have hB1 : ∀ u : Fin (2 * C), B.evalState x (fun r => decide (r.1 < C)) u = (lbl u).1 x :=
          fun u => congrFun (hev x) u
        let v_mid : Fin (C + C) → Bool := fun u => (B'.evalState x init_vec) (σ.symm u)
        have hvm : v_mid = fun u => xor ((fnNot f) x) (B'.evalState x init_vec u) := by
          funext u; dsimp only [v_mid]
          have hbe : ∀ z : Fin (C + C), B'.evalState x init_vec z = (lbl (eqvC z)).1 x := fun z => by
            conv_lhs => rw [(eqvC.symm_apply_apply z).symm]
            change (SwapProg.embed eqvC.symm.toEmbedding B).evalState x init_vec
                (eqvC.symm.toEmbedding (eqvC z)) = _
            rw [SwapProg.evalState_embed_apply]
            have hini : (fun r : Fin (2 * C) => init_vec (eqvC.symm.toEmbedding r)) =
                fun r => decide (r.1 < C) := by funext r; simp [init_vec, eqvC]
            rw [hini, hB1]
          rw [hbe (σ.symm u), hbe u]
          have hσu : (lbl (eqvC (σ.symm u))).1 = fnXor (lbl (eqvC u)).1 (fnNot f) := by
            rw [hσ_symm]; simp [σ, eqvC]
          rw [hσu]; simp [fnXor, Bool.xor_comm]
        have hstep_rev : B'.rev.evalState x v_mid w = xor ((fnNot f) x) (init_vec w) := by
          rw [hvm, B'.rev.evalState_xor_const, B'.evalState_rev]
        have hperm_eq : B'.rev.evalState x v_mid w = init_vec ((P.perm1 x).symm w) := by
          simp only [SwapProg.evalState, v_mid, CatSwapBP.perm1, P, SwapProg.perm_rev,
            Equiv.symm_trans, Equiv.symm_symm, Equiv.trans_apply]
        rw [← hperm_eq, hstep_rev]
      have hw := h_out (P.perm1 x ⟨j.1, by omega⟩)
      rw [Equiv.symm_apply_apply] at hw
      have hj_true : init_vec ⟨j.1, by omega⟩ = true := by simp [init_vec, j.isLt]
      rw [hj_true] at hw
      change true = xor (!(f x)) (init_vec (P.perm1 x ⟨j.1, by omega⟩)) at hw
      cases hf : f x <;> cases hdec : decide ((P.perm1 x ⟨j.1, by omega⟩).1 < C) <;>
        simp only [init_vec, hf, hdec] at hw ⊢ <;> first | rfl | exact Bool.noConfusion hw
    have hdeg_bd := (spanOrb_anfDeg_and_card f).2
    have hsum_pos : 1 ≤ ∑ k ∈ Finset.range (anfDeg f + 1), n.choose k := by
      have h0 : (0 : Nat) ∈ Finset.range (anfDeg f + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
      simpa using Finset.single_le_sum (f := fun k => n.choose k) (fun _ _ => Nat.zero_le _) h0
    have hC_bd : C ≤ 2 ^ ((∑ k ∈ Finset.range (anfDeg f + 1), n.choose k) - 1) := by
      have hp : 2 ^ (∑ k ∈ Finset.range (anfDeg f + 1), n.choose k) =
          2 * 2 ^ ((∑ k ∈ Finset.range (anfDeg f + 1), n.choose k) - 1) := by
        conv_lhs => rw [show ∑ k ∈ Finset.range (anfDeg f + 1), n.choose k =
          ((∑ k ∈ Finset.range (anfDeg f + 1), n.choose k) - 1) + 1 by omega, Nat.pow_succ]
        ring
      rw [hcard2, hp] at hdeg_bd; omega
    have hB_edge : B'.edges ≤ 4 * C * n := by
      simpa [B', SwapProg.edges, SwapProg.size_embed] using hedge
    have htot_edge : P.totalEdges = 6 * B'.edges := by
      simp [P, CatSwapBP.totalEdges, SwapProg.edges, SwapProg.size_rev]; ring
    have hP_24 : P.totalEdges ≤ 24 * C * n := by
      calc P.totalEdges = 6 * B'.edges := htot_edge
        _ ≤ 6 * (4 * C * n) := Nat.mul_le_mul_left 6 hB_edge
        _ = 24 * C * n := by ring
    have hP_12 : P.totalEdges ≤ 12 * (spanF2 (orbSet f)).card * n := by
      calc P.totalEdges ≤ 24 * C * n := hP_24
        _ = 12 * (spanF2 (orbSet f)).card * n := by rw [hcard2]; ring
    refine ⟨C, P, hC_pos, hC_bd, hP_24, hP_12, fun x j => ?_⟩
    dsimp only [CatSwapBP.run]; have ha := hacc x j
    have hret : (P.perm1 x) (P.perm1 x ⟨j.1, by omega⟩) = ⟨j.1, by omega⟩ := by
      conv_lhs => arg 1; rw [← hrev1 x]
      exact (P.perm1 x).symm_apply_apply _
    have h2 : ((P.stage2a.perm x).trans (P.midPerm2.trans (P.stage2b.perm x))) = P.perm1 x := rfl
    have h3 : ((P.stage3a.perm x).trans (P.midPerm3.trans (P.stage3b.perm x))) = P.perm1 x := rfl
    split_ifs with hw
    · have hft : f x = true := by simpa [hw] using ha.symm
      rw [hft, h2, hret]
    · have hff : f x = false := by simpa [hw] using ha.symm
      rw [hff, h3, hret]

private def CatSwapBP.layerVar {n m : Nat} (hn : 0 < n) (P : CatSwapBP n m) (layer : Nat) : Fin n :=
  let L₁ := P.stage1a.size
  if h1 : layer < L₁ then P.stage1a.gates[layer].var
  else if _ : layer = L₁ then ⟨0, hn⟩
  else if h2 : layer - L₁ - 1 < P.stage1b.size then (P.stage1b.gates[layer - L₁ - 1]'h2).var
  else ⟨0, hn⟩

private def CatSwapBP.layerWire {n m : Nat} (P : CatSwapBP n m) (j : Fin m) (b : Bool)
    (layer : Nat) (w0 : Fin (m + P.auxWires)) : Fin (m + P.auxWires) :=
  let W := m + P.auxWires; let L₁ := P.stage1a.size
  have hm_pos : 0 < m := lt_of_le_of_lt (Nat.zero_le _) j.isLt
  have hW_pos : 0 < W := lt_of_lt_of_le hm_pos (Nat.le_add_right _ _)
  let w := if layer = 0 then Equiv.swap ⟨0, hW_pos⟩ ⟨j.1, by omega⟩ w0 else w0
  if h1 : layer < L₁ then P.stage1a.gates[layer].stepBit b w
  else if _ : layer = L₁ then P.midPerm w
  else if h2 : layer - L₁ - 1 < P.stage1b.size then (P.stage1b.gates[layer - L₁ - 1]'h2).stepBit b w
  else w

private def CatSwapBP.stepDet {n m : Nat} (P : CatSwapBP n m) (j : Fin m) (b : Bool)
    (u : Fin ((P.stage1a.size + 1 + P.stage1b.size) * (m + P.auxWires) + 2 - 2)) :
    Fin ((P.stage1a.size + 1 + P.stage1b.size) * (m + P.auxWires) + 2) :=
  let W := m + P.auxWires; let L₁ := P.stage1a.size; let L := L₁ + 1 + P.stage1b.size
  have hm_pos : 0 < m := lt_of_le_of_lt (Nat.zero_le _) j.isLt
  have hW_pos : 0 < W := lt_of_lt_of_le hm_pos (Nat.le_add_right _ _)
  let layer := u.1 / W
  let w' := P.layerWire j b layer ⟨u.1 % W, Nat.mod_lt u.1 hW_pos⟩
  if hlast : layer + 1 < L then ⟨(layer + 1) * W + w'.1, by
    have := w'.isLt
    have hlw : (layer + 1) * W + W ≤ L * W := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right W hlast
    dsimp only [L, L₁, W] at hlw ⊢; omega⟩
  else if w'.1 < m then ⟨L * W + 1, by dsimp only [L, L₁, W]; omega⟩
  else ⟨L * W, by dsimp only [L, L₁, W]; omega⟩

private theorem CatSwapBP.stepDet_val {n m : Nat} (P : CatSwapBP n m) (j : Fin m) (b : Bool)
    (u : Fin ((P.stage1a.size + 1 + P.stage1b.size) * (m + P.auxWires) + 2 - 2)) :
    let W := m + P.auxWires; let L := P.stage1a.size + 1 + P.stage1b.size
    let w' := P.layerWire j b (u.1 / W) ⟨u.1 % W, Nat.mod_lt u.1
      (lt_of_le_of_lt (Nat.zero_le _) (lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)))⟩
    (P.stepDet j b u).1 =
      if u.1 / W + 1 < L then (u.1 / W + 1) * W + w'.1
      else if w'.1 < m then L * W + 1 else L * W := by
  intro W L w'; dsimp only [CatSwapBP.stepDet]; split_ifs <;> rfl

private theorem CatSwapBP.stepDet_gt {n m : Nat} (P : CatSwapBP n m) (j : Fin m) (b : Bool)
    (u : Fin ((P.stage1a.size + 1 + P.stage1b.size) * (m + P.auxWires) + 2 - 2)) :
    u.1 < (P.stepDet j b u).1 := by
  let W := m + P.auxWires; let L₁ := P.stage1a.size; let L := L₁ + 1 + P.stage1b.size
  have hm_pos : 0 < m := lt_of_le_of_lt (Nat.zero_le _) j.isLt
  have hW_pos : 0 < W := lt_of_lt_of_le hm_pos (Nat.le_add_right _ _)
  have hu : u.1 < L * W := by simpa [L, L₁, W] using u.isLt
  have hdiv : (u.1 / W) * W + u.1 % W = u.1 := Nat.div_add_mod' u.1 W
  have hmod : u.1 % W < W := Nat.mod_lt u.1 hW_pos
  have hdiv_lt : u.1 < (u.1 / W + 1) * W := by linarith [Nat.succ_mul (u.1 / W) W, hdiv, hmod]
  dsimp only [CatSwapBP.stepDet]
  split_ifs <;> first
    | exact Nat.lt_of_lt_of_le hdiv_lt (Nat.le_add_right _ _)
    | exact Nat.lt_trans hu (Nat.lt_succ_self _)
    | exact hu

/-- Compile any paired catalytic swap-gate BP `P : CatSwapBP n m` at start wire `j : Fin m` into
a concrete `GR20NechiporukLowerBoundsAndModelsCore.DetBP`, preserving exact evaluation and compiling
further to `SeqCompCircuit` via `DetBP.toCompCircuit_eval`. -/
def CatSwapBP.toDetBP {n m : Nat} (hn : 0 < n) (P : CatSwapBP n m) (j : Fin m) :
    PNP.GR20NechiporukLowerBoundsAndModelsCore.DetBP n
      ((P.stage1a.size + 1 + P.stage1b.size) * (m + P.auxWires) + 2) :=
  { hS := by omega
    varIdx := fun u => P.layerVar hn (u.1 / (m + P.auxWires))
    next0 := P.stepDet j false
    next1 := P.stepDet j true
    next0_gt := P.stepDet_gt j false
    next1_gt := P.stepDet_gt j true }

private theorem list_take_succ_append {α : Type*} :
    ∀ (l : List α) (k : Nat) (hk : k < l.length),
      l.take (k + 1) = l.take k ++ [l[k]]
  | [], _, hk => by simp at hk
  | _ :: _, 0, _ => rfl
  | a :: rest, k + 1, hk => by
      have hk' : k < rest.length := by simp at hk; omega
      rw [List.take_succ_cons, List.take_succ_cons, list_take_succ_append rest k hk',
        List.cons_append, List.getElem_cons_succ]

/-- Exact semantic preservation (`CatSwapBP.toDetBP` & `DetBP.toCompCircuit_eval`): if `P`
computes `f`, then for every start wire `j : Fin m`, `(P.toDetBP hn j).eval x = f x` and
`(P.toDetBP hn j).toCompCircuit.eval x = f x`. -/
theorem CatSwapBP.toDetBP_eval {n m : Nat} (hn : 0 < n) (P : CatSwapBP n m) {f : BoolFn n}
    (hf : P.Computes f) (j : Fin m) (x : Fin n → Bool) :
    (P.toDetBP hn j).eval x = f x ∧ (P.toDetBP hn j).toCompCircuit.eval x = f x := by
  let B := P.toDetBP hn j
  let W := m + P.auxWires; let L₁ := P.stage1a.size; let L := L₁ + 1 + P.stage1b.size; let S := L * W + 2
  have hm_pos : 0 < m := lt_of_le_of_lt (Nat.zero_le _) j.isLt
  have hW_pos : 0 < W := lt_of_lt_of_le hm_pos (Nat.le_add_right _ _)
  let swap0j : Equiv.Perm (Fin W) := Equiv.swap ⟨0, hW_pos⟩ ⟨j.1, by omega⟩
  have hadv_skip : ∀ (M₁ M₂ : Nat), M₁ ≤ M₂ → M₂ ≤ S - 2 →
      M₂ ≤ (B.advanceTo x M₁).1 → B.advanceTo x M₂ = B.advanceTo x M₁ := by
    intro M₁ M₂ h12 h2S hle
    have hk : ∀ k : Nat, M₁ + k ≤ S - 2 → M₁ + k ≤ (B.advanceTo x M₁).1 →
        B.advanceTo x (M₁ + k) = B.advanceTo x M₁ := by
      intro k; induction k with
      | zero => intro _ _; rfl
      | succ k ih =>
          intro hkS hkle
          have ih' := ih (by omega) (by omega)
          have hlt : ¬ ((B.advanceTo x (M₁ + k)).1 = M₁ + k ∧ M₁ + k < S - 2) := fun ⟨heq, _⟩ => by
            rw [ih'] at heq; omega
          rw [← Nat.add_assoc]
          dsimp only [PNP.GR20NechiporukLowerBoundsAndModelsCore.DetBP.advanceTo]
          rw [dite_eq_right hlt, ih']
    simpa [Nat.add_sub_cancel' h12] using hk (M₂ - M₁) (by omega) (by omega)
  have hstate : ∀ (k : Nat) (hk : k ≤ L),
      (k = 0 → B.advanceTo x 0 = ⟨0, Nat.zero_lt_succ _⟩) ∧
      (k ≤ L₁ → 0 < k → (B.advanceTo x (k * W)).1 =
        k * W + (swapListPerm (P.stage1a.gates.take k) x ⟨j.1, by omega⟩).1) ∧
      (L₁ < k → k < L → (B.advanceTo x (k * W)).1 =
        k * W + (((P.stage1a.perm x).trans (P.midPerm.trans
          (swapListPerm (P.stage1b.gates.take (k - L₁ - 1)) x))) ⟨j.1, by omega⟩).1) ∧
      (k = L → (B.advanceTo x (L * W)).1 =
        if (P.perm1 x ⟨j.1, by omega⟩).1 < m then L * W + 1 else L * W) := by
    intro k
    induction k with
    | zero =>
        intro _; refine ⟨fun _ => rfl, fun _ h => by omega, fun h => by omega, fun h => by omega⟩
    | succ k ih =>
        intro hk
        obtain ⟨ih0, ih1, ih2, _⟩ := ih (by omega)
        let w_cur : Fin W :=
          if hk0 : k = 0 then ⟨j.1, by omega⟩
          else if hk1 : k ≤ L₁ then swapListPerm (P.stage1a.gates.take k) x ⟨j.1, by omega⟩
          else ((P.stage1a.perm x).trans (P.midPerm.trans
            (swapListPerm (P.stage1b.gates.take (k - L₁ - 1)) x))) ⟨j.1, by omega⟩
        have hadv_k : (B.advanceTo x (k * W)).1 =
            if k = 0 then 0 else k * W + w_cur.1 := by
          by_cases hk0 : k = 0
          · subst hk0; simp [ih0 rfl]
          · simp only [hk0, ↓reduceIte]
            by_cases hk1 : k ≤ L₁
            · simp only [w_cur, hk0, ↓reduceDIte, hk1, ih1 hk1 (Nat.pos_of_ne_zero hk0)]
            · simp only [w_cur, hk0, ↓reduceDIte, hk1, ih2 (by omega) (by omega)]
        let u_idx : Nat := if k = 0 then 0 else k * W + w_cur.1
        have hu_lt : u_idx < L * W := by
          dsimp only [u_idx]; split_ifs with h0
          · exact Nat.mul_pos (by omega) hW_pos
          · have := w_cur.isLt
            have hmul : k * W + W ≤ L * W := by
              rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right W hk
            omega
        have hu_ge : k * W ≤ u_idx := by
          dsimp only [u_idx]; split_ifs with h0
          · simp [h0]
          · exact Nat.le_add_right _ _
        have hstep_to_u : B.advanceTo x u_idx = B.advanceTo x (k * W) :=
          hadv_skip (k * W) u_idx hu_ge (by dsimp only [S]; omega) (le_of_eq hadv_k.symm)
        have hu_idx2 : u_idx < (P.stage1a.size + 1 + P.stage1b.size) * (m + P.auxWires) + 2 - 2 := by
          dsimp only [L, L₁, W] at hu_lt; omega
        have hadv_u1 : B.advanceTo x (u_idx + 1) =
            if x (B.varIdx ⟨u_idx, hu_idx2⟩) then B.next1 ⟨u_idx, hu_idx2⟩
            else B.next0 ⟨u_idx, hu_idx2⟩ := by
          have hcond : (B.advanceTo x u_idx).1 = u_idx ∧
              u_idx < (P.stage1a.size + 1 + P.stage1b.size) * (m + P.auxWires) + 2 - 2 :=
            ⟨by rw [hstep_to_u]; exact hadv_k, hu_idx2⟩
          dsimp only [PNP.GR20NechiporukLowerBoundsAndModelsCore.DetBP.advanceTo]
          rw [dite_eq_left hcond]
        have hu_div : u_idx / W = k := by
          dsimp only [u_idx]; split_ifs with h0
          · simp [h0]
          · rw [Nat.add_div_eq_of_add_mod_lt (by
                rw [Nat.mul_mod_left, zero_add, Nat.mod_eq_of_lt w_cur.isLt]; exact w_cur.isLt),
              Nat.mul_div_left _ hW_pos, Nat.div_eq_of_lt w_cur.isLt, add_zero]
        have hu_mod : u_idx % W = if k = 0 then 0 else w_cur.1 := by
          dsimp only [u_idx]; split_ifs with h0
          · simp
          · simp [Nat.add_mod, Nat.mod_eq_of_lt w_cur.isLt]
        have hw_match : (if k = 0 then swap0j ⟨u_idx % W, Nat.mod_lt _ hW_pos⟩
            else ⟨u_idx % W, Nat.mod_lt _ hW_pos⟩) = w_cur := by
          by_cases h0 : k = 0
          · subst h0; ext; simp [hu_mod, swap0j, w_cur]
          · simp only [h0, ↓reduceIte]; ext; simp [hu_mod, h0]
        have hu_eq_step :
            let w_next : Fin W :=
              if h1 : k < L₁ then P.stage1a.gates[k].perm x w_cur
              else if h2 : k = L₁ then P.midPerm w_cur
              else (P.stage1b.gates[k - L₁ - 1]'(by
                change k - L₁ - 1 < P.stage1b.size; dsimp only [L, L₁] at hk; omega)).perm x w_cur
            (if x (B.varIdx ⟨u_idx, hu_idx2⟩) then B.next1 ⟨u_idx, hu_idx2⟩
              else B.next0 ⟨u_idx, hu_idx2⟩) =
            if hlast : k + 1 < L then ⟨(k + 1) * W + w_next.1, by
              have := w_next.isLt
              have hm := Nat.mul_le_mul_right W hlast
              simp only [L, L₁, W, Nat.succ_mul] at hm ⊢; omega⟩
            else if w_next.1 < m then ⟨L * W + 1, Nat.lt_succ_self _⟩
            else ⟨L * W, Nat.lt_add_of_pos_right (by decide)⟩ := by
          intro w_next
          let u0 : Fin W := ⟨u_idx % W, Nat.mod_lt u_idx hW_pos⟩
          have hvar : B.varIdx ⟨u_idx, hu_idx2⟩ = P.layerVar hn k := by
            change P.layerVar hn (u_idx / W) = _; rw [hu_div]
          have hwn : P.layerWire j (x (P.layerVar hn k)) k u0 = w_next := by
            dsimp only [CatSwapBP.layerWire]
            have hw_eq : (if k = 0 then Equiv.swap ⟨0, hW_pos⟩ ⟨j.1, by omega⟩ u0 else u0) = w_cur :=
              hw_match
            rw [hw_eq]
            by_cases h1 : k < L₁
            · have hv : P.layerVar hn k = P.stage1a.gates[k].var := by
                dsimp only [CatSwapBP.layerVar]; rw [dite_eq_left h1]
              rw [dite_eq_left h1, hv]; dsimp only [w_next]; rw [dite_eq_left h1]
              exact SwapGate.stepBit_eq_perm _ _ _
            · by_cases h2 : k = L₁
              · rw [dite_eq_right h1, dite_eq_left h2]; dsimp only [w_next]
                rw [dite_eq_right h1, dite_eq_left h2]
              · have h1b : k - L₁ - 1 < P.stage1b.size := by dsimp only [L, L₁] at hk; omega
                have hv : P.layerVar hn k = (P.stage1b.gates[k - L₁ - 1]'h1b).var := by
                  dsimp only [CatSwapBP.layerVar]; rw [dite_eq_right h1, dite_eq_right h2, dite_eq_left h1b]
                rw [dite_eq_right h1, dite_eq_right h2, dite_eq_left h1b, hv]
                dsimp only [w_next]; rw [dite_eq_right h1, dite_eq_right h2]
                exact SwapGate.stepBit_eq_perm _ _ _
          apply Fin.ext; rw [hvar]
          have hcond_eq : (if x (P.layerVar hn k) then B.next1 ⟨u_idx, hu_idx2⟩
              else B.next0 ⟨u_idx, hu_idx2⟩) = P.stepDet j (x (P.layerVar hn k)) ⟨u_idx, hu_idx2⟩ := by
            cases x (P.layerVar hn k) <;> rfl
          have hwn' : P.layerWire j (x (P.layerVar hn k))
              ((⟨u_idx, hu_idx2⟩ : Fin _).1 / (m + P.auxWires))
              ⟨(⟨u_idx, hu_idx2⟩ : Fin _).1 % (m + P.auxWires), Nat.mod_lt _ hW_pos⟩ = w_next := by
            change P.layerWire j (x (P.layerVar hn k)) (u_idx / W) u0 = w_next; rw [hu_div]; exact hwn
          rw [hcond_eq, CatSwapBP.stepDet_val, hwn', hu_div]
          by_cases hlast : k + 1 < L
          · have hl1 : k + 1 < P.stage1a.size + 1 + P.stage1b.size := hlast
            rw [dite_eq_left hlast]; simp only [hl1, ↓reduceIte]; rfl
          · have hl1 : ¬ k + 1 < P.stage1a.size + 1 + P.stage1b.size := hlast
            rw [dite_eq_right hlast]; simp only [hl1, ↓reduceIte]; split_ifs <;> rfl
        have hstep_final : B.advanceTo x ((k + 1) * W) = B.advanceTo x (u_idx + 1) := by
          have hle_if : ∀ (Pc : Prop) [Decidable Pc] (a b : Fin S), (k + 1) * W ≤ a.1 →
              (k + 1) * W ≤ b.1 → (k + 1) * W ≤ (if Pc then a else b).1 := fun _ _ _ _ ha hb => by
            split_ifs <;> assumption
          apply hadv_skip (u_idx + 1) ((k + 1) * W)
          · dsimp only [u_idx]; split_ifs with h0
            · exact Nat.mul_pos (Nat.succ_pos k) hW_pos
            · have := w_cur.isLt; nlinarith
          · simp [S]; exact Nat.mul_le_mul_right W hk
          · rw [hadv_u1, hu_eq_step]
            by_cases hlast : k + 1 < L
            · rw [dite_eq_left hlast]; exact Nat.le_add_right _ _
            · rw [dite_eq_right hlast]
              exact hle_if _ _ _ ((Nat.mul_le_mul_right W hk).trans (Nat.le_succ _))
                (Nat.mul_le_mul_right W hk)
        have hw_L1 : k = L₁ → w_cur = P.stage1a.perm x ⟨j.1, by omega⟩ := fun hk_eq => by
          subst hk_eq; dsimp only [w_cur]
          by_cases h0 : L₁ = 0
          · rw [dite_eq_left h0]
            have hsz0 : P.stage1a.gates = [] := List.length_eq_zero_iff.mp h0
            simp [SwapProg.perm, hsz0]
          · rw [dite_eq_right h0, dite_eq_left (le_rfl : L₁ ≤ L₁)]
            have htake1 : P.stage1a.gates.take L₁ = P.stage1a.gates := by
              change P.stage1a.gates.take P.stage1a.gates.length = P.stage1a.gates
              exact List.take_length
            simp [SwapProg.perm, htake1]
        rw [hstep_final, hadv_u1, hu_eq_step]
        refine ⟨fun h => by omega, fun hk1 _ => ?_, fun hk1 hk2 => ?_, fun hkL => ?_⟩
        · have hlast : k + 1 < L := by omega
          have h1 : k < L₁ := by omega
          simp only [hlast, h1, ↓reduceDIte]
          have htake : P.stage1a.gates.take (k + 1) =
              P.stage1a.gates.take k ++ [P.stage1a.gates[k]] := list_take_succ_append _ _ h1
          have hg_eq : swapListPerm [P.stage1a.gates[k]] x = P.stage1a.gates[k].perm x := by
            simp [swapListPerm]
          by_cases hk0 : k = 0
          · subst hk0; simp [w_cur, htake, swapListPerm]
          · simp only [w_cur, hk0, ↓reduceDIte, show k ≤ L₁ by omega]
            rw [htake, swapListPerm_append, hg_eq]; rfl
        · have hlast : k + 1 < L := by omega
          by_cases h1 : k < L₁
          · omega
          · by_cases h2 : k = L₁
            · have hw_eq := hw_L1 h2; subst h2
              have htake0 : P.stage1b.gates.take ((L₁ + 1) - L₁ - 1) = [] := by simp
              simp only [hlast, h1, ↓reduceDIte, htake0, swapListPerm_nil, hw_eq]; rfl
            · have hlt : k - L₁ - 1 < P.stage1b.gates.length := by
                change k - L₁ - 1 < P.stage1b.size; dsimp only [L, L₁] at hk; omega
              simp only [hlast, h1, h2, ↓reduceDIte]
              have htake : P.stage1b.gates.take (k + 1 - L₁ - 1) =
                  P.stage1b.gates.take (k - L₁ - 1) ++ [P.stage1b.gates[k - L₁ - 1]] := by
                rw [show k + 1 - L₁ - 1 = (k - L₁ - 1) + 1 by omega]
                exact list_take_succ_append _ _ hlt
              have hg_eq : swapListPerm [P.stage1b.gates[k - L₁ - 1]] x =
                  P.stage1b.gates[k - L₁ - 1].perm x := by simp [swapListPerm]
              have hnot_le : ¬ k ≤ L₁ := by omega
              have hk0 : k ≠ 0 := by omega
              simp only [w_cur, hk0, ↓reduceDIte, hnot_le]
              rw [htake, swapListPerm_append, hg_eq]; rfl
        · rw [← hkL, hstep_final, hadv_u1, hu_eq_step]
          have hnot_last : ¬ k + 1 < L := by omega
          have h1 : ¬ k < L₁ := by omega
          by_cases h2 : k = L₁
          · have hw_eq := hw_L1 h2; subst h2
            have hb0 : P.stage1b.gates = [] := by
              apply List.length_eq_zero_iff.mp; change P.stage1b.size = 0; omega
            have hperm1_eq : P.perm1 x ⟨j.1, by omega⟩ = P.midPerm w_cur := by
              dsimp only [CatSwapBP.perm1, SwapProg.perm]
              rw [hb0, swapListPerm_nil, Equiv.trans_refl]
              simp [hw_eq, SwapProg.perm]
            simp only [hnot_last, h1, ↓reduceDIte, ← hperm1_eq]
            split_ifs <;> simp [hkL]
          · have hlt : k - L₁ - 1 < P.stage1b.gates.length := by
              change k - L₁ - 1 < P.stage1b.size; dsimp only [L, L₁] at hk; omega
            simp only [hnot_last, h1, h2, ↓reduceDIte]
            have htake : P.stage1b.gates =
                P.stage1b.gates.take (k - L₁ - 1) ++ [P.stage1b.gates[k - L₁ - 1]] := by
              have hlen : k - L₁ - 1 + 1 = P.stage1b.gates.length := by change _ = P.stage1b.size; omega
              have ht := list_take_succ_append P.stage1b.gates (k - L₁ - 1) hlt
              rw [hlen, List.take_length] at ht
              exact ht
            have hg_eq : swapListPerm [P.stage1b.gates[k - L₁ - 1]] x =
                P.stage1b.gates[k - L₁ - 1].perm x := by simp [swapListPerm]
            have hnot_le : ¬ k ≤ L₁ := by omega
            have hk0 : k ≠ 0 := by omega
            have hperm1_eq : P.perm1 x ⟨j.1, by omega⟩ = P.stage1b.gates[k - L₁ - 1].perm x w_cur := by
              dsimp only [CatSwapBP.perm1, w_cur]
              simp only [hk0, ↓reduceDIte, hnot_le]
              conv_lhs => dsimp only [SwapProg.perm]; rw [htake, swapListPerm_append, hg_eq]
              rfl
            rw [hperm1_eq]
            split_ifs <;> simp [hkL]
  have hev_bp : B.eval x = f x := by
    dsimp only [PNP.GR20NechiporukLowerBoundsAndModelsCore.DetBP.eval]
    rw [show S - 2 = L * W by simp [S], show S - 1 = L * W + 1 by simp [S], (hstate L le_rfl).2.2.2 rfl]
    have hrun := hf x j; dsimp only [CatSwapBP.run] at hrun
    split_ifs at hrun with hw
    · simp only [hw, ↓reduceIte, decide_true]; exact (Prod.ext_iff.mp hrun).1
    · have hne : L * W ≠ L * W + 1 := by omega
      simp only [hw, ↓reduceIte, decide_eq_false hne]; exact (Prod.ext_iff.mp hrun).1
  exact ⟨hev_bp, (B.toCompCircuit_eval x).trans hev_bp⟩

end PNP.RZ21OrbitCatalyticSwapBPTheorem