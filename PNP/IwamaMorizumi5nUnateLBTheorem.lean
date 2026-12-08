/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.LachishRaz45nUnateGateElimCore

/-!
# Iwama–Morizumi (`5n - o(n)`) & Lachish–Raz (`4.5n - o(n)`) Unate-Basis Lower Bounds

Third module of the formalization of the Lachish–Raz (`4.5n - o(n)`, *STOC* 2001,
`doi:10.1145/380752.380832`) and Iwama–Morizumi (`5n - o(n)`, *MFCS* 2002,
`doi:10.1007/3-540-45687-2_29`) explicit circuit lower bounds over the unate dyadic basis `U_2`.

## Main Definitions and Results

1. **Multi-Pin Forcing & Symmetric Two-Variable Elimination (`Section 1`):**
   - `IM02Step n f C`: 1-variable (`ΔSD ≥ 5`) or 2-variable (`ΔSD ≥ 10`) gate-elimination step.
   - `elim_two_vars_sym`, `exists_assign_force_inputGate`, `exists_pin_force_throughGate`,
     `extract_deg2_other`, `extract_deg3_others`, `twoDep_deg2_pair_distinct`.
2. **Complete Case 2 Analysis — `deg(x₁) = deg(x₂) = 3` (`Section 2`):**
   - `im02_case_2_high_fanout` (Cases 2.1, 2.2, 2.3.1), `im02_case_2_3_2`, `im02_case_2_3_core`
     (unified proof of Cases 2.3.3.1–2.3.3.3.4 and 2.3.4.2, including Table 1 distinctions and
     `v₈ = v₉` cut-frontier escape), and `im02_case_2_3_4_1`.
3. **Complete Case 4 Analysis — `deg(x₁) = deg(x₂) = 2` (`Section 3`):**
   - `im02_case_4_1`, `im02_case_4_2` (`False`), `im02_case_4_3`, `im02_case_4_4_one_side`, and
     `im02_case_4_4` (Cases 4.4.1–4.4.3.5, including Table 2 distinctions, the tight `Case 4.4.3.3`
     `8 + 2 = 10 = 5 · 2` configuration, `v₈ = v₉` cut-frontier escape, and left/right symmetry
     for `Case 4.4.3.5`).
4. **Complete Lemma 4.1 Dispatch, Headline Theorems, & Tightness Witness (`Section 4`):**
   - `im02_lemma_4_1_step`: non-recursive max-depth dispatch covering all cases `1..4.4.3.5`.
   - `iwamaMorizumi02_stronglyTwoDep_five_n_lb` (Theorem 4.2: `5 * (n - (2 * k + 4)) ≤ C.size + k`),
     `iwamaMorizumi02_kMixed_five_n_lb`, `iwamaMorizumi02_explicit_five_n_lb` (on
     `explicitSavickyZakFn n`), `lachishRaz01_stronglyTwoDep_fourPointFive_n_lb`,
     `lachishRaz01_explicit_fourPointFive_n_lb`, `iwamaMorizumi02_explicit_beats_fourPointFive_n`,
     and `iwamaMorizumi02_beats_zwick91_four_n`.
   - Executable concrete `U_2` witness (`case4433_tight_witness_circuit`,
     `case4433_tight_witness_delta_sd`) verifying exact `ΔSD = 8 + 2 = 10 = 5 · 2` tightness.
-/

namespace PNP.IwamaMorizumi5nUnateLBTheorem

open Finset
open PNP.NearMaxCircuitAndLinearBounds
open PNP.Zwick91
open PNP.KMixedStronglyTwoDepCore
open PNP.LachishRaz45nUnateGateElimCore

/-! ## Section 1: Multi-Pin Forcing & Symmetric Elimination Helpers -/

/-- The amortized `ΔSD ≥ 5` per eliminated variable induction step (`m = 1` with `ΔSD ≥ 5`, or
`m = 2` with `ΔSD ≥ 10`) used by `sd_induction_of_step` with `(α, β) = (1, 5)`. -/
def IM02Step (n : Nat) (f : Word → Bool) (C : B2Circuit) : Prop :=
  (∃ (x : Nat), x < n ∧ ∃ (b : Bool) (E : B2Circuit),
    E.WellFormed ∧ E.varCount = n - 1 ∧ E.IsU2 ∧
    (∀ z, z.length = n - 1 → E.eval z = restrictFn f x b z) ∧
    (1 : Int) * sdMeasure E + (5 : Int) ≤ (1 : Int) * sdMeasure C) ∨
  (∃ (x₁ x₂ : Nat), x₁ < x₂ ∧ x₂ < n ∧ ∃ (b₁ b₂ : Bool) (E : B2Circuit),
    E.WellFormed ∧ E.varCount = n - 2 ∧ E.IsU2 ∧
    (∀ z, z.length = n - 2 → E.eval z = restrictFn (restrictFn f x₂ b₂) x₁ b₁ z) ∧
    (1 : Int) * sdMeasure E + 2 * (5 : Int) ≤ (1 : Int) * sdMeasure C)

/-- Lift a 1-variable `ΔSD ≥ 5` elimination into `IM02Step`. -/
theorem im02Step_of_one {n : Nat} {f : Word → Bool} {C : B2Circuit} {x : Nat} (hx : x < n)
    (h : ∃ (b : Bool) (E : B2Circuit), ValidU2For (n - 1) (restrictFn f x b) E ∧
      sdMeasure E + 5 ≤ sdMeasure C) : IM02Step n f C := by
  obtain ⟨b, E, ⟨hwf, hvc, hu, hcomp⟩, hsd⟩ := h; exact Or.inl ⟨x, hx, b, E, hwf, hvc, hu, hcomp, by omega⟩

/-- Fixing three variables on `PartialAssign.empty` yields `fixedCount ≤ 3`. -/
theorem fixedCount_set3_empty {n : Nat} (x y z : Fin n) (a b c : Bool) :
    ((((PartialAssign.empty n).set x a).set y b).set z c).fixedCount ≤ 3 := by
  dsimp only [PartialAssign.fixedCount, PartialAssign.fixedSet]
  have h : (Finset.univ.filter fun v : Fin n =>
      (((((PartialAssign.empty n).set x a).set y b).set z c) v).isSome) ⊆ {x, y, z} := by
    intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases hz : v = z
    · exact Or.inr (Or.inr hz)
    · by_cases hy : v = y
      · exact Or.inr (Or.inl hy)
      · by_cases hx : v = x
        · exact Or.inl hx
        · simp [PartialAssign.set, PartialAssign.empty, hx, hy, hz] at hv
  exact Nat.le_trans (Finset.card_le_card h)
    (by
      calc ({x, y, z} : Finset (Fin n)).card
          ≤ ({y, z} : Finset (Fin n)).card + 1 := Finset.card_insert_le _ _
        _ ≤ 2 + 1 := Nat.add_le_add_right Finset.card_le_two 1
        _ = 3 := rfl)

/-- Symmetric 2-variable batch elimination into `IM02Step`: accepts any `x₁ ≠ x₂ < n` (not
requiring `x₁ < x₂`), provided `10 ≤ R.card + Bonus.card`. -/
theorem elim_two_vars_sym {n : Nat} {f : Word → Bool} (hn : 3 ≤ n) {C : B2Circuit}
    (hmin : LexMinSD n f C) {x₁ x₂ : Nat} (hx1 : x₁ < n) (hx2 : x₂ < n) (hne : x₁ ≠ x₂)
    (b₁ b₂ : Bool) (R : Finset (Fin C.gates.length)) (Bonus : Finset (Fin C.varCount))
    (hdead : DeadGatesValid C
      (((PartialAssign.empty C.varCount).set ⟨x₁, hmin.1.2.1 ▸ hx1⟩ b₁).set
        ⟨x₂, hmin.1.2.1 ▸ hx2⟩ b₂) R)
    (hnd : ∀ j ∈ R, IsNDGate C j.val j.isLt)
    (hbonus_prop : ∀ v ∈ Bonus, v.val ≠ x₁ ∧ v.val ≠ x₂ ∧ 2 ≤ gateRefCount C v.val)
    (hbonus_nb : ∀ v ∈ Bonus, ∀ j ∈ R, gateReads (C.gates[j.val]'j.isLt) v.val →
      (propWire C (((PartialAssign.empty C.varCount).set ⟨x₁, hmin.1.2.1 ▸ hx1⟩ b₁).set
        ⟨x₂, hmin.1.2.1 ▸ hx2⟩ b₂) (C.varCount + j.val)).isSome = true ∨
      (propWire C (((PartialAssign.empty C.varCount).set ⟨x₁, hmin.1.2.1 ▸ hx1⟩ b₁).set
        ⟨x₂, hmin.1.2.1 ▸ hx2⟩ b₂) (C.gates[j.val]'j.isLt).lhs = none ∧
       propWire C (((PartialAssign.empty C.varCount).set ⟨x₁, hmin.1.2.1 ▸ hx1⟩ b₁).set
        ⟨x₂, hmin.1.2.1 ▸ hx2⟩ b₂) (C.gates[j.val]'j.isLt).rhs = none))
    (hbonus_drop : ∀ v ∈ Bonus, ((gateConsumers C v.val) \ R).card ≤ 1)
    (hx1_deg : 2 ≤ gateRefCount C x₁) (hx2_deg : 2 ≤ gateRefCount C x₂)
    (h10 : 10 ≤ R.card + Bonus.card) : IM02Step n f C := by
  have hcomm : (((PartialAssign.empty C.varCount).set ⟨x₁, hmin.1.2.1 ▸ hx1⟩ b₁).set
      ⟨x₂, hmin.1.2.1 ▸ hx2⟩ b₂) =
      (((PartialAssign.empty C.varCount).set ⟨x₂, hmin.1.2.1 ▸ hx2⟩ b₂).set
      ⟨x₁, hmin.1.2.1 ▸ hx1⟩ b₁) := by
    funext v
    have h12 : (⟨x₁, hmin.1.2.1 ▸ hx1⟩ : Fin C.varCount) ≠ ⟨x₂, hmin.1.2.1 ▸ hx2⟩ := fun h => hne (congrArg Fin.val h)
    by_cases h1 : v = ⟨x₁, hmin.1.2.1 ▸ hx1⟩
    · subst h1; simp [PartialAssign.set, h12]
    · by_cases h2 : v = ⟨x₂, hmin.1.2.1 ▸ hx2⟩
      · subst h2; simp [PartialAssign.set, h12.symm]
      · simp [PartialAssign.set, h1, h2]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨E, ⟨hwf, hvc, hu, hcomp⟩, hsd⟩ := elim_two_vars hn hmin hlt hx2 b₁ b₂ R Bonus
      hdead hnd hbonus_prop hbonus_nb hbonus_drop hx1_deg hx2_deg
    exact Or.inr ⟨x₁, x₂, hlt, hx2, b₁, b₂, E, hwf, hvc, hu, hcomp, by omega⟩
  · rw [hcomm] at hdead hbonus_nb
    obtain ⟨E, ⟨hwf, hvc, hu, hcomp⟩, hsd⟩ := elim_two_vars hn hmin hgt hx1 b₂ b₁ R Bonus
      hdead hnd (fun v hv => ⟨(hbonus_prop v hv).2.1, (hbonus_prop v hv).1, (hbonus_prop v hv).2.2⟩)
      hbonus_nb hbonus_drop hx2_deg hx1_deg
    exact Or.inr ⟨x₂, x₁, hgt, hx1, b₂, b₁, E, hwf, hvc, hu, hcomp, by omega⟩

/-- Extract the unique second consumer `v₂ ≠ v₁` of a degree-2 variable `x`. -/
theorem extract_deg2_other {C : B2Circuit} {x : Nat} {v₁ : Fin C.gates.length}
    (hv1 : v₁ ∈ gateConsumers C x) (hdeg : gateRefCount C x = 2) :
    ∃ v₂ : Fin C.gates.length, v₁ ≠ v₂ ∧ v₂ ∈ gateConsumers C x ∧
      gateConsumers C x = {v₁, v₂} := by
  have hc : ((gateConsumers C x).erase v₁).card = 1 := by
    rw [Finset.card_erase_of_mem hv1, card_gateConsumers_eq_gateRefCount, hdeg]
  obtain ⟨v₂, hv2_eq⟩ := Finset.card_eq_one.mp hc
  have hv2_in : v₂ ∈ gateConsumers C x := Finset.mem_of_mem_erase (by rw [hv2_eq]; simp)
  have h12 : v₁ ≠ v₂ := (Finset.mem_erase.mp (by rw [hv2_eq]; simp)).1.symm
  refine ⟨v₂, h12, hv2_in, ?_⟩
  ext u; by_cases hu1 : u = v₁
  · subst hu1; simp [hv1]
  · have : u ∈ (gateConsumers C x).erase v₁ ↔ u ∈ ({v₂} : Finset _) := by rw [hv2_eq]
    simp [Finset.mem_erase, hu1] at this ⊢; exact this

/-- Extract the two distinct other consumers `v₂, v₃` of a degree-3 variable `x`. -/
theorem extract_deg3_others {C : B2Circuit} {x : Nat} {v₁ : Fin C.gates.length}
    (hv1 : v₁ ∈ gateConsumers C x) (hdeg : gateRefCount C x = 3) :
    ∃ v₂ v₃ : Fin C.gates.length, v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₂ ≠ v₃ ∧
      v₂ ∈ gateConsumers C x ∧ v₃ ∈ gateConsumers C x ∧
      gateConsumers C x = {v₁, v₂, v₃} := by
  have hc : ((gateConsumers C x).erase v₁).card = 2 := by
    rw [Finset.card_erase_of_mem hv1, card_gateConsumers_eq_gateRefCount, hdeg]
  obtain ⟨v₂, v₃, h23, h123⟩ := Finset.card_eq_two.mp hc
  have hv2_in : v₂ ∈ gateConsumers C x := Finset.mem_of_mem_erase (by rw [h123]; simp)
  have hv3_in : v₃ ∈ gateConsumers C x := Finset.mem_of_mem_erase (by rw [h123]; simp)
  have h12 : v₁ ≠ v₂ := (Finset.mem_erase.mp (by rw [h123]; simp)).1.symm
  have h13 : v₁ ≠ v₃ := (Finset.mem_erase.mp (by rw [h123]; simp)).1.symm
  refine ⟨v₂, v₃, h12, h13, h23, hv2_in, hv3_in, ?_⟩
  ext u; by_cases hu1 : u = v₁
  · subst hu1; simp [hv1]
  · have : u ∈ (gateConsumers C x).erase v₁ ↔ u ∈ ({v₂, v₃} : Finset _) := by rw [h123]
    simp [Finset.mem_erase, hu1] at this ⊢; exact this

/-- Two distinct degree-2 variables sharing a gate `v₁` must have distinct other consumers. -/
theorem twoDep_deg2_pair_distinct {n : Nat} {f : Word → Bool} (hn : 2 ≤ n)
    (h2d : IsTwoDependent n f) {C : B2Circuit} (hmin : LexMinSD n f C)
    {x₁ x₂ : Nat} (hx1 : x₁ < n) (hx2 : x₂ < n) (hne : x₁ ≠ x₂) {v₁ v₂ v₃ : Fin C.gates.length} (_h12 : v₁ ≠ v₂)
    (hcov1 : gateConsumers C x₁ = {v₁, v₂}) (hcov2 : gateConsumers C x₂ = {v₁, v₃}) :
    v₂ ≠ v₃ := by
  intro h; subst h; exact twoDep_no_shared_deg2_pair hn h2d hmin.1.1 hmin.1.2.1 (lexMinSD_reduced hmin)
    hmin.1.2.2.1 hmin.1.2.2.2 hx1 hx2 hne v₁.isLt v₂.isLt hcov1 hcov2

/-- An input-only gate cannot read any gate output wire `C.varCount + u`. -/
theorem gate_not_reads_of_input_only {C : B2Circuit} {v : Fin C.gates.length}
    (hl : (C.gates[v.val]'v.isLt).lhs < C.varCount) (hr : (C.gates[v.val]'v.isLt).rhs < C.varCount) (u : Nat) :
    ¬ gateReads (C.gates[v.val]'v.isLt) (C.varCount + u) := by
  rintro (h | h) <;> omega

/-- If `v` reads `u` in a well-formed circuit, then `u.val < v.val`. -/
theorem gate_lt_of_reads {C : B2Circuit} (hwf : C.WellFormed)
    {u v : Fin C.gates.length} (hr : gateReads (C.gates[v.val]'v.isLt) (C.varCount + u.val)) :
    u.val < v.val := by
  have hgw : (C.gates[v.val]'v.isLt).lhs < C.varCount + v.val ∧
      (C.gates[v.val]'v.isLt).rhs < C.varCount + v.val := by simpa using hwf.2 v
  rcases hr with hl | hr' <;> omega

/-- Boolean negation from inequality: `a ≠ b` implies `(!a) = b`. -/
theorem neg_eq_of_ne_bool {a b : Bool} (h : a ≠ b) : (!a) = b := by
  cases a <;> cases b <;> simp_all

/-- On any reduced `U_2` input-only gate `v` reading distinct inputs `xa, xb`, for any target bit
`t : Bool`, there exist `(ba, bb)` such that setting `xa := ba, xb := bb` on top of any partial
assignment `θ₀` forces `propWire C _ (C.varCount + v) = some t`. -/
theorem exists_assign_force_inputGate {C : B2Circuit} (hwf : C.WellFormed)
    (hred : C.Reduced) (hu : C.IsU2) (θ₀ : PartialAssign C.varCount)
    {v : Fin C.gates.length} {xa xb : Nat} (hxa : xa < C.varCount) (hxb : xb < C.varCount)
    (hne : xa ≠ xb) (hra : gateReads (C.gates[v.val]'v.isLt) xa)
    (hrb : gateReads (C.gates[v.val]'v.isLt) xb) (t : Bool) :
    ∃ ba bb : Bool,
      propWire C ((θ₀.set ⟨xa, hxa⟩ ba).set ⟨xb, hxb⟩ bb) (C.varCount + v.val) = some t := by
  let g := C.gates[v.val]'v.isLt
  by_cases ht : t = gateBlockOut g
  · subst ht
    refine ⟨gateBlockVal g xa, false, ?_⟩
    have hpa : propWire C ((θ₀.set ⟨xa, hxa⟩ (gateBlockVal g xa)).set ⟨xb, hxb⟩ false) xa =
        some (gateBlockVal g xa) := by
      unfold propWire; simp [hxa, PartialAssign.set,
        show (⟨xa, hxa⟩ : Fin C.varCount) ≠ ⟨xb, hxb⟩ from fun h => hne (congrArg Fin.val h)]
    exact propWire_eq_gateBlockOut_of_blockVal hwf hred hu _ v.isLt hra hpa
  · have ht' : t = !(gateBlockOut g) := (neg_eq_of_ne_bool (Ne.symm ht)).symm
    subst ht'
    refine ⟨!(gateBlockVal g xa), !(gateBlockVal g xb), ?_⟩
    have hpa : propWire C ((θ₀.set ⟨xa, hxa⟩ (!(gateBlockVal g xa))).set ⟨xb, hxb⟩
        (!(gateBlockVal g xb))) xa = some (!(gateBlockVal g xa)) := by
      unfold propWire; simp [hxa, PartialAssign.set,
        show (⟨xa, hxa⟩ : Fin C.varCount) ≠ ⟨xb, hxb⟩ from fun h => hne (congrArg Fin.val h)]
    have hpb : propWire C ((θ₀.set ⟨xa, hxa⟩ (!(gateBlockVal g xa))).set ⟨xb, hxb⟩
        (!(gateBlockVal g xb))) xb = some (!(gateBlockVal g xb)) := by
      unfold propWire; simp [hxb, PartialAssign.set]
    exact propWire_eq_not_gateBlockOut_of_nonblock_both hwf hred hu _ v.isLt hne hra hrb hpa hpb

/-- On any reduced `U_2` gate `j` reading distinct wires `w₁ ≠ w₂`, if `propWire C θ w₁ = some a`
does NOT block `j` (`a ≠ gateBlockVal g w₁`), then `j` is a through-gate on `w₂`: for any target
bit `t : Bool`, there is a bit `t' : Bool` such that `propWire C θ w₂ = some t'` forces
`propWire C θ (C.varCount + j) = some t`. -/
theorem exists_pin_force_throughGate {C : B2Circuit} (hwf : C.WellFormed)
    (hred : C.Reduced) (hu : C.IsU2) {j : Fin C.gates.length} {w₁ w₂ : Nat} (hne : w₁ ≠ w₂)
    (hr1 : gateReads (C.gates[j.val]'j.isLt) w₁) (hr2 : gateReads (C.gates[j.val]'j.isLt) w₂)
    {a : Bool} (hnonblk : a ≠ gateBlockVal (C.gates[j.val]'j.isLt) w₁) (t : Bool) :
    ∃ t' : Bool, ∀ θ : PartialAssign C.varCount,
      propWire C θ w₁ = some a → propWire C θ w₂ = some t' →
      propWire C θ (C.varCount + j.val) = some t := by
  let g := C.gates[j.val]'j.isLt; have ha : a = !(gateBlockVal g w₁) := (neg_eq_of_ne_bool (Ne.symm hnonblk)).symm
  by_cases ht : t = gateBlockOut g
  · subst ht
    refine ⟨gateBlockVal g w₂, fun θ _ hp2 => ?_⟩
    exact propWire_eq_gateBlockOut_of_blockVal hwf hred hu θ j.isLt hr2 hp2
  · have ht' : t = !(gateBlockOut g) := (neg_eq_of_ne_bool (Ne.symm ht)).symm
    subst ht'
    refine ⟨!(gateBlockVal g w₂), fun θ hp1 hp2 => ?_⟩
    exact propWire_eq_not_gateBlockOut_of_nonblock_both hwf hred hu θ j.isLt hne hr1 hr2 (ha ▸ hp1) hp2

/-- A binary gate reading two distinct wires `a ≠ b` cannot read any third wire `c ∉ {a, b}`. -/
theorem gateReads_eq_or_eq {g : B2Gate} {a b c : Nat} (hab : a ≠ b)
    (ha : gateReads g a) (hb : gateReads g b) (hc : gateReads g c) : c = a ∨ c = b := by
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc <;> omega

/-- Helper: setting one non-degenerate variable `x` (`2 ≤ gateRefCount C x`) leaves every
`y ∈ degVarFinset C` unassigned (`none`). -/
theorem set1_deg_none {C : B2Circuit} (hred : C.Reduced) {x : Fin C.varCount}
    (hx : 2 ≤ gateRefCount C x.val) (b : Bool) :
    ∀ y ∈ degVarFinset C, ((PartialAssign.empty C.varCount).set x b) y = none := by
  intro y hy; have hy1 := (mem_degVarFinset_iff_of_reduced hred y).mp hy
  have hne : y ≠ x := fun e => by rw [e] at hy1; omega
  simp [PartialAssign.set, PartialAssign.empty, hne]

/-- Helper: setting two non-degenerate variables leaves every `y ∈ degVarFinset C` unassigned. -/
theorem set2_deg_none {C : B2Circuit} (hred : C.Reduced) {x y : Fin C.varCount}
    (hx : 2 ≤ gateRefCount C x.val) (hy : 2 ≤ gateRefCount C y.val) (a b : Bool) :
    ∀ z ∈ degVarFinset C, (((PartialAssign.empty C.varCount).set x a).set y b) z = none := by
  intro z hz; have hz1 := (mem_degVarFinset_iff_of_reduced hred z).mp hz
  have h1 : z ≠ x := fun e => by rw [e] at hz1; omega
  have h2 : z ≠ y := fun e => by rw [e] at hz1; omega
  simp [PartialAssign.set, PartialAssign.empty, h1, h2]

/-- Helper: setting three non-degenerate variables leaves every `y ∈ degVarFinset C` unassigned. -/
theorem set3_deg_none {C : B2Circuit} (hred : C.Reduced) {x y z : Fin C.varCount}
    (hx : 2 ≤ gateRefCount C x.val) (hy : 2 ≤ gateRefCount C y.val) (hz : 2 ≤ gateRefCount C z.val) (a b c : Bool) :
    ∀ w ∈ degVarFinset C,
      ((((PartialAssign.empty C.varCount).set x a).set y b).set z c) w = none := by
  intro w hw; have hw1 := (mem_degVarFinset_iff_of_reduced hred w).mp hw
  have h1 : w ≠ x := fun e => by rw [e] at hw1; omega
  have h2 : w ≠ y := fun e => by rw [e] at hw1; omega
  have h3 : w ≠ z := fun e => by rw [e] at hw1; omega
  simp [PartialAssign.set, PartialAssign.empty, h1, h2, h3]

/-- Boolean trichotomy helper: if `a ≠ b` and `c ≠ a`, then `c = b`. -/
theorem eq_of_ne_bool_ne {a b c : Bool} (h1 : a ≠ b) (h2 : c ≠ a) : c = b := by
  cases a <;> cases b <;> cases c <;> simp_all

/-- Any gate reading an input variable `x < n` in a `LexMinSD` circuit for a `(n, k)`-strongly
`2`-dependent function (`k + 1 ≤ n`) cannot be the circuit output gate. -/
theorem not_out_of_reads_var {n k : Nat} {f : Word → Bool}
    (hk2 : 2 ≤ k) (hkn : k + 1 ≤ n) (hstd : IsStronglyTwoDependent n k f)
    {C : B2Circuit} (hmin : LexMinSD n f C) {x : Nat} (hx : x < n)
    {v : Fin C.gates.length} (hv : gateReads (C.gates[v.val]'v.isLt) x) :
    ∀ neg, C.out ≠ .wire (C.varCount + v.val) neg := by
  let θ := (PartialAssign.empty C.varCount).set ⟨x, hmin.1.2.1 ▸ hx⟩ (gateBlockVal (C.gates[v.val]'v.isLt) x)
  exact (not_out_of_prop_const hk2 (by omega) hstd hmin θ (by rw [fixedCount_set_empty]; omega)
    v.isLt (propWire_eq_gateBlockOut_of_blockVal hmin.1.1 (lexMinSD_reduced hmin) hmin.1.2.2.1
      θ v.isLt hv (propWire_set_self C (hmin.1.2.1 ▸ hx) _))).1

/-- A list whose `toFinset` has cardinality equal to its length is duplicate-free (`Nodup`). -/
theorem nodup_of_toFinset_card_eq_length {α : Type*} [DecidableEq α] :
    ∀ (l : List α), l.toFinset.card = l.length → l.Nodup
  | [], _ => List.nodup_nil
  | a :: l, h => by
      have hle : ∀ m : List α, m.toFinset.card ≤ m.length := by
        intro m; induction m with
        | nil => simp
        | cons x xs ih =>
            rw [List.toFinset_cons, List.length_cons]
            exact Nat.le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ ih)
      have hna : a ∉ l := fun hm => by
        have heq : (a :: l).toFinset = l.toFinset := by
          rw [List.toFinset_cons, Finset.insert_eq_of_mem (List.mem_toFinset.mpr hm)]
        have := hle l; rw [heq, List.length_cons] at h; omega
      have hcard : l.toFinset.card = l.length := by
        rw [List.toFinset_cons, Finset.card_insert_of_notMem (by simpa using hna), List.length_cons] at h; omega
      exact List.nodup_cons.mpr ⟨hna, nodup_of_toFinset_card_eq_length l hcard⟩

/-- If `gateConsumers C x = {va, vb}` and `va ∈ R`, then at most one consumer of `x` survives
outside `R`. -/
theorem bonus_deg2_drop {C : B2Circuit} {x : Nat} {va vb : Fin C.gates.length}
    {R : Finset (Fin C.gates.length)} (hcov : gateConsumers C x = {va, vb}) (hva : va ∈ R) :
    ((gateConsumers C x) \ R).card ≤ 1 := by
  have hsub : (gateConsumers C x) \ R ⊆ {vb} := by
    intro u hu'; rw [hcov] at hu'; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hu' ⊢
    rcases hu'.1 with rfl | rfl
    · exact absurd hva hu'.2
    · rfl
  exact Nat.le_trans (Finset.card_le_card hsub) (by simp)

/-- If `gateRefCount C x = 2` and `v ∈ gateConsumers C x ∩ R`, at most one consumer survives
outside `R`. -/
theorem bonus_deg2_drop_mem {C : B2Circuit} {x : Nat} {v : Fin C.gates.length}
    {R : Finset (Fin C.gates.length)} (hdeg : gateRefCount C x = 2)
    (hv : v ∈ gateConsumers C x) (hvR : v ∈ R) : ((gateConsumers C x) \ R).card ≤ 1 := by
  have hsub : (gateConsumers C x) \ R ⊆ (gateConsumers C x).erase v := fun u hu =>
    Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp hu).2 (h ▸ hvR), (Finset.mem_sdiff.mp hu).1⟩
  exact Nat.le_trans (Finset.card_le_card hsub)
    (by rw [Finset.card_erase_of_mem hv, card_gateConsumers_eq_gateRefCount, hdeg])

/-- Contradiction when a gate reads a wire propagated to `some b`, yet both pins are `none`. -/
theorem false_of_reads_some_none {C : B2Circuit} {θ : PartialAssign C.varCount}
    {j : Fin C.gates.length} {w : Nat} {b : Bool} (hr : gateReads (C.gates[j.val]'j.isLt) w)
    (hp : propWire C θ w = some b) (hpl : propWire C θ (C.gates[j.val]'j.isLt).lhs = none)
    (hpr : propWire C θ (C.gates[j.val]'j.isLt).rhs = none) : False := by
  rcases hr with hl | hr'
  · rw [hl, hp] at hpl; cases hpl
  · rw [hr', hp] at hpr; cases hpr

/-- Contradiction when a gate has a `some` output or pin, yet all three are `none`. -/
theorem false_of_active_none {C : B2Circuit} {θ : PartialAssign C.varCount}
    {j : Fin C.gates.length}
    (hact : (propWire C θ (C.varCount + j.val)).isSome = true ∨
      (propWire C θ (C.gates[j.val]'j.isLt).lhs).isSome = true ∨
      (propWire C θ (C.gates[j.val]'j.isLt).rhs).isSome = true)
    (hpj : propWire C θ (C.varCount + j.val) = none) (hpl : propWire C θ (C.gates[j.val]'j.isLt).lhs = none)
    (hpr : propWire C θ (C.gates[j.val]'j.isLt).rhs = none) : False := by
  rcases hact with h | h | h
  · rw [hpj] at h; cases h
  · rw [hpl] at h; cases h
  · rw [hpr] at h; cases h

/-- Cardinality `4` for four pairwise distinct elements (avoids heavy `simp` search). -/
theorem card_finset4 {α : Type*} [DecidableEq α] {a b c d : α}
    (h1 : a ≠ b ∧ a ≠ c ∧ a ≠ d) (h2 : b ≠ c ∧ b ≠ d) (h3 : c ≠ d) :
    ({a, b, c, d} : Finset α).card = 4 := by
  rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact h1),
    Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact h2),
    Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; exact h3), Finset.card_singleton]

/-- Cardinality `5` for five pairwise distinct elements (avoids heavy `simp` search). -/
theorem card_finset5 {α : Type*} [DecidableEq α] {a b c d e : α}
    (h1 : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e) (h2 : b ≠ c ∧ b ≠ d ∧ b ≠ e)
    (h3 : c ≠ d ∧ c ≠ e) (h4 : d ≠ e) : ({a, b, c, d, e} : Finset α).card = 5 := by
  rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact h1),
    Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact h2),
    Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact h3),
    Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; exact h4), Finset.card_singleton]

/-- Cardinality `9` for nine pairwise distinct elements (avoids heavy `simp` search). -/
theorem card_finset9 {α : Type*} [DecidableEq α] {a b c d e f g h i : α}
    (h1 : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ a ≠ f ∧ a ≠ g ∧ a ≠ h ∧ a ≠ i)
    (h2 : b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ b ≠ f ∧ b ≠ g ∧ b ≠ h ∧ b ≠ i)
    (h3 : c ≠ d ∧ c ≠ e ∧ c ≠ f ∧ c ≠ g ∧ c ≠ h ∧ c ≠ i)
    (h4 : d ≠ e ∧ d ≠ f ∧ d ≠ g ∧ d ≠ h ∧ d ≠ i)
    (h5 : e ≠ f ∧ e ≠ g ∧ e ≠ h ∧ e ≠ i) (h6 : f ≠ g ∧ f ≠ h ∧ f ≠ i)
    (h7 : g ≠ h ∧ g ≠ i) (h8 : h ≠ i) : ({a, b, c, d, e, f, g, h, i} : Finset α).card = 9 := by
  rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact h1),
    Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact h2),
    Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact h3),
    Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact h4),
    card_finset5 h5 h6 h7 h8]

/-- Swapping `(a, b, c)` and `(e, f, g)` preserves a `7`-element Finset. -/
theorem finset7_swap_sides {α : Type*} [DecidableEq α] (a b c d e f g : α) :
    ({e, f, g, d, a, b, c} : Finset α) = {a, b, c, d, e, f, g} := by
  ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

/-- Swapping `b` and `c` preserves a `7`-element Finset. -/
theorem finset7_swap_bc {α : Type*} [DecidableEq α] (a b c d e f g : α) :
    ({a, c, b, d, e, f, g} : Finset α) = {a, b, c, d, e, f, g} := by
  ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

/-- Swapping sides and swapping `(f, g)` preserves a `7`-element Finset. -/
theorem finset7_swap_sides_fg {α : Type*} [DecidableEq α] (a b c d e f g : α) :
    ({e, g, f, d, a, b, c} : Finset α) = {a, b, c, d, e, f, g} := by
  ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

/-- Swapping the last two elements preserves a `3`-element Finset. -/
theorem finset3_swap {α : Type*} [DecidableEq α] (a b c : α) : ({a, c, b} : Finset α) = {a, b, c} := by
  ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

/-- Swapping elements `2, 3` preserves a `6`-element Finset. -/
theorem finset6_swap_23 {α : Type*} [DecidableEq α] (a b c d e f : α) :
    ({a, c, b, d, e, f} : Finset α) = {a, b, c, d, e, f} := by
  ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

/-- Swapping elements `4, 5` preserves a `6`-element Finset. -/
theorem finset6_swap_45 {α : Type*} [DecidableEq α] (a b c d e f : α) :
    ({a, b, c, e, d, f} : Finset α) = {a, b, c, d, e, f} := by
  ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

/-- Membership exclusion for a `9`-element Finset given exclusion from its first `6` elements and
inequality against its last `3`. -/
theorem not_mem_of_not_mem6 {α : Type*} [DecidableEq α] {x a b c d e f g h i : α}
    (h6 : x ∉ ({a, b, c, d, e, f} : Finset α)) (hg : x ≠ g) (hh : x ≠ h) (hi : x ≠ i) :
    x ∉ ({a, b, c, d, e, f, g, h, i} : Finset α) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h6 ⊢
  exact ⟨h6.1, h6.2.1, h6.2.2.1, h6.2.2.2.1, h6.2.2.2.2.1, h6.2.2.2.2.2, hg, hh, hi⟩

/-! ## Section 2: Complete Case 2 Analysis (`deg(x₁) = 3` and `deg(x₂) = 3`) -/

/-- **Cases 2.1, 2.2, and 2.3.1 (`im02_case_2_high_fanout`):**
If an input-only gate `v₁` reads `x₁ ≠ x₂` with `deg(x₁) = deg(x₂) = 3` and either
`2 ≤ (gateConsumers C x₁ ∩ gateConsumers C x₂).card` or `2 ≤ gateRefCount C (C.varCount + v₁)`,
then `IM02Step n f C` holds (`ΔSD ≥ 5` via 1 variable). -/
theorem im02_case_2_high_fanout {n k : Nat} {f : Word → Bool}
    (hk2 : 2 ≤ k) (hn1 : 2 * k + 4 ≤ n) (hstd : IsStronglyTwoDependent n k f) {C : B2Circuit} (hmin : LexMinSD n f C)
    {v₁ : Fin C.gates.length} (hl1 : (C.gates[v₁.val]'v₁.isLt).lhs < C.varCount)
    (hr1 : (C.gates[v₁.val]'v₁.isLt).rhs < C.varCount) {x₁ x₂ : Nat} (hne : x₁ ≠ x₂)
    (hr1_1 : gateReads (C.gates[v₁.val]'v₁.isLt) x₁) (hr1_2 : gateReads (C.gates[v₁.val]'v₁.isLt) x₂)
    (hdeg1 : gateRefCount C x₁ = 3) (hdeg2 : gateRefCount C x₂ = 3)
    (hcond : 2 ≤ (gateConsumers C x₁ ∩ gateConsumers C x₂).card ∨ 2 ≤ gateRefCount C (C.varCount + v₁.val)) :
    IM02Step n f C := by
  classical
  have hwf := hmin.1.1; have hvc := hmin.1.2.1; have hu := hmin.1.2.2.1; have hred := lexMinSD_reduced hmin
  have h2d := isStronglyTwoDependent_twoDep (by omega) hstd
  have hx1_lt : x₁ < n := by rcases hr1_1 with rfl | rfl <;> omega
  have hx2_lt : x₂ < n := by rcases hr1_2 with rfl | rfl <;> omega
  have hp1 := inputGate_props hk2 (by omega) hstd hmin v₁.isLt hl1 hr1
  have hv1_1 : v₁ ∈ gateConsumers C x₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr1_1⟩
  have hv1_2 : v₁ ∈ gateConsumers C x₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr1_2⟩
  obtain ⟨v₂, v₃, h12, h13, h23, hv2_1, hv3_1, hcov1⟩ := extract_deg3_others hv1_1 hdeg1
  obtain ⟨v₄, v₅, h14, h15, h45, hv4_2, hv5_2, hcov2⟩ := extract_deg3_others hv1_2 hdeg2
  rcases hcond with hinter | hv1_deg2
  · -- Cases 2.1 (`|∩| = 3`) and 2.2 (`|∩| = 2`):
    have hshared_in : ∀ v : Fin C.gates.length, v ∈ gateConsumers C x₁ → v ∈ gateConsumers C x₂ →
        (C.gates[v.val]'v.isLt).lhs < C.varCount ∧ (C.gates[v.val]'v.isLt).rhs < C.varCount := by
      intro v h1 h2; have hr1' := (Finset.mem_filter.mp h1).2; have hr2' := (Finset.mem_filter.mp h2).2
      rcases hr1' with a | a <;> rcases hr2' with b | b
      · exact absurd (a.symm.trans b) hne
      · exact ⟨by omega, by omega⟩
      · exact ⟨by omega, by omega⟩
      · exact absurd (a.symm.trans b) hne
    by_cases h3 : (gateConsumers C x₁ ∩ gateConsumers C x₂).card = 3
    · -- Case 2.1: `OUT(x₁) = OUT(x₂) = {v₁, v₂, v₃}`, so `v₂, v₃` are both input-only!
      have hsub1 : gateConsumers C x₁ ∩ gateConsumers C x₂ ⊆ gateConsumers C x₁ := Finset.inter_subset_left
      have heq1 : gateConsumers C x₁ ∩ gateConsumers C x₂ = gateConsumers C x₁ :=
        Finset.eq_of_subset_of_card_le hsub1 (by rw [card_gateConsumers_eq_gateRefCount, hdeg1, h3])
      have hv2_2 : v₂ ∈ gateConsumers C x₂ := (Finset.mem_inter.mp (heq1.symm ▸ hv2_1)).2
      have hv3_2 : v₃ ∈ gateConsumers C x₂ := (Finset.mem_inter.mp (heq1.symm ▸ hv3_1)).2
      obtain ⟨v₆, hv₆⟩ := Finset.card_pos.mp (by rw [card_gateConsumers_eq_gateRefCount]; exact hp1.2.2.1)
      have hv6_nd : (ndConsumers C (C.varCount + v₁.val)).Nonempty :=
        ⟨v₆, Finset.mem_filter.mpr ⟨hv₆, hp1.2.2.2 v₆ hv₆⟩⟩
      exact im02Step_of_one hx1_lt (im02_lemma_4_4 hk2 hn1 (by omega) hstd hmin hx1_lt h12 h13 h23
        hcov1 hv6_nd (hshared_in v₂ hv2_1 hv2_2) (hshared_in v₃ hv3_1 hv3_2))
    · -- Case 2.2: `|∩| = 2`, pick `v_sh ≠ v₁` in `OUT(x₁) ∩ OUT(x₂)` (`v₁, v_sh` both input-only!)
      have hv1_inter : v₁ ∈ gateConsumers C x₁ ∩ gateConsumers C x₂ := Finset.mem_inter.mpr ⟨hv1_1, hv1_2⟩
      obtain ⟨v_sh, hvsh_er⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hv1_inter]; omega)
      have hvsh_ne1 : v₁ ≠ v_sh := (Finset.mem_erase.mp hvsh_er).1.symm
      have hvsh_mem := Finset.mem_inter.mp (Finset.mem_of_mem_erase hvsh_er)
      have hvsh_in := hshared_in v_sh hvsh_mem.1 hvsh_mem.2
      have hextra : ((gateConsumers C x₁ ∪ gateConsumers C x₂) \ {v₁, v_sh}).Nonempty := by
        by_cases hsh2 : v_sh = v₂
        · exact ⟨v₃, Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hv3_1, by subst hsh2; simp [h13.symm, h23.symm]⟩⟩
        · exact ⟨v₂, Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hv2_1, by simp [h12.symm, Ne.symm hsh2]⟩⟩
      obtain ⟨v_l, hvl_mem, hvl_nd⟩ := im02_lemma_4_5 hk2 hn1 hstd hmin hx1_lt hx2_lt hne hvsh_ne1
        hv1_1 hvsh_mem.1 hv1_2 hvsh_mem.2 hextra
      have hvl_ne1sh : v_l ≠ v₁ ∧ v_l ≠ v_sh := by
        have h2 := (Finset.mem_sdiff.mp hvl_mem).2
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h2; exact h2
      have hcov_of : ∀ (x : Nat), gateRefCount C x = 3 → v_l ∈ gateConsumers C x →
          v₁ ∈ gateConsumers C x → v_sh ∈ gateConsumers C x → gateConsumers C x = {v_l, v₁, v_sh} := by
        intro x hdx hl hv1 hsh
        have hsub : ({v_l, v₁, v_sh} : Finset _) ⊆ gateConsumers C x := by
          intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl; exact hl; exact hv1; exact hsh
        have hc : ({v_l, v₁, v_sh} : Finset _).card = 3 := by
          rw [Finset.card_insert_of_notMem (by
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact hvl_ne1sh),
            Finset.card_pair hvsh_ne1]
        exact (Finset.eq_of_subset_of_card_le hsub (by rw [card_gateConsumers_eq_gateRefCount, hdx, hc])).symm
      rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hvl_mem).1 with h1 | h2
      · exact im02Step_of_one hx1_lt (im02_lemma_4_4 hk2 hn1 (by omega) hstd hmin hx1_lt
          hvl_ne1sh.1 hvl_ne1sh.2 hvsh_ne1 (hcov_of x₁ hdeg1 h1 hv1_1 hvsh_mem.1) hvl_nd ⟨hl1, hr1⟩ hvsh_in)
      · exact im02Step_of_one hx2_lt (im02_lemma_4_4 hk2 hn1 (by omega) hstd hmin hx2_lt
          hvl_ne1sh.1 hvl_ne1sh.2 hvsh_ne1 (hcov_of x₂ hdeg2 h2 hv1_2 hvsh_mem.2) hvl_nd ⟨hl1, hr1⟩ hvsh_in)
  · -- Case 2.3.1: `2 ≤ deg(v₁)` → block `v₁` via `x₁`, remove `{v₁, v₂, v₃, v₆, u₁}` (5 ND gates)!
    have hc_v1 : 1 < (gateConsumers C (C.varCount + v₁.val)).card := by rw [card_gateConsumers_eq_gateRefCount]; omega
    obtain ⟨v₆, hv₆, u₁, hu₁, h6u⟩ := Finset.one_lt_card.mp hc_v1
    have hno_tri : ∀ u ∈ gateConsumers C (C.varCount + v₁.val), u ∉ gateConsumers C x₁ :=
      fun u hu' hm => lexMinSD_no_triangle (by omega) h2d hmin hx1_lt v₁.isLt u.isLt hr1_1
        ⟨(Finset.mem_filter.mp hm).2, hvc ▸ (Finset.mem_filter.mp hu').2⟩
    let R : Finset (Fin C.gates.length) := {v₁, v₂, v₃, v₆, u₁}; have hRcard : R.card = 5 := card_finset5
      ⟨h12, h13, fun h => hno_tri v₆ hv₆ (h ▸ hv1_1), fun h => hno_tri u₁ hu₁ (h ▸ hv1_1)⟩
      ⟨h23, fun h => hno_tri v₆ hv₆ (h ▸ hv2_1), fun h => hno_tri u₁ hu₁ (h ▸ hv2_1)⟩
      ⟨fun h => hno_tri v₆ hv₆ (h ▸ hv3_1), fun h => hno_tri u₁ hu₁ (h ▸ hv3_1)⟩ h6u
    let b := gateBlockVal (C.gates[v₁.val]'v₁.isLt) x₁; have hpx := propWire_set_self C (hvc ▸ hx1_lt) b
    have hpv1 := propWire_eq_gateBlockOut_of_blockVal hwf hred hu _ v₁.isLt hr1_1 hpx
    apply im02Step_of_one hx1_lt
    obtain ⟨E, hval, hsd⟩ := elim_one_var_no_dead (by omega) hmin hx1_lt b R ∅
      (fun j hj => by
        simp only [R, Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with hj | hj | hj | hj | hj <;> rw [hj]
        · exact Or.inl (by rw [hpv1]; rfl)
        · exact Or.inr (propWire_input_isSome_of_reads _ (Finset.mem_filter.mp hv2_1).2 (by rw [hpx]; rfl))
        · exact Or.inr (propWire_input_isSome_of_reads _ (Finset.mem_filter.mp hv3_1).2 (by rw [hpx]; rfl))
        · exact Or.inr (propWire_input_isSome_of_reads _ (Finset.mem_filter.mp hv₆).2 (by rw [hpv1]; rfl))
        · exact Or.inr (propWire_input_isSome_of_reads _ (Finset.mem_filter.mp hu₁).2 (by rw [hpv1]; rfl)))
      (fun j hj => by
        simp only [R, Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with hj | hj | hj | hj | hj <;> rw [hj]
        · exact gate_reading_deg_ge_two_var_is_ND hk2 (by omega) hstd hmin (hvc ▸ hx1_lt) (by omega) v₁.isLt hr1_1
        · exact gate_reading_deg_ge_two_var_is_ND hk2 (by omega) hstd hmin (hvc ▸ hx1_lt) (by omega) v₂.isLt
            (Finset.mem_filter.mp hv2_1).2
        · exact gate_reading_deg_ge_two_var_is_ND hk2 (by omega) hstd hmin (hvc ▸ hx1_lt) (by omega) v₃.isLt
            (Finset.mem_filter.mp hv3_1).2
        · exact hp1.2.2.2 v₆ hv₆
        · exact hp1.2.2.2 u₁ hu₁)
      (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) (by omega)
    exact ⟨b, E, hval, by rw [hRcard, Finset.card_empty] at hsd; omega⟩

/-- **Case 2.3.2 (`im02_case_2_3_2`):**
If `v₁` reads `x₁ ≠ x₂` (`OUT(x₁) = {v₁, v₂, v₃}` disjoint from `OUT(x₂) \ {v₁}`), `v₁` has unique
consumer `v₆`, and `v₂` is an input-only gate feeding `v₆`, then `v₃` has an ND consumer and
`im02_lemma_4_4` yields `IM02Step n f C`. -/
theorem im02_case_2_3_2 {n k : Nat} {f : Word → Bool}
    (hk2 : 2 ≤ k) (hn1 : 2 * k + 4 ≤ n) (hstd : IsStronglyTwoDependent n k f) {C : B2Circuit} (hmin : LexMinSD n f C)
    {v₁ v₂ v₃ : Fin C.gates.length} (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (hl1 : (C.gates[v₁.val]'v₁.isLt).lhs < C.varCount) (hr1 : (C.gates[v₁.val]'v₁.isLt).rhs < C.varCount)
    (hl2 : (C.gates[v₂.val]'v₂.isLt).lhs < C.varCount) (hr2 : (C.gates[v₂.val]'v₂.isLt).rhs < C.varCount)
    {x₁ x₂ : Nat} (hne : x₁ ≠ x₂) (hr1_1 : gateReads (C.gates[v₁.val]'v₁.isLt) x₁)
    (hr1_2 : gateReads (C.gates[v₁.val]'v₁.isLt) x₂) (hcov1 : gateConsumers C x₁ = {v₁, v₂, v₃})
    (hdeg2 : gateRefCount C x₂ = 3) (hv2_nx2 : v₂ ∉ gateConsumers C x₂) :
    IM02Step n f C := by
  classical
  have hwf := hmin.1.1; have hvc := hmin.1.2.1; have hu := hmin.1.2.2.1; have hred := lexMinSD_reduced hmin
  have hx1_lt : x₁ < n := by rcases hr1_1 with rfl | rfl <;> omega
  have hx2_lt : x₂ < n := by rcases hr1_2 with rfl | rfl <;> omega
  have hv2_1 := (Finset.mem_filter.mp (show v₂ ∈ gateConsumers C x₁ by rw [hcov1]; simp)).2
  have hv3_1 := (Finset.mem_filter.mp (show v₃ ∈ gateConsumers C x₁ by rw [hcov1]; simp)).2
  have hp2 := inputGate_props hk2 (by omega) hstd hmin v₂.isLt hl2 hr2; have hv2_ne_lr := (hred v₂.val v₂.isLt).2.1
  let x_i : Nat := if (C.gates[v₂.val]'v₂.isLt).lhs = x₁ then (C.gates[v₂.val]'v₂.isLt).rhs
    else (C.gates[v₂.val]'v₂.isLt).lhs
  have hxi_lt : x_i < C.varCount := by dsimp only [x_i]; split_ifs <;> omega
  have hxi_ne1 : x_i ≠ x₁ := by
    dsimp only [x_i]; split_ifs with h
    · intro heq; exact hv2_ne_lr (h.trans heq.symm)
    · exact h
  have hxi_r2 : gateReads (C.gates[v₂.val]'v₂.isLt) x_i := by
    dsimp only [x_i]; split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hxi_ne2 : x_i ≠ x₂ := fun h => hv2_nx2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h ▸ hxi_r2⟩)
  have hxi_deg : 2 ≤ gateRefCount C x_i := by
    dsimp only [x_i]; split_ifs
    · exact hp2.1.2
    · exact hp2.1.1
  -- Fix `x₂` to block `v₁` and `x_i` to block `v₂` → `v₃` must have an ND consumer!
  let θ_blk : PartialAssign C.varCount :=
    ((PartialAssign.empty C.varCount).set ⟨x₂, hvc ▸ hx2_lt⟩ (gateBlockVal (C.gates[v₁.val]'v₁.isLt) x₂)).set
      ⟨x_i, hxi_lt⟩ (gateBlockVal (C.gates[v₂.val]'v₂.isLt) x_i)
  have hcnt : θ_blk.fixedCount + 2 * k ≤ n := by
    have := fixedCount_set_set_empty (⟨x₂, hvc ▸ hx2_lt⟩ : Fin C.varCount) ⟨x_i, hxi_lt⟩
      (gateBlockVal (C.gates[v₁.val]'v₁.isLt) x₂) (gateBlockVal (C.gates[v₂.val]'v₂.isLt) x_i)
    dsimp only [θ_blk]; omega
  have hθ_nd : ∀ y ∈ degVarFinset C, θ_blk y = none :=
    set2_deg_none hred (x := ⟨x₂, hvc ▸ hx2_lt⟩) (y := ⟨x_i, hxi_lt⟩) (by dsimp only; omega) hxi_deg _ _
  have hx1_free : θ_blk ⟨x₁, hvc ▸ hx1_lt⟩ = none := by
    have h1 : (⟨x₁, hvc ▸ hx1_lt⟩ : Fin C.varCount) ≠ ⟨x₂, hvc ▸ hx2_lt⟩ := fun h => hne (congrArg Fin.val h)
    have h2 : (⟨x₁, hvc ▸ hx1_lt⟩ : Fin C.varCount) ≠ ⟨x_i, hxi_lt⟩ := fun h => hxi_ne1 (congrArg Fin.val h).symm
    simp [θ_blk, PartialAssign.set, PartialAssign.empty, h1, h2]
  have hp_x2 : propWire C θ_blk x₂ = some (gateBlockVal (C.gates[v₁.val]'v₁.isLt) x₂) := by
    unfold propWire; simp [hvc ▸ hx2_lt, θ_blk, PartialAssign.set,
      show (⟨x₂, hvc ▸ hx2_lt⟩ : Fin C.varCount) ≠ ⟨x_i, hxi_lt⟩ from fun h => hxi_ne2 (congrArg Fin.val h).symm]
  have hp_xi : propWire C θ_blk x_i = some (gateBlockVal (C.gates[v₂.val]'v₂.isLt) x_i) := by
    unfold propWire; simp [hxi_lt, θ_blk, PartialAssign.set]
  have hpv1 := propWire_eq_gateBlockOut_of_blockVal hwf hred hu θ_blk v₁.isLt hr1_2 hp_x2
  have hpv2 := propWire_eq_gateBlockOut_of_blockVal hwf hred hu θ_blk v₂.isLt hxi_r2 hp_xi
  have hv3_no_out := not_out_of_reads_var hk2 (by omega) hstd hmin hx1_lt hv3_1
  have hx1_deg : 2 ≤ gateRefCount C x₁ := by
    rw [← card_gateConsumers_eq_gateRefCount, hcov1]
    have hc : ({v₁, v₂, v₃} : Finset _).card = 3 := (by simp [Finset.card_insert_of_notMem, h12, h13, h23]); omega
  obtain ⟨u, _, hu_nd, _, j, hj, hru⟩ := exists_nd_consumer_of_closed_set hk2 (by omega) hstd hmin
    θ_blk hcnt hθ_nd hx1_free hx1_deg {v₃}
    (fun j hj => by rw [Finset.mem_singleton.mp hj]; exact hv3_no_out)
    (fun m hrm hm_n3 => by
      have hm : m ∈ gateConsumers C x₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrm⟩
      rw [hcov1] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl
      · exact Or.inl (by rw [hpv1]; rfl)
      · exact Or.inl (by rw [hpv2]; rfl)
      · exact absurd (Finset.mem_singleton_self _) hm_n3)
  rw [Finset.mem_singleton.mp hj] at hru
  have hv3_nd : (ndConsumers C (C.varCount + v₃.val)).Nonempty :=
    ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hru⟩, hu_nd⟩⟩
  exact im02Step_of_one hx1_lt (im02_lemma_4_4 hk2 hn1 (by omega) hstd hmin hx1_lt h13.symm h23.symm h12
    (by rw [hcov1]; ext g; simp [or_left_comm, or_comm]) hv3_nd ⟨hl1, hr1⟩ ⟨hl2, hr2⟩)

/-- Parameterization of the sibling wire `w` feeding `v₆` in Cases `2.3.3` (an input-only gate
`v₇` with `deg(v₇) = 1`) and `2.3.4.2` (an input variable `x₅` with `deg(x₅) = 2`). -/
inductive Case23Other (C : B2Circuit) (v₁ v₂ v₃ v₄ v₅ v₆ : Fin C.gates.length) (w : Nat) : Prop where
  | gate (v₇ : Fin C.gates.length) (hw : w = C.varCount + v₇.val)
      (hl7 : (C.gates[v₇.val]'v₇.isLt).lhs < C.varCount)
      (hr7 : (C.gates[v₇.val]'v₇.isLt).rhs < C.varCount)
      (hv7_cov : gateConsumers C (C.varCount + v₇.val) = {v₆})
      (hv7_disj : v₇ ∉ ({v₁, v₂, v₃, v₄, v₅, v₆} : Finset (Fin C.gates.length))) :
      Case23Other C v₁ v₂ v₃ v₄ v₅ v₆ w
  | var (x₅ : Nat) (hx5 : x₅ < C.varCount) (hw : w = x₅)
      (hdeg5 : gateRefCount C x₅ = 2) (v₇ : Fin C.gates.length)
      (hcov5 : gateConsumers C x₅ = {v₆, v₇})
      (hv7_disj : v₇ ∉ ({v₁, v₂, v₃, v₄, v₅, v₆} : Finset (Fin C.gates.length))) :
      Case23Other C v₁ v₂ v₃ v₄ v₅ v₆ w

/-- Helper for Case `2.3.3.3.2`: if `OUT(x₁) = {v₁, v₂, v₃}`, `v₁ → v₆`, both `v₂` and `v₃`
feed a single ND gate `v₈` (the sole ND consumer of `{v₂, v₃}`), and `x₁` cannot block both
`v₁` and `v₂`, then fixing `x₁` eliminates `5` ND gates (`ΔSD ≥ 5`). -/
theorem im02_case_2_3_both_into_v8 {n k : Nat} {f : Word → Bool}
    (hk2 : 2 ≤ k) (hn : 2 * k + 5 ≤ n) (hstd : IsStronglyTwoDependent n k f) {C : B2Circuit} (hmin : LexMinSD n f C)
    {v₁ v₂ v₃ v₆ v₈ : Fin C.gates.length} (hl1 : (C.gates[v₁.val]'v₁.isLt).lhs < C.varCount)
    (hr1 : (C.gates[v₁.val]'v₁.isLt).rhs < C.varCount) {x₁ x₂ : Nat} (hne : x₁ ≠ x₂)
    (hr1_1 : gateReads (C.gates[v₁.val]'v₁.isLt) x₁) (hr1_2 : gateReads (C.gates[v₁.val]'v₁.isLt) x₂)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃) (hcov1 : gateConsumers C x₁ = {v₁, v₂, v₃})
    (hdeg2 : 2 ≤ gateRefCount C x₂) (hv6_in : v₆ ∈ gateConsumers C (C.varCount + v₁.val))
    (hnd_v23 : ndConsumers C (C.varCount + v₂.val) ∪ ndConsumers C (C.varCount + v₃.val) = {v₈})
    (hv8_2 : v₈ ∈ ndConsumers C (C.varCount + v₂.val)) (hv8_3 : v₈ ∈ ndConsumers C (C.varCount + v₃.val))
    (h86 : v₈ ≠ v₆)
    (hno_blk12 : gateBlockVal (C.gates[v₁.val]'v₁.isLt) x₁ ≠ gateBlockVal (C.gates[v₂.val]'v₂.isLt) x₁) :
    IM02Step n f C := by
  classical
  have hwf := hmin.1.1; have hvc := hmin.1.2.1; have hu := hmin.1.2.2.1; have hred := lexMinSD_reduced hmin
  have h2d := isStronglyTwoDependent_twoDep (by omega) hstd
  have hx1_lt : x₁ < n := by rcases hr1_1 with rfl | rfl <;> omega
  have hx2_lt : x₂ < n := by rcases hr1_2 with rfl | rfl <;> omega
  have hp1 := inputGate_props hk2 (by omega) hstd hmin v₁.isLt hl1 hr1
  have hv2_1 := (Finset.mem_filter.mp (show v₂ ∈ gateConsumers C x₁ by rw [hcov1]; simp)).2
  have hv3_1 := (Finset.mem_filter.mp (show v₃ ∈ gateConsumers C x₁ by rw [hcov1]; simp)).2
  have hdeg1 : 2 ≤ gateRefCount C x₁ := by
    rw [← card_gateConsumers_eq_gateRefCount, hcov1]; simp [Finset.card_insert_of_notMem, h12, h13, h23]
  have hnd1 := gate_reading_deg_ge_two_var_is_ND hk2 (by omega) hstd hmin (hvc ▸ hx1_lt) hdeg1 v₁.isLt hr1_1
  have hnd2 := gate_reading_deg_ge_two_var_is_ND hk2 (by omega) hstd hmin (hvc ▸ hx1_lt) hdeg1 v₂.isLt hv2_1
  have hnd3 := gate_reading_deg_ge_two_var_is_ND hk2 (by omega) hstd hmin (hvc ▸ hx1_lt) hdeg1 v₃.isLt hv3_1
  have hv6_nd : IsNDGate C v₆.val v₆.isLt := hp1.2.2.2 v₆ hv6_in
  have hv8_nd : IsNDGate C v₈.val v₈.isLt := (Finset.mem_filter.mp hv8_2).2
  have hr8_2 : gateReads (C.gates[v₈.val]'v₈.isLt) (C.varCount + v₂.val) :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hv8_2).1).2
  have hr8_3 : gateReads (C.gates[v₈.val]'v₈.isLt) (C.varCount + v₃.val) :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hv8_3).1).2
  have hv6_nx1 : v₆ ∉ gateConsumers C x₁ := fun hm =>
    lexMinSD_no_triangle (by omega) h2d hmin hx1_lt v₁.isLt v₆.isLt hr1_1
      ⟨(Finset.mem_filter.mp hm).2, hvc ▸ (Finset.mem_filter.mp hv6_in).2⟩
  have hv8_nx1 : v₈ ∉ gateConsumers C x₁ := fun hm =>
    lexMinSD_no_triangle (by omega) h2d hmin hx1_lt v₂.isLt v₈.isLt hv2_1 ⟨(Finset.mem_filter.mp hm).2, hvc ▸ hr8_2⟩
  have h61 : v₆ ≠ v₁ := fun h => hv6_nx1 (by rw [h, hcov1]; simp)
  have h62 : v₆ ≠ v₂ := fun h => hv6_nx1 (by rw [h, hcov1]; simp)
  have h63 : v₆ ≠ v₃ := fun h => hv6_nx1 (by rw [h, hcov1]; simp)
  have h81 : v₈ ≠ v₁ := fun h => hv8_nx1 (by rw [h, hcov1]; simp)
  have h82 : v₈ ≠ v₂ := fun h => hv8_nx1 (by rw [h, hcov1]; simp)
  have h83 : v₈ ≠ v₃ := fun h => hv8_nx1 (by rw [h, hcov1]; simp)
  by_cases h13_blk : gateBlockVal (C.gates[v₃.val]'v₃.isLt) x₁ = gateBlockVal (C.gates[v₁.val]'v₁.isLt) x₁
  · -- Fix `x₁` to block `v₁` and `v₃`: removes `{v₁, v₂, v₃, v₆, v₈}` (5 ND gates)!
    let b := gateBlockVal (C.gates[v₁.val]'v₁.isLt) x₁; have hpx := propWire_set_self C (hvc ▸ hx1_lt) b
    have hpv1 := propWire_eq_gateBlockOut_of_blockVal hwf hred hu _ v₁.isLt hr1_1 hpx
    have hpv3 := propWire_eq_gateBlockOut_of_blockVal hwf hred hu _ v₃.isLt hv3_1
      (by rw [hpx]; dsimp only [b]; rw [← h13_blk])
    let R : Finset (Fin C.gates.length) := {v₁, v₂, v₃, v₆, v₈}
    have hRcard : R.card = 5 := card_finset5 ⟨h12, h13, h61.symm, h81.symm⟩
      ⟨h23, h62.symm, h82.symm⟩ ⟨h63.symm, h83.symm⟩ h86.symm
    apply im02Step_of_one hx1_lt
    obtain ⟨E, hval, hsd⟩ := elim_one_var_no_dead (by omega) hmin hx1_lt b R ∅
      (fun j hj => by
        simp only [R, Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with hj | hj | hj | hj | hj <;> rw [hj]
        · exact Or.inl (by rw [hpv1]; rfl)
        · exact Or.inr (propWire_input_isSome_of_reads _ hv2_1 (by rw [hpx]; rfl))
        · exact Or.inl (by rw [hpv3]; rfl)
        · exact Or.inr (propWire_input_isSome_of_reads _ (Finset.mem_filter.mp hv6_in).2 (by rw [hpv1]; rfl))
        · exact Or.inr (propWire_input_isSome_of_reads _ hr8_3 (by rw [hpv3]; rfl)))
      (fun j hj => by
        simp only [R, Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl | rfl | rfl | rfl <;> assumption)
      (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) hdeg1
    exact ⟨b, E, hval, by rw [hRcard, Finset.card_empty] at hsd; omega⟩
  · -- Fix `x₁` to block `v₂` and `v₃`: `v₈` is KILLED, find ND consumer `u₁` of `v₈`!
    have h23_blk : gateBlockVal (C.gates[v₃.val]'v₃.isLt) x₁ = gateBlockVal (C.gates[v₂.val]'v₂.isLt) x₁ :=
      eq_of_ne_bool_ne hno_blk12 h13_blk
    let b := gateBlockVal (C.gates[v₂.val]'v₂.isLt) x₁
    let θx := (PartialAssign.empty C.varCount).set ⟨x₁, hvc ▸ hx1_lt⟩ b
    have hpx := propWire_set_self C (hvc ▸ hx1_lt) b
    have hpv2 := propWire_eq_gateBlockOut_of_blockVal hwf hred hu θx v₂.isLt hv2_1 hpx
    have hpv3 := propWire_eq_gateBlockOut_of_blockVal hwf hred hu θx v₃.isLt hv3_1
      (by rw [hpx]; dsimp only [b]; rw [← h23_blk])
    have hpv8 : (propWire C θx (C.varCount + v₈.val)).isSome = true := by
      rw [propWire_gate hwf θx v₈.isLt]
      have hne23 : C.varCount + v₂.val ≠ C.varCount + v₃.val := fun h => h23 (Fin.ext (by omega))
      rcases hr8_2 with h2l | h2r <;> rcases hr8_3 with h3l | h3r
      · exact absurd (h2l.symm.trans h3l) hne23
      · rw [h2l, h3r, hpv2, hpv3]; rfl
      · rw [h3l, h2r, hpv3, hpv2]; rfl
      · exact absurd (h2r.symm.trans h3r) hne23
    have hcntx : θx.fixedCount + k ≤ n := by rw [fixedCount_set_empty]; omega
    obtain ⟨c8, hc8⟩ := Option.isSome_iff_exists.mp hpv8
    have hv8_no_out := (not_out_of_prop_const hk2 (by omega) hstd hmin θx hcntx v₈.isLt hc8).1
    have hv2_no_out := (not_out_of_prop_const hk2 (by omega) hstd hmin θx hcntx v₂.isLt hpv2).1
    have hv3_no_out := (not_out_of_prop_const hk2 (by omega) hstd hmin θx hcntx v₃.isLt hpv3).1
    -- Cut-frontier escape with `θ_blk = set x₂ (block v₁)` and `S = {v₂, v₃, v₈}` yields ND `u₁` reading `v₈`!
    let θ_blk := (PartialAssign.empty C.varCount).set ⟨x₂, hvc ▸ hx2_lt⟩ (gateBlockVal (C.gates[v₁.val]'v₁.isLt) x₂)
    have hcnt_b : θ_blk.fixedCount + 2 * k ≤ n := by rw [fixedCount_set_empty]; omega
    have hθ_nd : ∀ y ∈ degVarFinset C, θ_blk y = none := set1_deg_none hred (x := ⟨x₂, hvc ▸ hx2_lt⟩) hdeg2 _
    have hx1_free : θ_blk ⟨x₁, hvc ▸ hx1_lt⟩ = none := by
      have h12' : (⟨x₁, hvc ▸ hx1_lt⟩ : Fin C.varCount) ≠ ⟨x₂, hvc ▸ hx2_lt⟩ := fun h => hne (congrArg Fin.val h)
      simp [θ_blk, PartialAssign.set, PartialAssign.empty, h12']
    have hpv1_b := propWire_eq_gateBlockOut_of_blockVal hwf hred hu θ_blk v₁.isLt hr1_2
      (propWire_set_self C (hvc ▸ hx2_lt) _)
    obtain ⟨u₁, hu1_nS, hu1_nd, hu1_unb, j, hjS, hru1⟩ := exists_nd_consumer_of_closed_set hk2 (by omega) hstd hmin
      θ_blk hcnt_b hθ_nd hx1_free hdeg1 ({v₂, v₃, v₈} : Finset _)
      (fun j hj => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl | rfl <;> assumption)
      (fun m hrm hm_nS => by
        have hm : m ∈ gateConsumers C x₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrm⟩
        rw [hcov1] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl
        · exact Or.inl (by rw [hpv1_b]; rfl)
        · exact absurd (by simp) hm_nS
        · exact absurd (by simp) hm_nS)
    have hj8 : j = v₈ := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hjS
      rcases hjS with hj | hj | hj
      · exfalso; rw [hj] at hru1
        have hm : u₁ ∈ ndConsumers C (C.varCount + v₂.val) ∪ ndConsumers C (C.varCount + v₃.val) :=
          Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hru1⟩, hu1_nd⟩)
        rw [hnd_v23] at hm; rw [Finset.mem_singleton.mp hm] at hu1_nS; exact hu1_nS (by simp)
      · exfalso; rw [hj] at hru1
        have hm : u₁ ∈ ndConsumers C (C.varCount + v₂.val) ∪ ndConsumers C (C.varCount + v₃.val) :=
          Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hru1⟩, hu1_nd⟩)
        rw [hnd_v23] at hm; rw [Finset.mem_singleton.mp hm] at hu1_nS; exact hu1_nS (by simp)
      · exact hj
    rw [hj8] at hru1; have hu1_ne1 : u₁ ≠ v₁ := fun h => by rw [h, hpv1_b] at hu1_unb; cases hu1_unb
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu1_nS
    let R : Finset (Fin C.gates.length) := {v₁, v₂, v₃, v₈, u₁}
    have hRcard : R.card = 5 := card_finset5 ⟨h12, h13, h81.symm, hu1_ne1.symm⟩
      ⟨h23, h82.symm, Ne.symm hu1_nS.1⟩ ⟨h83.symm, Ne.symm hu1_nS.2.1⟩ (Ne.symm hu1_nS.2.2)
    apply im02Step_of_one hx1_lt
    obtain ⟨E, hval, hsd⟩ := elim_one_var_no_dead (by omega) hmin hx1_lt b R ∅
      (fun m hm => by
        simp only [R, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with hm | hm | hm | hm | hm <;> rw [hm]
        · exact Or.inr (propWire_input_isSome_of_reads _ hr1_1 (by rw [hpx]; rfl))
        · exact Or.inl (by rw [hpv2]; rfl)
        · exact Or.inl (by rw [hpv3]; rfl)
        · exact Or.inl hpv8
        · exact Or.inr (propWire_input_isSome_of_reads _ hru1 hpv8))
      (fun m hm => by
        simp only [R, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl <;> assumption)
      (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) hdeg1
    exact ⟨b, E, hval, by rw [hRcard, Finset.card_empty] at hsd; omega⟩

/-- Permuting the sibling pairs `(v₂, v₃)` and `(v₄, v₅)` preserves `Case23Other`. -/
theorem Case23Other.permute {C : B2Circuit} {v₁ v₂ v₃ v₄ v₅ v₆ v₂' v₃' v₄' v₅' : Fin C.gates.length}
    {w : Nat} (heq : ({v₁, v₂', v₃', v₄', v₅', v₆} : Finset _) = {v₁, v₂, v₃, v₄, v₅, v₆})
    (h : Case23Other C v₁ v₂ v₃ v₄ v₅ v₆ w) : Case23Other C v₁ v₂' v₃' v₄' v₅' v₆ w := by
  cases h with
  | gate v₇ hw hl7 hr7 hcov hdisj => exact .gate v₇ hw hl7 hr7 hcov (heq.symm ▸ hdisj)
  | var x₅ hx5 hw hd5 v₇ hcov hdisj => exact .var x₅ hx5 hw hd5 v₇ hcov (heq.symm ▸ hdisj)

/-- Helper: under `Case23Other`, we can simultaneously fix `x_fix ∈ {x₁, x₂}` to `b_fix` and force
the sibling wire `w` of `v₆` to any target bit `t` using at most `3` non-degenerate variables. -/
theorem im02_case_2_3_force_w {n k : Nat} {f : Word → Bool}
    (hk2 : 2 ≤ k) (hn : 2 * k + 5 ≤ n) (hstd : IsStronglyTwoDependent n k f) {C : B2Circuit} (hmin : LexMinSD n f C)
    {v₁ v₂ v₃ v₄ v₅ v₆ : Fin C.gates.length} {x₁ x₂ : Nat} (hx1 : x₁ < n) (hx2 : x₂ < n) (hne : x₁ ≠ x₂)
    (hcov1 : gateConsumers C x₁ = {v₁, v₂, v₃}) (hcov2 : gateConsumers C x₂ = {v₁, v₄, v₅})
    (hdeg1 : 2 ≤ gateRefCount C x₁) (hdeg2 : 2 ≤ gateRefCount C x₂)
    (hv6_nx1 : v₆ ∉ gateConsumers C x₁) (hv6_nx2 : v₆ ∉ gateConsumers C x₂)
    {w : Nat} (hr6_w : gateReads (C.gates[v₆.val]'v₆.isLt) w) (hother : Case23Other C v₁ v₂ v₃ v₄ v₅ v₆ w)
    (x_fix : Fin C.varCount) (hxf : x_fix = ⟨x₁, hmin.1.2.1 ▸ hx1⟩ ∨ x_fix = ⟨x₂, hmin.1.2.1 ▸ hx2⟩) (b_fix t : Bool) :
    ∃ θ : PartialAssign C.varCount,
      θ ⟨x₁, hmin.1.2.1 ▸ hx1⟩ = (if x_fix = ⟨x₁, hmin.1.2.1 ▸ hx1⟩ then some b_fix else none) ∧
      θ ⟨x₂, hmin.1.2.1 ▸ hx2⟩ = (if x_fix = ⟨x₂, hmin.1.2.1 ▸ hx2⟩ then some b_fix else none) ∧
      (∀ y ∈ degVarFinset C, θ y = none) ∧
      θ.fixedCount ≤ 3 ∧
      propWire C θ w = some t := by
  have hwf := hmin.1.1; have hvc := hmin.1.2.1; have hu := hmin.1.2.2.1; have hred := lexMinSD_reduced hmin
  let x1F : Fin C.varCount := ⟨x₁, hvc ▸ hx1⟩; let x2F : Fin C.varCount := ⟨x₂, hvc ▸ hx2⟩
  have h12F : x1F ≠ x2F := fun h => hne (congrArg Fin.val h); have hxf' : x_fix = x1F ∨ x_fix = x2F := hxf
  have hxfix_deg : 2 ≤ gateRefCount C x_fix.val := by
    rcases hxf' with rfl | rfl <;> dsimp [x1F, x2F] <;> omega
  cases hother with
  | gate v₇ hw hl7 hr7 _ hv7_disj =>
      let xa := (C.gates[v₇.val]'v₇.isLt).lhs; let xb := (C.gates[v₇.val]'v₇.isLt).rhs
      have hne_ab : xa ≠ xb := (hred v₇.val v₇.isLt).2.1
      have hp7 := inputGate_props hk2 (by omega) hstd hmin v₇.isLt hl7 hr7
      have hne_v7 : ∀ x : Nat, gateReads (C.gates[v₇.val]'v₇.isLt) x → x ≠ x₁ ∧ x ≠ x₂ := fun x hrx =>
        ⟨fun h => hv7_disj (by
            have hm : v₇ ∈ gateConsumers C x₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h ▸ hrx⟩
            rw [hcov1] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢; tauto),
         fun h => hv7_disj (by
            have hm : v₇ ∈ gateConsumers C x₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h ▸ hrx⟩
            rw [hcov2] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢; tauto)⟩
      have hxa_ne := hne_v7 xa (Or.inl rfl); have hxb_ne := hne_v7 xb (Or.inr rfl)
      let θ₀ := (PartialAssign.empty C.varCount).set x_fix b_fix
      obtain ⟨ba, bb, hpw⟩ := exists_assign_force_inputGate hwf hred hu θ₀ hl7 hr7 hne_ab (Or.inl rfl) (Or.inr rfl) t
      let θ := (θ₀.set ⟨xa, hl7⟩ ba).set ⟨xb, hr7⟩ bb
      have h1a : x1F ≠ ⟨xa, hl7⟩ := fun h => hxa_ne.1 (congrArg Fin.val h).symm
      have h1b : x1F ≠ ⟨xb, hr7⟩ := fun h => hxb_ne.1 (congrArg Fin.val h).symm
      have h2a : x2F ≠ ⟨xa, hl7⟩ := fun h => hxa_ne.2 (congrArg Fin.val h).symm
      have h2b : x2F ≠ ⟨xb, hr7⟩ := fun h => hxb_ne.2 (congrArg Fin.val h).symm
      refine ⟨θ, ?_, ?_, set3_deg_none hred hxfix_deg hp7.1.1 hp7.1.2 b_fix ba bb,
        fixedCount_set3_empty x_fix ⟨xa, hl7⟩ ⟨xb, hr7⟩ b_fix ba bb, hw ▸ hpw⟩
      · change θ x1F = (if x_fix = x1F then some b_fix else none)
        rcases hxf' with rfl | rfl
        · simp [θ, θ₀, PartialAssign.set, h1a, h1b]
        · simp [θ, θ₀, PartialAssign.set, PartialAssign.empty, h1a, h1b, h12F, h12F.symm]
      · change θ x2F = (if x_fix = x2F then some b_fix else none)
        rcases hxf' with rfl | rfl
        · simp [θ, θ₀, PartialAssign.set, PartialAssign.empty, h2a, h2b, h12F, h12F.symm]
        · simp [θ, θ₀, PartialAssign.set, h2a, h2b]
  | var x₅ hx5 hw hdeg5 _ _ _ =>
      have hx5_ne1 : x₅ ≠ x₁ := fun h => hv6_nx1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h ▸ hw ▸ hr6_w⟩)
      have hx5_ne2 : x₅ ≠ x₂ := fun h => hv6_nx2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h ▸ hw ▸ hr6_w⟩)
      let θ := ((PartialAssign.empty C.varCount).set x_fix b_fix).set ⟨x₅, hx5⟩ t
      have h15F : x1F ≠ ⟨x₅, hx5⟩ := fun h => hx5_ne1 (congrArg Fin.val h).symm
      have h25F : x2F ≠ ⟨x₅, hx5⟩ := fun h => hx5_ne2 (congrArg Fin.val h).symm
      refine ⟨θ, ?_, ?_, set2_deg_none hred hxfix_deg (by dsimp only; omega) b_fix t,
        Nat.le_trans (fixedCount_set_set_empty x_fix ⟨x₅, hx5⟩ b_fix t) (by omega), ?_⟩
      · change θ x1F = (if x_fix = x1F then some b_fix else none)
        rcases hxf' with rfl | rfl
        · simp [θ, PartialAssign.set, h15F]
        · simp [θ, PartialAssign.set, PartialAssign.empty, h15F, h12F, h12F.symm]
      · change θ x2F = (if x_fix = x2F then some b_fix else none)
        rcases hxf' with rfl | rfl
        · simp [θ, PartialAssign.set, PartialAssign.empty, h25F, h12F, h12F.symm]
        · simp [θ, PartialAssign.set, h25F]
      · rw [hw]; unfold propWire; simp [hx5, θ, PartialAssign.set]

/-- **Case `2.3.3.2` / `2.3.4.2` Blocking Subcase (`im02_case_2_3_3_2`):**
When blocking `v₁` via `x₁` also blocks `v₆`, fixing `x₁` kills `v₁, v₆` and either makes the
sibling input-only gate `v₇` dead (`5` ND gates) or yields a degree-`2` bonus variable `x₅`
(`4` ND gates + `1` bonus = `ΔSD ≥ 5`). -/
theorem im02_case_2_3_3_2 {n k : Nat} {f : Word → Bool}
    (hk2 : 2 ≤ k) (hn : 2 * k + 5 ≤ n) (hstd : IsStronglyTwoDependent n k f) {C : B2Circuit} (hmin : LexMinSD n f C)
    {v₁ v₂ v₃ v₄ v₅ v₆ : Fin C.gates.length} {x₁ : Nat} (hx1_lt : x₁ < n)
    (hr1_1 : gateReads (C.gates[v₁.val]'v₁.isLt) x₁) (hv2_1 : gateReads (C.gates[v₂.val]'v₂.isLt) x₁)
    (hv3_1 : gateReads (C.gates[v₃.val]'v₃.isLt) x₁) (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (h61 : v₆ ≠ v₁) (h62 : v₆ ≠ v₂) (h63 : v₆ ≠ v₃) (hdeg1 : 2 ≤ gateRefCount C x₁)
    (hnd1 : IsNDGate C v₁.val v₁.isLt) (hnd2 : IsNDGate C v₂.val v₂.isLt)
    (hnd3 : IsNDGate C v₃.val v₃.isLt) (hv6_nd : IsNDGate C v₆.val v₆.isLt) (hv6_nx1 : v₆ ∉ gateConsumers C x₁)
    (hr6_1 : gateReads (C.gates[v₆.val]'v₆.isLt) (C.varCount + v₁.val))
    {w : Nat} (hr6_w : gateReads (C.gates[v₆.val]'v₆.isLt) w) (hother : Case23Other C v₁ v₂ v₃ v₄ v₅ v₆ w)
    (h1_blk_6 : gateBlockOut (C.gates[v₁.val]'v₁.isLt) = gateBlockVal (C.gates[v₆.val]'v₆.isLt) (C.varCount + v₁.val)) :
    IM02Step n f C := by
  classical
  have hwf := hmin.1.1; have hvc := hmin.1.2.1; have hu := hmin.1.2.2.1; have hred := lexMinSD_reduced hmin
  let b := gateBlockVal (C.gates[v₁.val]'v₁.isLt) x₁
  let θx := (PartialAssign.empty C.varCount).set ⟨x₁, hvc ▸ hx1_lt⟩ b; have hpx := propWire_set_self C (hvc ▸ hx1_lt) b
  have hpv1 := propWire_eq_gateBlockOut_of_blockVal hwf hred hu θx v₁.isLt hr1_1 hpx
  have hpv6 := propWire_eq_gateBlockOut_of_blockVal hwf hred hu θx v₆.isLt hr6_1 (by rw [hpv1, h1_blk_6])
  apply im02Step_of_one hx1_lt
  cases hother with
  | gate v₇ _ hl7 hr7 hv7_cov hv7_disj =>
      have hp7 := inputGate_props hk2 (by omega) hstd hmin v₇.isLt hl7 hr7
      have hv7_nd := gate_reading_deg_ge_two_var_is_ND hk2 (by omega) hstd hmin hl7 hp7.1.1 v₇.isLt (Or.inl rfl)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv7_disj
      let R : Finset (Fin C.gates.length) := {v₁, v₂, v₃, v₆, v₇}
      have hRc : R.card = 5 := card_finset5 ⟨h12, h13, h61.symm, Ne.symm hv7_disj.1⟩
        ⟨h23, h62.symm, Ne.symm hv7_disj.2.1⟩ ⟨h63.symm, Ne.symm hv7_disj.2.2.1⟩ (Ne.symm hv7_disj.2.2.2.2.2)
      have hdead : DeadGatesValid C θx R := by
        intro j hjR hpj hpl hpr; simp only [R, Finset.mem_insert, Finset.mem_singleton] at hjR
        rcases hjR with hj | hj | hj | hj | hj
        · rw [hj, hpv1] at hpj; cases hpj
        · rw [hj] at hpl hpr; exact (false_of_reads_some_none hv2_1 hpx hpl hpr).elim
        · rw [hj] at hpl hpr; exact (false_of_reads_some_none hv3_1 hpx hpl hpr).elim
        · rw [hj, hpv6] at hpj; cases hpj
        · rw [hj]; refine ⟨hp7.2.1, fun u hru => ?_⟩
          have hu6 : u = v₆ := Finset.mem_singleton.mp
            (hv7_cov ▸ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hru⟩ : u ∈ gateConsumers C _))
          subst hu6; exact ⟨by simp [R], by rw [hpv6]; rfl⟩
      obtain ⟨E, hval, hsd⟩ := elim_one_var (by omega) hmin hx1_lt b R ∅ hdead
        (fun j hj => by
          simp only [R, Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl | rfl | rfl | rfl <;> assumption)
        (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) hdeg1
      refine ⟨b, E, hval, ?_⟩; rw [hRc, Finset.card_empty] at hsd; omega
  | var x₅ hx5 hw hdeg5 v₇ hcov5 hv7_disj =>
      have hx5_ne1 : x₅ ≠ x₁ := fun h => hv6_nx1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h ▸ hw ▸ hr6_w⟩)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv7_disj
      let R : Finset (Fin C.gates.length) := {v₁, v₂, v₃, v₆}
      have hRc : R.card = 4 := card_finset4 ⟨h12, h13, h61.symm⟩ ⟨h23, h62.symm⟩ h63.symm
      let x5F : Fin C.varCount := ⟨x₅, hx5⟩
      obtain ⟨E, hval, hsd⟩ := elim_one_var_no_dead (by omega) hmin hx1_lt b R {x5F}
        (fun j hj => by
          simp only [R, Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with hj | hj | hj | hj <;> rw [hj]
          · exact Or.inl (by rw [hpv1]; rfl)
          · exact Or.inr (propWire_input_isSome_of_reads _ hv2_1 (by rw [hpx]; rfl))
          · exact Or.inr (propWire_input_isSome_of_reads _ hv3_1 (by rw [hpx]; rfl))
          · exact Or.inl (by rw [hpv6]; rfl))
        (fun j hj => by
          simp only [R, Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl | rfl | rfl <;> assumption)
        (fun v hv => by simp only [Finset.mem_singleton] at hv; subst hv; exact ⟨hx5_ne1, by dsimp [x5F]; omega⟩)
        (fun v hv j hjR hrj => by
          simp only [Finset.mem_singleton] at hv; subst hv
          have hm5 : j ∈ gateConsumers C x₅ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrj⟩
          rw [hcov5] at hm5; simp only [Finset.mem_insert, Finset.mem_singleton] at hm5
          rcases hm5 with rfl | rfl
          · rw [hpv6]; rfl
          · exfalso; simp only [R, Finset.mem_insert, Finset.mem_singleton] at hjR
            rcases hjR with h | h | h | h
            · exact hv7_disj.1 h
            · exact hv7_disj.2.1 h
            · exact hv7_disj.2.2.1 h
            · exact hv7_disj.2.2.2.2.2 h)
        (fun v hv => by simp only [Finset.mem_singleton] at hv; subst hv; exact bonus_deg2_drop hcov5 (by simp [R]))
        hdeg1
      refine ⟨b, E, hval, ?_⟩; rw [hRc, Finset.card_singleton] at hsd; omega

/-- **Cases `2.3.3.3.3` & `2.3.3.3.4` Batch Elimination (`im02_case_2_3_3_3_finish`):**
Once Table 1 establishes all pairwise distinctness among `{v₁..v₆, v₈, v₉, v₁₀}` except possibly
`v₈ = v₉`, fixing `x₁ := block v₂` and `x₂ := block v₅` eliminates `10` SD units (`9` ND gates plus
either dead `v₇` or bonus `x₅`, using cut-frontier escape when `v₈ = v₉`). -/
theorem im02_case_2_3_3_3_finish {n k : Nat} {f : Word → Bool}
    (hk2 : 2 ≤ k) (hn : 2 * k + 5 ≤ n) (hstd : IsStronglyTwoDependent n k f) {C : B2Circuit} (hmin : LexMinSD n f C)
    {v₁ v₂ v₃ v₄ v₅ v₆ v₈ v₉ v₁₀ : Fin C.gates.length} {x₁ x₂ : Nat} (hx1_lt : x₁ < n) (hx2_lt : x₂ < n) (hne : x₁ ≠ x₂)
    (hr1_1 : gateReads (C.gates[v₁.val]'v₁.isLt) x₁) (hr1_2 : gateReads (C.gates[v₁.val]'v₁.isLt) x₂)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃) (h14 : v₁ ≠ v₄) (h15 : v₁ ≠ v₅) (h45 : v₄ ≠ v₅)
    (hcov1 : gateConsumers C x₁ = {v₁, v₂, v₃}) (hcov2 : gateConsumers C x₂ = {v₁, v₄, v₅})
    (h24 : v₂ ≠ v₄) (h25 : v₂ ≠ v₅) (h34 : v₃ ≠ v₄) (h35 : v₃ ≠ v₅)
    (h61 : v₆ ≠ v₁) (h62 : v₆ ≠ v₂) (h63 : v₆ ≠ v₃) (h64 : v₆ ≠ v₄) (h65 : v₆ ≠ v₅)
    (h81 : v₈ ≠ v₁) (h82 : v₈ ≠ v₂) (h83 : v₈ ≠ v₃) (h84 : v₈ ≠ v₄) (h85 : v₈ ≠ v₅) (h86 : v₈ ≠ v₆)
    (h91 : v₉ ≠ v₁) (h92 : v₉ ≠ v₂) (h93 : v₉ ≠ v₃) (h94 : v₉ ≠ v₄) (h95 : v₉ ≠ v₅) (h96 : v₉ ≠ v₆)
    (h10_1 : v₁₀ ≠ v₁) (h10_2 : v₁₀ ≠ v₂) (h10_3 : v₁₀ ≠ v₃) (h10_4 : v₁₀ ≠ v₄) (h10_5 : v₁₀ ≠ v₅)
    (h10_6 : v₁₀ ≠ v₆) (h10_8 : v₁₀ ≠ v₈) (h10_9 : v₁₀ ≠ v₉)
    (hdeg1 : gateRefCount C x₁ = 3) (hdeg2 : gateRefCount C x₂ = 3)
    (hnd1 : IsNDGate C v₁.val v₁.isLt) (hnd2 : IsNDGate C v₂.val v₂.isLt) (hnd3 : IsNDGate C v₃.val v₃.isLt)
    (hnd4 : IsNDGate C v₄.val v₄.isLt) (hnd5 : IsNDGate C v₅.val v₅.isLt) (hv6_nd : IsNDGate C v₆.val v₆.isLt)
    (hv8_nd : IsNDGate C v₈.val v₈.isLt) (hv9_nd : IsNDGate C v₉.val v₉.isLt) (hv10_nd : IsNDGate C v₁₀.val v₁₀.isLt)
    (hv6_nx1 : v₆ ∉ gateConsumers C x₁) (hv6_nx2 : v₆ ∉ gateConsumers C x₂)
    (hr6_1 : gateReads (C.gates[v₆.val]'v₆.isLt) (C.varCount + v₁.val))
    {w : Nat} (hw_ne : w ≠ C.varCount + v₁.val) (hr6_w : gateReads (C.gates[v₆.val]'v₆.isLt) w)
    (hother : Case23Other C v₁ v₂ v₃ v₄ v₅ v₆ w) (hv10_in : v₁₀ ∈ gateConsumers C (C.varCount + v₆.val))
    (h8eq : ndConsumers C (C.varCount + v₂.val) ∪ ndConsumers C (C.varCount + v₃.val) = {v₈})
    (h9eq : ndConsumers C (C.varCount + v₄.val) ∪ ndConsumers C (C.varCount + v₅.val) = {v₉})
    (hr8_2 : gateReads (C.gates[v₈.val]'v₈.isLt) (C.varCount + v₂.val))
    (hr9_5 : gateReads (C.gates[v₉.val]'v₉.isLt) (C.varCount + v₅.val))
    (hblk_12 : gateBlockVal (C.gates[v₁.val]'v₁.isLt) x₁ ≠ gateBlockVal (C.gates[v₂.val]'v₂.isLt) x₁)
    (hblk_15 : gateBlockVal (C.gates[v₁.val]'v₁.isLt) x₂ ≠ gateBlockVal (C.gates[v₅.val]'v₅.isLt) x₂)
    (h1_blk_6 : gateBlockOut (C.gates[v₁.val]'v₁.isLt) ≠ gateBlockVal (C.gates[v₆.val]'v₆.isLt) (C.varCount + v₁.val)) :
    IM02Step n f C := by
  classical
  have hwf := hmin.1.1; have hvc := hmin.1.2.1; have hu := hmin.1.2.2.1; have hred := lexMinSD_reduced hmin
  have h2d := isStronglyTwoDependent_twoDep (by omega) hstd
  have hv2_1 := (Finset.mem_filter.mp (show v₂ ∈ gateConsumers C x₁ by rw [hcov1]; simp)).2
  have hv3_1 := (Finset.mem_filter.mp (show v₃ ∈ gateConsumers C x₁ by rw [hcov1]; simp)).2
  have hv4_2 := (Finset.mem_filter.mp (show v₄ ∈ gateConsumers C x₂ by rw [hcov2]; simp)).2
  have hv5_2 := (Finset.mem_filter.mp (show v₅ ∈ gateConsumers C x₂ by rw [hcov2]; simp)).2
  let x1F : Fin C.varCount := ⟨x₁, hvc ▸ hx1_lt⟩; let x2F : Fin C.varCount := ⟨x₂, hvc ▸ hx2_lt⟩
  have h12F : x1F ≠ x2F := fun e => hne (congrArg Fin.val e); let b₁ := gateBlockVal (C.gates[v₂.val]'v₂.isLt) x₁
  let b₂ := gateBlockVal (C.gates[v₅.val]'v₅.isLt) x₂; let θ := ((PartialAssign.empty C.varCount).set x1F b₁).set x2F b₂
  have hpx1 : propWire C θ x₁ = some b₁ := by
    change propWire C θ x1F.val = some b₁; unfold propWire; simp [x1F.isLt, θ, PartialAssign.set, h12F]
  have hpx2 : propWire C θ x₂ = some b₂ := by
    change propWire C θ x2F.val = some b₂; unfold propWire; simp [x2F.isLt, θ, PartialAssign.set]
  have hpv2 := propWire_eq_gateBlockOut_of_blockVal hwf hred hu θ v₂.isLt hv2_1 hpx1
  have hpv5 := propWire_eq_gateBlockOut_of_blockVal hwf hred hu θ v₅.isLt hv5_2 hpx2
  have hpv1 := propWire_eq_not_gateBlockOut_of_nonblock_both hwf hred hu θ v₁.isLt hne hr1_1 hr1_2
    (by rw [hpx1]; exact congrArg some (neg_eq_of_ne_bool hblk_12).symm)
    (by rw [hpx2]; exact congrArg some (neg_eq_of_ne_bool hblk_15).symm)
  have hpv6 := propWire_eq_gateBlockOut_of_blockVal hwf hred hu θ v₆.isLt hr6_1
    (by rw [hpv1, neg_eq_of_ne_bool h1_blk_6])
  have hfinish9 : ∀ (R9 : Finset (Fin C.gates.length)),
      R9.card = 9 → v₆ ∈ R9 →
      (∀ j ∈ R9, (propWire C θ (C.varCount + j.val)).isSome = true ∨
        (propWire C θ (C.gates[j.val]'j.isLt).lhs).isSome = true ∨
        (propWire C θ (C.gates[j.val]'j.isLt).rhs).isSome = true) →
      (∀ j ∈ R9, IsNDGate C j.val j.isLt) →
      (∀ v₇ : Fin C.gates.length,
        (C.gates[v₇.val]'v₇.isLt).lhs < C.varCount ∧ (C.gates[v₇.val]'v₇.isLt).rhs < C.varCount →
        v₇ ∉ ({v₁, v₂, v₃, v₄, v₅, v₆} : Finset _) → v₇ ∉ R9) →
      (∀ x₅ : Nat, x₅ < C.varCount → w = x₅ → gateRefCount C x₅ = 2 →
        ∀ v₇ : Fin C.gates.length, gateConsumers C x₅ = {v₆, v₇} →
        v₇ ∉ ({v₁, v₂, v₃, v₄, v₅, v₆} : Finset _) → v₇ ∉ R9) →
      IM02Step n f C := by
    intro R9 hR9c hv6_R9 hact9 hnd9 hdisj_g hdisj_v
    cases hother with
    | gate v₇ _ hl7 hr7 hv7_cov hv7_disj =>
        have hv7_nR9 := hdisj_g v₇ ⟨hl7, hr7⟩ hv7_disj
        have hp7 := inputGate_props hk2 (by omega) hstd hmin v₇.isLt hl7 hr7
        have hv7_nd := gate_reading_deg_ge_two_var_is_ND hk2 (by omega) hstd hmin hl7 hp7.1.1 v₇.isLt (Or.inl rfl)
        refine elim_two_vars_sym (by omega) hmin hx1_lt hx2_lt hne b₁ b₂ (insert v₇ R9) ∅ ?_ ?_
          (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
          (by omega) (by omega) (by rw [Finset.card_insert_of_notMem hv7_nR9, hR9c]; simp)
        · intro j hjR hpj hpl hpr
          rcases Finset.mem_insert.mp hjR with rfl | hj9
          · refine ⟨hp7.2.1, fun u hru => ?_⟩
            have hu6 : u = v₆ := Finset.mem_singleton.mp
              (hv7_cov ▸ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hru⟩ : u ∈ gateConsumers C _))
            subst hu6; exact ⟨Finset.mem_insert_of_mem hv6_R9, by rw [hpv6]; rfl⟩
          · exact (false_of_active_none (hact9 j hj9) hpj hpl hpr).elim
        · intro j hjR; rcases Finset.mem_insert.mp hjR with rfl | hj9; exact hv7_nd; exact hnd9 j hj9
    | var x₅ hx5 hw hdeg5 v₇ hcov5 hv7_disj =>
        have hv7_nR9 := hdisj_v x₅ hx5 hw hdeg5 v₇ hcov5 hv7_disj
        have hx5_ne1 : x₅ ≠ x₁ := fun h => hv6_nx1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h ▸ hw ▸ hr6_w⟩)
        have hx5_ne2 : x₅ ≠ x₂ := fun h => hv6_nx2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h ▸ hw ▸ hr6_w⟩)
        let x5F : Fin C.varCount := ⟨x₅, hx5⟩
        refine elim_two_vars_sym (by omega) hmin hx1_lt hx2_lt hne b₁ b₂ R9 {x5F}
          (fun j hj9 hpj hpl hpr => (false_of_active_none (hact9 j hj9) hpj hpl hpr).elim) hnd9
          (fun v hv => by
            simp only [Finset.mem_singleton] at hv; subst hv
            exact ⟨hx5_ne1, hx5_ne2, by dsimp [x5F]; omega⟩)
          (fun v hv j hjR hrj => by
            simp only [Finset.mem_singleton] at hv; subst hv
            have hm5 : j ∈ gateConsumers C x₅ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrj⟩
            rw [hcov5] at hm5; simp only [Finset.mem_insert, Finset.mem_singleton] at hm5
            rcases hm5 with rfl | rfl; exact Or.inl (by rw [hpv6]; rfl); exact absurd hjR hv7_nR9)
          (fun v hv => by simp only [Finset.mem_singleton] at hv; subst hv; exact bonus_deg2_drop hcov5 hv6_R9)
          (by omega) (by omega) (by rw [hR9c, Finset.card_singleton])
  have hvar_v7_ne : ∀ (x₅ : Nat) (hx5 : x₅ < C.varCount), w = x₅ → gateRefCount C x₅ = 2 →
      ∀ v₇ : Fin C.gates.length, gateConsumers C x₅ = {v₆, v₇} →
      v₇ ≠ v₈ ∧ v₇ ≠ v₉ ∧ v₇ ≠ v₁₀ := by
    intro x₅ hx5 hw hdeg5 v₇ hcov5
    have hx5_ne1 : x₅ ≠ x₁ := fun h => hv6_nx1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h ▸ hw ▸ hr6_w⟩)
    have hx5_ne2 : x₅ ≠ x₂ := fun h => hv6_nx2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h ▸ hw ▸ hr6_w⟩)
    have hv7_r5 := (Finset.mem_filter.mp (show v₇ ∈ gateConsumers C x₅ by rw [hcov5]; simp)).2
    have h7_10 : v₇ ≠ v₁₀ := fun h =>
      lexMinSD_no_triangle (by omega) h2d hmin (by omega) v₆.isLt v₁₀.isLt (hw ▸ hr6_w)
        ⟨h ▸ hv7_r5, hvc ▸ (Finset.mem_filter.mp hv10_in).2⟩
    have h7_side : ∀ (xf xother : Fin C.varCount),
        (xf = x1F ∧ xother = x2F) ∨ (xf = x2F ∧ xother = x1F) →
        ∀ (g1 g2 gtgt : Fin C.gates.length),
        gateConsumers C xf.val = {v₁, g1, g2} →
        ndConsumers C (C.varCount + g1.val) ∪ ndConsumers C (C.varCount + g2.val) = {gtgt} →
        v₇ ≠ gtgt := by
      intro xf xother hor g1 g2 gtgt hcovf hnd_eq heq; subst heq
      have hro : gateReads (C.gates[v₁.val]'v₁.isLt) xother.val := by
        rcases hor with ⟨_, rfl⟩ | ⟨_, rfl⟩; exact hr1_2; exact hr1_1
      have hxf_deg : 2 ≤ gateRefCount C xf.val := by
        rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> dsimp [x1F, x2F] <;> omega
      have hxo_deg : 2 ≤ gateRefCount C xother.val := by
        rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> dsimp [x1F, x2F] <;> omega
      let x5F : Fin C.varCount := ⟨x₅, hx5⟩
      let θb := ((PartialAssign.empty C.varCount).set xother
        (gateBlockVal (C.gates[v₁.val]'v₁.isLt) xother.val)).set x5F (gateBlockVal (C.gates[v₇.val]'v₇.isLt) x₅)
      have hxf_free : θb xf = none := by
        rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp [θb, x5F, PartialAssign.set, PartialAssign.empty, h12F,
            show x1F ≠ x5F from fun e => hx5_ne1 (congrArg Fin.val e).symm]
        · simp [θb, x5F, PartialAssign.set, PartialAssign.empty, h12F.symm,
            show x2F ≠ x5F from fun e => hx5_ne2 (congrArg Fin.val e).symm]
      have hpo : propWire C θb xother.val = some (gateBlockVal (C.gates[v₁.val]'v₁.isLt) xother.val) := by
        unfold propWire; simp only [xother.isLt, ↓reduceDIte]
        rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp [θb, x5F, PartialAssign.set, show x2F ≠ x5F from fun e => hx5_ne2 (congrArg Fin.val e).symm]
        · simp [θb, x5F, PartialAssign.set, show x1F ≠ x5F from fun e => hx5_ne1 (congrArg Fin.val e).symm]
      have hp5 : propWire C θb x₅ = some (gateBlockVal (C.gates[v₇.val]'v₇.isLt) x₅) := by
        unfold propWire; simp [hx5, θb, x5F, PartialAssign.set]
      have hpv1_b := propWire_eq_gateBlockOut_of_blockVal hwf hred hu θb v₁.isLt hro hpo
      have hpv7_b := propWire_eq_gateBlockOut_of_blockVal hwf hred hu θb v₇.isLt hv7_r5 hp5
      obtain ⟨u, _, hu_nd, hu_unb, j, hjS, hru⟩ := exists_nd_consumer_of_closed_set hk2 (by omega) hstd hmin
        θb (by
          have := fixedCount_set_set_empty xother x5F
            (gateBlockVal (C.gates[v₁.val]'v₁.isLt) xother.val) (gateBlockVal (C.gates[v₇.val]'v₇.isLt) x₅)
          dsimp only [θb]; omega)
        (set2_deg_none hred hxo_deg (by dsimp [x5F]; omega) _ _) hxf_free hxf_deg ({g1, g2} : Finset _)
        (fun j hj => not_out_of_reads_var hk2 (by omega) hstd hmin (x := xf.val) (hvc ▸ xf.isLt)
          (Finset.mem_filter.mp (show j ∈ gateConsumers C xf.val by
            rw [hcovf]; simp only [Finset.mem_insert, Finset.mem_singleton] at hj ⊢; tauto)).2)
        (fun m hrm hm_n => by
          have hm : m ∈ gateConsumers C xf.val := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrm⟩
          rw [hcovf] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with hm | hm | hm
          · rw [hm]; exact Or.inl (by rw [hpv1_b]; rfl)
          · rw [hm] at hm_n; exact absurd (by simp) hm_n
          · rw [hm] at hm_n; exact absurd (by simp) hm_n)
      have hu7 : u = v₇ := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hjS
        have hm : u ∈ ndConsumers C (C.varCount + g1.val) ∪ ndConsumers C (C.varCount + g2.val) := by
          rcases hjS with hj | hj
          · rw [hj] at hru
            exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hru⟩,
              hu_nd⟩)
          · rw [hj] at hru
            exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hru⟩,
              hu_nd⟩)
        rw [hnd_eq] at hm; exact Finset.mem_singleton.mp hm
      rw [hu7, hpv7_b] at hu_unb; cases hu_unb
    exact ⟨h7_side x1F x2F (Or.inl ⟨rfl, rfl⟩) v₂ v₃ v₈ hcov1 h8eq,
      h7_side x2F x1F (Or.inr ⟨rfl, rfl⟩) v₄ v₅ v₉ hcov2 h9eq, h7_10⟩
  by_cases h89 : v₈ ≠ v₉
  · -- **Case 2.3.3.3.3**: All 9 gates `{v₁, v₂, v₃, v₄, v₅, v₆, v₈, v₉, v₁₀}` pairwise distinct!
    let R9 : Finset (Fin C.gates.length) := {v₁, v₂, v₃, v₄, v₅, v₆, v₈, v₉, v₁₀}
    have hR9c : R9.card = 9 := card_finset9 ⟨h12, h13, h14, h15, h61.symm, h81.symm, h91.symm, h10_1.symm⟩
      ⟨h23, h24, h25, h62.symm, h82.symm, h92.symm, h10_2.symm⟩ ⟨h34, h35, h63.symm, h83.symm, h93.symm, h10_3.symm⟩
      ⟨h45, h64.symm, h84.symm, h94.symm, h10_4.symm⟩ ⟨h65.symm, h85.symm, h95.symm, h10_5.symm⟩
      ⟨h86.symm, h96.symm, h10_6.symm⟩ ⟨h89, h10_8.symm⟩ h10_9.symm
    refine hfinish9 R9 hR9c (by simp [R9]) ?_ ?_ ?_ ?_
    · intro j hj; simp only [R9, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with hj | hj | hj | hj | hj | hj | hj | hj | hj <;> rw [hj]
      · exact Or.inl (by rw [hpv1]; rfl)
      · exact Or.inl (by rw [hpv2]; rfl)
      · exact Or.inr (propWire_input_isSome_of_reads θ hv3_1 (by rw [hpx1]; rfl))
      · exact Or.inr (propWire_input_isSome_of_reads θ hv4_2 (by rw [hpx2]; rfl))
      · exact Or.inl (by rw [hpv5]; rfl)
      · exact Or.inl (by rw [hpv6]; rfl)
      · exact Or.inr (propWire_input_isSome_of_reads θ hr8_2 (by rw [hpv2]; rfl))
      · exact Or.inr (propWire_input_isSome_of_reads θ hr9_5 (by rw [hpv5]; rfl))
      · exact Or.inr (propWire_input_isSome_of_reads θ (Finset.mem_filter.mp hv10_in).2 (by rw [hpv6]; rfl))
    · intro j hj; simp only [R9, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    · exact fun v₇ h7in h7disj => not_mem_of_not_mem6 h7disj
        (fun h => gate_not_reads_of_input_only h7in.1 h7in.2 v₂.val (h ▸ hr8_2))
        (fun h => gate_not_reads_of_input_only h7in.1 h7in.2 v₅.val (h ▸ hr9_5))
        (fun h => gate_not_reads_of_input_only h7in.1 h7in.2 v₆.val (h ▸ (Finset.mem_filter.mp hv10_in).2))
    · intro x₅ hx5 hw hd5 v₇ hcov5 h7disj
      have ⟨h78, h79, h710⟩ := hvar_v7_ne x₅ hx5 hw hd5 v₇ hcov5; exact not_mem_of_not_mem6 h7disj h78 h79 h710
  · -- **Case 2.3.3.3.4**: `v₈ = v₉`! Both killed `v₂, v₅` feed `v₈`, so `v₈` is KILLED!
    push Not at h89; subst h89
    have hpv8 : (propWire C θ (C.varCount + v₈.val)).isSome = true := by
      rw [propWire_gate hwf θ v₈.isLt]
      have hne25 : C.varCount + v₂.val ≠ C.varCount + v₅.val := fun e => h25 (Fin.ext (by omega))
      rcases hr8_2 with h2l | h2r <;> rcases hr9_5 with h5l | h5r
      · exact absurd (h2l.symm.trans h5l) hne25
      · rw [h2l, h5r, hpv2, hpv5]; rfl
      · rw [h5l, h2r, hpv5, hpv2]; rfl
      · exact absurd (h2r.symm.trans h5r) hne25
    have hex_θb : ∃ θ_blk : PartialAssign C.varCount,
        θ_blk.fixedCount + 2 * k ≤ n ∧ (∀ y ∈ degVarFinset C, θ_blk y = none) ∧
        θ_blk x1F = none ∧ (propWire C θ_blk (C.varCount + v₁.val)).isSome = true ∧
        (∀ x₅ : Nat, x₅ < C.varCount → w = x₅ → gateRefCount C x₅ = 2 →
          ∀ v₇ : Fin C.gates.length, gateConsumers C x₅ = {v₆, v₇} →
          (propWire C θ_blk (C.varCount + v₇.val)).isSome = true) := by
      cases hother with
      | gate v₇ hw _ _ _ _ =>
          let θ_blk := (PartialAssign.empty C.varCount).set x2F (gateBlockVal (C.gates[v₁.val]'v₁.isLt) x₂)
          refine ⟨θ_blk, by rw [fixedCount_set_empty]; omega, set1_deg_none hred (by dsimp [x2F]; omega) _,
            by simp [θ_blk, PartialAssign.set, PartialAssign.empty, h12F],
            by rw [propWire_eq_gateBlockOut_of_blockVal hwf hred hu θ_blk v₁.isLt hr1_2
              (propWire_set_self C (hvc ▸ hx2_lt) _)]; rfl, fun _ hx5' hw' _ _ _ => by omega⟩
      | var x₅ hx5 hw hd5 v₇ hcov5 _ =>
          have hx5_ne1 : x₅ ≠ x₁ := fun h => hv6_nx1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h ▸ hw ▸ hr6_w⟩)
          have hx5_ne2 : x₅ ≠ x₂ := fun h => hv6_nx2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h ▸ hw ▸ hr6_w⟩)
          have hv7_r5 := (Finset.mem_filter.mp (show v₇ ∈ gateConsumers C x₅ by rw [hcov5]; simp)).2
          let x5F : Fin C.varCount := ⟨x₅, hx5⟩
          let θ_blk := ((PartialAssign.empty C.varCount).set x2F
            (gateBlockVal (C.gates[v₁.val]'v₁.isLt) x₂)).set x5F (gateBlockVal (C.gates[v₇.val]'v₇.isLt) x₅)
          refine ⟨θ_blk, by
            have := fixedCount_set_set_empty x2F x5F
              (gateBlockVal (C.gates[v₁.val]'v₁.isLt) x₂) (gateBlockVal (C.gates[v₇.val]'v₇.isLt) x₅)
            dsimp only [θ_blk]; omega,
            set2_deg_none hred (by dsimp [x2F]; omega) (by dsimp [x5F]; omega) _ _,
            by simp [θ_blk, x5F, PartialAssign.set, PartialAssign.empty, h12F,
              show x1F ≠ x5F from fun e => hx5_ne1 (congrArg Fin.val e).symm], ?_, ?_⟩
          · have hp2 : propWire C θ_blk x₂ = some (gateBlockVal (C.gates[v₁.val]'v₁.isLt) x₂) := by
              change propWire C θ_blk x2F.val = _; unfold propWire
              simp [x2F.isLt, θ_blk, PartialAssign.set, show x2F ≠ x5F from fun e => hx5_ne2 (congrArg Fin.val e).symm]
            rw [propWire_eq_gateBlockOut_of_blockVal hwf hred hu θ_blk v₁.isLt hr1_2 hp2]; rfl
          · intro x₅' hx5' hw' _ v₇' hcov5'
            have hx5eq : x₅' = x₅ := (by omega); rw [hx5eq] at hcov5'
            have hv7eq : v₇' = v₇ := by
              have hm : v₇' ∈ ({v₆, v₇} : Finset _) := by rw [← hcov5, hcov5']; simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with hm | hm
              · exfalso; rw [hm] at hcov5'
                have h2 : (gateConsumers C x₅).card = 2 := by rw [card_gateConsumers_eq_gateRefCount]; exact hd5
                rw [hcov5'] at h2; simp at h2
              · exact hm
            rw [hv7eq]
            have hp5 : propWire C θ_blk x₅ = some (gateBlockVal (C.gates[v₇.val]'v₇.isLt) x₅) := by
              unfold propWire; simp [hx5, θ_blk, x5F, PartialAssign.set]
            rw [propWire_eq_gateBlockOut_of_blockVal hwf hred hu θ_blk v₇.isLt hv7_r5 hp5]; rfl
    obtain ⟨θ_blk, hcnt_b, hθb_nd, hx1_free, hpv1_b, hpv7_b⟩ := hex_θb
    let S : Finset (Fin C.gates.length) :=
      ({v₂, v₃, v₄, v₅, v₈, v₁₀} : Finset _).filter fun j => j = v₃ ∨ (propWire C θ (C.varCount + j.val)).isSome = true
    have hcnt_θ : θ.fixedCount + k ≤ n := by have := fixedCount_set_set_empty x1F x2F b₁ b₂; dsimp only [θ]; omega
    obtain ⟨u, hu_nS, hu_nd, hu_unb, j, hjS, hru⟩ := exists_nd_consumer_of_closed_set hk2 (by omega) hstd hmin
      θ_blk hcnt_b hθb_nd hx1_free (by dsimp [x1F]; omega) S
      (fun j hj => by
        rcases (Finset.mem_filter.mp hj).2 with hj3 | hkill
        · rw [hj3]; exact not_out_of_reads_var hk2 (by omega) hstd hmin hx1_lt hv3_1
        · obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hkill
          exact (not_out_of_prop_const hk2 (by omega) hstd hmin θ hcnt_θ j.isLt hc).1)
      (fun m hrm hm_nS => by
        have hm : m ∈ gateConsumers C x₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrm⟩
        rw [hcov1] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with hm | hm | hm
        · rw [hm]; exact Or.inl hpv1_b
        · rw [hm] at hm_nS
          exact absurd (show v₂ ∈ S from Finset.mem_filter.mpr ⟨by simp, Or.inr (by rw [hpv2]; rfl)⟩) hm_nS
        · rw [hm] at hm_nS
          exact absurd (show v₃ ∈ S from Finset.mem_filter.mpr ⟨by simp, Or.inl rfl⟩) hm_nS)
    have hj_kill : (propWire C θ (C.varCount + j.val)).isSome = true := by
      rcases (Finset.mem_filter.mp hjS).2 with hj3 | hkill
      · exfalso; rw [hj3] at hru
        have hm : u ∈ ndConsumers C (C.varCount + v₂.val) ∪ ndConsumers C (C.varCount + v₃.val) :=
          Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hru⟩, hu_nd⟩)
        rw [h8eq] at hm; rw [Finset.mem_singleton.mp hm] at hu_nS
        exact hu_nS (Finset.mem_filter.mpr ⟨by simp, Or.inr hpv8⟩)
      · exact hkill
    have hu_ne1 : u ≠ v₁ := fun h => by rw [h] at hu_unb; rw [hu_unb] at hpv1_b; cases hpv1_b
    have hu_ne2 : u ≠ v₂ := fun h => hu_nS (h ▸ Finset.mem_filter.mpr ⟨by simp, Or.inr (by rw [hpv2]; rfl)⟩)
    have hu_ne3 : u ≠ v₃ := fun h => hu_nS (h ▸ Finset.mem_filter.mpr ⟨by simp, Or.inl rfl⟩)
    have hu_ne5 : u ≠ v₅ := fun h => hu_nS (h ▸ Finset.mem_filter.mpr ⟨by simp, Or.inr (by rw [hpv5]; rfl)⟩)
    have hu_ne8 : u ≠ v₈ := fun h => hu_nS (h ▸ Finset.mem_filter.mpr ⟨by simp, Or.inr hpv8⟩)
    have hu_ne6 : u ≠ v₆ := fun h => by
      have hj_pool := (Finset.mem_filter.mp hjS).1
      rcases gateReads_eq_or_eq hw_ne.symm hr6_1 hr6_w (h ▸ hru) with e1 | ew
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hj_pool
        rcases hj_pool with rfl | rfl | rfl | rfl | rfl | rfl
        · exact h12 (Fin.ext (by omega)).symm
        · exact h13 (Fin.ext (by omega)).symm
        · exact h14 (Fin.ext (by omega)).symm
        · exact h15 (Fin.ext (by omega)).symm
        · exact h81 (Fin.ext (by omega))
        · exact h10_1 (Fin.ext (by omega))
      · cases hother with
        | gate v₇ hw hl7 hr7 _ h7disj =>
            have h7j : v₇ = j := Fin.ext (by omega); rw [h7j] at h7disj hl7 hr7
            simp only [Finset.mem_insert, Finset.mem_singleton] at hj_pool
            rcases hj_pool with rfl | rfl | rfl | rfl | rfl | rfl
            · exact h7disj (by simp)
            · exact h7disj (by simp)
            · exact h7disj (by simp)
            · exact h7disj (by simp)
            · exact gate_not_reads_of_input_only hl7 hr7 v₂.val hr8_2
            · exact gate_not_reads_of_input_only hl7 hr7 v₆.val (Finset.mem_filter.mp hv10_in).2
        | var x₅ hx5 hw _ _ _ _ => omega
    have hu_ne4 : u ≠ v₄ := fun h => by
      rw [h] at hu_nS hru; apply hu_nS; refine Finset.mem_filter.mpr ⟨by simp, Or.inr ?_⟩
      obtain ⟨cj, hcj⟩ := Option.isSome_iff_exists.mp hj_kill; rw [propWire_gate hwf θ v₄.isLt]
      rcases hv4_2 with h2l | h2r <;> rcases hru with hjl | hjr
      · omega
      · rw [h2l, hjr, hpx2, hcj]; rfl
      · rw [hjl, h2r, hcj, hpx2]; rfl
      · omega
    have hu_ne10 : u ≠ v₁₀ := fun h => by
      rw [h] at hu_nS hru; apply hu_nS; refine Finset.mem_filter.mpr ⟨by simp, Or.inr ?_⟩
      obtain ⟨cj, hcj⟩ := Option.isSome_iff_exists.mp hj_kill
      have hj_ne6 : j ≠ v₆ := by
        have hj_pool := (Finset.mem_filter.mp hjS).1; simp only [Finset.mem_insert, Finset.mem_singleton] at hj_pool
        rcases hj_pool with rfl | rfl | rfl | rfl | rfl | rfl
        · exact h62.symm
        · exact h63.symm
        · exact h64.symm
        · exact h65.symm
        · exact h86
        · exact h10_6
      rw [propWire_gate hwf θ v₁₀.isLt]
      rcases (Finset.mem_filter.mp hv10_in).2 with h6l | h6r <;> rcases hru with hjl | hjr
      · exact (hj_ne6 (Fin.ext (by omega))).elim
      · rw [h6l, hjr, hpv6, hcj]; rfl
      · rw [hjl, h6r, hcj, hpv6]; rfl
      · exact (hj_ne6 (Fin.ext (by omega))).elim
    let R9 : Finset (Fin C.gates.length) := {v₁, v₂, v₃, v₄, v₅, v₆, v₈, v₁₀, u}
    have hR9c : R9.card = 9 := card_finset9 ⟨h12, h13, h14, h15, h61.symm, h81.symm, h10_1.symm, hu_ne1.symm⟩
      ⟨h23, h24, h25, h62.symm, h82.symm, h10_2.symm, hu_ne2.symm⟩
      ⟨h34, h35, h63.symm, h83.symm, h10_3.symm, hu_ne3.symm⟩
      ⟨h45, h64.symm, h84.symm, h10_4.symm, hu_ne4.symm⟩ ⟨h65.symm, h85.symm, h10_5.symm, hu_ne5.symm⟩
      ⟨h86.symm, h10_6.symm, hu_ne6.symm⟩ ⟨h10_8.symm, hu_ne8.symm⟩ hu_ne10.symm
    refine hfinish9 R9 hR9c (by simp [R9]) ?_ ?_ ?_ ?_
    · intro m hm; simp only [R9, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with hm | hm | hm | hm | hm | hm | hm | hm | hm <;> rw [hm]
      · exact Or.inl (by rw [hpv1]; rfl)
      · exact Or.inl (by rw [hpv2]; rfl)
      · exact Or.inr (propWire_input_isSome_of_reads θ hv3_1 (by rw [hpx1]; rfl))
      · exact Or.inr (propWire_input_isSome_of_reads θ hv4_2 (by rw [hpx2]; rfl))
      · exact Or.inl (by rw [hpv5]; rfl)
      · exact Or.inl (by rw [hpv6]; rfl)
      · exact Or.inl hpv8
      · exact Or.inr (propWire_input_isSome_of_reads θ (Finset.mem_filter.mp hv10_in).2 (by rw [hpv6]; rfl))
      · exact Or.inr (propWire_input_isSome_of_reads θ hru hj_kill)
    · intro m hm; simp only [R9, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    · exact fun v₇ h7in h7disj => not_mem_of_not_mem6 h7disj
        (fun h => gate_not_reads_of_input_only h7in.1 h7in.2 v₂.val (h ▸ hr8_2))
        (fun h => gate_not_reads_of_input_only h7in.1 h7in.2 v₆.val (h ▸ (Finset.mem_filter.mp hv10_in).2))
        (fun h => gate_not_reads_of_input_only h7in.1 h7in.2 j.val (h ▸ hru))
    · intro x₅ hx5 hw hd5 v₇ hcov5 h7disj
      have ⟨h78, _, h710⟩ := hvar_v7_ne x₅ hx5 hw hd5 v₇ hcov5
      exact not_mem_of_not_mem6 h7disj h78 h710 (fun h => by
        have hp := hpv7_b x₅ hx5 hw hd5 v₇ hcov5; rw [h, hu_unb] at hp; cases hp)

/-- **Case `2.3.3.3.2` Table 1 `v₁₀` Separation & Dispatch (`im02_case_2_3_table1_v10`):**
Separates `v₁₀` from `{v₈, v₉, v₂, v₃, v₄, v₅}` (dispatching into `im02_case_2_3_both_into_v8` if
`v₁₀ ∈ {v₂, v₃, v₄, v₅}`) and finishes Cases `2.3.3.3.3` and `2.3.3.3.4`. -/
theorem im02_case_2_3_table1_v10 {n k : Nat} {f : Word → Bool}
    (hk2 : 2 ≤ k) (hn : 2 * k + 5 ≤ n) (hstd : IsStronglyTwoDependent n k f) {C : B2Circuit} (hmin : LexMinSD n f C)
    {v₁ v₂ v₃ v₄ v₅ v₆ v₈ v₉ v₁₀ : Fin C.gates.length}
    (hl1 : (C.gates[v₁.val]'v₁.isLt).lhs < C.varCount) (hr1 : (C.gates[v₁.val]'v₁.isLt).rhs < C.varCount)
    {x₁ x₂ : Nat} (hx1_lt : x₁ < n) (hx2_lt : x₂ < n) (hne : x₁ ≠ x₂)
    (hr1_1 : gateReads (C.gates[v₁.val]'v₁.isLt) x₁) (hr1_2 : gateReads (C.gates[v₁.val]'v₁.isLt) x₂)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃) (h14 : v₁ ≠ v₄) (h15 : v₁ ≠ v₅) (h45 : v₄ ≠ v₅)
    (hcov1 : gateConsumers C x₁ = {v₁, v₂, v₃}) (hcov2 : gateConsumers C x₂ = {v₁, v₄, v₅})
    (h24 : v₂ ≠ v₄) (h25 : v₂ ≠ v₅) (h34 : v₃ ≠ v₄) (h35 : v₃ ≠ v₅)
    (h61 : v₆ ≠ v₁) (h62 : v₆ ≠ v₂) (h63 : v₆ ≠ v₃) (h64 : v₆ ≠ v₄) (h65 : v₆ ≠ v₅)
    (h81 : v₈ ≠ v₁) (h82 : v₈ ≠ v₂) (h83 : v₈ ≠ v₃) (h84 : v₈ ≠ v₄) (h85 : v₈ ≠ v₅) (h86 : v₈ ≠ v₆)
    (h91 : v₉ ≠ v₁) (h92 : v₉ ≠ v₂) (h93 : v₉ ≠ v₃) (h94 : v₉ ≠ v₄) (h95 : v₉ ≠ v₅) (h96 : v₉ ≠ v₆)
    (h10_1 : v₁₀ ≠ v₁) (h10_6 : v₁₀ ≠ v₆) (hdeg1 : gateRefCount C x₁ = 3) (hdeg2 : gateRefCount C x₂ = 3)
    (hnd1 : IsNDGate C v₁.val v₁.isLt) (hnd2 : IsNDGate C v₂.val v₂.isLt) (hnd3 : IsNDGate C v₃.val v₃.isLt)
    (hnd4 : IsNDGate C v₄.val v₄.isLt) (hnd5 : IsNDGate C v₅.val v₅.isLt) (hv6_nd : IsNDGate C v₆.val v₆.isLt)
    (hv8_nd : IsNDGate C v₈.val v₈.isLt) (hv9_nd : IsNDGate C v₉.val v₉.isLt) (hv10_nd : IsNDGate C v₁₀.val v₁₀.isLt)
    (hv6_in : v₆ ∈ gateConsumers C (C.varCount + v₁.val))
    (hv6_nx1 : v₆ ∉ gateConsumers C x₁) (hv6_nx2 : v₆ ∉ gateConsumers C x₂)
    (hfv6 : (faninVars C (C.varCount + v₆.val)).card ≤ 4)
    {w : Nat} (hw_ne : w ≠ C.varCount + v₁.val) (hr6_w : gateReads (C.gates[v₆.val]'v₆.isLt) w)
    (hother : Case23Other C v₁ v₂ v₃ v₄ v₅ v₆ w) (hv10_in : v₁₀ ∈ gateConsumers C (C.varCount + v₆.val))
    (h8eq : ndConsumers C (C.varCount + v₂.val) ∪ ndConsumers C (C.varCount + v₃.val) = {v₈})
    (h9eq : ndConsumers C (C.varCount + v₄.val) ∪ ndConsumers C (C.varCount + v₅.val) = {v₉})
    (hv8_2 : v₈ ∈ ndConsumers C (C.varCount + v₂.val)) (hv9_5 : v₉ ∈ ndConsumers C (C.varCount + v₅.val))
    (hblk_12 : gateBlockVal (C.gates[v₁.val]'v₁.isLt) x₁ ≠ gateBlockVal (C.gates[v₂.val]'v₂.isLt) x₁)
    (hblk_15 : gateBlockVal (C.gates[v₁.val]'v₁.isLt) x₂ ≠ gateBlockVal (C.gates[v₅.val]'v₅.isLt) x₂)
    (h1_blk_6 : gateBlockOut (C.gates[v₁.val]'v₁.isLt) ≠ gateBlockVal (C.gates[v₆.val]'v₆.isLt) (C.varCount + v₁.val)) :
    IM02Step n f C := by
  classical
  have hwf := hmin.1.1; have hvc := hmin.1.2.1; have hu := hmin.1.2.2.1; have hred := lexMinSD_reduced hmin
  have hr6_1 := (Finset.mem_filter.mp hv6_in).2; have hr8_2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hv8_2).1).2
  have hr9_5 := (Finset.mem_filter.mp (Finset.mem_filter.mp hv9_5).1).2; let x1F : Fin C.varCount := ⟨x₁, hvc ▸ hx1_lt⟩
  let x2F : Fin C.varCount := ⟨x₂, hvc ▸ hx2_lt⟩; have h12F : x1F ≠ x2F := fun e => hne (congrArg Fin.val e)
  have hforce_block_v10 : ∀ (xother : Fin C.varCount), xother = x1F ∨ xother = x2F →
      ∃ θ : PartialAssign C.varCount,
        θ x1F = (if xother = x1F then some (gateBlockVal (C.gates[v₁.val]'v₁.isLt) xother.val) else none) ∧
        θ x2F = (if xother = x2F then some (gateBlockVal (C.gates[v₁.val]'v₁.isLt) xother.val) else none) ∧
        (∀ y ∈ degVarFinset C, θ y = none) ∧ θ.fixedCount ≤ 3 ∧
        (propWire C θ (C.varCount + v₁.val)).isSome = true ∧
        (propWire C θ (C.varCount + v₁₀.val)).isSome = true := by
    intro xother hxo; obtain ⟨t_w, ht_w⟩ := exists_pin_force_throughGate hwf hred hu hw_ne.symm hr6_1 hr6_w h1_blk_6
      (gateBlockVal (C.gates[v₁₀.val]'v₁₀.isLt) (C.varCount + v₆.val))
    obtain ⟨θ, hθ1, hθ2, hθ_nd, hθ_cnt, hpw⟩ :=
      im02_case_2_3_force_w hk2 hn hstd hmin hx1_lt hx2_lt hne hcov1 hcov2 (by omega) (by omega)
        hv6_nx1 hv6_nx2 hr6_w hother xother hxo (gateBlockVal (C.gates[v₁.val]'v₁.isLt) xother.val) t_w
    change θ x1F = (if xother = x1F then some _ else none) at hθ1
    change θ x2F = (if xother = x2F then some _ else none) at hθ2
    have hpo : propWire C θ xother.val = some (gateBlockVal (C.gates[v₁.val]'v₁.isLt) xother.val) := by
      unfold propWire; simp only [xother.isLt, ↓reduceDIte]
      rcases hxo with rfl | rfl
      · simp only [↓reduceIte] at hθ1; exact hθ1
      · simp only [↓reduceIte] at hθ2; exact hθ2
    have hro : gateReads (C.gates[v₁.val]'v₁.isLt) xother.val := by rcases hxo with rfl | rfl; exact hr1_1; exact hr1_2
    have hpv1 := propWire_eq_gateBlockOut_of_blockVal hwf hred hu θ v₁.isLt hro hpo
    have hpv10 := propWire_eq_gateBlockOut_of_blockVal hwf hred hu θ v₁₀.isLt
      (Finset.mem_filter.mp hv10_in).2 (ht_w θ hpv1 hpw)
    exact ⟨θ, hθ1, hθ2, hθ_nd, hθ_cnt, by rw [hpv1]; rfl, by rw [hpv10]; rfl⟩
  have h10_ne_target : ∀ (xf xother : Fin C.varCount),
      (xf = x1F ∧ xother = x2F) ∨ (xf = x2F ∧ xother = x1F) →
      ∀ (g1 g2 gtgt : Fin C.gates.length),
      gateConsumers C xf.val = {v₁, g1, g2} →
      ndConsumers C (C.varCount + g1.val) ∪ ndConsumers C (C.varCount + g2.val) = {gtgt} →
      v₁₀ ≠ gtgt := by
    intro xf xother hor g1 g2 gtgt hcovf hnd_eq heq; subst heq
    have hxo : xother = x1F ∨ xother = x2F := by rcases hor with ⟨_, rfl⟩ | ⟨_, rfl⟩; right; rfl; left; rfl
    obtain ⟨θ, hθ1, hθ2, hθ_nd, hθ_cnt, hp1_s, hp10_s⟩ := hforce_block_v10 xother hxo
    have hxf_free : θ xf = none := by
      rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [h12F.symm, ↓reduceIte] at hθ1; exact hθ1
      · simp only [h12F, ↓reduceIte] at hθ2; exact hθ2
    have hxf_deg : 2 ≤ gateRefCount C xf.val := by
      rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> dsimp [x1F, x2F] <;> omega
    obtain ⟨u, _, hu_nd, hu_unb, j, hjS, hru⟩ := exists_nd_consumer_of_closed_set hk2 (by omega) hstd hmin
      θ (by omega) hθ_nd hxf_free hxf_deg ({g1, g2} : Finset _)
      (fun j hj => not_out_of_reads_var hk2 (by omega) hstd hmin (x := xf.val) (hvc ▸ xf.isLt)
        (Finset.mem_filter.mp (show j ∈ gateConsumers C xf.val by
          rw [hcovf]; simp only [Finset.mem_insert, Finset.mem_singleton] at hj ⊢; tauto)).2)
      (fun m hrm hm_n => by
        have hm : m ∈ gateConsumers C xf.val := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrm⟩
        rw [hcovf] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with hm | hm | hm
        · rw [hm]; exact Or.inl hp1_s
        · rw [hm] at hm_n; exact absurd (by simp) hm_n
        · rw [hm] at hm_n; exact absurd (by simp) hm_n)
    have hu10 : u = v₁₀ := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hjS
      have hm : u ∈ ndConsumers C (C.varCount + g1.val) ∪ ndConsumers C (C.varCount + g2.val) := by
        rcases hjS with hj | hj
        · rw [hj] at hru
          exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hru⟩, hu_nd⟩)
        · rw [hj] at hru
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hru⟩, hu_nd⟩)
      rw [hnd_eq] at hm; exact Finset.mem_singleton.mp hm
    rw [hu10] at hu_unb; rw [hu_unb] at hp10_s; cases hp10_s
  have h10_8 := h10_ne_target x1F x2F (Or.inl ⟨rfl, rfl⟩) v₂ v₃ v₈ hcov1 h8eq
  have h10_9 := h10_ne_target x2F x1F (Or.inr ⟨rfl, rfl⟩) v₄ v₅ v₉ hcov2 h9eq
  have h10_in_side : ∀ (xf xother : Fin C.varCount),
      (xf = x1F ∧ xother = x2F) ∨ (xf = x2F ∧ xother = x1F) →
      ∀ (va vb vg : Fin C.gates.length),
      v₁ ≠ va → v₁ ≠ vb → va ≠ vb →
      gateConsumers C xf.val = {v₁, va, vb} →
      ndConsumers C (C.varCount + va.val) ∪ ndConsumers C (C.varCount + vb.val) = {vg} →
      vg ∈ ndConsumers C (C.varCount + va.val) → vg ≠ v₆ →
      gateBlockVal (C.gates[v₁.val]'v₁.isLt) xf.val ≠ gateBlockVal (C.gates[va.val]'va.isLt) xf.val →
      (v₁₀ = va ∨ v₁₀ = vb) → IM02Step n f C := by
    intro xf xother hor va vb vg h1a h1b hab hcovf hnd_eq hvg_a hvg6 hno_ba h10_ab
    have hxo : xother = x1F ∨ xother = x2F := by rcases hor with ⟨_, rfl⟩ | ⟨_, rfl⟩; right; rfl; left; rfl
    have hneq : xf.val ≠ xother.val := by rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hne; exact hne.symm
    have hrf : gateReads (C.gates[v₁.val]'v₁.isLt) xf.val := by
      rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hr1_1; exact hr1_2
    have hro : gateReads (C.gates[v₁.val]'v₁.isLt) xother.val := by
      rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hr1_2; exact hr1_1
    have hvb_f := (Finset.mem_filter.mp (show vb ∈ gateConsumers C xf.val by rw [hcovf]; simp)).2
    have hxf_deg : 2 ≤ gateRefCount C xf.val :=
      by rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> dsimp [x1F, x2F] <;> omega
    have hxo_deg : 2 ≤ gateRefCount C xother.val :=
      by rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> dsimp [x1F, x2F] <;> omega
    have hvg_b : vg ∈ ndConsumers C (C.varCount + vb.val) := by
      rcases h10_ab with h10a | h10b
      · obtain ⟨θ, hθ1, hθ2, hθ_nd, hθ_cnt, hp1_s, hp10_s⟩ := hforce_block_v10 xother hxo
        have hxf_free : θ xf = none := by
          rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · simp only [h12F.symm, ↓reduceIte] at hθ1; exact hθ1
          · simp only [h12F, ↓reduceIte] at hθ2; exact hθ2
        obtain ⟨u, _, hu_nd, _, j, hjS, hru⟩ := exists_nd_consumer_of_closed_set hk2 (by omega) hstd hmin
          θ (by omega) hθ_nd hxf_free hxf_deg ({vb} : Finset _)
          (fun j hj => by
            rw [Finset.mem_singleton.mp hj]
            exact not_out_of_reads_var hk2 (by omega) hstd hmin (x := xf.val) (hvc ▸ xf.isLt) hvb_f)
          (fun m hrm hm_n => by
            have hm : m ∈ gateConsumers C xf.val := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrm⟩
            rw [hcovf] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with hm | hm | hm
            · rw [hm]; exact Or.inl hp1_s
            · rw [hm]; exact Or.inl (h10a ▸ hp10_s)
            · rw [hm] at hm_n; exact absurd (Finset.mem_singleton_self _) hm_n)
        rw [Finset.mem_singleton.mp hjS] at hru
        have hu_mem : u ∈ ndConsumers C (C.varCount + vb.val) :=
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hru⟩, hu_nd⟩
        exact (Finset.mem_singleton.mp (hnd_eq ▸ Finset.mem_union_right _ hu_mem)) ▸ hu_mem
      · have hxf_in_fv6 : xf ∈ faninVars C (C.varCount + v₆.val) := by
          rw [faninVars_gate hwf v₆.isLt]
          have hxf_in_fv1 : xf ∈ faninVars C (C.varCount + v₁.val) := by
            rw [faninVars_gate hwf v₁.isLt]
            rcases hrf with hl | hr
            · exact Finset.mem_union_left _ (by rw [hl]; unfold faninVars; simp [xf.isLt])
            · exact Finset.mem_union_right _ (by rw [hr]; unfold faninVars; simp [xf.isLt])
          rcases hr6_1 with hl | hr
          · exact Finset.mem_union_left _ (hl ▸ hxf_in_fv1)
          · exact Finset.mem_union_right _ (hr ▸ hxf_in_fv1)
        have hfvb4 : (faninVars C (C.varCount + vb.val)).card ≤ 4 := by
          rw [faninVars_gate hwf vb.isLt]
          have hr10_6 : gateReads (C.gates[vb.val]'vb.isLt) (C.varCount + v₆.val) :=
            h10b ▸ (Finset.mem_filter.mp hv10_in).2
          have hsub : faninVars C (C.gates[vb.val]'vb.isLt).lhs ∪ faninVars C (C.gates[vb.val]'vb.isLt).rhs ⊆
              faninVars C (C.varCount + v₆.val) := by
            have hxf_sub : faninVars C xf.val ⊆ faninVars C (C.varCount + v₆.val) := by
              intro z hz; unfold faninVars at hz; simp only [xf.isLt, ↓reduceDIte, Finset.mem_singleton] at hz
              exact hz ▸ hxf_in_fv6
            rcases hr10_6 with h6l | h6r <;> rcases hvb_f with hfl | hfr
            · omega
            · rw [h6l, hfr]; exact Finset.union_subset (Finset.Subset.refl _) hxf_sub
            · rw [hfl, h6r]; exact Finset.union_subset hxf_sub (Finset.Subset.refl _)
            · omega
          exact Nat.le_trans (Finset.card_le_card hsub) hfv6
        let θb := (PartialAssign.empty C.varCount).set xf (gateBlockVal (C.gates[vb.val]'vb.isLt) xf.val)
        have hposb := (not_out_of_prop_const hk2 (by omega) hstd hmin θb (by rw [fixedCount_set_empty]; omega) vb.isLt
          (propWire_eq_gateBlockOut_of_blockVal hwf hred hu θb vb.isLt hvb_f (propWire_set_self C xf.isLt _))).2
        obtain ⟨ub, hub⟩ := Finset.card_pos.mp (by rw [card_gateConsumers_eq_gateRefCount]; exact hposb)
        have hub_mem : ub ∈ ndConsumers C (C.varCount + vb.val) := Finset.mem_filter.mpr ⟨hub,
          gate_reading_small_gate_is_ND hk2 (by omega) hstd hmin (by omega) ub.isLt (Finset.mem_filter.mp hub).2⟩
        exact (Finset.mem_singleton.mp (hnd_eq ▸ Finset.mem_union_right _ hub_mem)) ▸ hub_mem
    exact im02_case_2_3_both_into_v8 hk2 hn hstd hmin hl1 hr1 hneq hrf hro h1a h1b hab hcovf
      hxo_deg hv6_in hnd_eq hvg_a hvg_b hvg6 hno_ba
  by_cases h10_23 : v₁₀ = v₂ ∨ v₁₀ = v₃
  · exact h10_in_side x1F x2F (Or.inl ⟨rfl, rfl⟩) v₂ v₃ v₈ h12 h13 h23 hcov1 h8eq hv8_2 h86 hblk_12 h10_23
  by_cases h10_54 : v₁₀ = v₅ ∨ v₁₀ = v₄
  · exact h10_in_side x2F x1F (Or.inr ⟨rfl, rfl⟩) v₅ v₄ v₉ h15 h14 h45.symm
      (by rw [hcov2, finset3_swap]) (by rw [Finset.union_comm]; exact h9eq) hv9_5 h96 hblk_15 h10_54
  push Not at h10_23 h10_54
  exact im02_case_2_3_3_3_finish hk2 hn hstd hmin hx1_lt hx2_lt hne hr1_1 hr1_2 h12 h13 h23 h14 h15 h45
    hcov1 hcov2 h24 h25 h34 h35 h61 h62 h63 h64 h65 h81 h82 h83 h84 h85 h86 h91 h92 h93 h94 h95 h96
    h10_1 h10_23.1 h10_23.2 h10_54.2 h10_54.1 h10_6 h10_8 h10_9 hdeg1 hdeg2 hnd1 hnd2 hnd3 hnd4 hnd5
    hv6_nd hv8_nd hv9_nd hv10_nd hv6_nx1 hv6_nx2 hr6_1 hw_ne hr6_w hother hv10_in h8eq h9eq hr8_2 hr9_5
    hblk_12 hblk_15 h1_blk_6

/-- **Oriented Table 1 Core (`im02_case_2_3_oriented`):**
Handles Cases `2.3.3.1`, `2.3.3.2`, `2.3.3.3.1`, `2.3.3.3.2`, `2.3.3.3.3`, `2.3.3.3.4` and their
`2.3.4.2` counterparts once `v₈ ∈ ndConsumers v₂` and `v₉ ∈ ndConsumers v₅` are oriented. -/
theorem im02_case_2_3_oriented {n k : Nat} {f : Word → Bool}
    (hk2 : 2 ≤ k) (hn : 2 * k + 5 ≤ n) (hstd : IsStronglyTwoDependent n k f) {C : B2Circuit} (hmin : LexMinSD n f C)
    {v₁ v₂ v₃ v₄ v₅ v₆ v₈ v₉ v₁₀ : Fin C.gates.length} (hl1 : (C.gates[v₁.val]'v₁.isLt).lhs < C.varCount)
    (hr1 : (C.gates[v₁.val]'v₁.isLt).rhs < C.varCount) {x₁ x₂ : Nat} (hne : x₁ ≠ x₂)
    (hr1_1 : gateReads (C.gates[v₁.val]'v₁.isLt) x₁) (hr1_2 : gateReads (C.gates[v₁.val]'v₁.isLt) x₂)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃) (h14 : v₁ ≠ v₄) (h15 : v₁ ≠ v₅) (h45 : v₄ ≠ v₅)
    (hcov1 : gateConsumers C x₁ = {v₁, v₂, v₃}) (hcov2 : gateConsumers C x₂ = {v₁, v₄, v₅})
    (h24 : v₂ ≠ v₄) (h25 : v₂ ≠ v₅) (h34 : v₃ ≠ v₄) (h35 : v₃ ≠ v₅)
    (hv1_cov : gateConsumers C (C.varCount + v₁.val) = {v₆})
    {w : Nat} (hw_ne : w ≠ C.varCount + v₁.val) (hr6_w : gateReads (C.gates[v₆.val]'v₆.isLt) w)
    (hother : Case23Other C v₁ v₂ v₃ v₄ v₅ v₆ w) (hv10_in : v₁₀ ∈ gateConsumers C (C.varCount + v₆.val))
    (h8eq : ndConsumers C (C.varCount + v₂.val) ∪ ndConsumers C (C.varCount + v₃.val) = {v₈})
    (h9eq : ndConsumers C (C.varCount + v₄.val) ∪ ndConsumers C (C.varCount + v₅.val) = {v₉})
    (hv8_2 : v₈ ∈ ndConsumers C (C.varCount + v₂.val)) (hv9_5 : v₉ ∈ ndConsumers C (C.varCount + v₅.val)) :
    IM02Step n f C := by
  classical
  have hwf := hmin.1.1; have hvc := hmin.1.2.1; have hu := hmin.1.2.2.1; have hred := lexMinSD_reduced hmin
  have h2d := isStronglyTwoDependent_twoDep (by omega) hstd
  have hx1_lt : x₁ < n := by rcases hr1_1 with rfl | rfl <;> omega
  have hx2_lt : x₂ < n := by rcases hr1_2 with rfl | rfl <;> omega
  have hdeg1 : gateRefCount C x₁ = 3 := by
    rw [← card_gateConsumers_eq_gateRefCount, hcov1]; simp [Finset.card_insert_of_notMem, h12, h13, h23]
  have hdeg2 : gateRefCount C x₂ = 3 := by
    rw [← card_gateConsumers_eq_gateRefCount, hcov2]; simp [Finset.card_insert_of_notMem, h14, h15, h45]
  have hp1 := inputGate_props hk2 (by omega) hstd hmin v₁.isLt hl1 hr1
  have hv6_in : v₆ ∈ gateConsumers C (C.varCount + v₁.val) := by rw [hv1_cov]; simp
  have hv6_nd : IsNDGate C v₆.val v₆.isLt := hp1.2.2.2 v₆ hv6_in; have hr6_1 := (Finset.mem_filter.mp hv6_in).2
  have hv2_1 := (Finset.mem_filter.mp (show v₂ ∈ gateConsumers C x₁ by rw [hcov1]; simp)).2
  have hv3_1 := (Finset.mem_filter.mp (show v₃ ∈ gateConsumers C x₁ by rw [hcov1]; simp)).2
  have hv4_2 := (Finset.mem_filter.mp (show v₄ ∈ gateConsumers C x₂ by rw [hcov2]; simp)).2
  have hv5_2 := (Finset.mem_filter.mp (show v₅ ∈ gateConsumers C x₂ by rw [hcov2]; simp)).2
  have hnd1 := gate_reading_deg_ge_two_var_is_ND hk2 (by omega) hstd hmin (hvc ▸ hx1_lt) (by omega) v₁.isLt hr1_1
  have hnd2 := gate_reading_deg_ge_two_var_is_ND hk2 (by omega) hstd hmin (hvc ▸ hx1_lt) (by omega) v₂.isLt hv2_1
  have hnd3 := gate_reading_deg_ge_two_var_is_ND hk2 (by omega) hstd hmin (hvc ▸ hx1_lt) (by omega) v₃.isLt hv3_1
  have hnd4 := gate_reading_deg_ge_two_var_is_ND hk2 (by omega) hstd hmin (hvc ▸ hx2_lt) (by omega) v₄.isLt hv4_2
  have hnd5 := gate_reading_deg_ge_two_var_is_ND hk2 (by omega) hstd hmin (hvc ▸ hx2_lt) (by omega) v₅.isLt hv5_2
  have hv8_nd : IsNDGate C v₈.val v₈.isLt := (Finset.mem_filter.mp hv8_2).2
  have hv9_nd : IsNDGate C v₉.val v₉.isLt := (Finset.mem_filter.mp hv9_5).2
  have hr8_2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hv8_2).1).2
  have hr9_5 := (Finset.mem_filter.mp (Finset.mem_filter.mp hv9_5).1).2
  have hfv6 : (faninVars C (C.varCount + v₆.val)).card ≤ 4 := by
    rw [faninVars_gate hwf v₆.isLt]; have hf1 := card_faninVars_le_two_of_inputs hwf v₁.isLt hl1 hr1
    have hfw : (faninVars C w).card ≤ 2 := by
      cases hother with
      | gate v₇ hw hl7 hr7 _ _ => rw [hw]; exact card_faninVars_le_two_of_inputs hwf v₇.isLt hl7 hr7
      | var x₅ hx5 hw _ _ _ _ => rw [hw]; unfold faninVars; simp [hx5]
    have hle := Finset.card_union_le (faninVars C (C.gates[v₆.val]'v₆.isLt).lhs)
      (faninVars C (C.gates[v₆.val]'v₆.isLt).rhs)
    rcases hr6_1 with h1l | h1r <;> rcases hr6_w with hwl | hwr
    · exact absurd (h1l.symm.trans hwl) hw_ne.symm
    · rw [h1l, hwr] at hle ⊢; omega
    · rw [hwl, h1r] at hle ⊢; omega
    · exact absurd (h1r.symm.trans hwr) hw_ne.symm
  have hv10_nd := gate_reading_small_gate_is_ND hk2 (by omega) hstd hmin (by omega) v₁₀.isLt
    (Finset.mem_filter.mp hv10_in).2
  have hv6_nx1 : v₆ ∉ gateConsumers C x₁ := fun hm =>
    lexMinSD_no_triangle (by omega) h2d hmin hx1_lt v₁.isLt v₆.isLt hr1_1 ⟨(Finset.mem_filter.mp hm).2, hvc ▸ hr6_1⟩
  have hv6_nx2 : v₆ ∉ gateConsumers C x₂ := fun hm =>
    lexMinSD_no_triangle (by omega) h2d hmin hx2_lt v₁.isLt v₆.isLt hr1_2 ⟨(Finset.mem_filter.mp hm).2, hvc ▸ hr6_1⟩
  have h61 : v₆ ≠ v₁ := fun h => hv6_nx1 (by rw [h, hcov1]; simp)
  have h62 : v₆ ≠ v₂ := fun h => hv6_nx1 (by rw [h, hcov1]; simp)
  have h63 : v₆ ≠ v₃ := fun h => hv6_nx1 (by rw [h, hcov1]; simp)
  have h64 : v₆ ≠ v₄ := fun h => hv6_nx2 (by rw [h, hcov2]; simp)
  have h65 : v₆ ≠ v₅ := fun h => hv6_nx2 (by rw [h, hcov2]; simp)
  have hv8_nx1 : v₈ ∉ gateConsumers C x₁ := fun hm =>
    lexMinSD_no_triangle (by omega) h2d hmin hx1_lt v₂.isLt v₈.isLt hv2_1 ⟨(Finset.mem_filter.mp hm).2, hvc ▸ hr8_2⟩
  have hv9_nx2 : v₉ ∉ gateConsumers C x₂ := fun hm =>
    lexMinSD_no_triangle (by omega) h2d hmin hx2_lt v₅.isLt v₉.isLt hv5_2 ⟨(Finset.mem_filter.mp hm).2, hvc ▸ hr9_5⟩
  have h81 : v₈ ≠ v₁ := fun h => hv8_nx1 (by rw [h, hcov1]; simp)
  have h82 : v₈ ≠ v₂ := fun h => hv8_nx1 (by rw [h, hcov1]; simp)
  have h83 : v₈ ≠ v₃ := fun h => hv8_nx1 (by rw [h, hcov1]; simp)
  have h91 : v₉ ≠ v₁ := fun h => hv9_nx2 (by rw [h, hcov2]; simp)
  have h94 : v₉ ≠ v₄ := fun h => hv9_nx2 (by rw [h, hcov2]; simp)
  have h95 : v₉ ≠ v₅ := fun h => hv9_nx2 (by rw [h, hcov2]; simp)
  have h10_1 : v₁₀ ≠ v₁ := fun h => by
    have := gate_lt_of_reads hwf hr6_1; have := gate_lt_of_reads hwf (Finset.mem_filter.mp hv10_in).2; omega
  have h10_6 : v₁₀ ≠ v₆ := fun h => by have := gate_lt_of_reads hwf (Finset.mem_filter.mp hv10_in).2; omega
  have hw_not_2345 : ∀ g ∈ ({v₂, v₃, v₄, v₅} : Finset (Fin C.gates.length)), w ≠ C.varCount + g.val := by
    intro g hg heq; cases hother with
    | gate v₇ hw _ _ _ hdisj =>
        have h7g : v₇ = g := Fin.ext (by omega); simp only [Finset.mem_insert, Finset.mem_singleton] at hg
        apply hdisj; rw [h7g]; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    | var _ _ _ _ _ _ _ => omega
  have h86 : v₈ ≠ v₆ := fun h => by
    rcases gateReads_eq_or_eq hw_ne.symm hr6_1 hr6_w (h ▸ hr8_2) with e1 | ew
    · exact h12 (Fin.ext (by omega)).symm
    · exact hw_not_2345 v₂ (by simp) ew.symm
  have h96 : v₉ ≠ v₆ := fun h => by
    rcases gateReads_eq_or_eq hw_ne.symm hr6_1 hr6_w (h ▸ hr9_5) with e1 | ew
    · exact h15 (Fin.ext (by omega)).symm
    · exact hw_not_2345 v₅ (by simp) ew.symm
  let x1F : Fin C.varCount := ⟨x₁, hvc ▸ hx1_lt⟩; let x2F : Fin C.varCount := ⟨x₂, hvc ▸ hx2_lt⟩
  have h12F : x1F ≠ x2F := fun e => hne (congrArg Fin.val e)
  have hblk_side : ∀ (x : Nat) (hx : x < n) (va vb vg : Fin C.gates.length),
      gateReads (C.gates[v₁.val]'v₁.isLt) x → gateReads (C.gates[va.val]'va.isLt) x →
      gateReads (C.gates[vb.val]'vb.isLt) x → gateReads (C.gates[vg.val]'vg.isLt) (C.varCount + va.val) →
      2 ≤ gateRefCount C x → IsNDGate C va.val va.isLt → IsNDGate C vb.val vb.isLt →
      IsNDGate C vg.val vg.isLt →
      v₁ ≠ va → v₁ ≠ vb → va ≠ vb → v₆ ≠ va → v₆ ≠ vb → vg ≠ v₁ → vg ≠ va → vg ≠ vb → vg ≠ v₆ →
      gateBlockVal (C.gates[v₁.val]'v₁.isLt) x = gateBlockVal (C.gates[va.val]'va.isLt) x →
      IM02Step n f C := by
    intro x hx va vb vg hr1x hrax hrbx hrgx hdx hnda hndb hndg h1a h1b hab h6a h6b hg1 hga hgb hg6 hsame
    let b := gateBlockVal (C.gates[v₁.val]'v₁.isLt) x; have hpx := propWire_set_self C (hvc ▸ hx) b
    have hpv1 := propWire_eq_gateBlockOut_of_blockVal hwf hred hu _ v₁.isLt hr1x hpx
    have hpva := propWire_eq_gateBlockOut_of_blockVal hwf hred hu _ va.isLt hrax
      (by rw [hpx]; dsimp only [b]; rw [hsame])
    let R : Finset (Fin C.gates.length) := {v₁, va, vb, v₆, vg}
    have hRc : R.card = 5 := card_finset5 ⟨h1a, h1b, h61.symm, hg1.symm⟩
      ⟨hab, h6a.symm, hga.symm⟩ ⟨h6b.symm, hgb.symm⟩ hg6.symm
    apply im02Step_of_one hx
    obtain ⟨E, hval, hsd⟩ := elim_one_var_no_dead (by omega) hmin hx b R ∅
      (fun j hj => by
        simp only [R, Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with hj | hj | hj | hj | hj <;> rw [hj]
        · exact Or.inl (by rw [hpv1]; rfl)
        · exact Or.inl (by rw [hpva]; rfl)
        · exact Or.inr (propWire_input_isSome_of_reads _ hrbx (by rw [hpx]; rfl))
        · exact Or.inr (propWire_input_isSome_of_reads _ hr6_1 (by rw [hpv1]; rfl))
        · exact Or.inr (propWire_input_isSome_of_reads _ hrgx (by rw [hpva]; rfl)))
      (fun j hj => by
        simp only [R, Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl | rfl | rfl | rfl <;> assumption)
      (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) hdx
    refine ⟨b, E, hval, ?_⟩; rw [hRc, Finset.card_empty] at hsd; omega
  by_cases hblk_12 : gateBlockVal (C.gates[v₁.val]'v₁.isLt) x₁ = gateBlockVal (C.gates[v₂.val]'v₂.isLt) x₁
  · exact hblk_side x₁ hx1_lt v₂ v₃ v₈ hr1_1 hv2_1 hv3_1 hr8_2 (by omega) hnd2 hnd3 hv8_nd
      h12 h13 h23 h62 h63 h81 h82 h83 h86 hblk_12
  by_cases hblk_15 : gateBlockVal (C.gates[v₁.val]'v₁.isLt) x₂ = gateBlockVal (C.gates[v₅.val]'v₅.isLt) x₂
  · exact hblk_side x₂ hx2_lt v₅ v₄ v₉ hr1_2 hv5_2 hv4_2 hr9_5 (by omega) hnd5 hnd4 hv9_nd
      h15 h14 h45.symm h65 h64 h91 h95 h94 h96 hblk_15
  by_cases h1_blk_6 : gateBlockOut (C.gates[v₁.val]'v₁.isLt) =
      gateBlockVal (C.gates[v₆.val]'v₆.isLt) (C.varCount + v₁.val)
  · exact im02_case_2_3_3_2 hk2 hn hstd hmin hx1_lt hr1_1 hv2_1 hv3_1 h12 h13 h23 h61 h62 h63
      (by omega) hnd1 hnd2 hnd3 hv6_nd hv6_nx1 hr6_1 hr6_w hother h1_blk_6
  have hno_cross : ∀ (xf xother : Fin C.varCount),
      (xf = x1F ∧ xother = x2F) ∨ (xf = x2F ∧ xother = x1F) →
      ∀ (g1 g2 g_blk g_tgt : Fin C.gates.length),
      gateConsumers C xf.val = {v₁, g1, g2} →
      gateReads (C.gates[g_blk.val]'g_blk.isLt) xother.val →
      ndConsumers C (C.varCount + g1.val) ∪ ndConsumers C (C.varCount + g2.val) = {g_tgt} →
      g_tgt ≠ g_blk := by
    intro xf xother hor g1 g2 g_blk g_tgt hcovf hr_blk hnd_eq heq_t; subst heq_t
    have hxo : xother = x1F ∨ xother = x2F := by rcases hor with ⟨_, rfl⟩ | ⟨_, rfl⟩; right; rfl; left; rfl
    obtain ⟨θ, hθ1, hθ2, hθ_nd, hθ_cnt, hpw⟩ :=
      im02_case_2_3_force_w hk2 hn hstd hmin hx1_lt hx2_lt hne hcov1 hcov2 (by omega) (by omega)
        hv6_nx1 hv6_nx2 hr6_w hother xother hxo (gateBlockVal (C.gates[g_tgt.val]'g_tgt.isLt) xother.val)
        (gateBlockVal (C.gates[v₆.val]'v₆.isLt) w)
    change θ x1F = (if xother = x1F then some _ else none) at hθ1
    change θ x2F = (if xother = x2F then some _ else none) at hθ2
    have hpo : propWire C θ xother.val = some (gateBlockVal (C.gates[g_tgt.val]'g_tgt.isLt) xother.val) := by
      unfold propWire; simp only [xother.isLt, ↓reduceDIte]
      rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [↓reduceIte] at hθ2; exact hθ2
      · simp only [↓reduceIte] at hθ1; exact hθ1
    have hxf_free : θ xf = none := by
      rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [h12F.symm, ↓reduceIte] at hθ1; exact hθ1
      · simp only [h12F, ↓reduceIte] at hθ2; exact hθ2
    have hxf_deg : 2 ≤ gateRefCount C xf.val := by
      rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> dsimp [x1F, x2F] <;> omega
    have hpv6 := propWire_eq_gateBlockOut_of_blockVal hwf hred hu θ v₆.isLt hr6_w hpw
    have hpvt := propWire_eq_gateBlockOut_of_blockVal hwf hred hu θ g_tgt.isLt hr_blk hpo
    obtain ⟨u, _, hu_nd, hu_unb, j, hjS, hru⟩ := exists_nd_consumer_of_closed_set hk2 (by omega) hstd hmin
      θ (by omega) hθ_nd hxf_free hxf_deg ({v₁, g1, g2} : Finset _)
      (fun j hj => not_out_of_reads_var hk2 (by omega) hstd hmin (x := xf.val) (hvc ▸ xf.isLt)
        (Finset.mem_filter.mp (show j ∈ gateConsumers C xf.val by rw [hcovf]; exact hj)).2)
      (fun m hrm hm_nS => absurd (by rw [← hcovf]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrm⟩) hm_nS)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hjS
    rcases hjS with hj | hj | hj
    · rw [hj] at hru
      have hu6 : u = v₆ := Finset.mem_singleton.mp
        (hv1_cov ▸ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hru⟩ : u ∈ gateConsumers C _))
      rw [hu6, hpv6] at hu_unb; cases hu_unb
    · rw [hj] at hru
      have hut : u = g_tgt := Finset.mem_singleton.mp
        (hnd_eq ▸ Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hru⟩,
          hu_nd⟩))
      rw [hut, hpvt] at hu_unb; cases hu_unb
    · rw [hj] at hru
      have hut : u = g_tgt := Finset.mem_singleton.mp
        (hnd_eq ▸ Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hru⟩,
          hu_nd⟩))
      rw [hut, hpvt] at hu_unb; cases hu_unb
  have h84 := hno_cross x1F x2F (Or.inl ⟨rfl, rfl⟩) v₂ v₃ v₄ v₈ hcov1 hv4_2 h8eq
  have h85 := hno_cross x1F x2F (Or.inl ⟨rfl, rfl⟩) v₂ v₃ v₅ v₈ hcov1 hv5_2 h8eq
  have h92 := hno_cross x2F x1F (Or.inr ⟨rfl, rfl⟩) v₄ v₅ v₂ v₉ hcov2 hv2_1 h9eq
  have h93 := hno_cross x2F x1F (Or.inr ⟨rfl, rfl⟩) v₄ v₅ v₃ v₉ hcov2 hv3_1 h9eq
  exact im02_case_2_3_table1_v10 hk2 hn hstd hmin hl1 hr1 hx1_lt hx2_lt hne hr1_1 hr1_2 h12 h13 h23
    h14 h15 h45 hcov1 hcov2 h24 h25 h34 h35 h61 h62 h63 h64 h65 h81 h82 h83 h84 h85 h86
    h91 h92 h93 h94 h95 h96 h10_1 h10_6 hdeg1 hdeg2 hnd1 hnd2 hnd3 hnd4 hnd5 hv6_nd hv8_nd
    hv9_nd hv10_nd hv6_in hv6_nx1 hv6_nx2 hfv6 hw_ne hr6_w hother hv10_in h8eq h9eq hv8_2 hv9_5
    hblk_12 hblk_15 h1_blk_6

/-- **Unified Core for Cases `2.3.3` and `2.3.4.2` (`im02_case_2_3_core`):**
Either `|ndConsumers v₂ ∪ ndConsumers v₃| ≥ 2` or `|ndConsumers v₄ ∪ ndConsumers v₅| ≥ 2`
(handled by `im02_lemma_4_3`), or both are singletons `{v₈}, {v₉}` and we dispatch the 4
orientations into `im02_case_2_3_oriented`. -/
theorem im02_case_2_3_core {n k : Nat} {f : Word → Bool}
    (hk2 : 2 ≤ k) (hn : 2 * k + 5 ≤ n) (hstd : IsStronglyTwoDependent n k f) {C : B2Circuit} (hmin : LexMinSD n f C)
    {v₁ v₂ v₃ v₄ v₅ v₆ : Fin C.gates.length} (hl1 : (C.gates[v₁.val]'v₁.isLt).lhs < C.varCount)
    (hr1 : (C.gates[v₁.val]'v₁.isLt).rhs < C.varCount) {x₁ x₂ : Nat} (hne : x₁ ≠ x₂)
    (hr1_1 : gateReads (C.gates[v₁.val]'v₁.isLt) x₁) (hr1_2 : gateReads (C.gates[v₁.val]'v₁.isLt) x₂)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃) (h14 : v₁ ≠ v₄) (h15 : v₁ ≠ v₅) (h45 : v₄ ≠ v₅)
    (hcov1 : gateConsumers C x₁ = {v₁, v₂, v₃}) (hcov2 : gateConsumers C x₂ = {v₁, v₄, v₅})
    (hdisj24 : v₂ ≠ v₄) (hdisj25 : v₂ ≠ v₅) (hdisj34 : v₃ ≠ v₄) (hdisj35 : v₃ ≠ v₅)
    (hv1_cov : gateConsumers C (C.varCount + v₁.val) = {v₆})
    {w : Nat} (hw_ne : w ≠ C.varCount + v₁.val) (hr6_w : gateReads (C.gates[v₆.val]'v₆.isLt) w)
    (hother : Case23Other C v₁ v₂ v₃ v₄ v₅ v₆ w) :
    IM02Step n f C := by
  classical
  have hwf := hmin.1.1; have hvc := hmin.1.2.1; have hu := hmin.1.2.2.1; have hred := lexMinSD_reduced hmin
  have h2d := isStronglyTwoDependent_twoDep (by omega) hstd
  have hx1_lt : x₁ < n := by rcases hr1_1 with rfl | rfl <;> omega
  have hx2_lt : x₂ < n := by rcases hr1_2 with rfl | rfl <;> omega
  have hdeg1 : gateRefCount C x₁ = 3 := by
    rw [← card_gateConsumers_eq_gateRefCount, hcov1]; simp [Finset.card_insert_of_notMem, h12, h13, h23]
  have hdeg2 : gateRefCount C x₂ = 3 := by
    rw [← card_gateConsumers_eq_gateRefCount, hcov2]; simp [Finset.card_insert_of_notMem, h14, h15, h45]
  have hp1 := inputGate_props hk2 (by omega) hstd hmin v₁.isLt hl1 hr1
  have hv6_in : v₆ ∈ gateConsumers C (C.varCount + v₁.val) := by rw [hv1_cov]; simp
  have hv6_nd : IsNDGate C v₆.val v₆.isLt := hp1.2.2.2 v₆ hv6_in; have hr6_1 := (Finset.mem_filter.mp hv6_in).2
  have hv6_nx1 : v₆ ∉ gateConsumers C x₁ := fun hm =>
    lexMinSD_no_triangle (by omega) h2d hmin hx1_lt v₁.isLt v₆.isLt hr1_1 ⟨(Finset.mem_filter.mp hm).2, hvc ▸ hr6_1⟩
  have hv6_nx2 : v₆ ∉ gateConsumers C x₂ := fun hm =>
    lexMinSD_no_triangle (by omega) h2d hmin hx2_lt v₁.isLt v₆.isLt hr1_2 ⟨(Finset.mem_filter.mp hm).2, hvc ▸ hr6_1⟩
  obtain ⟨θ_k6, _, _, _, hcnt_k6, hpw_k6⟩ :=
    im02_case_2_3_force_w hk2 hn hstd hmin hx1_lt hx2_lt hne hcov1 hcov2 (by omega) (by omega)
      hv6_nx1 hv6_nx2 hr6_w hother ⟨x₂, hvc ▸ hx2_lt⟩ (Or.inr rfl) false
      (gateBlockVal (C.gates[v₆.val]'v₆.isLt) w)
  have hpv6_k6 := propWire_eq_gateBlockOut_of_blockVal hwf hred hu θ_k6 v₆.isLt hr6_w hpw_k6
  obtain ⟨v₁₀, hv10_in⟩ := Finset.card_pos.mp
    (by rw [card_gateConsumers_eq_gateRefCount]
        exact (not_out_of_prop_const hk2 (by omega) hstd hmin θ_k6 (by omega) v₆.isLt hpv6_k6).2)
  have hw_not_2345 : ∀ g ∈ ({v₂, v₃, v₄, v₅} : Finset (Fin C.gates.length)), w ≠ C.varCount + g.val := by
    intro g hg heq
    cases hother with
    | gate v₇ hw _ _ _ hdisj =>
        have h7g : v₇ = g := Fin.ext (by omega); simp only [Finset.mem_insert, Finset.mem_singleton] at hg
        apply hdisj; rw [h7g]; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    | var x₅ hx5 hw _ _ _ _ => omega
  have hcard_nd_pair : ∀ (x xa : Nat) (hx : x < n) (hxa : xa < n) (hneq : x ≠ xa)
      (va vb : Fin C.gates.length),
      gateReads (C.gates[v₁.val]'v₁.isLt) x → gateReads (C.gates[v₁.val]'v₁.isLt) xa →
      v₁ ≠ va → v₁ ≠ vb → va ≠ vb →
      va ∈ ({v₂, v₃, v₄, v₅} : Finset _) → vb ∈ ({v₂, v₃, v₄, v₅} : Finset _) →
      gateConsumers C x = {v₁, va, vb} →
      IM02Step n f C ∨ ∃ vc : Fin C.gates.length,
        ndConsumers C (C.varCount + va.val) ∪ ndConsumers C (C.varCount + vb.val) = {vc} := by
    intro x xa hx hxa hneq va vb hrx hrxa h1a h1b hab hva_m hvb_m hcovx
    let U := ndConsumers C (C.varCount + va.val) ∪ ndConsumers C (C.varCount + vb.val)
    by_cases hge2 : 2 ≤ U.card
    · left
      have hv6_nU : v₆ ∉ U := fun hmem => by
        rcases Finset.mem_union.mp hmem with ha | hb
        · rcases gateReads_eq_or_eq hw_ne.symm hr6_1 hr6_w
            (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2 with e1 | ew
          · exact h1a (Fin.ext (by omega)).symm
          · exact hw_not_2345 va hva_m ew.symm
        · rcases gateReads_eq_or_eq hw_ne.symm hr6_1 hr6_w
            (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2 with e1 | ew
          · exact h1b (Fin.ext (by omega)).symm
          · exact hw_not_2345 vb hvb_m ew.symm
      have hsub3 : insert v₆ U ⊆ ndConsumers C (C.varCount + v₁.val) ∪
          ndConsumers C (C.varCount + va.val) ∪ ndConsumers C (C.varCount + vb.val) := by
        intro u hu'; simp only [Finset.mem_insert, Finset.mem_union, U] at hu' ⊢
        rcases hu' with rfl | h1 | h2
        · exact Or.inl (Or.inl (Finset.mem_filter.mpr ⟨hv6_in, hv6_nd⟩))
        · exact Or.inl (Or.inr h1)
        · exact Or.inr h2
      have h3 : 3 ≤ (ndConsumers C (C.varCount + v₁.val) ∪
          ndConsumers C (C.varCount + va.val) ∪ ndConsumers C (C.varCount + vb.val)).card := by
        have hc := Finset.card_insert_of_notMem hv6_nU; have := Finset.card_le_card hsub3; omega
      exact im02Step_of_one hx (im02_lemma_4_3 hk2 (by omega) hstd hmin hx h1a h1b hab hcovx h3)
    · have hneU : U.Nonempty := by
        let θb := (PartialAssign.empty C.varCount).set ⟨xa, hvc ▸ hxa⟩ (gateBlockVal (C.gates[v₁.val]'v₁.isLt) xa)
        have hxa_deg : 2 ≤ gateRefCount C xa := by rcases hrxa with h | h; exact h ▸ hp1.1.1; exact h ▸ hp1.1.2
        have hx_deg : 2 ≤ gateRefCount C x := by rcases hrx with h | h; exact h ▸ hp1.1.1; exact h ▸ hp1.1.2
        have hpv1_b := propWire_eq_gateBlockOut_of_blockVal hwf hred hu θb v₁.isLt hrxa
          (propWire_set_self C (hvc ▸ hxa) _)
        obtain ⟨u, _, hu_nd, _, j, hjS, hru⟩ := exists_nd_consumer_of_closed_set hk2 (by omega) hstd hmin
          θb (by rw [fixedCount_set_empty]; omega) (set1_deg_none hred (by dsimp only; omega) _)
          (x := ⟨x, hvc ▸ hx⟩) (by simp [θb, PartialAssign.set, PartialAssign.empty,
            show (⟨x, hvc ▸ hx⟩ : Fin C.varCount) ≠ ⟨xa, hvc ▸ hxa⟩ from fun e => hneq (congrArg Fin.val e)])
          hx_deg ({va, vb} : Finset _)
          (fun j hj => not_out_of_reads_var hk2 (by omega) hstd hmin hx
            (Finset.mem_filter.mp (show j ∈ gateConsumers C x by
              rw [hcovx]; simp only [Finset.mem_insert, Finset.mem_singleton] at hj ⊢; tauto)).2)
          (fun m hrm hm_nS => by
            have hm : m ∈ gateConsumers C x := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrm⟩
            rw [hcovx] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with rfl | rfl | rfl; exact Or.inl (by rw [hpv1_b]; rfl)
            · exact absurd (by simp) hm_nS
            · exact absurd (by simp) hm_nS)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hjS
        rcases hjS with rfl | rfl
        · exact ⟨u, Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hru⟩,
          hu_nd⟩)⟩
        · exact ⟨u, Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hru⟩,
          hu_nd⟩)⟩
      exact Or.inr (Finset.card_eq_one.mp (by have := Finset.card_pos.mpr hneU; dsimp only [U] at hge2 this; omega))
  rcases hcard_nd_pair x₁ x₂ hx1_lt hx2_lt hne v₂ v₃ hr1_1 hr1_2 h12 h13 h23 (by simp) (by simp) hcov1 with
    hstep | ⟨v₈, hv8_eq⟩
  · exact hstep
  rcases hcard_nd_pair x₂ x₁ hx2_lt hx1_lt hne.symm v₄ v₅ hr1_2 hr1_1 h14 h15 h45 (by simp) (by simp) hcov2 with
    hstep | ⟨v₉, hv9_eq⟩
  · exact hstep
  have hv8_mem : v₈ ∈ ndConsumers C (C.varCount + v₂.val) ∪ ndConsumers C (C.varCount + v₃.val) := by rw [hv8_eq]; simp
  have hv9_mem : v₉ ∈ ndConsumers C (C.varCount + v₄.val) ∪ ndConsumers C (C.varCount + v₅.val) := by rw [hv9_eq]; simp
  rcases Finset.mem_union.mp hv8_mem with h8_2 | h8_3 <;>
    rcases Finset.mem_union.mp hv9_mem with h9_4 | h9_5
  · exact im02_case_2_3_oriented hk2 hn hstd hmin hl1 hr1 hne hr1_1 hr1_2 h12 h13 h23 h15 h14 h45.symm
      hcov1 (by rw [hcov2, finset3_swap]) hdisj25 hdisj24 hdisj35 hdisj34 hv1_cov hw_ne hr6_w
      (hother.permute (finset6_swap_45 v₁ v₂ v₃ v₄ v₅ v₆)) hv10_in
      hv8_eq (by rw [Finset.union_comm]; exact hv9_eq) h8_2 h9_4
  · exact im02_case_2_3_oriented hk2 hn hstd hmin hl1 hr1 hne hr1_1 hr1_2 h12 h13 h23 h14 h15 h45
      hcov1 hcov2 hdisj24 hdisj25 hdisj34 hdisj35 hv1_cov hw_ne hr6_w hother hv10_in
      hv8_eq hv9_eq h8_2 h9_5
  · exact im02_case_2_3_oriented hk2 hn hstd hmin hl1 hr1 hne hr1_1 hr1_2 h13 h12 h23.symm h15 h14 h45.symm
      (by rw [hcov1, finset3_swap]) (by rw [hcov2, finset3_swap]) hdisj35 hdisj34 hdisj25 hdisj24 hv1_cov hw_ne hr6_w
      (hother.permute (by rw [finset6_swap_23, finset6_swap_45])) hv10_in
      (by rw [Finset.union_comm]; exact hv8_eq) (by rw [Finset.union_comm]; exact hv9_eq) h8_3 h9_4
  · exact im02_case_2_3_oriented hk2 hn hstd hmin hl1 hr1 hne hr1_1 hr1_2 h13 h12 h23.symm h14 h15 h45
      (by rw [hcov1, finset3_swap]) hcov2 hdisj34 hdisj35 hdisj24 hdisj25 hv1_cov hw_ne hr6_w
      (hother.permute (finset6_swap_23 v₁ v₂ v₃ v₄ v₅ v₆)) hv10_in
      (by rw [Finset.union_comm]; exact hv8_eq) hv9_eq h8_3 h9_5

/-- **Case `2.3.4.1` (`im02_case_2_3_4_1`):**
When `v₁` (`deg(v₁) = 1`) feeds `v₆` whose other input is an input variable `x₅` with
`3 ≤ gateRefCount C x₅`, fixing `x₅` to block `v₆` kills `v₆`, makes `v₁` dead, and removes
`v₁₀ ∈ OUT(v₆)` plus two other consumers of `x₅` (`5` ND gates, `ΔSD ≥ 5`). -/
theorem im02_case_2_3_4_1 {n k : Nat} {f : Word → Bool}
    (hk2 : 2 ≤ k) (hn : 2 * k + 5 ≤ n) (hstd : IsStronglyTwoDependent n k f) {C : B2Circuit} (hmin : LexMinSD n f C)
    {v₁ v₆ : Fin C.gates.length} (hl1 : (C.gates[v₁.val]'v₁.isLt).lhs < C.varCount)
    (hr1 : (C.gates[v₁.val]'v₁.isLt).rhs < C.varCount) (hv1_cov : gateConsumers C (C.varCount + v₁.val) = {v₆})
    {x₅ : Nat} (hx5 : x₅ < C.varCount) (hr6_5 : gateReads (C.gates[v₆.val]'v₆.isLt) x₅)
    (hdeg5 : 3 ≤ gateRefCount C x₅) :
    IM02Step n f C := by
  classical
  have hwf := hmin.1.1; have hvc := hmin.1.2.1; have hu := hmin.1.2.2.1; have hred := lexMinSD_reduced hmin
  have h2d := isStronglyTwoDependent_twoDep (by omega) hstd
  have hp1 := inputGate_props hk2 (by omega) hstd hmin v₁.isLt hl1 hr1
  have hv6_in : v₆ ∈ gateConsumers C (C.varCount + v₁.val) := by rw [hv1_cov]; simp
  have hv6_nd : IsNDGate C v₆.val v₆.isLt := hp1.2.2.2 v₆ hv6_in
  have hr6_1 : gateReads (C.gates[v₆.val]'v₆.isLt) (C.varCount + v₁.val) := (Finset.mem_filter.mp hv6_in).2
  have hv1_nd := gate_reading_deg_ge_two_var_is_ND hk2 (by omega) hstd hmin hl1 hp1.1.1 v₁.isLt (Or.inl rfl)
  -- `x₅` cannot be read by `v₁` (triangle `x₅ → v₁ → v₆` and `x₅ → v₆`!).
  have hv1_nx5 : v₁ ∉ gateConsumers C x₅ := fun hm =>
    lexMinSD_no_triangle (by omega) h2d hmin (by omega) v₁.isLt v₆.isLt (Finset.mem_filter.mp hm).2 ⟨hr6_5, hvc ▸ hr6_1⟩
  have hfv6 : (faninVars C (C.varCount + v₆.val)).card ≤ 3 := by
    rw [faninVars_gate hwf v₆.isLt]; have hf1 := card_faninVars_le_two_of_inputs hwf v₁.isLt hl1 hr1
    have hf5 : (faninVars C x₅).card = 1 := by unfold faninVars; simp [hx5]
    have hle := Finset.card_union_le (faninVars C (C.gates[v₆.val]'v₆.isLt).lhs)
      (faninVars C (C.gates[v₆.val]'v₆.isLt).rhs)
    rcases hr6_1 with h1l | h1r <;> rcases hr6_5 with h5l | h5r
    · omega
    · rw [h1l, h5r] at hle ⊢; omega
    · rw [h5l, h1r] at hle ⊢; omega
    · omega
  let b := gateBlockVal (C.gates[v₆.val]'v₆.isLt) x₅; let θx := (PartialAssign.empty C.varCount).set ⟨x₅, hx5⟩ b
  have hpx := propWire_set_self C hx5 b
  have hpv6 := propWire_eq_gateBlockOut_of_blockVal hwf hred hu θx v₆.isLt hr6_5 hpx
  have hcntx : θx.fixedCount + k ≤ n := by rw [fixedCount_set_empty]; omega
  have hv6_not_out := not_out_of_prop_const hk2 (by omega) hstd hmin θx hcntx v₆.isLt hpv6
  obtain ⟨v₁₀, hv10⟩ := Finset.card_pos.mp (by rw [card_gateConsumers_eq_gateRefCount]; exact hv6_not_out.2)
  have hv10_nd : IsNDGate C v₁₀.val v₁₀.isLt :=
    gate_reading_small_gate_is_ND hk2 (by omega) hstd hmin (by omega) v₁₀.isLt (Finset.mem_filter.mp hv10).2
  have hv10_nx5 : v₁₀ ∉ gateConsumers C x₅ := fun hm =>
    lexMinSD_no_triangle (by omega) h2d hmin (by omega) v₆.isLt v₁₀.isLt hr6_5
      ⟨(Finset.mem_filter.mp hm).2, hvc ▸ (Finset.mem_filter.mp hv10).2⟩
  have hv6_x5 : v₆ ∈ gateConsumers C x₅ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr6_5⟩
  have hc2 : 1 < ((gateConsumers C x₅).erase v₆).card := by
    rw [Finset.card_erase_of_mem hv6_x5, card_gateConsumers_eq_gateRefCount]; omega
  obtain ⟨v₇, hv7_er, u₆, hu6_er, h7u⟩ := Finset.one_lt_card.mp hc2
  have hv7_x5 : v₇ ∈ gateConsumers C x₅ := Finset.mem_of_mem_erase hv7_er
  have hu6_x5 : u₆ ∈ gateConsumers C x₅ := Finset.mem_of_mem_erase hu6_er
  have h76 : v₇ ≠ v₆ := (Finset.mem_erase.mp hv7_er).1; have hu66 : u₆ ≠ v₆ := (Finset.mem_erase.mp hu6_er).1
  have h16 : v₁ ≠ v₆ := fun h => hv1_nx5 (h ▸ hv6_x5); have h17 : v₁ ≠ v₇ := fun h => hv1_nx5 (h ▸ hv7_x5)
  have h1u : v₁ ≠ u₆ := fun h => hv1_nx5 (h ▸ hu6_x5)
  have h1_10 : v₁ ≠ v₁₀ := fun h => by
    have hlt1 := gate_lt_of_reads hwf hr6_1; have hlt2 := gate_lt_of_reads hwf (Finset.mem_filter.mp hv10).2; omega
  have h6_10 : v₆ ≠ v₁₀ := fun h => hv10_nx5 (h ▸ hv6_x5); have h7_10 : v₇ ≠ v₁₀ := fun h => hv10_nx5 (h ▸ hv7_x5)
  have hu_10 : u₆ ≠ v₁₀ := fun h => hv10_nx5 (h ▸ hu6_x5); let R : Finset (Fin C.gates.length) := {v₁, v₆, v₇, u₆, v₁₀}
  have hRcard : R.card = 5 := card_finset5 ⟨h16, h17, h1u, h1_10⟩ ⟨h76.symm, hu66.symm, h6_10⟩ ⟨h7u, h7_10⟩ hu_10
  have hdead : DeadGatesValid C θx R := by
    intro j hjR hpj hpl hpr; simp only [R, Finset.mem_insert, Finset.mem_singleton] at hjR
    rcases hjR with hj | hj | hj | hj | hj
    · rw [hj]; refine ⟨hp1.2.1, fun u hru => ?_⟩
      have hu6' : u = v₆ := by
        have hm : u ∈ gateConsumers C (C.varCount + v₁.val) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hru⟩
        rw [hv1_cov] at hm; exact Finset.mem_singleton.mp hm
      subst hu6'; exact ⟨by simp [R], by rw [hpv6]; rfl⟩
    · rw [hj, hpv6] at hpj; cases hpj
    · rw [hj] at hpl hpr; exact (false_of_reads_some_none (Finset.mem_filter.mp hv7_x5).2 hpx hpl hpr).elim
    · rw [hj] at hpl hpr; exact (false_of_reads_some_none (Finset.mem_filter.mp hu6_x5).2 hpx hpl hpr).elim
    · rw [hj] at hpl hpr; exact (false_of_reads_some_none (Finset.mem_filter.mp hv10).2 hpv6 hpl hpr).elim
  apply im02Step_of_one (show x₅ < n by omega)
  obtain ⟨E, hval, hsd⟩ := elim_one_var (by omega) hmin (show x₅ < n by omega) b R ∅ hdead
    (fun j hj => by
      simp only [R, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with hj | hj | hj | hj | hj <;> rw [hj]
      · exact hv1_nd
      · exact hv6_nd
      · exact gate_reading_deg_ge_two_var_is_ND hk2 (by omega) hstd hmin hx5 (by omega) v₇.isLt
          (Finset.mem_filter.mp hv7_x5).2
      · exact gate_reading_deg_ge_two_var_is_ND hk2 (by omega) hstd hmin hx5 (by omega) u₆.isLt
          (Finset.mem_filter.mp hu6_x5).2
      · exact hv10_nd)
    (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) (by omega)
  exact ⟨b, E, hval, by rw [hRcard, Finset.card_empty] at hsd; omega⟩

/-- **Complete Case 2 (`im02_case_2`):**
Given a max-depth gate `v₁` (`gateDistToOut C v₁ = D`, maximal over all gates) reading `x₁ ≠ x₂`
with `deg(x₁) = deg(x₂) = 3`, and assuming every max-depth gate `v` has `deg(v) = 1`, yields
`IM02Step n f C` across all subcases `2.1, 2.2, 2.3.1, 2.3.2, 2.3.3, 2.3.4`. -/
theorem im02_case_2 {n k : Nat} {f : Word → Bool}
    (hk2 : 2 ≤ k) (hn : 2 * k + 5 ≤ n) (hstd : IsStronglyTwoDependent n k f) {C : B2Circuit} (hmin : LexMinSD n f C)
    {D : Nat} (hmaxD : ∀ m < C.gates.length, gateDistToOut C m ≤ D)
    (hall_deg1 : ∀ u : Fin C.gates.length, gateDistToOut C u.val = D → gateRefCount C (C.varCount + u.val) = 1)
    {v₁ : Fin C.gates.length} (hv1_D : gateDistToOut C v₁.val = D) {x₁ x₂ : Nat} (hne : x₁ ≠ x₂)
    (hr1_1 : gateReads (C.gates[v₁.val]'v₁.isLt) x₁) (hr1_2 : gateReads (C.gates[v₁.val]'v₁.isLt) x₂)
    (hdeg1 : gateRefCount C x₁ = 3) (hdeg2 : gateRefCount C x₂ = 3) :
    IM02Step n f C := by
  classical
  have hwf := hmin.1.1; have hvc := hmin.1.2.1; have hu := hmin.1.2.2.1; have hred := lexMinSD_reduced hmin
  have h2d := isStronglyTwoDependent_twoDep (by omega) hstd
  have hv1_in := maxDepth_gate_inputs_are_vars hwf hmaxD v₁.isLt hv1_D
  have hx1_lt : x₁ < n := by rcases hr1_1 with rfl | rfl <;> omega
  have hx2_lt : x₂ < n := by rcases hr1_2 with rfl | rfl <;> omega
  have hv1_1 : v₁ ∈ gateConsumers C x₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr1_1⟩
  have hv1_2 : v₁ ∈ gateConsumers C x₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr1_2⟩
  by_cases hinter : 2 ≤ (gateConsumers C x₁ ∩ gateConsumers C x₂).card
  · exact im02_case_2_high_fanout hk2 (by omega) hstd hmin hv1_in.1 hv1_in.2 hne hr1_1 hr1_2 hdeg1 hdeg2 (Or.inl hinter)
  obtain ⟨v₂, v₃, h12, h13, h23, hv2_1, hv3_1, hcov1⟩ := extract_deg3_others hv1_1 hdeg1
  obtain ⟨v₄, v₅, h14, h15, h45, hv4_2, hv5_2, hcov2⟩ := extract_deg3_others hv1_2 hdeg2
  have hdisj : ∀ u ∈ ({v₂, v₃} : Finset _), u ∉ gateConsumers C x₂ := by
    intro u hu' hu2
    have hu1 : u ∈ gateConsumers C x₁ := by
      rw [hcov1]; simp only [Finset.mem_insert, Finset.mem_singleton] at hu' ⊢; tauto
    have hu_ne1 : u ≠ v₁ := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu'
      rcases hu' with rfl | rfl; exact h12.symm; exact h13.symm
    have h2 : 1 < (gateConsumers C x₁ ∩ gateConsumers C x₂).card :=
      Finset.one_lt_card.mpr ⟨v₁, Finset.mem_inter.mpr ⟨hv1_1, hv1_2⟩, u, Finset.mem_inter.mpr ⟨hu1, hu2⟩, hu_ne1.symm⟩
    omega
  have h24 : v₂ ≠ v₄ := fun h => hdisj v₂ (by simp) (h ▸ hv4_2)
  have h25 : v₂ ≠ v₅ := fun h => hdisj v₂ (by simp) (h ▸ hv5_2)
  have h34 : v₃ ≠ v₄ := fun h => hdisj v₃ (by simp) (h ▸ hv4_2)
  have h35 : v₃ ≠ v₅ := fun h => hdisj v₃ (by simp) (h ▸ hv5_2); have hv1_deg1 := hall_deg1 v₁ hv1_D
  obtain ⟨v₆, hv1_cov⟩ := Finset.card_eq_one.mp (by rw [card_gateConsumers_eq_gateRefCount]; exact hv1_deg1)
  have hv6_in : v₆ ∈ gateConsumers C (C.varCount + v₁.val) := by rw [hv1_cov]; simp
  have hr6_1 : gateReads (C.gates[v₆.val]'v₆.isLt) (C.varCount + v₁.val) := (Finset.mem_filter.mp hv6_in).2
  have hp1 := inputGate_props hk2 (by omega) hstd hmin v₁.isLt hv1_in.1 hv1_in.2
  obtain ⟨k₆, hk₆, _, hrk₆, _, hksib⟩ := maxDepth_gate_child_and_sibling hwf hmaxD v₁.isLt hv1_D (by omega)
  have hk6_eq : (⟨k₆, hk₆⟩ : Fin C.gates.length) = v₆ := by
    have hm : (⟨k₆, hk₆⟩ : Fin C.gates.length) ∈ gateConsumers C (C.varCount + v₁.val) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrk₆⟩
    rw [hv1_cov] at hm; exact Finset.mem_singleton.mp hm
  let w := if (C.gates[v₆.val]'v₆.isLt).lhs = C.varCount + v₁.val
    then (C.gates[v₆.val]'v₆.isLt).rhs else (C.gates[v₆.val]'v₆.isLt).lhs
  have hw_ne : w ≠ C.varCount + v₁.val := by
    have hlr := (hred v₆.val v₆.isLt).2.1; dsimp only [w]; split_ifs with h
    · exact fun e => hlr (h.trans e.symm)
    · exact h
  have hr6_w : gateReads (C.gates[v₆.val]'v₆.isLt) w := by
    dsimp only [w]; split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hgw6 : (C.gates[v₆.val]'v₆.isLt).lhs < C.varCount + v₆.val ∧
      (C.gates[v₆.val]'v₆.isLt).rhs < C.varCount + v₆.val := by simpa using hwf.2 v₆
  have hw_lt : w < C.varCount + C.gates.length := by dsimp only [w]; split_ifs <;> omega
  have hdispatch_v7 : ∀ (v₇ : Fin C.gates.length),
      ((v₇ = v₂ ∨ v₇ = v₃ ∨ v₇ = v₄ ∨ v₇ = v₅) →
        (C.gates[v₇.val]'v₇.isLt).lhs < C.varCount ∧ (C.gates[v₇.val]'v₇.isLt).rhs < C.varCount) →
      (v₇ = v₂ ∨ v₇ = v₃ ∨ v₇ = v₄ ∨ v₇ = v₅) → IM02Step n f C := by
    intro v₇ h7in hmem; have ⟨hl7, hr7⟩ := h7in hmem
    rcases hmem with h7 | h7 | h7 | h7
    · rw [h7] at hl7 hr7
      exact im02_case_2_3_2 hk2 (by omega) hstd hmin h12 h13 h23 hv1_in.1 hv1_in.2 hl7 hr7
        hne hr1_1 hr1_2 hcov1 hdeg2 (hdisj v₂ (by simp))
    · rw [h7] at hl7 hr7
      exact im02_case_2_3_2 hk2 (by omega) hstd hmin h13 h12 h23.symm hv1_in.1 hv1_in.2 hl7 hr7
        hne hr1_1 hr1_2 (by rw [hcov1]; ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
        hdeg2 (hdisj v₃ (by simp))
    · rw [h7] at hl7 hr7
      have hv4_nx1 : v₄ ∉ gateConsumers C x₁ := fun hm => by
        rw [hcov1] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h; exact h14 h.symm; exact h24 h.symm; exact h34 h.symm
      exact im02_case_2_3_2 hk2 (by omega) hstd hmin h14 h15 h45 hv1_in.1 hv1_in.2 hl7 hr7
        hne.symm hr1_2 hr1_1 hcov2 hdeg1 hv4_nx1
    · rw [h7] at hl7 hr7
      have hv5_nx1 : v₅ ∉ gateConsumers C x₁ := fun hm => by
        rw [hcov1] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h; exact h15 h.symm; exact h25 h.symm; exact h35 h.symm
      exact im02_case_2_3_2 hk2 (by omega) hstd hmin h15 h14 h45.symm hv1_in.1 hv1_in.2 hl7 hr7
        hne.symm hr1_2 hr1_1 (by rw [hcov2]; ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
        hdeg1 hv5_nx1
  by_cases hwin : w < C.varCount
  · -- **Case 2.3.4**: `w = x₅` is an input variable!
    have hv6_nd : IsNDGate C v₆.val v₆.isLt := hp1.2.2.2 v₆ hv6_in
    have hx5_deg2 : 2 ≤ gateRefCount C w := by
      by_contra hlt; push Not at hlt
      have hd : IsDegVar C w := ⟨hwin, by omega⟩
      rcases hr6_w with hl | hr
      · exact hv6_nd.1 (hl ▸ hd)
      · exact hv6_nd.2 (hr ▸ hd)
    by_cases hdeg5_ge3 : 3 ≤ gateRefCount C w
    · exact im02_case_2_3_4_1 hk2 hn hstd hmin hv1_in.1 hv1_in.2 hv1_cov hwin hr6_w hdeg5_ge3
    · have hdeg5_eq2 : gateRefCount C w = 2 := by omega
      have hv6_w : v₆ ∈ gateConsumers C w := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr6_w⟩
      obtain ⟨v₇, h67, hv7_w, hcov5⟩ := extract_deg2_other hv6_w hdeg5_eq2
      have hv6_nx1 : v₆ ∉ gateConsumers C x₁ := fun hm =>
        lexMinSD_no_triangle (by omega) h2d hmin hx1_lt v₁.isLt v₆.isLt hr1_1 ⟨(Finset.mem_filter.mp hm).2, hvc ▸ hr6_1⟩
      have hv6_nx2 : v₆ ∉ gateConsumers C x₂ := fun hm =>
        lexMinSD_no_triangle (by omega) h2d hmin hx2_lt v₁.isLt v₆.isLt hr1_2 ⟨(Finset.mem_filter.mp hm).2, hvc ▸ hr6_1⟩
      have hw_ne1 : w ≠ x₁ := fun h => hv6_nx1 (h ▸ hv6_w); have hw_ne2 : w ≠ x₂ := fun h => hv6_nx2 (h ▸ hv6_w)
      have h71 : v₇ ≠ v₁ := fun h => by
        have hr1_w : gateReads (C.gates[v₁.val]'v₁.isLt) w := h ▸ (Finset.mem_filter.mp hv7_w).2
        rcases gateReads_eq_or_eq hne hr1_1 hr1_2 hr1_w with e | e
        · exact hw_ne1 e
        · exact hw_ne2 e
      have h7_in_pair : ∀ (v : Fin C.gates.length), v ∈ gateConsumers C w →
          ∀ (xa : Nat), xa < n → w ≠ xa → v ∈ gateConsumers C xa →
          (C.gates[v.val]'v.isLt).lhs < C.varCount ∧ (C.gates[v.val]'v.isLt).rhs < C.varCount := by
        intro v hvw xa hxa hne_wa hva
        have hrw := (Finset.mem_filter.mp hvw).2; have hra := (Finset.mem_filter.mp hva).2
        rcases hrw with hl | hr <;> rcases hra with a | a
        · exact absurd (hl.symm.trans a) hne_wa
        · exact ⟨by omega, by omega⟩
        · exact ⟨by omega, by omega⟩
        · exact absurd (hr.symm.trans a) hne_wa
      by_cases h7m : v₇ = v₂ ∨ v₇ = v₃ ∨ v₇ = v₄ ∨ v₇ = v₅
      · exact hdispatch_v7 v₇ (fun hm => by
          rcases hm with hm | hm | hm | hm
          · exact h7_in_pair v₇ hv7_w x₁ hx1_lt hw_ne1 (hm ▸ hv2_1)
          · exact h7_in_pair v₇ hv7_w x₁ hx1_lt hw_ne1 (hm ▸ hv3_1)
          · exact h7_in_pair v₇ hv7_w x₂ hx2_lt hw_ne2 (hm ▸ hv4_2)
          · exact h7_in_pair v₇ hv7_w x₂ hx2_lt hw_ne2 (hm ▸ hv5_2)) h7m
      push Not at h7m
      have hv7_disj : v₇ ∉ ({v₁, v₂, v₃, v₄, v₅, v₆} : Finset _) := by
        simp [h71, h7m.1, h7m.2.1, h7m.2.2.1, h7m.2.2.2, h67.symm]
      exact im02_case_2_3_core hk2 hn hstd hmin hv1_in.1 hv1_in.2 hne hr1_1 hr1_2
        h12 h13 h23 h14 h15 h45 hcov1 hcov2 h24 h25 h34 h35 hv1_cov hw_ne hr6_w
        (.var w hwin rfl hdeg5_eq2 v₇ hcov5 hv7_disj)
  · -- **Cases 2.3.2 & 2.3.3**: `w = C.varCount + v₇` is a gate of max depth `D` (`input-only` AND `deg(v₇) = 1`)!
    let v₇ : Fin C.gates.length := ⟨w - C.varCount, by omega⟩
    have hw_eq : w = C.varCount + v₇.val := by dsimp only [v₇]; omega
    have h7_info := hksib v₇.val v₇.isLt (by
      have hv6_val : k₆ = v₆.val := congrArg Fin.val hk6_eq
      subst hv6_val; exact hw_eq ▸ hr6_w)
    have h7_D : gateDistToOut C v₇.val = D := h7_info.1
    have hv7_in : (C.gates[v₇.val]'v₇.isLt).lhs < C.varCount ∧ (C.gates[v₇.val]'v₇.isLt).rhs < C.varCount := h7_info.2
    have hv7_deg1 := hall_deg1 v₇ h7_D
    have hv6_7 : v₆ ∈ gateConsumers C (C.varCount + v₇.val) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_eq ▸ hr6_w⟩
    have hv7_cov : gateConsumers C (C.varCount + v₇.val) = {v₆} := by
      obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp (by rw [card_gateConsumers_eq_gateRefCount]; exact hv7_deg1)
      have h6u : v₆ = u := Finset.mem_singleton.mp (hu_eq ▸ hv6_7); exact h6u ▸ hu_eq
    by_cases h7m : v₇ = v₂ ∨ v₇ = v₃ ∨ v₇ = v₄ ∨ v₇ = v₅
    · exact hdispatch_v7 v₇ (fun _ => hv7_in) h7m
    push Not at h7m; have h71 : v₇ ≠ v₁ := fun h => hw_ne (hw_eq.trans (congrArg (C.varCount + ·) (congrArg Fin.val h)))
    have h76 : v₇ ≠ v₆ := fun h => by have := gate_lt_of_reads hwf (hw_eq ▸ hr6_w); omega
    have hv7_disj : v₇ ∉ ({v₁, v₂, v₃, v₄, v₅, v₆} : Finset _) := by
      simp [h71, h7m.1, h7m.2.1, h7m.2.2.1, h7m.2.2.2, h76]
    exact im02_case_2_3_core hk2 hn hstd hmin hv1_in.1 hv1_in.2 hne hr1_1 hr1_2
      h12 h13 h23 h14 h15 h45 hcov1 hcov2 h24 h25 h34 h35 hv1_cov hw_ne hr6_w
      (.gate v₇ hw_eq hv7_in.1 hv7_in.2 hv7_cov hv7_disj)

/-! ## Section 3: Complete Case 4 Analysis (`deg(x₁) = 2` and `deg(x₂) = 2`) -/

/-- **Case 4.1 (`im02_case_4_1`):** If an input-only gate `v₁` reads `x₁ ≠ x₂` with
`deg(x₁) = deg(x₂) = 2` and `2 ≤ deg(v₁)`, fixing `x₁` to block `v₁` eliminates `4` ND gates and
yields `1` bonus degenerate variable `x₂` (`ΔSD ≥ 5`). -/
theorem im02_case_4_1 {n k : Nat} {f : Word → Bool}
    (hk2 : 2 ≤ k) (hkn : k + 2 ≤ n) (hstd : IsStronglyTwoDependent n k f) {C : B2Circuit} (hmin : LexMinSD n f C)
    {v₁ : Fin C.gates.length} (hl : (C.gates[v₁.val]'v₁.isLt).lhs < C.varCount)
    (hr : (C.gates[v₁.val]'v₁.isLt).rhs < C.varCount) {x₁ x₂ : Nat} (hne : x₁ ≠ x₂)
    (hr1 : gateReads (C.gates[v₁.val]'v₁.isLt) x₁) (hr2 : gateReads (C.gates[v₁.val]'v₁.isLt) x₂)
    (hdeg1 : gateRefCount C x₁ = 2) (hdeg2 : gateRefCount C x₂ = 2)
    (hv1_deg : 2 ≤ gateRefCount C (C.varCount + v₁.val)) :
    IM02Step n f C := by
  classical
  have hwf := hmin.1.1; have hvc := hmin.1.2.1; have hu := hmin.1.2.2.1; have hred := lexMinSD_reduced hmin
  have h2d := isStronglyTwoDependent_twoDep (by omega) hstd
  have hx1_lt : x₁ < n := by rcases hr1 with rfl | rfl <;> omega
  have hx2_lt : x₂ < n := by rcases hr2 with rfl | rfl <;> omega
  have hp1 := inputGate_props hk2 hkn hstd hmin v₁.isLt hl hr
  have hv1_1 : v₁ ∈ gateConsumers C x₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr1⟩
  have hv1_2 : v₁ ∈ gateConsumers C x₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr2⟩
  obtain ⟨v₂, h12, hv2_1, hcov1⟩ := extract_deg2_other hv1_1 hdeg1
  obtain ⟨v₃, h13, _, hcov2⟩ := extract_deg2_other hv1_2 hdeg2
  have h23 := twoDep_deg2_pair_distinct (by omega) h2d hmin hx1_lt hx2_lt hne h12 hcov1 hcov2
  have hc_v1 : 1 < (gateConsumers C (C.varCount + v₁.val)).card := by rw [card_gateConsumers_eq_gateRefCount]; omega
  obtain ⟨v₄, hv₄, u₁, hu₁, h4u⟩ := Finset.one_lt_card.mp hc_v1
  have hno_tri : ∀ u ∈ gateConsumers C (C.varCount + v₁.val),
      u ∉ gateConsumers C x₁ ∧ u ∉ gateConsumers C x₂ := fun u hu' =>
    ⟨fun hm => lexMinSD_no_triangle (by omega) h2d hmin hx1_lt v₁.isLt u.isLt hr1
        ⟨(Finset.mem_filter.mp hm).2, hvc ▸ (Finset.mem_filter.mp hu').2⟩,
     fun hm => lexMinSD_no_triangle (by omega) h2d hmin hx2_lt v₁.isLt u.isLt hr2
        ⟨(Finset.mem_filter.mp hm).2, hvc ▸ (Finset.mem_filter.mp hu').2⟩⟩
  let R : Finset (Fin C.gates.length) := {v₁, v₂, v₄, u₁}; have hRcard : R.card = 4 := card_finset4
    ⟨h12, fun h => (hno_tri v₄ hv₄).1 (h ▸ hv1_1), fun h => (hno_tri u₁ hu₁).1 (h ▸ hv1_1)⟩
    ⟨fun h => (hno_tri v₄ hv₄).1 (h ▸ hv2_1), fun h => (hno_tri u₁ hu₁).1 (h ▸ hv2_1)⟩ h4u
  let x2F : Fin C.varCount := ⟨x₂, hvc ▸ hx2_lt⟩; let b := gateBlockVal (C.gates[v₁.val]'v₁.isLt) x₁
  have hpx := propWire_set_self C (hvc ▸ hx1_lt) b
  have hpv1 := propWire_eq_gateBlockOut_of_blockVal hwf hred hu _ v₁.isLt hr1 hpx
  apply im02Step_of_one hx1_lt
  obtain ⟨E, hval, hsd⟩ := elim_one_var_no_dead (by omega) hmin hx1_lt b R {x2F}
    (fun j hj => by
      simp only [R, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with hj | hj | hj | hj <;> rw [hj]
      · exact Or.inl (by rw [hpv1]; rfl)
      · exact Or.inr (propWire_input_isSome_of_reads _ (Finset.mem_filter.mp hv2_1).2 (by rw [hpx]; rfl))
      · exact Or.inr (propWire_input_isSome_of_reads _ (Finset.mem_filter.mp hv₄).2 (by rw [hpv1]; rfl))
      · exact Or.inr (propWire_input_isSome_of_reads _ (Finset.mem_filter.mp hu₁).2 (by rw [hpv1]; rfl)))
    (fun j hj => by
      simp only [R, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with hj | hj | hj | hj <;> rw [hj]
      · exact gate_reading_deg_ge_two_var_is_ND hk2 (by omega) hstd hmin (hvc ▸ hx1_lt) (by omega) v₁.isLt hr1
      · exact gate_reading_deg_ge_two_var_is_ND hk2 (by omega) hstd hmin (hvc ▸ hx1_lt) (by omega) v₂.isLt
          (Finset.mem_filter.mp hv2_1).2
      · exact hp1.2.2.2 v₄ hv₄
      · exact hp1.2.2.2 u₁ hu₁)
    (fun v hv => by simp only [Finset.mem_singleton] at hv; subst hv; exact ⟨hne.symm, by dsimp [x2F]; omega⟩)
    (fun v hv j hjR hrj => by
      simp only [Finset.mem_singleton] at hv; subst hv; simp only [R, Finset.mem_insert, Finset.mem_singleton] at hjR
      rcases hjR with hjR | hjR | hjR | hjR
      · rw [hjR, hpv1]; rfl
      · exfalso; subst hjR
        have hm : j ∈ gateConsumers C x₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrj⟩
        rw [hcov2] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h
        · exact h12 h.symm
        · exact h23 h
      · subst hjR
        exact absurd (show j ∈ gateConsumers C x₂ from Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrj⟩) (hno_tri j hv₄).2
      · subst hjR
        exact absurd (show j ∈ gateConsumers C x₂ from Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrj⟩)
          (hno_tri j hu₁).2)
    (fun v hv => by simp only [Finset.mem_singleton] at hv; subst hv; exact bonus_deg2_drop hcov2 (by simp [R]))
    (by omega)
  exact ⟨b, E, hval, by rw [hRcard, Finset.card_singleton] at hsd; omega⟩

/-- **Case 4.2 (`im02_case_4_2`):** An input-only gate `v₁` (`deg(x₁) = deg(x₂) = 2`) cannot share
its consumer `v₄` with the sibling input-only gate `v₂ ∈ OUT(x₁) \ {v₁}`. -/
theorem im02_case_4_2 {n k : Nat} {f : Word → Bool}
    (hk2 : 2 ≤ k) (hn1 : 2 * k + 4 ≤ n) (hstd : IsStronglyTwoDependent n k f) {C : B2Circuit} (hmin : LexMinSD n f C)
    {v₁ v₂ : Fin C.gates.length} (h12 : v₁ ≠ v₂) (hl1 : (C.gates[v₁.val]'v₁.isLt).lhs < C.varCount)
    (hr1 : (C.gates[v₁.val]'v₁.isLt).rhs < C.varCount) (hl2 : (C.gates[v₂.val]'v₂.isLt).lhs < C.varCount)
    (hr2 : (C.gates[v₂.val]'v₂.isLt).rhs < C.varCount) {x₁ x₂ : Nat} (hne : x₁ ≠ x₂)
    (hr1_1 : gateReads (C.gates[v₁.val]'v₁.isLt) x₁) (hr1_2 : gateReads (C.gates[v₁.val]'v₁.isLt) x₂)
    (hcov1 : gateConsumers C x₁ = {v₁, v₂})
    (hdeg2 : gateRefCount C x₂ = 2) : False := by
  classical
  have hwf := hmin.1.1; have hvc := hmin.1.2.1; have hu := hmin.1.2.2.1; have hred := lexMinSD_reduced hmin
  have h2d := isStronglyTwoDependent_twoDep (by omega) hstd
  have hx1_lt : x₁ < n := by rcases hr1_1 with rfl | rfl <;> omega
  have hx2_lt : x₂ < n := by rcases hr1_2 with rfl | rfl <;> omega
  have hv2_1 := (Finset.mem_filter.mp (show v₂ ∈ gateConsumers C x₁ by rw [hcov1]; simp)).2
  have hdeg1 : gateRefCount C x₁ = 2 := by rw [← card_gateConsumers_eq_gateRefCount, hcov1, Finset.card_pair h12]
  have hv2_ne_lr := (hred v₂.val v₂.isLt).2.1
  let x_i : Nat := if (C.gates[v₂.val]'v₂.isLt).lhs = x₁ then (C.gates[v₂.val]'v₂.isLt).rhs
    else (C.gates[v₂.val]'v₂.isLt).lhs
  have hxi_lt : x_i < C.varCount := by dsimp only [x_i]; split_ifs <;> omega
  have hxi_ne1 : x_i ≠ x₁ := by
    dsimp only [x_i]; split_ifs with h
    · intro heq; exact hv2_ne_lr (h.trans heq.symm)
    · exact h
  have hxi_r2 : gateReads (C.gates[v₂.val]'v₂.isLt) x_i := by
    dsimp only [x_i]; split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hp2 := inputGate_props hk2 (by omega) hstd hmin v₂.isLt hl2 hr2
  have hxi_deg : 2 ≤ gateRefCount C x_i := by
    dsimp only [x_i]; split_ifs
    · exact hp2.1.2
    · exact hp2.1.1
  have hxi_ne2 : x_i ≠ x₂ := by
    intro h; rw [h] at hxi_r2; have hv1_2 : v₁ ∈ gateConsumers C x₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr1_2⟩
    have hv2_2 : v₂ ∈ gateConsumers C x₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxi_r2⟩
    obtain ⟨v₃, _, _, hcov2⟩ := extract_deg2_other hv1_2 hdeg2
    have h23 := twoDep_deg2_pair_distinct (by omega) h2d hmin hx1_lt hx2_lt hne h12 hcov1 hcov2
    rw [hcov2] at hv2_2; simp only [Finset.mem_insert, Finset.mem_singleton] at hv2_2
    rcases hv2_2 with h' | h'
    · exact h12 h'.symm
    · exact h23 h'
  let θ_blk : PartialAssign C.varCount :=
    ((PartialAssign.empty C.varCount).set ⟨x₂, hvc ▸ hx2_lt⟩ (gateBlockVal (C.gates[v₁.val]'v₁.isLt) x₂)).set
      ⟨x_i, hxi_lt⟩ (gateBlockVal (C.gates[v₂.val]'v₂.isLt) x_i)
  have hcnt : θ_blk.fixedCount + 2 * k ≤ n := by
    have := fixedCount_set_set_empty (⟨x₂, hvc ▸ hx2_lt⟩ : Fin C.varCount) ⟨x_i, hxi_lt⟩
      (gateBlockVal (C.gates[v₁.val]'v₁.isLt) x₂) (gateBlockVal (C.gates[v₂.val]'v₂.isLt) x_i)
    dsimp only [θ_blk]; omega
  have hθ_nd : ∀ y ∈ degVarFinset C, θ_blk y = none :=
    set2_deg_none hred (x := ⟨x₂, hvc ▸ hx2_lt⟩) (y := ⟨x_i, hxi_lt⟩) (by dsimp only; omega) hxi_deg _ _
  have hx1_free : θ_blk ⟨x₁, hvc ▸ hx1_lt⟩ = none := by
    have h12' : (⟨x₁, hvc ▸ hx1_lt⟩ : Fin C.varCount) ≠ ⟨x₂, hvc ▸ hx2_lt⟩ := fun h => hne (congrArg Fin.val h)
    have h1i' : (⟨x₁, hvc ▸ hx1_lt⟩ : Fin C.varCount) ≠ ⟨x_i, hxi_lt⟩ := fun h => hxi_ne1 (congrArg Fin.val h).symm
    simp [θ_blk, PartialAssign.set, PartialAssign.empty, h12', h1i']
  have hp_x2 : propWire C θ_blk x₂ = some (gateBlockVal (C.gates[v₁.val]'v₁.isLt) x₂) := by
    unfold propWire; simp [hvc ▸ hx2_lt, θ_blk, PartialAssign.set,
      show (⟨x₂, hvc ▸ hx2_lt⟩ : Fin C.varCount) ≠ ⟨x_i, hxi_lt⟩ from fun h => hxi_ne2 (congrArg Fin.val h).symm]
  have hp_xi : propWire C θ_blk x_i = some (gateBlockVal (C.gates[v₂.val]'v₂.isLt) x_i) := by
    unfold propWire; simp [hxi_lt, θ_blk, PartialAssign.set]
  have hpv1 := propWire_eq_gateBlockOut_of_blockVal hwf hred hu θ_blk v₁.isLt hr1_2 hp_x2
  have hpv2 := propWire_eq_gateBlockOut_of_blockVal hwf hred hu θ_blk v₂.isLt hxi_r2 hp_xi
  obtain ⟨_, _, _, _, j, hj, _⟩ := exists_nd_consumer_of_closed_set hk2 (by omega) hstd hmin θ_blk hcnt hθ_nd
    hx1_free (by dsimp only; omega) ∅ (fun _ h => by cases h) (fun m hrm _ => by
      have hm : m ∈ gateConsumers C x₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrm⟩
      rw [hcov1] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl
      · exact Or.inl (by rw [hpv1]; rfl)
      · exact Or.inl (by rw [hpv2]; rfl))
  exact Finset.notMem_empty j hj

/-- **Case 4.3 (`im02_case_4_3`):** If `v₁` (`deg(x₁) = deg(x₂) = 2`) has unique consumer `v₄`
whose other input is an input variable `x₃`, fixing `x₃` to block `v₄` yields `IM02Step n f C`
(`R = {v₁, v₄, u₂}` with `v₁` dead, `Bonus = {x₁, x₂}`, `ΔSD ≥ 5`). -/
theorem im02_case_4_3 {n k : Nat} {f : Word → Bool}
    (hk2 : 2 ≤ k) (hn1 : 2 * k + 4 ≤ n) (hstd : IsStronglyTwoDependent n k f) {C : B2Circuit} (hmin : LexMinSD n f C)
    {v₁ v₄ : Fin C.gates.length} (hl1 : (C.gates[v₁.val]'v₁.isLt).lhs < C.varCount)
    (hr1 : (C.gates[v₁.val]'v₁.isLt).rhs < C.varCount) {x₁ x₂ x₃ : Nat} (hne12 : x₁ ≠ x₂)
    (hr1_1 : gateReads (C.gates[v₁.val]'v₁.isLt) x₁) (hr1_2 : gateReads (C.gates[v₁.val]'v₁.isLt) x₂)
    (hdeg1 : gateRefCount C x₁ = 2) (hdeg2 : gateRefCount C x₂ = 2)
    (hv1_cov : gateConsumers C (C.varCount + v₁.val) = {v₄})
    (hx3_lt : x₃ < C.varCount) (hr4_x3 : gateReads (C.gates[v₄.val]'v₄.isLt) x₃) :
    IM02Step n f C := by
  classical
  have hwf := hmin.1.1; have hvc := hmin.1.2.1; have hu := hmin.1.2.2.1; have hred := lexMinSD_reduced hmin
  have h2d := isStronglyTwoDependent_twoDep (by omega) hstd
  have hx1_lt : x₁ < n := by rcases hr1_1 with rfl | rfl <;> omega
  have hx2_lt : x₂ < n := by rcases hr1_2 with rfl | rfl <;> omega
  have hp1 := inputGate_props hk2 (by omega) hstd hmin v₁.isLt hl1 hr1
  have hv4_in : v₄ ∈ gateConsumers C (C.varCount + v₁.val) := by rw [hv1_cov]; simp
  have hv4_nd : IsNDGate C v₄.val v₄.isLt := hp1.2.2.2 v₄ hv4_in
  have hx3_deg : 2 ≤ gateRefCount C x₃ := by
    by_contra hlt; push Not at hlt
    have hd : IsDegVar C x₃ := ⟨hx3_lt, by omega⟩
    rcases hr4_x3 with hl | hr
    · exact hv4_nd.1 (hl ▸ hd)
    · exact hv4_nd.2 (hr ▸ hd)
  have hx3_ne1 : x₃ ≠ x₁ := fun h =>
    lexMinSD_no_triangle (by omega) h2d hmin hx1_lt v₁.isLt v₄.isLt hr1_1
      ⟨h ▸ hr4_x3, hvc ▸ (Finset.mem_filter.mp hv4_in).2⟩
  have hx3_ne2 : x₃ ≠ x₂ := fun h =>
    lexMinSD_no_triangle (by omega) h2d hmin hx2_lt v₁.isLt v₄.isLt hr1_2
      ⟨h ▸ hr4_x3, hvc ▸ (Finset.mem_filter.mp hv4_in).2⟩
  have hv4_x3 : v₄ ∈ gateConsumers C x₃ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr4_x3⟩
  obtain ⟨u₂, hu2_er⟩ := Finset.card_pos.mp
    (by rw [Finset.card_erase_of_mem hv4_x3, card_gateConsumers_eq_gateRefCount]; omega)
  have hu2_ne4 : u₂ ≠ v₄ := (Finset.mem_erase.mp hu2_er).1
  have hu2_x3 : u₂ ∈ gateConsumers C x₃ := Finset.mem_of_mem_erase hu2_er
  have hu2_ne1 : u₂ ≠ v₁ := by
    intro h; subst h; rcases (Finset.mem_filter.mp hu2_x3).2 with hl | hr
    · rcases hr1_1 with h1 | h1 <;> rcases hr1_2 with h2 | h2 <;> omega
    · rcases hr1_1 with h1 | h1 <;> rcases hr1_2 with h2 | h2 <;> omega
  have hv4_ne1 : v₄ ≠ v₁ := fun h => by
    have hlt := gate_lt_of_reads hwf (Finset.mem_filter.mp hv4_in).2; omega
  have hu2_nx : ∀ (xa xb : Nat), xa ≠ xb → xa < n → xb < n → x₃ ≠ xa → x₃ ≠ xb →
      gateReads (C.gates[v₁.val]'v₁.isLt) xa → gateReads (C.gates[v₁.val]'v₁.isLt) xb →
      gateRefCount C xa = 2 → gateRefCount C xb = 2 →
      ¬ gateReads (C.gates[u₂.val]'u₂.isLt) xa := by
    intro xa xb hab hxa hxb h3a h3b hra hrb hda hdb hu2a
    have hv1_a : v₁ ∈ gateConsumers C xa := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hra⟩
    have hu2_a : u₂ ∈ gateConsumers C xa := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu2a⟩
    have hcov_a : gateConsumers C xa = {v₁, u₂} := by
      have hsub : ({v₁, u₂} : Finset _) ⊆ gateConsumers C xa := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl <;> assumption
      exact (Finset.eq_of_subset_of_card_le hsub
        (by rw [card_gateConsumers_eq_gateRefCount, hda, Finset.card_pair hu2_ne1.symm])).symm
    let θ_b : PartialAssign C.varCount :=
      ((PartialAssign.empty C.varCount).set ⟨xb, hvc ▸ hxb⟩ (gateBlockVal (C.gates[v₁.val]'v₁.isLt) xb)).set
        ⟨x₃, hx3_lt⟩ (gateBlockVal (C.gates[u₂.val]'u₂.isLt) x₃)
    have hcnt : θ_b.fixedCount + 2 * k ≤ n := by
      have := fixedCount_set_set_empty (⟨xb, hvc ▸ hxb⟩ : Fin C.varCount) ⟨x₃, hx3_lt⟩
        (gateBlockVal (C.gates[v₁.val]'v₁.isLt) xb) (gateBlockVal (C.gates[u₂.val]'u₂.isLt) x₃)
      dsimp only [θ_b]; omega
    have hθ_nd : ∀ y ∈ degVarFinset C, θ_b y = none :=
      set2_deg_none hred (x := ⟨xb, hvc ▸ hxb⟩) (y := ⟨x₃, hx3_lt⟩) (by dsimp only; omega) hx3_deg _ _
    have hxa_free : θ_b ⟨xa, hvc ▸ hxa⟩ = none := by
      have h1 : (⟨xa, hvc ▸ hxa⟩ : Fin C.varCount) ≠ ⟨xb, hvc ▸ hxb⟩ := fun h => hab (congrArg Fin.val h)
      have h2 : (⟨xa, hvc ▸ hxa⟩ : Fin C.varCount) ≠ ⟨x₃, hx3_lt⟩ := fun h => h3a (congrArg Fin.val h).symm
      simp [θ_b, PartialAssign.set, PartialAssign.empty, h1, h2]
    have hpb : propWire C θ_b xb = some (gateBlockVal (C.gates[v₁.val]'v₁.isLt) xb) := by
      unfold propWire; simp [hvc ▸ hxb, θ_b, PartialAssign.set,
        show (⟨xb, hvc ▸ hxb⟩ : Fin C.varCount) ≠ ⟨x₃, hx3_lt⟩ from fun h => h3b (congrArg Fin.val h).symm]
    have hp3 : propWire C θ_b x₃ = some (gateBlockVal (C.gates[u₂.val]'u₂.isLt) x₃) := by
      unfold propWire; simp [hx3_lt, θ_b, PartialAssign.set]
    have hpv1 := propWire_eq_gateBlockOut_of_blockVal hwf hred hu θ_b v₁.isLt hrb hpb
    have hpu2 := propWire_eq_gateBlockOut_of_blockVal hwf hred hu θ_b u₂.isLt (Finset.mem_filter.mp hu2_x3).2 hp3
    obtain ⟨_, _, _, _, j, hj, _⟩ := exists_nd_consumer_of_closed_set hk2 (by omega) hstd hmin θ_b hcnt hθ_nd
      hxa_free (by dsimp only; omega) ∅ (fun _ h => by cases h) (fun m hrm _ => by
        have hm : m ∈ gateConsumers C xa := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrm⟩
        rw [hcov_a] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl
        · exact Or.inl (by rw [hpv1]; rfl)
        · exact Or.inl (by rw [hpu2]; rfl))
    exact Finset.notMem_empty j hj
  have hu2_nx1 := hu2_nx x₁ x₂ hne12 hx1_lt hx2_lt hx3_ne1 hx3_ne2 hr1_1 hr1_2 hdeg1 hdeg2
  have hu2_nx2 := hu2_nx x₂ x₁ hne12.symm hx2_lt hx1_lt hx3_ne2 hx3_ne1 hr1_2 hr1_1 hdeg2 hdeg1
  have hv4_nx1 : ¬ gateReads (C.gates[v₄.val]'v₄.isLt) x₁ := fun h =>
    lexMinSD_no_triangle (by omega) h2d hmin hx1_lt v₁.isLt v₄.isLt hr1_1 ⟨h, hvc ▸ (Finset.mem_filter.mp hv4_in).2⟩
  have hv4_nx2 : ¬ gateReads (C.gates[v₄.val]'v₄.isLt) x₂ := fun h =>
    lexMinSD_no_triangle (by omega) h2d hmin hx2_lt v₁.isLt v₄.isLt hr1_2 ⟨h, hvc ▸ (Finset.mem_filter.mp hv4_in).2⟩
  let R : Finset (Fin C.gates.length) := {v₁, v₄, u₂}
  have hRcard : R.card = 3 := by
    dsimp only [R]
    rw [Finset.card_insert_of_notMem (by simp [hv4_ne1.symm, hu2_ne1.symm]),
      Finset.card_insert_of_notMem (by simp [hu2_ne4.symm]), Finset.card_singleton]
  let x1F : Fin C.varCount := ⟨x₁, hvc ▸ hx1_lt⟩; let x2F : Fin C.varCount := ⟨x₂, hvc ▸ hx2_lt⟩
  let Bonus : Finset (Fin C.varCount) := {x1F, x2F}
  have hBcard : Bonus.card = 2 := Finset.card_pair (fun h => hne12 (congrArg Fin.val h))
  let b := gateBlockVal (C.gates[v₄.val]'v₄.isLt) x₃; let θx := (PartialAssign.empty C.varCount).set ⟨x₃, hx3_lt⟩ b
  have hpx3 := propWire_set_self C hx3_lt b
  have hpv4 := propWire_eq_gateBlockOut_of_blockVal hwf hred hu θx v₄.isLt hr4_x3 hpx3
  have hdead : DeadGatesValid C θx R := by
    intro j hjR hpj hpl hpr; simp only [R, Finset.mem_insert, Finset.mem_singleton] at hjR
    rcases hjR with hj | hj | hj
    · rw [hj]; refine ⟨hp1.2.1, fun u hu_r => ?_⟩
      have hu4 : u = v₄ := by
        have hm : u ∈ gateConsumers C (C.varCount + v₁.val) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_r⟩
        rw [hv1_cov] at hm; exact Finset.mem_singleton.mp hm
      subst hu4; exact ⟨by simp [R], by rw [hpv4]; rfl⟩
    · rw [hj, hpv4] at hpj; cases hpj
    · rw [hj] at hpl hpr
      exact (false_of_reads_some_none (Finset.mem_filter.mp hu2_x3).2 hpx3 hpl hpr).elim
  have hv1_dead_pins : propWire C θx (C.gates[v₁.val]'v₁.isLt).lhs = none ∧
      propWire C θx (C.gates[v₁.val]'v₁.isLt).rhs = none := by
    constructor
    · unfold propWire; simp only [hl1, ↓reduceDIte]
      have hne_l : (⟨(C.gates[v₁.val]'v₁.isLt).lhs, hl1⟩ : Fin C.varCount) ≠ ⟨x₃, hx3_lt⟩ := by
        intro heq; have hv := congrArg Fin.val heq; dsimp only at hv
        rcases hr1_1 with h1 | h1 <;> rcases hr1_2 with h2 | h2 <;> omega
      simp [θx, PartialAssign.set, PartialAssign.empty, hne_l]
    · unfold propWire; simp only [hr1, ↓reduceDIte]
      have hne_r : (⟨(C.gates[v₁.val]'v₁.isLt).rhs, hr1⟩ : Fin C.varCount) ≠ ⟨x₃, hx3_lt⟩ := by
        intro heq; have hv := congrArg Fin.val heq; dsimp only at hv
        rcases hr1_1 with h1 | h1 <;> rcases hr1_2 with h2 | h2 <;> omega
      simp [θx, PartialAssign.set, PartialAssign.empty, hne_r]
  apply im02Step_of_one (show x₃ < n by omega)
  obtain ⟨E, hval, hsd⟩ := elim_one_var (by omega) hmin (show x₃ < n by omega) b R Bonus hdead
    (fun j hj => by
      simp only [R, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with hj | hj | hj <;> rw [hj]
      · exact gate_reading_deg_ge_two_var_is_ND hk2 (by omega) hstd hmin (hvc ▸ hx1_lt) (by omega) v₁.isLt hr1_1
      · exact hv4_nd
      · exact gate_reading_deg_ge_two_var_is_ND hk2 (by omega) hstd hmin hx3_lt hx3_deg u₂.isLt
          (Finset.mem_filter.mp hu2_x3).2)
    (fun v hv => by
      simp only [Bonus, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact ⟨hx3_ne1.symm, by dsimp [x1F]; omega⟩
      · exact ⟨hx3_ne2.symm, by dsimp [x2F]; omega⟩)
    (fun v hv j hjR hrj => by
      simp only [Bonus, Finset.mem_insert, Finset.mem_singleton] at hv
      simp only [R, Finset.mem_insert, Finset.mem_singleton] at hjR
      rcases hv with rfl | rfl <;> rcases hjR with hjR | hjR | hjR
      · rw [hjR]; exact Or.inr hv1_dead_pins
      · rw [hjR] at hrj; exact absurd hrj hv4_nx1
      · rw [hjR] at hrj; exact absurd hrj hu2_nx1
      · rw [hjR]; exact Or.inr hv1_dead_pins
      · rw [hjR] at hrj; exact absurd hrj hv4_nx2
      · rw [hjR] at hrj; exact absurd hrj hu2_nx2)
    (fun v hv => by
      simp only [Bonus, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact bonus_deg2_drop_mem hdeg1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr1_1⟩) (by simp [R])
      · exact bonus_deg2_drop_mem hdeg2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr1_2⟩) (by simp [R]))
    hx3_deg
  exact ⟨b, E, hval, by rw [hRcard, hBcard] at hsd; omega⟩

/-- **One-Sided Core for Case `4.4.3` (`im02_case_4_4_one_side`):**
Given the symmetric `Case 4.4` configuration (`v₁ → v₄ ← v₅`, `v₄ → v₁₀`, `v₁..v₇` pairwise
distinct, `deg(x₁)=deg(x₂)=deg(x₄)=deg(x₅)=2`, `deg(v₁)=deg(v₅)=1`, and neither `4.4.1` nor
`4.4.2` holds on either side), either `IM02Step n f C` holds (via Cases `4.4.3.1`, `4.4.3.2`,
tight `4.4.3.3` with `8 + 2 = 10 = 5 · 2`, or `4.4.3.4`), OR `v₁₀` lies in
`ndConsumers v₂ ∪ ndConsumers v₃` (discharged by calling the symmetric right-hand side in
`Case 4.4.3.5`). -/
theorem im02_case_4_4_one_side {n k : Nat} {f : Word → Bool}
    (hk2 : 2 ≤ k) (hn : 2 * k + 5 ≤ n) (hstd : IsStronglyTwoDependent n k f) {C : B2Circuit} (hmin : LexMinSD n f C)
    {v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₁₀ : Fin C.gates.length} {x₁ x₂ x₄ x₅ : Nat}
    (hl1 : (C.gates[v₁.val]'v₁.isLt).lhs < C.varCount) (hr1 : (C.gates[v₁.val]'v₁.isLt).rhs < C.varCount)
    (hl5 : (C.gates[v₅.val]'v₅.isLt).lhs < C.varCount) (hr5 : (C.gates[v₅.val]'v₅.isLt).rhs < C.varCount)
    (hne12 : x₁ ≠ x₂) (hne45 : x₄ ≠ x₅)
    (hr1_1 : gateReads (C.gates[v₁.val]'v₁.isLt) x₁) (hr1_2 : gateReads (C.gates[v₁.val]'v₁.isLt) x₂)
    (hr5_4 : gateReads (C.gates[v₅.val]'v₅.isLt) x₄) (hr5_5 : gateReads (C.gates[v₅.val]'v₅.isLt) x₅)
    (hcov1 : gateConsumers C x₁ = {v₁, v₂}) (hcov2 : gateConsumers C x₂ = {v₁, v₃})
    (hcov4 : gateConsumers C x₄ = {v₅, v₆}) (hcov5 : gateConsumers C x₅ = {v₅, v₇})
    (hv1_cov : gateConsumers C (C.varCount + v₁.val) = {v₄}) (hv5_cov : gateConsumers C (C.varCount + v₅.val) = {v₄})
    (hv10_in : v₁₀ ∈ gateConsumers C (C.varCount + v₄.val))
    (hdist7 : ({v₁, v₂, v₃, v₄, v₅, v₆, v₇} : Finset (Fin C.gates.length)).card = 7)
    (hno441_1 : gateBlockVal (C.gates[v₁.val]'v₁.isLt) x₁ ≠ gateBlockVal (C.gates[v₂.val]'v₂.isLt) x₁)
    (hno441_2 : gateBlockVal (C.gates[v₁.val]'v₁.isLt) x₂ ≠ gateBlockVal (C.gates[v₃.val]'v₃.isLt) x₂)
    (hno441_4 : gateBlockVal (C.gates[v₅.val]'v₅.isLt) x₄ ≠ gateBlockVal (C.gates[v₆.val]'v₆.isLt) x₄)
    (hno441_5 : gateBlockVal (C.gates[v₅.val]'v₅.isLt) x₅ ≠ gateBlockVal (C.gates[v₇.val]'v₇.isLt) x₅)
    (hno442_1 : gateBlockOut (C.gates[v₁.val]'v₁.isLt) ≠ gateBlockVal (C.gates[v₄.val]'v₄.isLt) (C.varCount + v₁.val))
    (hno442_5 : gateBlockOut (C.gates[v₅.val]'v₅.isLt) ≠ gateBlockVal (C.gates[v₄.val]'v₄.isLt) (C.varCount + v₅.val)) :
    IM02Step n f C ∨
      v₁₀ ∈ ndConsumers C (C.varCount + v₂.val) ∪ ndConsumers C (C.varCount + v₃.val) := by
  classical
  have hwf := hmin.1.1; have hvc := hmin.1.2.1; have hu := hmin.1.2.2.1; have hred := lexMinSD_reduced hmin
  have h2d := isStronglyTwoDependent_twoDep (by omega) hstd
  have hx1_lt : x₁ < n := by rcases hr1_1 with rfl | rfl <;> omega
  have hx2_lt : x₂ < n := by rcases hr1_2 with rfl | rfl <;> omega
  have hx4_lt : x₄ < n := by rcases hr5_4 with rfl | rfl <;> omega
  have hx5_lt : x₅ < n := by rcases hr5_5 with rfl | rfl <;> omega
  -- Extract all pairwise inequalities among `v₁..v₇` from `hdist7`!
  have hp7 : v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₁ ≠ v₄ ∧ v₁ ≠ v₅ ∧ v₁ ≠ v₆ ∧ v₁ ≠ v₇ ∧
      v₂ ≠ v₃ ∧ v₂ ≠ v₄ ∧ v₂ ≠ v₅ ∧ v₂ ≠ v₆ ∧ v₂ ≠ v₇ ∧
      v₃ ≠ v₄ ∧ v₃ ≠ v₅ ∧ v₃ ≠ v₆ ∧ v₃ ≠ v₇ ∧
      v₄ ≠ v₅ ∧ v₄ ≠ v₆ ∧ v₄ ≠ v₇ ∧
      v₅ ≠ v₆ ∧ v₅ ≠ v₇ ∧ v₆ ≠ v₇ := by
    have hnodup : [v₁, v₂, v₃, v₄, v₅, v₆, v₇].Nodup := by
      have hto : [v₁, v₂, v₃, v₄, v₅, v₆, v₇].toFinset = {v₁, v₂, v₃, v₄, v₅, v₆, v₇} := by ext u; simp
      exact nodup_of_toFinset_card_eq_length _ (by rw [hto, hdist7]; rfl)
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnodup
    rcases hnodup with ⟨⟨h12', h13', h14', h15', h16', h17'⟩, ⟨h23', h24', h25', h26', h27'⟩,
      ⟨h34', h35', h36', h37'⟩, ⟨h45', h46', h47'⟩, ⟨h56', h57'⟩, h67', _⟩
    exact ⟨h12', h13', h14', h15', h16', h17', h23', h24', h25', h26', h27',
      h34', h35', h36', h37', h45', h46', h47', h56', h57', h67'⟩
  rcases hp7 with ⟨h12, h13, h14, h15, h16, h17, h23, h24, h25, h26, h27,
    h34, h35, h36, h37, h45, h46, h47, h56, h57, h67⟩
  have hdeg1 : gateRefCount C x₁ = 2 := by rw [← card_gateConsumers_eq_gateRefCount, hcov1, Finset.card_pair h12]
  have hdeg2 : gateRefCount C x₂ = 2 := by rw [← card_gateConsumers_eq_gateRefCount, hcov2, Finset.card_pair h13]
  have hdeg4 : gateRefCount C x₄ = 2 := by rw [← card_gateConsumers_eq_gateRefCount, hcov4, Finset.card_pair h56]
  have hdeg5 : gateRefCount C x₅ = 2 := by rw [← card_gateConsumers_eq_gateRefCount, hcov5, Finset.card_pair h57]
  -- `x₁, x₂, x₄, x₅` are all pairwise distinct (since `v₁ ≠ v₅`, `v₅ ∉ OUT(x₁) ∪ OUT(x₂)`, `v₁ ∉ OUT(x₄) ∪ OUT(x₅)`)!
  have hne_x : ∀ (xa xb : Nat) (va vb : Fin C.gates.length),
      gateConsumers C xa = {v₁, va} → gateConsumers C xb = {v₅, vb} → v₅ ≠ va → xa ≠ xb := fun xa _ _ _ ha hb h5 h => by
    have hm : v₅ ∈ gateConsumers C xa := by rw [h, hb]; simp
    rw [ha] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h' | h'; exact h15 h'.symm; exact h5 h'
  have hx14 := hne_x x₁ x₄ v₂ v₆ hcov1 hcov4 h25.symm; have hx15 := hne_x x₁ x₅ v₂ v₇ hcov1 hcov5 h25.symm
  have hx24 := hne_x x₂ x₄ v₃ v₆ hcov2 hcov4 h35.symm; have hx25 := hne_x x₂ x₅ v₃ v₇ hcov2 hcov5 h35.symm
  have hp1 := inputGate_props hk2 (by omega) hstd hmin v₁.isLt hl1 hr1
  have hp5 := inputGate_props hk2 (by omega) hstd hmin v₅.isLt hl5 hr5
  have hv4_1 : v₄ ∈ gateConsumers C (C.varCount + v₁.val) := by rw [hv1_cov]; simp
  have hv4_5 : v₄ ∈ gateConsumers C (C.varCount + v₅.val) := by rw [hv5_cov]; simp
  have hr4_1 := (Finset.mem_filter.mp hv4_1).2; have hr4_5 := (Finset.mem_filter.mp hv4_5).2
  have hv2_1 := (Finset.mem_filter.mp (show v₂ ∈ gateConsumers C x₁ by rw [hcov1]; simp)).2
  have hv3_2 := (Finset.mem_filter.mp (show v₃ ∈ gateConsumers C x₂ by rw [hcov2]; simp)).2
  have hv6_4 := (Finset.mem_filter.mp (show v₆ ∈ gateConsumers C x₄ by rw [hcov4]; simp)).2
  have hv7_5 := (Finset.mem_filter.mp (show v₇ ∈ gateConsumers C x₅ by rw [hcov5]; simp)).2
  have hnd1 := gate_reading_deg_ge_two_var_is_ND hk2 (by omega) hstd hmin (hvc ▸ hx1_lt) (by omega) v₁.isLt hr1_1
  have hnd2 := gate_reading_deg_ge_two_var_is_ND hk2 (by omega) hstd hmin (hvc ▸ hx1_lt) (by omega) v₂.isLt hv2_1
  have hnd3 := gate_reading_deg_ge_two_var_is_ND hk2 (by omega) hstd hmin (hvc ▸ hx2_lt) (by omega) v₃.isLt hv3_2
  have hnd4 : IsNDGate C v₄.val v₄.isLt := hp1.2.2.2 v₄ hv4_1
  have hnd5 := gate_reading_deg_ge_two_var_is_ND hk2 (by omega) hstd hmin (hvc ▸ hx4_lt) (by omega) v₅.isLt hr5_4
  have hnd6 := gate_reading_deg_ge_two_var_is_ND hk2 (by omega) hstd hmin (hvc ▸ hx4_lt) (by omega) v₆.isLt hv6_4
  have hnd7 := gate_reading_deg_ge_two_var_is_ND hk2 (by omega) hstd hmin (hvc ▸ hx5_lt) (by omega) v₇.isLt hv7_5
  have hfv4 : (faninVars C (C.varCount + v₄.val)).card ≤ 4 := by
    rw [faninVars_gate hwf v₄.isLt]; have hf1 := card_faninVars_le_two_of_inputs hwf v₁.isLt hl1 hr1
    have hf5 := card_faninVars_le_two_of_inputs hwf v₅.isLt hl5 hr5
    have hne15w : C.varCount + v₁.val ≠ C.varCount + v₅.val := fun h => h15 (Fin.ext (by omega))
    have hle := Finset.card_union_le (faninVars C (C.gates[v₄.val]'v₄.isLt).lhs)
      (faninVars C (C.gates[v₄.val]'v₄.isLt).rhs)
    rcases hr4_1 with h1l | h1r <;> rcases hr4_5 with h5l | h5r
    · exact absurd (h1l.symm.trans h5l) hne15w
    · rw [h1l, h5r] at hle ⊢; omega
    · rw [h5l, h1r] at hle ⊢; omega
    · exact absurd (h1r.symm.trans h5r) hne15w
  have hnd10 : IsNDGate C v₁₀.val v₁₀.isLt :=
    gate_reading_small_gate_is_ND hk2 (by omega) hstd hmin (by omega) v₁₀.isLt (Finset.mem_filter.mp hv10_in).2
  let x1F : Fin C.varCount := ⟨x₁, hvc ▸ hx1_lt⟩; let x2F : Fin C.varCount := ⟨x₂, hvc ▸ hx2_lt⟩
  let x4F : Fin C.varCount := ⟨x₄, hvc ▸ hx4_lt⟩; let x5F : Fin C.varCount := ⟨x₅, hvc ▸ hx5_lt⟩
  -- **Case 4.4.3.2**: `v₁₀ ∉ {v₁, v₂, v₃, v₄, v₅, v₆, v₇}`!
  have h10_1 : v₁₀ ≠ v₁ := fun h => by
    have hlt1 := gate_lt_of_reads hwf hr4_1; have hlt2 := gate_lt_of_reads hwf (Finset.mem_filter.mp hv10_in).2; omega
  have h10_4 : v₁₀ ≠ v₄ := fun h => by
    have hlt := gate_lt_of_reads hwf (Finset.mem_filter.mp hv10_in).2; omega
  have h10_5 : v₁₀ ≠ v₅ := fun h => by
    have hlt1 := gate_lt_of_reads hwf hr4_5; have hlt2 := gate_lt_of_reads hwf (Finset.mem_filter.mp hv10_in).2; omega
  have h10_not_2367 : ∀ (xa xb xc xd : Fin C.varCount) (va vb vc : Fin C.gates.length),
      xa ≠ xb → xa ≠ xc → xa ≠ xd → xb ≠ xc → xb ≠ xd → xc ≠ xd →
      gateReads (C.gates[va.val]'va.isLt) xa.val → gateReads (C.gates[va.val]'va.isLt) xb.val →
      gateReads (C.gates[vb.val]'vb.isLt) xc.val → gateReads (C.gates[vb.val]'vb.isLt) xd.val →
      gateConsumers C xa.val = {va, vc} →
      va ≠ vb →
      gateReads (C.gates[v₄.val]'v₄.isLt) (C.varCount + va.val) →
      gateReads (C.gates[v₄.val]'v₄.isLt) (C.varCount + vb.val) →
      gateBlockOut (C.gates[va.val]'va.isLt) ≠
        gateBlockVal (C.gates[v₄.val]'v₄.isLt) (C.varCount + va.val) →
      2 ≤ gateRefCount C xa.val → 2 ≤ gateRefCount C xb.val →
      2 ≤ gateRefCount C xc.val → 2 ≤ gateRefCount C xd.val →
      v₁₀ ≠ vc := by
    intro xa xb xc xd va vb vc hab hac had hbc hbd hcd hra hrb hrc hrd hcova hvab hr4a hr4b hnob da db dc dd h10c
    subst h10c; obtain ⟨t5, ht5⟩ := exists_pin_force_throughGate hwf hred hu
      (fun h => hvab (Fin.ext (by omega))) hr4a hr4b hnob
      (gateBlockVal (C.gates[v₁₀.val]'v₁₀.isLt) (C.varCount + v₄.val))
    let θ₀ := (PartialAssign.empty C.varCount).set xb (gateBlockVal (C.gates[va.val]'va.isLt) xb.val)
    obtain ⟨bc, bd, hpb⟩ := exists_assign_force_inputGate hwf hred hu θ₀ xc.isLt xd.isLt
      (fun h => hcd (Fin.ext h)) hrc hrd t5
    let θ := (θ₀.set xc bc).set xd bd
    have hcnt : θ.fixedCount + 2 * k ≤ n := by
      have := fixedCount_set3_empty xb xc xd (gateBlockVal (C.gates[va.val]'va.isLt) xb.val) bc bd
      dsimp only [θ, θ₀]; omega
    have hθ_nd : ∀ y ∈ degVarFinset C, θ y = none := set3_deg_none hred db dc dd _ bc bd
    have hxa_free : θ xa = none := by simp [θ, θ₀, PartialAssign.set, PartialAssign.empty, hab, hac, had]
    have hpxb : propWire C θ xb.val = some (gateBlockVal (C.gates[va.val]'va.isLt) xb.val) := by
      unfold propWire; simp [xb.isLt, θ, θ₀, PartialAssign.set, hbc, hbd]
    have hpva := propWire_eq_gateBlockOut_of_blockVal hwf hred hu θ va.isLt hrb hpxb; have hpv4 := ht5 θ hpva hpb
    have hpv10 := propWire_eq_gateBlockOut_of_blockVal hwf hred hu θ v₁₀.isLt (Finset.mem_filter.mp hv10_in).2 hpv4
    obtain ⟨_, _, _, _, j, hj, _⟩ := exists_nd_consumer_of_closed_set hk2 (by omega) hstd hmin
      θ hcnt hθ_nd hxa_free da ∅ (fun _ h => by cases h) (fun m hrm _ => by
        have hm : m ∈ gateConsumers C xa.val := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrm⟩
        rw [hcova] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl
        · exact Or.inl (by rw [hpva]; rfl)
        · exact Or.inl (by rw [hpv10]; rfl))
    exact Finset.notMem_empty j hj
  have h12F : x1F ≠ x2F := fun e => hne12 (congrArg Fin.val e)
  have h14F : x1F ≠ x4F := fun e => hx14 (congrArg Fin.val e)
  have h15F : x1F ≠ x5F := fun e => hx15 (congrArg Fin.val e)
  have h24F : x2F ≠ x4F := fun e => hx24 (congrArg Fin.val e)
  have h25F : x2F ≠ x5F := fun e => hx25 (congrArg Fin.val e)
  have h45F : x4F ≠ x5F := fun e => hne45 (congrArg Fin.val e)
  have h10_2 : v₁₀ ≠ v₂ := h10_not_2367 x1F x2F x4F x5F v₁ v₅ v₂ h12F h14F h15F h24F h25F h45F
    hr1_1 hr1_2 hr5_4 hr5_5 hcov1 h15 hr4_1 hr4_5 hno442_1 (by dsimp [x1F]; omega) (by dsimp [x2F]; omega)
    (by dsimp [x4F]; omega) (by dsimp [x5F]; omega)
  have h10_3 : v₁₀ ≠ v₃ := h10_not_2367 x2F x1F x4F x5F v₁ v₅ v₃ h12F.symm h24F h25F h14F h15F h45F
    hr1_2 hr1_1 hr5_4 hr5_5 hcov2 h15 hr4_1 hr4_5 hno442_1 (by dsimp [x2F]; omega) (by dsimp [x1F]; omega)
    (by dsimp [x4F]; omega) (by dsimp [x5F]; omega)
  have h10_6 : v₁₀ ≠ v₆ := h10_not_2367 x4F x5F x1F x2F v₅ v₁ v₆ h45F h14F.symm h24F.symm h15F.symm h25F.symm h12F
    hr5_4 hr5_5 hr1_1 hr1_2 hcov4 h15.symm hr4_5 hr4_1 hno442_5 (by dsimp [x4F]; omega) (by dsimp [x5F]; omega)
    (by dsimp [x1F]; omega) (by dsimp [x2F]; omega)
  have h10_7 : v₁₀ ≠ v₇ := h10_not_2367 x5F x4F x1F x2F v₅ v₁ v₇ h45F.symm h15F.symm h25F.symm h14F.symm h24F.symm h12F
    hr5_5 hr5_4 hr1_1 hr1_2 hcov5 h15.symm hr4_5 hr4_1 hno442_5 (by dsimp [x5F]; omega) (by dsimp [x4F]; omega)
    (by dsimp [x1F]; omega) (by dsimp [x2F]; omega)
  -- **Case 4.4.3.1 helper**: for `va ∈ {v₂, v₃}` (with partner `vb`), either `ndConsumers va \ {vb, v₆, v₇}` is
  -- nonempty, OR `{vb, v₆, v₇} ⊆ ndConsumers va` (giving `ΔSD ≥ 5` by blocking `va` via `xa`)!
  have hcase4431 : ∀ (xa xb : Fin C.varCount) (va vb : Fin C.gates.length),
      (xa = x1F ∧ xb = x2F ∧ va = v₂ ∧ vb = v₃) ∨ (xa = x2F ∧ xb = x1F ∧ va = v₃ ∧ vb = v₂) →
      IM02Step n f C ∨ ∃ vg ∈ ndConsumers C (C.varCount + va.val), vg ∉ ({vb, v₆, v₇} : Finset _) := by
    intro xa xb va vb hor
    by_cases hex : ∃ vg ∈ ndConsumers C (C.varCount + va.val), vg ∉ ({vb, v₆, v₇} : Finset _)
    · exact Or.inr hex
    · left; push Not at hex
      -- Every `vg ∈ ndConsumers va` lies in `{vb, v₆, v₇}`! Prove ALL THREE `{vb, v₆, v₇}` belong to `ndConsumers va`!
      have hxa_lt : xa.val < n := by rcases hor with ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩ <;> dsimp [x1F, x2F] <;> omega
      have hne_ab : xa ≠ xb := by rcases hor with ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, _⟩; exact h12F; exact h12F.symm
      have hne_a4 : xa ≠ x4F := by rcases hor with ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩; exact h14F; exact h24F
      have hne_a5 : xa ≠ x5F := by rcases hor with ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩; exact h15F; exact h25F
      have hne_b4 : xb ≠ x4F := by rcases hor with ⟨_, rfl, _, _⟩ | ⟨_, rfl, _, _⟩; exact h24F; exact h14F
      have hne_b5 : xb ≠ x5F := by rcases hor with ⟨_, rfl, _, _⟩ | ⟨_, rfl, _, _⟩; exact h25F; exact h15F
      have hcova : gateConsumers C xa.val = {v₁, va} := by
        rcases hor with ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩; exact hcov1; exact hcov2
      have hcovb : gateConsumers C xb.val = {v₁, vb} := by
        rcases hor with ⟨_, rfl, _, rfl⟩ | ⟨_, rfl, _, rfl⟩; exact hcov2; exact hcov1
      have hra1 : gateReads (C.gates[v₁.val]'v₁.isLt) xa.val := by
        rcases hor with ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩; exact hr1_1; exact hr1_2
      have hrb1 : gateReads (C.gates[v₁.val]'v₁.isLt) xb.val := by
        rcases hor with ⟨_, rfl, _, _⟩ | ⟨_, rfl, _, _⟩; exact hr1_2; exact hr1_1
      have hva_a := (Finset.mem_filter.mp (show va ∈ gateConsumers C xa.val by rw [hcova]; simp)).2
      have hvb_b := (Finset.mem_filter.mp (show vb ∈ gateConsumers C xb.val by rw [hcovb]; simp)).2
      have hda : 2 ≤ gateRefCount C xa.val :=
        by rcases hor with ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩ <;> dsimp [x1F, x2F] <;> omega
      have hdb : 2 ≤ gateRefCount C xb.val :=
        by rcases hor with ⟨_, rfl, _, _⟩ | ⟨_, rfl, _, _⟩ <;> dsimp [x1F, x2F] <;> omega
      have hvb_mem : vb ∈ ndConsumers C (C.varCount + va.val) := by
        by_contra hnot
        let θ := (((PartialAssign.empty C.varCount).set xb (gateBlockVal (C.gates[v₁.val]'v₁.isLt) xb.val)).set
          x4F (gateBlockVal (C.gates[v₆.val]'v₆.isLt) x₄)).set x5F (gateBlockVal (C.gates[v₇.val]'v₇.isLt) x₅)
        have hcnt : θ.fixedCount + 2 * k ≤ n := by
          have := fixedCount_set3_empty xb x4F x5F (gateBlockVal (C.gates[v₁.val]'v₁.isLt) xb.val)
            (gateBlockVal (C.gates[v₆.val]'v₆.isLt) x₄) (gateBlockVal (C.gates[v₇.val]'v₇.isLt) x₅)
          dsimp only [θ]; omega
        have hθ_nd : ∀ y ∈ degVarFinset C, θ y = none :=
          set3_deg_none hred hdb (by dsimp [x4F]; omega) (by dsimp [x5F]; omega) _ _ _
        have hxa_free : θ xa = none := by simp [θ, PartialAssign.set, PartialAssign.empty, hne_ab, hne_a4, hne_a5]
        have hpb : propWire C θ xb.val = some (gateBlockVal (C.gates[v₁.val]'v₁.isLt) xb.val) := by
          unfold propWire; simp [xb.isLt, θ, PartialAssign.set, hne_b4, hne_b5]
        have hp4 : propWire C θ x₄ = some (gateBlockVal (C.gates[v₆.val]'v₆.isLt) x₄) := by
          change propWire C θ x4F.val = _; unfold propWire; simp [x4F.isLt, θ, PartialAssign.set, h45F]
        have hp5 : propWire C θ x₅ = some (gateBlockVal (C.gates[v₇.val]'v₇.isLt) x₅) := by
          change propWire C θ x5F.val = _; unfold propWire; simp [x5F.isLt, θ, PartialAssign.set]
        have hpv1 := propWire_eq_gateBlockOut_of_blockVal hwf hred hu θ v₁.isLt hrb1 hpb
        have hpv6 := propWire_eq_gateBlockOut_of_blockVal hwf hred hu θ v₆.isLt hv6_4 hp4
        have hpv7 := propWire_eq_gateBlockOut_of_blockVal hwf hred hu θ v₇.isLt hv7_5 hp5
        obtain ⟨u, _, hu_nd, hu_unb, j, hjS, hru⟩ := exists_nd_consumer_of_closed_set hk2 (by omega) hstd hmin
          θ hcnt hθ_nd hxa_free hda {va}
          (fun j hj => by
            rw [Finset.mem_singleton.mp hj]; exact not_out_of_reads_var hk2 (by omega) hstd hmin hxa_lt hva_a)
          (fun m hrm hm_n => by
            have hm : m ∈ gateConsumers C xa.val := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrm⟩
            rw [hcova] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with rfl | rfl; exact Or.inl (by rw [hpv1]; rfl); exact absurd (Finset.mem_singleton_self _) hm_n)
        rw [Finset.mem_singleton.mp hjS] at hru
        have hu_mem : u ∈ ndConsumers C (C.varCount + va.val) :=
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hru⟩, hu_nd⟩
        have hu_in := hex u hu_mem; simp only [Finset.mem_insert, Finset.mem_singleton] at hu_in
        rcases hu_in with rfl | rfl | rfl
        · exact hnot hu_mem
        · rw [hpv6] at hu_unb; cases hu_unb
        · rw [hpv7] at hu_unb; cases hu_unb
      have h67_mem : ∀ (xc xd : Fin C.varCount) (vc vd : Fin C.gates.length),
          (xc = x4F ∧ xd = x5F ∧ vc = v₆ ∧ vd = v₇) ∨ (xc = x5F ∧ xd = x4F ∧ vc = v₇ ∧ vd = v₆) →
          vd ∈ ndConsumers C (C.varCount + va.val) := by
        intro xc xd vc vd hcd
        by_contra hnot
        have hrc : gateReads (C.gates[v₅.val]'v₅.isLt) xc.val := by
          rcases hcd with ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩; exact hr5_4; exact hr5_5
        have hrd : gateReads (C.gates[v₅.val]'v₅.isLt) xd.val := by
          rcases hcd with ⟨_, rfl, _, _⟩ | ⟨_, rfl, _, _⟩; exact hr5_5; exact hr5_4
        have hvc_c : gateReads (C.gates[vc.val]'vc.isLt) xc.val :=
          by rcases hcd with ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩; exact hv6_4; exact hv7_5
        have hnob5 : gateBlockVal (C.gates[vc.val]'vc.isLt) xc.val ≠ gateBlockVal (C.gates[v₅.val]'v₅.isLt) xc.val := by
          rcases hcd with ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩; exact hno441_4.symm; exact hno441_5.symm
        have hne_cd : xc ≠ xd := by rcases hcd with ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, _⟩; exact h45F; exact h45F.symm
        obtain ⟨td, htd⟩ := exists_pin_force_throughGate hwf hred hu (fun h => hne_cd (Fin.ext h)) hrc hrd hnob5
          (gateBlockVal (C.gates[v₄.val]'v₄.isLt) (C.varCount + v₅.val))
        let θ := (((PartialAssign.empty C.varCount).set xb (gateBlockVal (C.gates[vb.val]'vb.isLt) xb.val)).set
          xc (gateBlockVal (C.gates[vc.val]'vc.isLt) xc.val)).set xd td
        have hcnt : θ.fixedCount + 2 * k ≤ n := by
          have := fixedCount_set3_empty xb xc xd (gateBlockVal (C.gates[vb.val]'vb.isLt) xb.val)
            (gateBlockVal (C.gates[vc.val]'vc.isLt) xc.val) td
          dsimp only [θ]; omega
        have hbc : xb ≠ xc := by rcases hcd with ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩; exact hne_b4; exact hne_b5
        have hbd : xb ≠ xd := by rcases hcd with ⟨_, rfl, _, _⟩ | ⟨_, rfl, _, _⟩; exact hne_b5; exact hne_b4
        have hac : xa ≠ xc := by rcases hcd with ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩; exact hne_a4; exact hne_a5
        have had : xa ≠ xd := by rcases hcd with ⟨_, rfl, _, _⟩ | ⟨_, rfl, _, _⟩; exact hne_a5; exact hne_a4
        have hdc : 2 ≤ gateRefCount C xc.val :=
          by rcases hcd with ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩ <;> dsimp [x4F, x5F] <;> omega
        have hdd : 2 ≤ gateRefCount C xd.val :=
          by rcases hcd with ⟨_, rfl, _, _⟩ | ⟨_, rfl, _, _⟩ <;> dsimp [x4F, x5F] <;> omega
        have hθ_nd : ∀ y ∈ degVarFinset C, θ y = none := set3_deg_none hred hdb hdc hdd _ _ td
        have hxa_free : θ xa = none := by simp [θ, PartialAssign.set, PartialAssign.empty, hne_ab, hac, had]
        have hpb : propWire C θ xb.val = some (gateBlockVal (C.gates[vb.val]'vb.isLt) xb.val) := by
          unfold propWire; simp [xb.isLt, θ, PartialAssign.set, hbc, hbd]
        have hpc : propWire C θ xc.val = some (gateBlockVal (C.gates[vc.val]'vc.isLt) xc.val) := by
          unfold propWire; simp [xc.isLt, θ, PartialAssign.set, hne_cd]
        have hpd : propWire C θ xd.val = some td := by unfold propWire; simp [xd.isLt, θ, PartialAssign.set]
        have hpvb := propWire_eq_gateBlockOut_of_blockVal hwf hred hu θ vb.isLt hvb_b hpb
        have hpvc := propWire_eq_gateBlockOut_of_blockVal hwf hred hu θ vc.isLt hvc_c hpc; have hpv5 := htd θ hpc hpd
        have hpv4 := propWire_eq_gateBlockOut_of_blockVal hwf hred hu θ v₄.isLt hr4_5 hpv5
        obtain ⟨u, _, hu_nd, hu_unb, j, hjS, hru⟩ := exists_nd_consumer_of_closed_set hk2 (by omega) hstd hmin
          θ hcnt hθ_nd hxa_free hda ({v₁, va} : Finset _)
          (fun j hj => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hj
            rcases hj with rfl | rfl; exact hp1.2.1; exact not_out_of_reads_var hk2 (by omega) hstd hmin hxa_lt hva_a)
          (fun m hrm hm_n => absurd (by rw [← hcova]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrm⟩) hm_n)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hjS
        rcases hjS with hj | hj
        · rw [hj] at hru
          have hu4 : u = v₄ := by
            have hm : u ∈ gateConsumers C (C.varCount + v₁.val) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hru⟩
            rw [hv1_cov] at hm; exact Finset.mem_singleton.mp hm
          rw [hu4, hpv4] at hu_unb; cases hu_unb
        · rw [hj] at hru
          have hu_mem : u ∈ ndConsumers C (C.varCount + va.val) :=
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hru⟩, hu_nd⟩
          have hu_in := hex u hu_mem; simp only [Finset.mem_insert, Finset.mem_singleton] at hu_in
          rcases hcd with ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩ <;> rcases hu_in with rfl | rfl | rfl
          · rw [hpvb] at hu_unb; cases hu_unb
          · rw [hpvc] at hu_unb; cases hu_unb
          · exact hnot hu_mem
          · rw [hpvb] at hu_unb; cases hu_unb
          · exact hnot hu_mem
          · rw [hpvc] at hu_unb; cases hu_unb
      have hv7_mem := h67_mem x4F x5F v₆ v₇ (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
      have hv6_mem := h67_mem x5F x4F v₇ v₆ (Or.inr ⟨rfl, rfl, rfl, rfl⟩)
      -- Fix `xa := block va`: removes `{v₁, va, vb, v₆, v₇}` (`5` ND gates)!
      let b := gateBlockVal (C.gates[va.val]'va.isLt) xa.val; have hpx := propWire_set_self C xa.isLt b
      have hpva := propWire_eq_gateBlockOut_of_blockVal hwf hred hu _ va.isLt hva_a hpx
      let R : Finset (Fin C.gates.length) := {v₁, va, vb, v₆, v₇}
      have hRcard : R.card = 5 := by
        rcases hor with ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩
        · exact card_finset5 ⟨h12, h13, h16, h17⟩ ⟨h23, h26, h27⟩ ⟨h36, h37⟩ h67
        · exact card_finset5 ⟨h13, h12, h16, h17⟩ ⟨h23.symm, h36, h37⟩ ⟨h26, h27⟩ h67
      apply im02Step_of_one hxa_lt
      obtain ⟨E, hval, hsd⟩ := elim_one_var_no_dead (by omega) hmin hxa_lt b R ∅
        (fun j hj => by
          simp only [R, Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with hj | hj | hj | hj | hj <;> rw [hj]
          · exact Or.inr (propWire_input_isSome_of_reads _ hra1 (by rw [hpx]; rfl))
          · exact Or.inl (by rw [hpva]; rfl)
          · exact Or.inr (propWire_input_isSome_of_reads _ (Finset.mem_filter.mp (Finset.mem_filter.mp hvb_mem).1).2
              (by rw [hpva]; rfl))
          · exact Or.inr (propWire_input_isSome_of_reads _ (Finset.mem_filter.mp (Finset.mem_filter.mp hv6_mem).1).2
              (by rw [hpva]; rfl))
          · exact Or.inr (propWire_input_isSome_of_reads _ (Finset.mem_filter.mp (Finset.mem_filter.mp hv7_mem).1).2
              (by rw [hpva]; rfl)))
        (fun j hj => by
          simp only [R, Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with hj | hj | hj | hj | hj <;> rw [hj]
          · exact hnd1
          · rcases hor with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩; exact hnd2; exact hnd3
          · rcases hor with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩; exact hnd3; exact hnd2
          · exact hnd6
          · exact hnd7)
        (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) hda
      exact ⟨b, E, hval, by rw [hRcard, Finset.card_empty] at hsd; omega⟩
  rcases hcase4431 x1F x2F v₂ v₃ (Or.inl ⟨rfl, rfl, rfl, rfl⟩) with hstep | ⟨v₈, hv8_2, hv8_n367⟩
  · exact Or.inl hstep
  rcases hcase4431 x2F x1F v₃ v₂ (Or.inr ⟨rfl, rfl, rfl, rfl⟩) with hstep | ⟨v₉, hv9_3, hv9_n267⟩
  · exact Or.inl hstep
  -- If `v₁₀ = v₈` or `v₁₀ = v₉`, return `Or.inr` (handled by Case `4.4.3.5` on the symmetric right side)!
  by_cases h10_8 : v₁₀ = v₈
  · exact Or.inr (Finset.mem_union_left _ (h10_8 ▸ hv8_2))
  by_cases h10_9 : v₁₀ = v₉
  · exact Or.inr (Finset.mem_union_right _ (h10_9 ▸ hv9_3))
  -- Now `v₈, v₉` are disjoint from `v₁..v₇` and `v₁₀`!
  have hv8_nd : IsNDGate C v₈.val v₈.isLt := (Finset.mem_filter.mp hv8_2).2
  have hv9_nd : IsNDGate C v₉.val v₉.isLt := (Finset.mem_filter.mp hv9_3).2
  have hr8_2 : gateReads (C.gates[v₈.val]'v₈.isLt) (C.varCount + v₂.val) :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hv8_2).1).2
  have hr9_3 : gateReads (C.gates[v₉.val]'v₉.isLt) (C.varCount + v₃.val) :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hv9_3).1).2
  have h81 : v₈ ≠ v₁ := fun h => gate_not_reads_of_input_only hl1 hr1 v₂.val (h ▸ hr8_2)
  have h82 : v₈ ≠ v₂ := fun h => by have := gate_lt_of_reads hwf hr8_2; omega
  have h85 : v₈ ≠ v₅ := fun h => gate_not_reads_of_input_only hl5 hr5 v₂.val (h ▸ hr8_2)
  have h84 : v₈ ≠ v₄ := fun h => by
    rcases gateReads_eq_or_eq (fun e => h15 (Fin.ext (by omega))) hr4_1 hr4_5 (h ▸ hr8_2) with e | e
    · exact h12 (Fin.ext (by omega)).symm
    · exact h25 (Fin.ext (by omega))
  have h91 : v₉ ≠ v₁ := fun h => gate_not_reads_of_input_only hl1 hr1 v₃.val (h ▸ hr9_3)
  have h93 : v₉ ≠ v₃ := fun h => by have := gate_lt_of_reads hwf hr9_3; omega
  have h95 : v₉ ≠ v₅ := fun h => gate_not_reads_of_input_only hl5 hr5 v₃.val (h ▸ hr9_3)
  have h94 : v₉ ≠ v₄ := fun h => by
    rcases gateReads_eq_or_eq (fun e => h15 (Fin.ext (by omega))) hr4_1 hr4_5 (h ▸ hr9_3) with e | e
    · exact h13 (Fin.ext (by omega)).symm
    · exact h35 (Fin.ext (by omega))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv8_n367 hv9_n267
  -- Fix `x₁ := block v₂`, `x₂ := block v₃` → kills `v₁, v₂, v₃, v₄`, makes `v₅` DEAD, and `Bonus = {x₄, x₅}`!
  let b₁ := gateBlockVal (C.gates[v₂.val]'v₂.isLt) x₁; let b₂ := gateBlockVal (C.gates[v₃.val]'v₃.isLt) x₂
  let θ := ((PartialAssign.empty C.varCount).set x1F b₁).set x2F b₂
  have hpx1 : propWire C θ x₁ = some b₁ := by
    change propWire C θ x1F.val = some b₁; unfold propWire; simp [x1F.isLt, θ, PartialAssign.set, h12F]
  have hpx2 : propWire C θ x₂ = some b₂ := by
    change propWire C θ x2F.val = some b₂; unfold propWire; simp [x2F.isLt, θ, PartialAssign.set]
  have hpv2 := propWire_eq_gateBlockOut_of_blockVal hwf hred hu θ v₂.isLt hv2_1 hpx1
  have hpv3 := propWire_eq_gateBlockOut_of_blockVal hwf hred hu θ v₃.isLt hv3_2 hpx2
  have hpv1 := propWire_eq_not_gateBlockOut_of_nonblock_both hwf hred hu θ v₁.isLt hne12 hr1_1 hr1_2
    (by rw [hpx1]; exact congrArg some (neg_eq_of_ne_bool hno441_1).symm)
    (by rw [hpx2]; exact congrArg some (neg_eq_of_ne_bool hno441_2).symm)
  have hpv4 := propWire_eq_gateBlockOut_of_blockVal hwf hred hu θ v₄.isLt hr4_1
    (by rw [hpv1, neg_eq_of_ne_bool hno442_1])
  have hv5_dead_pins : propWire C θ (C.gates[v₅.val]'v₅.isLt).lhs = none ∧
      propWire C θ (C.gates[v₅.val]'v₅.isLt).rhs = none := by
    have hpin : ∀ (p : Nat) (hp : p < C.varCount), gateReads (C.gates[v₅.val]'v₅.isLt) p →
        propWire C θ p = none := by
      intro p hp hrp; have hp45 : p = x₄ ∨ p = x₅ := gateReads_eq_or_eq hne45 hr5_4 hr5_5 hrp
      have hne1 : (⟨p, hp⟩ : Fin C.varCount) ≠ x1F := fun e => by
        have hv : p = x₁ := congrArg Fin.val e
        rcases hp45 with h4 | h5; exact hx14 (hv.symm.trans h4); exact hx15 (hv.symm.trans h5)
      have hne2 : (⟨p, hp⟩ : Fin C.varCount) ≠ x2F := fun e => by
        have hv : p = x₂ := congrArg Fin.val e
        rcases hp45 with h4 | h5; exact hx24 (hv.symm.trans h4); exact hx25 (hv.symm.trans h5)
      unfold propWire; simp only [hp, ↓reduceDIte]; simp [θ, PartialAssign.set, PartialAssign.empty, hne1, hne2]
    exact ⟨hpin _ hl5 (Or.inl rfl), hpin _ hr5 (Or.inr rfl)⟩
  have hfinish8 : ∀ (R8 : Finset (Fin C.gates.length)),
      R8.card = 8 → v₄ ∈ R8 → v₅ ∈ R8 → v₆ ∉ R8 → v₇ ∉ R8 →
      (∀ j ∈ R8, j ≠ v₅ → (propWire C θ (C.varCount + j.val)).isSome = true ∨
        (propWire C θ (C.gates[j.val]'j.isLt).lhs).isSome = true ∨
        (propWire C θ (C.gates[j.val]'j.isLt).rhs).isSome = true) →
      (∀ j ∈ R8, IsNDGate C j.val j.isLt) →
      IM02Step n f C := by
    intro R8 hR8c hv4_R8 hv5_R8 hv6_nR8 hv7_nR8 hact8 hnd8; let Bonus : Finset (Fin C.varCount) := {x4F, x5F}
    have hBc : Bonus.card = 2 := Finset.card_pair h45F
    refine elim_two_vars_sym (by omega) hmin hx1_lt hx2_lt hne12 b₁ b₂ R8 Bonus ?_ hnd8 ?_ ?_ ?_
      (by omega) (by omega) (by rw [hR8c, hBc])
    · intro j hjR hpj hpl hpr
      by_cases hj5 : j = v₅
      · rw [hj5]; refine ⟨hp5.2.1, fun u hru => ?_⟩
        have hu4 : u = v₄ := by
          have hm : u ∈ gateConsumers C (C.varCount + v₅.val) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hru⟩
          rw [hv5_cov] at hm; exact Finset.mem_singleton.mp hm
        subst hu4; exact ⟨hv4_R8, by rw [hpv4]; rfl⟩
      · exact (false_of_active_none (hact8 j hjR hj5) hpj hpl hpr).elim
    · intro v hv; simp only [Bonus, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact ⟨hx14.symm, hx24.symm, by dsimp [x4F]; omega⟩
      · exact ⟨hx15.symm, hx25.symm, by dsimp [x5F]; omega⟩
    · intro v hv j hjR hrj
      simp only [Bonus, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · have hm : j ∈ gateConsumers C x₄ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrj⟩
        rw [hcov4] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl; exact Or.inr hv5_dead_pins; exact absurd hjR hv6_nR8
      · have hm : j ∈ gateConsumers C x₅ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrj⟩
        rw [hcov5] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl; exact Or.inr hv5_dead_pins; exact absurd hjR hv7_nR8
    · intro v hv; simp only [Bonus, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact bonus_deg2_drop hcov4 hv5_R8
      · exact bonus_deg2_drop hcov5 hv5_R8
  by_cases h89 : v₈ ≠ v₉
  · -- **Case 4.4.3.3 (TIGHT `8 + 2 = 10 = 5 · 2`)**: `R8 = {v₁, v₂, v₃, v₄, v₅, v₈, v₉, v₁₀}` + `Bonus = {x₄, x₅}`!
    left
    let R8 : Finset (Fin C.gates.length) := {v₁, v₂, v₃, v₄, v₅, v₈, v₉, v₁₀}
    have hR8c : R8.card = 8 := by
      dsimp only [R8]
      rw [Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨h12, h13, h14, h15, h81.symm, h91.symm, h10_1.symm⟩),
        Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨h23, h24, h25, h82.symm, Ne.symm hv9_n267.1, h10_2.symm⟩),
        Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨h34, h35, Ne.symm hv8_n367.1, h93.symm, h10_3.symm⟩),
        card_finset5 ⟨h45, h84.symm, h94.symm, h10_4.symm⟩ ⟨h85.symm, h95.symm, h10_5.symm⟩
          ⟨h89, Ne.symm h10_8⟩ (Ne.symm h10_9)]
    refine hfinish8 R8 hR8c (by simp [R8]) (by simp [R8])
      (by simp [R8, h16.symm, h26.symm, h36.symm, h46.symm, h56.symm, Ne.symm hv8_n367.2.1, Ne.symm hv9_n267.2.1,
        h10_6.symm])
      (by simp [R8, h17.symm, h27.symm, h37.symm, h47.symm, h57.symm, Ne.symm hv8_n367.2.2, Ne.symm hv9_n267.2.2,
        h10_7.symm])
      ?_ ?_
    · intro j hj hj5
      simp only [R8, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with hj | hj | hj | hj | hj | hj | hj | hj <;> rw [hj]
      · exact Or.inl (by rw [hpv1]; rfl)
      · exact Or.inl (by rw [hpv2]; rfl)
      · exact Or.inl (by rw [hpv3]; rfl)
      · exact Or.inl (by rw [hpv4]; rfl)
      · exact absurd hj hj5
      · exact Or.inr (propWire_input_isSome_of_reads θ hr8_2 (by rw [hpv2]; rfl))
      · exact Or.inr (propWire_input_isSome_of_reads θ hr9_3 (by rw [hpv3]; rfl))
      · exact Or.inr (propWire_input_isSome_of_reads θ (Finset.mem_filter.mp hv10_in).2 (by rw [hpv4]; rfl))
    · intro j hj; simp only [R8, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · -- **Case 4.4.3.4**: `v₈ = v₉`! Both killed `v₂, v₃` feed `v₈`, so `v₈` is KILLED! Escape from `{v₂, v₃, v₈, v₁₀}`!
    left; push Not at h89; subst h89
    have hpv8 : (propWire C θ (C.varCount + v₈.val)).isSome = true := by
      rw [propWire_gate hwf θ v₈.isLt]
      have hne23w : C.varCount + v₂.val ≠ C.varCount + v₃.val := fun e => h23 (Fin.ext (by omega))
      rcases hr8_2 with h2l | h2r <;> rcases hr9_3 with h3l | h3r
      · exact absurd (h2l.symm.trans h3l) hne23w
      · rw [h2l, h3r, hpv2, hpv3]; rfl
      · rw [h3l, h2r, hpv3, hpv2]; rfl
      · exact absurd (h2r.symm.trans h3r) hne23w
    let θ_blk := (((PartialAssign.empty C.varCount).set x2F (gateBlockVal (C.gates[v₁.val]'v₁.isLt) x₂)).set
      x4F (gateBlockVal (C.gates[v₆.val]'v₆.isLt) x₄)).set x5F (gateBlockVal (C.gates[v₇.val]'v₇.isLt) x₅)
    have hcnt_b : θ_blk.fixedCount + 2 * k ≤ n := by
      have := fixedCount_set3_empty x2F x4F x5F (gateBlockVal (C.gates[v₁.val]'v₁.isLt) x₂)
        (gateBlockVal (C.gates[v₆.val]'v₆.isLt) x₄) (gateBlockVal (C.gates[v₇.val]'v₇.isLt) x₅)
      dsimp only [θ_blk]; omega
    have hθb_nd : ∀ y ∈ degVarFinset C, θ_blk y = none := set3_deg_none hred (x := x2F) (y := x4F) (z := x5F)
      (by dsimp [x2F]; omega) (by dsimp [x4F]; omega) (by dsimp [x5F]; omega) _ _ _
    have hx1_free : θ_blk x1F = none := by simp [θ_blk, PartialAssign.set, PartialAssign.empty, h12F, h14F, h15F]
    have hp2_b : propWire C θ_blk x₂ = some (gateBlockVal (C.gates[v₁.val]'v₁.isLt) x₂) := by
      change propWire C θ_blk x2F.val = _; unfold propWire; simp [x2F.isLt, θ_blk, PartialAssign.set, h24F, h25F]
    have hp4_b : propWire C θ_blk x₄ = some (gateBlockVal (C.gates[v₆.val]'v₆.isLt) x₄) := by
      change propWire C θ_blk x4F.val = _; unfold propWire; simp [x4F.isLt, θ_blk, PartialAssign.set, h45F]
    have hp5_b : propWire C θ_blk x₅ = some (gateBlockVal (C.gates[v₇.val]'v₇.isLt) x₅) := by
      change propWire C θ_blk x5F.val = _; unfold propWire; simp [x5F.isLt, θ_blk, PartialAssign.set]
    have hpv1_b := propWire_eq_gateBlockOut_of_blockVal hwf hred hu θ_blk v₁.isLt hr1_2 hp2_b
    have hpv6_b := propWire_eq_gateBlockOut_of_blockVal hwf hred hu θ_blk v₆.isLt hv6_4 hp4_b
    have hpv7_b := propWire_eq_gateBlockOut_of_blockVal hwf hred hu θ_blk v₇.isLt hv7_5 hp5_b
    let S : Finset (Fin C.gates.length) :=
      ({v₂, v₃, v₈, v₁₀} : Finset _).filter fun j => (propWire C θ (C.varCount + j.val)).isSome = true
    have hcnt_θ : θ.fixedCount + k ≤ n := by have := fixedCount_set_set_empty x1F x2F b₁ b₂; dsimp only [θ]; omega
    obtain ⟨u, hu_nS, hu_nd, hu_unb, j, hjS, hru⟩ := exists_nd_consumer_of_closed_set hk2 (by omega) hstd hmin
      θ_blk hcnt_b hθb_nd hx1_free (by dsimp [x1F]; omega) S
      (fun j hj => by
        obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hj).2
        exact (not_out_of_prop_const hk2 (by omega) hstd hmin θ hcnt_θ j.isLt hc).1)
      (fun m hrm hm_nS => by
        have hm : m ∈ gateConsumers C x₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrm⟩
        rw [hcov1] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl
        · exact Or.inl (by rw [hpv1_b]; rfl)
        · exact absurd (Finset.mem_filter.mpr ⟨by simp, by rw [hpv2]; rfl⟩) hm_nS)
    have hj_kill : (propWire C θ (C.varCount + j.val)).isSome = true := (Finset.mem_filter.mp hjS).2
    have hu_ne1 : u ≠ v₁ := fun h => by rw [h, hpv1_b] at hu_unb; cases hu_unb
    have hu_ne6 : u ≠ v₆ := fun h => by rw [h, hpv6_b] at hu_unb; cases hu_unb
    have hu_ne7 : u ≠ v₇ := fun h => by rw [h, hpv7_b] at hu_unb; cases hu_unb
    have hu_ne2 : u ≠ v₂ := fun h => hu_nS (h ▸ Finset.mem_filter.mpr ⟨by simp, by rw [hpv2]; rfl⟩)
    have hu_ne3 : u ≠ v₃ := fun h => hu_nS (h ▸ Finset.mem_filter.mpr ⟨by simp, by rw [hpv3]; rfl⟩)
    have hu_ne8 : u ≠ v₈ := fun h => hu_nS (h ▸ Finset.mem_filter.mpr ⟨by simp, hpv8⟩)
    have hu_ne5 : u ≠ v₅ := fun h => gate_not_reads_of_input_only hl5 hr5 j.val (h ▸ hru)
    have hu_ne4 : u ≠ v₄ := fun h => by
      have hj_pool := (Finset.mem_filter.mp hjS).1
      have hj_ne15 : j ≠ v₁ ∧ j ≠ v₅ := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj_pool
        rcases hj_pool with rfl | rfl | rfl | rfl
        · exact ⟨h12.symm, h25⟩
        · exact ⟨h13.symm, h35⟩
        · exact ⟨h81, h85⟩
        · exact ⟨h10_1, h10_5⟩
      rcases gateReads_eq_or_eq (fun e => h15 (Fin.ext (by omega))) hr4_1 hr4_5 (h ▸ hru) with e | e
      · exact hj_ne15.1 (Fin.ext (by omega))
      · exact hj_ne15.2 (Fin.ext (by omega))
    have hu_ne10 : u ≠ v₁₀ := by
      intro h; rw [h] at hu_nS hru
      apply hu_nS; refine Finset.mem_filter.mpr ⟨by simp, ?_⟩
      obtain ⟨cj, hcj⟩ := Option.isSome_iff_exists.mp hj_kill
      have hj_ne4 : j ≠ v₄ := by
        have hj_pool := (Finset.mem_filter.mp hjS).1; simp only [Finset.mem_insert, Finset.mem_singleton] at hj_pool
        rcases hj_pool with rfl | rfl | rfl | rfl; exact h24; exact h34; exact h84; exact h10_4
      rw [propWire_gate hwf θ v₁₀.isLt]
      rcases (Finset.mem_filter.mp hv10_in).2 with h4l | h4r <;> rcases hru with hjl | hjr
      · exact (hj_ne4 (Fin.ext (by omega))).elim
      · rw [h4l, hjr, hpv4, hcj]; rfl
      · rw [hjl, h4r, hcj, hpv4]; rfl
      · exact (hj_ne4 (Fin.ext (by omega))).elim
    let R8 : Finset (Fin C.gates.length) := {v₁, v₂, v₃, v₄, v₅, v₈, v₁₀, u}
    have hR8c : R8.card = 8 := by
      dsimp only [R8]
      rw [Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨h12, h13, h14, h15, h81.symm, h10_1.symm, hu_ne1.symm⟩),
        Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨h23, h24, h25, h82.symm, h10_2.symm, hu_ne2.symm⟩),
        Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨h34, h35, Ne.symm hv8_n367.1, h10_3.symm, hu_ne3.symm⟩),
        card_finset5 ⟨h45, h84.symm, h10_4.symm, hu_ne4.symm⟩ ⟨h85.symm, h10_5.symm, hu_ne5.symm⟩
          ⟨Ne.symm h10_8, hu_ne8.symm⟩ hu_ne10.symm]
    refine hfinish8 R8 hR8c (by simp [R8]) (by simp [R8])
      (by simp [R8, h16.symm, h26.symm, h36.symm, h46.symm, h56.symm, Ne.symm hv8_n367.2.1, h10_6.symm, hu_ne6.symm])
      (by simp [R8, h17.symm, h27.symm, h37.symm, h47.symm, h57.symm, Ne.symm hv8_n367.2.2, h10_7.symm, hu_ne7.symm])
      ?_ ?_
    · intro m hm hm5
      simp only [R8, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with hm | hm | hm | hm | hm | hm | hm | hm <;> rw [hm]
      · exact Or.inl (by rw [hpv1]; rfl)
      · exact Or.inl (by rw [hpv2]; rfl)
      · exact Or.inl (by rw [hpv3]; rfl)
      · exact Or.inl (by rw [hpv4]; rfl)
      · exact absurd hm hm5
      · exact Or.inl hpv8
      · exact Or.inr (propWire_input_isSome_of_reads θ (Finset.mem_filter.mp hv10_in).2 (by rw [hpv4]; rfl))
      · exact Or.inr (propWire_input_isSome_of_reads θ hru hj_kill)
    · intro m hm; simp only [R8, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

/-- **Case `4.4.2` (`im02_case_4_4_2`):**
If blocking `vtop` via `xa` also blocks `v₄`, then `vother` becomes dead and fixing `xa` removes
`{vtop, va, v₄, vother}` (`4` ND gates) plus bonus variable `xb` (`ΔSD ≥ 5`). -/
theorem im02_case_4_4_2 {n k : Nat} {f : Word → Bool}
    (hk2 : 2 ≤ k) (hn : 2 * k + 5 ≤ n) (hstd : IsStronglyTwoDependent n k f) {C : B2Circuit} (hmin : LexMinSD n f C)
    {v₄ vtop va vb vother vc vd : Fin C.gates.length}
    {xa xb xc xd : Nat} (hxa : xa < n) (hxb : xb < n) (hxc : xc < n) (_hxd : xd < n) (hab : xa ≠ xb)
    (htin : (C.gates[vtop.val]'vtop.isLt).lhs < C.varCount ∧ (C.gates[vtop.val]'vtop.isLt).rhs < C.varCount)
    (hoin : (C.gates[vother.val]'vother.isLt).lhs < C.varCount ∧ (C.gates[vother.val]'vother.isLt).rhs < C.varCount)
    (hta : gateReads (C.gates[vtop.val]'vtop.isLt) xa) (hoc : gateReads (C.gates[vother.val]'vother.isLt) xc)
    (hcova : gateConsumers C xa = {vtop, va}) (hcovb : gateConsumers C xb = {vtop, vb})
    (hcovc : gateConsumers C xc = {vother, vc}) (htcov : gateConsumers C (C.varCount + vtop.val) = {v₄})
    (hocov : gateConsumers C (C.varCount + vother.val) = {v₄})
    (hd7 : ({vtop, va, vb, v₄, vother, vc, vd} : Finset (Fin C.gates.length)).card = 7)
    (hblk4 : gateBlockOut (C.gates[vtop.val]'vtop.isLt) =
      gateBlockVal (C.gates[v₄.val]'v₄.isLt) (C.varCount + vtop.val)) :
    IM02Step n f C := by
  classical
  have hwf := hmin.1.1; have hvc := hmin.1.2.1; have hu := hmin.1.2.2.1; have hred := lexMinSD_reduced hmin
  have hnodup : [vtop, va, vb, v₄, vother, vc, vd].Nodup := by
    have hto : [vtop, va, vb, v₄, vother, vc, vd].toFinset = {vtop, va, vb, v₄, vother, vc, vd} := by ext u; simp
    exact nodup_of_toFinset_card_eq_length _ (by rw [hto, hd7]; rfl)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnodup
  rcases hnodup with ⟨⟨hta', htb', ht4, hto', _, _⟩, ⟨hab', ha4, hao, _, _⟩,
    ⟨hb4, hbo, _, _⟩, ⟨h4o, _, _⟩, ⟨hoc', _⟩, _, _⟩
  have hda : gateRefCount C xa = 2 := by rw [← card_gateConsumers_eq_gateRefCount, hcova, Finset.card_pair hta']
  have hdb : gateRefCount C xb = 2 := by rw [← card_gateConsumers_eq_gateRefCount, hcovb, Finset.card_pair htb']
  have hdc : gateRefCount C xc = 2 := by rw [← card_gateConsumers_eq_gateRefCount, hcovc, Finset.card_pair hoc']
  have hpt := inputGate_props hk2 (by omega) hstd hmin vtop.isLt htin.1 htin.2
  have hpo := inputGate_props hk2 (by omega) hstd hmin vother.isLt hoin.1 hoin.2
  have hva_a := (Finset.mem_filter.mp (show va ∈ gateConsumers C xa by rw [hcova]; simp)).2
  have hv4_t : v₄ ∈ gateConsumers C (C.varCount + vtop.val) := by rw [htcov]; simp
  let b := gateBlockVal (C.gates[vtop.val]'vtop.isLt) xa
  let θx := (PartialAssign.empty C.varCount).set ⟨xa, hvc ▸ hxa⟩ b; have hpx := propWire_set_self C (hvc ▸ hxa) b
  have hpvt := propWire_eq_gateBlockOut_of_blockVal hwf hred hu θx vtop.isLt hta hpx
  have hpv4 := propWire_eq_gateBlockOut_of_blockVal hwf hred hu θx v₄.isLt
    (Finset.mem_filter.mp hv4_t).2 (by rw [hpvt, hblk4])
  let R : Finset (Fin C.gates.length) := {vtop, va, v₄, vother}
  have hRc : R.card = 4 := card_finset4 ⟨hta', ht4, hto'⟩ ⟨ha4, hao⟩ h4o; let xbF : Fin C.varCount := ⟨xb, hvc ▸ hxb⟩
  have hdead : DeadGatesValid C θx R := by
    intro j hjR hpj hpl hpr; simp only [R, Finset.mem_insert, Finset.mem_singleton] at hjR
    rcases hjR with hj | hj | hj | hj
    · rw [hj, hpvt] at hpj; cases hpj
    · rw [hj] at hpl hpr; exact (false_of_reads_some_none hva_a hpx hpl hpr).elim
    · rw [hj, hpv4] at hpj; cases hpj
    · rw [hj]; refine ⟨hpo.2.1, fun u hru => ?_⟩
      have hu4 : u = v₄ := by
        have hm : u ∈ gateConsumers C (C.varCount + vother.val) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hru⟩
        rw [hocov] at hm; exact Finset.mem_singleton.mp hm
      subst hu4; exact ⟨by simp [R], by rw [hpv4]; rfl⟩
  apply im02Step_of_one hxa
  obtain ⟨E, hval, hsd⟩ := elim_one_var (by omega) hmin hxa b R {xbF} hdead
    (fun j hj => by
      simp only [R, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with hj | hj | hj | hj <;> rw [hj]
      · exact gate_reading_deg_ge_two_var_is_ND hk2 (by omega) hstd hmin (hvc ▸ hxa) (by omega) vtop.isLt hta
      · exact gate_reading_deg_ge_two_var_is_ND hk2 (by omega) hstd hmin (hvc ▸ hxa) (by omega) va.isLt hva_a
      · exact hpt.2.2.2 v₄ hv4_t
      · exact gate_reading_deg_ge_two_var_is_ND hk2 (by omega) hstd hmin (hvc ▸ hxc) (by omega) vother.isLt hoc)
    (fun v hv => by simp only [Finset.mem_singleton] at hv; subst hv; exact ⟨hab.symm, by dsimp [xbF]; omega⟩)
    (fun v hv j hjR hrj => by
      simp only [Finset.mem_singleton] at hv; subst hv
      have hm : j ∈ gateConsumers C xb := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrj⟩
      rw [hcovb] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl
      · exact Or.inl (by rw [hpvt]; rfl)
      · exfalso; simp only [R, Finset.mem_insert, Finset.mem_singleton] at hjR
        rcases hjR with h | h | h | h; exact htb' h.symm; exact hab' h.symm; exact hb4 h; exact hbo h)
    (fun v hv => by simp only [Finset.mem_singleton] at hv; subst hv; exact bonus_deg2_drop hcovb (by simp [R]))
    (by omega)
  exact ⟨b, E, hval, by rw [hRc, Finset.card_singleton] at hsd; omega⟩

/-- **Case `4.4.1` (`im02_case_4_4_1`):**
If `xa` blocks both `vtop` and `va`, blocking `vb` via `xb` and `v₄` via `vother` (`xc, xd`)
produces an ND consumer `vg ∉ {vtop, va, vb, v₄}` of `va`, so fixing `xa` removes `{vtop, va, v₄, vg}`
plus bonus `xb` (`4 + 1 = 5`). -/
theorem im02_case_4_4_1 {n k : Nat} {f : Word → Bool}
    (hk2 : 2 ≤ k) (hn : 2 * k + 5 ≤ n) (hstd : IsStronglyTwoDependent n k f) {C : B2Circuit} (hmin : LexMinSD n f C)
    {v₄ vtop va vb vother vc vd : Fin C.gates.length}
    {xa xb xc xd : Nat} (hxa : xa < n) (hxb : xb < n) (hxc : xc < n) (hxd : xd < n)
    (hab : xa ≠ xb) (hac : xa ≠ xc) (had : xa ≠ xd) (hbc : xb ≠ xc) (hbd : xb ≠ xd) (hcd : xc ≠ xd)
    (htin : (C.gates[vtop.val]'vtop.isLt).lhs < C.varCount ∧ (C.gates[vtop.val]'vtop.isLt).rhs < C.varCount)
    (hta : gateReads (C.gates[vtop.val]'vtop.isLt) xa)
    (hoc : gateReads (C.gates[vother.val]'vother.isLt) xc) (hod : gateReads (C.gates[vother.val]'vother.isLt) xd)
    (hcova : gateConsumers C xa = {vtop, va}) (hcovb : gateConsumers C xb = {vtop, vb})
    (hcovc : gateConsumers C xc = {vother, vc}) (hcovd : gateConsumers C xd = {vother, vd})
    (htcov : gateConsumers C (C.varCount + vtop.val) = {v₄}) (hocov : gateConsumers C (C.varCount + vother.val) = {v₄})
    (hd7 : ({vtop, va, vb, v₄, vother, vc, vd} : Finset (Fin C.gates.length)).card = 7)
    (hsame : gateBlockVal (C.gates[vtop.val]'vtop.isLt) xa = gateBlockVal (C.gates[va.val]'va.isLt) xa) :
    IM02Step n f C := by
  classical
  have hwf := hmin.1.1; have hvc := hmin.1.2.1; have hu := hmin.1.2.2.1; have hred := lexMinSD_reduced hmin
  have hnodup : [vtop, va, vb, v₄, vother, vc, vd].Nodup := by
    have hto : [vtop, va, vb, v₄, vother, vc, vd].toFinset = {vtop, va, vb, v₄, vother, vc, vd} := by ext u; simp
    exact nodup_of_toFinset_card_eq_length _ (by rw [hto, hd7]; rfl)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnodup
  rcases hnodup with ⟨⟨hta', htb', ht4, _, _, _⟩, ⟨hab', ha4, _, _, _⟩, ⟨hb4, _, _, _⟩, _, ⟨hoc', hod'⟩, _, _⟩
  have hda : gateRefCount C xa = 2 := by rw [← card_gateConsumers_eq_gateRefCount, hcova, Finset.card_pair hta']
  have hdb : gateRefCount C xb = 2 := by rw [← card_gateConsumers_eq_gateRefCount, hcovb, Finset.card_pair htb']
  have hdc : gateRefCount C xc = 2 := by rw [← card_gateConsumers_eq_gateRefCount, hcovc, Finset.card_pair hoc']
  have hdd : gateRefCount C xd = 2 := by rw [← card_gateConsumers_eq_gateRefCount, hcovd, Finset.card_pair hod']
  have hpt := inputGate_props hk2 (by omega) hstd hmin vtop.isLt htin.1 htin.2
  have hva_a := (Finset.mem_filter.mp (show va ∈ gateConsumers C xa by rw [hcova]; simp)).2
  have hvb_b := (Finset.mem_filter.mp (show vb ∈ gateConsumers C xb by rw [hcovb]; simp)).2
  have hv4_t : v₄ ∈ gateConsumers C (C.varCount + vtop.val) := by rw [htcov]; simp
  have hv4_o : v₄ ∈ gateConsumers C (C.varCount + vother.val) := by rw [hocov]; simp
  let xaF : Fin C.varCount := ⟨xa, hvc ▸ hxa⟩; let xbF : Fin C.varCount := ⟨xb, hvc ▸ hxb⟩
  let xcF : Fin C.varCount := ⟨xc, hvc ▸ hxc⟩; let xdF : Fin C.varCount := ⟨xd, hvc ▸ hxd⟩
  let θ₀ := (PartialAssign.empty C.varCount).set xbF (gateBlockVal (C.gates[vb.val]'vb.isLt) xb)
  obtain ⟨bc, bd, hpvo⟩ := exists_assign_force_inputGate hwf hred hu θ₀ (hvc ▸ hxc) (hvc ▸ hxd) hcd hoc hod
    (gateBlockVal (C.gates[v₄.val]'v₄.isLt) (C.varCount + vother.val))
  let θb := (θ₀.set xcF bc).set xdF bd
  have hcntb : θb.fixedCount + 2 * k ≤ n := by
    have := fixedCount_set3_empty xbF xcF xdF (gateBlockVal (C.gates[vb.val]'vb.isLt) xb) bc bd
    dsimp only [θb, θ₀]; omega
  have hθb_nd : ∀ y ∈ degVarFinset C, θb y = none :=
    set3_deg_none hred (x := xbF) (y := xcF) (z := xdF) (by dsimp [xbF]; omega)
      (by dsimp [xcF]; omega) (by dsimp [xdF]; omega) (gateBlockVal (C.gates[vb.val]'vb.isLt) xb) bc bd
  have hxa_free : θb xaF = none := by
    simp [θb, θ₀, PartialAssign.set, PartialAssign.empty,
      show xaF ≠ xbF from fun e => hab (congrArg Fin.val e),
      show xaF ≠ xcF from fun e => hac (congrArg Fin.val e),
      show xaF ≠ xdF from fun e => had (congrArg Fin.val e)]
  have hpxb : propWire C θb xb = some (gateBlockVal (C.gates[vb.val]'vb.isLt) xb) := by
    change propWire C θb xbF.val = _; unfold propWire
    simp [xbF.isLt, θb, θ₀, PartialAssign.set,
      show xbF ≠ xcF from fun e => hbc (congrArg Fin.val e),
      show xbF ≠ xdF from fun e => hbd (congrArg Fin.val e)]
  have hpvb := propWire_eq_gateBlockOut_of_blockVal hwf hred hu θb vb.isLt hvb_b hpxb
  have hpv4 := propWire_eq_gateBlockOut_of_blockVal hwf hred hu θb v₄.isLt (Finset.mem_filter.mp hv4_o).2 hpvo
  have hva_no_out := not_out_of_reads_var hk2 (by omega) hstd hmin hxa hva_a
  obtain ⟨vg, hvg_nS, hvg_nd, hvg_unb, j, hjS, hrvg⟩ := exists_nd_consumer_of_closed_set hk2 (by omega) hstd hmin
    θb hcntb hθb_nd hxa_free (by dsimp [xaF]; omega) ({vtop, va} : Finset _)
    (fun j hj => by simp only [Finset.mem_insert, Finset.mem_singleton] at hj
                    rcases hj with rfl | rfl; exact hpt.2.1; exact hva_no_out)
    (fun m hrm hm_n => absurd (by rw [← hcova]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrm⟩) hm_n)
  have hja : j = va := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hjS
    rcases hjS with hj | hj
    · exfalso; rw [hj] at hrvg
      have hu4 : vg = v₄ := by
        have hm : vg ∈ gateConsumers C (C.varCount + vtop.val) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrvg⟩
        rw [htcov] at hm; exact Finset.mem_singleton.mp hm
      rw [hu4, hpv4] at hvg_unb; cases hvg_unb
    · exact hj
  rw [hja] at hrvg; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hvg_nS
  have hvg_nb : vg ≠ vb := fun h => by rw [h, hpvb] at hvg_unb; cases hvg_unb
  have hvg_n4 : vg ≠ v₄ := fun h => by rw [h, hpv4] at hvg_unb; cases hvg_unb
  let R : Finset (Fin C.gates.length) := {vtop, va, v₄, vg}
  have hRc : R.card = 4 := card_finset4 ⟨hta', ht4, Ne.symm hvg_nS.1⟩ ⟨ha4, Ne.symm hvg_nS.2⟩ hvg_n4.symm
  let b := gateBlockVal (C.gates[vtop.val]'vtop.isLt) xa; have hpx := propWire_set_self C (hvc ▸ hxa) b
  have hpvt := propWire_eq_gateBlockOut_of_blockVal hwf hred hu _ vtop.isLt hta hpx
  have hpva := propWire_eq_gateBlockOut_of_blockVal hwf hred hu _ va.isLt hva_a
    (by rw [hpx]; dsimp only [b]; rw [hsame])
  apply im02Step_of_one hxa
  obtain ⟨E, hval, hsd⟩ := elim_one_var_no_dead (by omega) hmin hxa b R {xbF}
    (fun m hm => by
      simp only [R, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with hm | hm | hm | hm <;> rw [hm]
      · exact Or.inl (by rw [hpvt]; rfl)
      · exact Or.inl (by rw [hpva]; rfl)
      · exact Or.inr (propWire_input_isSome_of_reads _ (Finset.mem_filter.mp hv4_t).2 (by rw [hpvt]; rfl))
      · exact Or.inr (propWire_input_isSome_of_reads _ hrvg (by rw [hpva]; rfl)))
    (fun m hm => by
      simp only [R, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with hm | hm | hm | hm <;> rw [hm]
      · exact gate_reading_deg_ge_two_var_is_ND hk2 (by omega) hstd hmin (hvc ▸ hxa) (by omega) vtop.isLt hta
      · exact gate_reading_deg_ge_two_var_is_ND hk2 (by omega) hstd hmin (hvc ▸ hxa) (by omega) va.isLt hva_a
      · exact hpt.2.2.2 v₄ hv4_t
      · exact hvg_nd)
    (fun v hv => by simp only [Finset.mem_singleton] at hv; subst hv; exact ⟨hab.symm, by dsimp [xbF]; omega⟩)
    (fun v hv m hmR hrm => by
      simp only [Finset.mem_singleton] at hv; subst hv
      have hm : m ∈ gateConsumers C xb := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrm⟩
      rw [hcovb] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl
      · rw [hpvt]; rfl
      · exfalso; simp only [R, Finset.mem_insert, Finset.mem_singleton] at hmR
        rcases hmR with h | h | h | h; exact htb' h.symm; exact hab' h.symm; exact hb4 h; exact hvg_nb h.symm)
    (fun v hv => by simp only [Finset.mem_singleton] at hv; subst hv; exact bonus_deg2_drop hcovb (by simp [R]))
    (by omega)
  exact ⟨b, E, hval, by rw [hRc, Finset.card_singleton] at hsd; omega⟩

/-- **Complete Case 4 (`im02_case_4`):**
When every max-depth gate `v` (`gateDistToOut C v = D`) has `deg(lhs) = deg(rhs) = 2` and
`deg(v) = 1`, yields `IM02Step n f C` across Cases `4.2, 4.3, 4.4.1, 4.4.2, 4.4.3.1..4.4.3.5`. -/
theorem im02_case_4 {n k : Nat} {f : Word → Bool}
    (hk2 : 2 ≤ k) (hn : 2 * k + 5 ≤ n) (hstd : IsStronglyTwoDependent n k f) {C : B2Circuit} (hmin : LexMinSD n f C)
    {D : Nat} (hmaxD : ∀ m < C.gates.length, gateDistToOut C m ≤ D)
    (hall_22_1 : ∀ u : Fin C.gates.length, gateDistToOut C u.val = D →
      gateRefCount C (C.gates[u.val]'u.isLt).lhs = 2 ∧
      gateRefCount C (C.gates[u.val]'u.isLt).rhs = 2 ∧
      gateRefCount C (C.varCount + u.val) = 1)
    {v₁ : Fin C.gates.length} (hv1_D : gateDistToOut C v₁.val = D) :
    IM02Step n f C := by
  classical
  have hwf := hmin.1.1; have hvc := hmin.1.2.1; have hu := hmin.1.2.2.1; have hred := lexMinSD_reduced hmin
  have h2d := isStronglyTwoDependent_twoDep (by omega) hstd
  have hv1_in := maxDepth_gate_inputs_are_vars hwf hmaxD v₁.isLt hv1_D
  have ⟨hdeg1, hdeg2, hv1_deg1⟩ := hall_22_1 v₁ hv1_D; let x₁ := (C.gates[v₁.val]'v₁.isLt).lhs
  let x₂ := (C.gates[v₁.val]'v₁.isLt).rhs; have hne12 : x₁ ≠ x₂ := (hred v₁.val v₁.isLt).2.1
  have hx1_lt : x₁ < n := (by omega); have hx2_lt : x₂ < n := by omega
  have hv1_1 : v₁ ∈ gateConsumers C x₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩
  have hv1_2 : v₁ ∈ gateConsumers C x₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr rfl⟩
  obtain ⟨v₂, h12, hv2_1, hcov1⟩ := extract_deg2_other hv1_1 hdeg1
  obtain ⟨v₃, h13, hv3_2, hcov2⟩ := extract_deg2_other hv1_2 hdeg2
  have h23 := twoDep_deg2_pair_distinct (by omega) h2d hmin hx1_lt hx2_lt hne12 h12 hcov1 hcov2
  obtain ⟨v₄, hv1_cov⟩ := Finset.card_eq_one.mp (by rw [card_gateConsumers_eq_gateRefCount]; exact hv1_deg1)
  have hv4_in : v₄ ∈ gateConsumers C (C.varCount + v₁.val) := by rw [hv1_cov]; simp
  have hr4_1 : gateReads (C.gates[v₄.val]'v₄.isLt) (C.varCount + v₁.val) := (Finset.mem_filter.mp hv4_in).2
  have hp1 := inputGate_props hk2 (by omega) hstd hmin v₁.isLt hv1_in.1 hv1_in.2
  obtain ⟨k₄, hk₄, _, hrk₄, _, hksib⟩ := maxDepth_gate_child_and_sibling hwf hmaxD v₁.isLt hv1_D (by omega)
  have hk4_eq : (⟨k₄, hk₄⟩ : Fin C.gates.length) = v₄ := by
    have hm : (⟨k₄, hk₄⟩ : Fin C.gates.length) ∈ gateConsumers C (C.varCount + v₁.val) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrk₄⟩
    rw [hv1_cov] at hm; exact Finset.mem_singleton.mp hm
  let w := if (C.gates[v₄.val]'v₄.isLt).lhs = C.varCount + v₁.val
    then (C.gates[v₄.val]'v₄.isLt).rhs else (C.gates[v₄.val]'v₄.isLt).lhs
  have hw_ne : w ≠ C.varCount + v₁.val := by
    have hlr := (hred v₄.val v₄.isLt).2.1; dsimp only [w]; split_ifs with h
    · exact fun e => hlr (h.trans e.symm)
    · exact h
  have hr4_w : gateReads (C.gates[v₄.val]'v₄.isLt) w := by
    dsimp only [w]; split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hgw4 : (C.gates[v₄.val]'v₄.isLt).lhs < C.varCount + v₄.val ∧
      (C.gates[v₄.val]'v₄.isLt).rhs < C.varCount + v₄.val := by simpa using hwf.2 v₄
  have hw_lt : w < C.varCount + C.gates.length := by dsimp only [w]; split_ifs <;> omega
  by_cases hwin : w < C.varCount
  · exact im02_case_4_3 hk2 (by omega) hstd hmin hv1_in.1 hv1_in.2 hne12 (Or.inl rfl) (Or.inr rfl)
      hdeg1 hdeg2 hv1_cov hwin hr4_w
  · let v₅ : Fin C.gates.length := ⟨w - C.varCount, by omega⟩
    have hw_eq : w = C.varCount + v₅.val := by dsimp only [v₅]; omega
    have h5_info := hksib v₅.val v₅.isLt (by
      have hv4_val : k₄ = v₄.val := congrArg Fin.val hk4_eq
      subst hv4_val; exact hw_eq ▸ hr4_w)
    have h5_D : gateDistToOut C v₅.val = D := h5_info.1
    have hv5_in : (C.gates[v₅.val]'v₅.isLt).lhs < C.varCount ∧ (C.gates[v₅.val]'v₅.isLt).rhs < C.varCount := h5_info.2
    have ⟨hdeg4, hdeg5, hv5_deg1⟩ := hall_22_1 v₅ h5_D
    by_cases h52 : v₅ = v₂
    · exact absurd (im02_case_4_2 hk2 (by omega) hstd hmin h12 hv1_in.1 hv1_in.2
        (h52 ▸ hv5_in.1) (h52 ▸ hv5_in.2) hne12 (Or.inl rfl) (Or.inr rfl) hcov1 hdeg2) id
    by_cases h53 : v₅ = v₃
    · exact absurd (im02_case_4_2 hk2 (by omega) hstd hmin h13 hv1_in.1 hv1_in.2
        (h53 ▸ hv5_in.1) (h53 ▸ hv5_in.2) hne12.symm (Or.inr rfl) (Or.inl rfl) hcov2 hdeg1) id
    let x₄ := (C.gates[v₅.val]'v₅.isLt).lhs; let x₅ := (C.gates[v₅.val]'v₅.isLt).rhs
    have hne45 : x₄ ≠ x₅ := (hred v₅.val v₅.isLt).2.1; have hx4_lt : x₄ < n := by omega
    have hx5_lt : x₅ < n := by omega
    have hv5_4 : v₅ ∈ gateConsumers C x₄ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩
    have hv5_5 : v₅ ∈ gateConsumers C x₅ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr rfl⟩
    obtain ⟨v₆, h56, hv6_4, hcov4⟩ := extract_deg2_other hv5_4 hdeg4
    obtain ⟨v₇, h57, hv7_5, hcov5⟩ := extract_deg2_other hv5_5 hdeg5
    have h67 := twoDep_deg2_pair_distinct (by omega) h2d hmin hx4_lt hx5_lt hne45 h56 hcov4 hcov5
    have hv4_5 : v₄ ∈ gateConsumers C (C.varCount + v₅.val) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_eq ▸ hr4_w⟩
    have hv5_cov : gateConsumers C (C.varCount + v₅.val) = {v₄} := by
      obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp (by rw [card_gateConsumers_eq_gateRefCount]; exact hv5_deg1)
      exact (Finset.mem_singleton.mp (hu_eq ▸ hv4_5)) ▸ hu_eq
    have h15 : v₁ ≠ v₅ := fun h => hw_ne (hw_eq.trans (congrArg (C.varCount + ·) (congrArg Fin.val h.symm)))
    have h4_nx1 : v₄ ∉ gateConsumers C x₁ := fun hm =>
      lexMinSD_no_triangle (by omega) h2d hmin hx1_lt v₁.isLt v₄.isLt (Or.inl rfl) ⟨(Finset.mem_filter.mp hm).2,
        hvc ▸ hr4_1⟩
    have h4_nx2 : v₄ ∉ gateConsumers C x₂ := fun hm =>
      lexMinSD_no_triangle (by omega) h2d hmin hx2_lt v₁.isLt v₄.isLt (Or.inr rfl) ⟨(Finset.mem_filter.mp hm).2,
        hvc ▸ hr4_1⟩
    have h4_nx4 : v₄ ∉ gateConsumers C x₄ := fun hm =>
      lexMinSD_no_triangle (by omega) h2d hmin hx4_lt v₅.isLt v₄.isLt (Or.inl rfl) ⟨(Finset.mem_filter.mp hm).2,
        hvc ▸ (hw_eq ▸ hr4_w)⟩
    have h4_nx5 : v₄ ∉ gateConsumers C x₅ := fun hm =>
      lexMinSD_no_triangle (by omega) h2d hmin hx5_lt v₅.isLt v₄.isLt (Or.inr rfl) ⟨(Finset.mem_filter.mp hm).2,
        hvc ▸ (hw_eq ▸ hr4_w)⟩
    have h14 : v₁ ≠ v₄ := fun h => h4_nx1 (h ▸ hv1_1); have h24 : v₂ ≠ v₄ := fun h => h4_nx1 (h ▸ hv2_1)
    have h34 : v₃ ≠ v₄ := fun h => h4_nx2 (h ▸ hv3_2); have h45 : v₄ ≠ v₅ := fun h => h4_nx4 (h ▸ hv5_4)
    have h46 : v₄ ≠ v₆ := fun h => h4_nx4 (h ▸ hv6_4); have h47 : v₄ ≠ v₇ := fun h => h4_nx5 (h ▸ hv7_5)
    have hne_x45 : ∀ (xa xb : Nat) (vb : Fin C.gates.length),
        v₅ ∈ gateConsumers C xa → gateConsumers C xb = {v₁, vb} → v₅ ≠ vb → xa ≠ xb := fun _ xb _ h5a hb h5b h => by
      have hm : v₅ ∈ gateConsumers C xb := h ▸ h5a
      rw [hb] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h' | h'; exact h15 h'.symm; exact h5b h'
    have hx4_n1 := hne_x45 x₄ x₁ v₂ hv5_4 hcov1 h52; have hx4_n2 := hne_x45 x₄ x₂ v₃ hv5_4 hcov2 h53
    have hx5_n1 := hne_x45 x₅ x₁ v₂ hv5_5 hcov1 h52; have hx5_n2 := hne_x45 x₅ x₂ v₃ hv5_5 hcov2 h53
    have h16 : v₁ ≠ v₆ := fun h => by rcases (Finset.mem_filter.mp (h ▸ hv6_4)).2 with hl | hr <;> omega
    have h17 : v₁ ≠ v₇ := fun h => by rcases (Finset.mem_filter.mp (h ▸ hv7_5)).2 with hl | hr <;> omega
    have hno_23_67 : ∀ (xa xb xc : Nat) (hxa : xa < n) (hxb : xb < n) (hxc : xc < n),
        xa ≠ xb → xa ≠ xc → xb ≠ xc →
        gateReads (C.gates[v₁.val]'v₁.isLt) xa → gateReads (C.gates[v₁.val]'v₁.isLt) xb →
        gateRefCount C xa = 2 → gateRefCount C xb = 2 → gateRefCount C xc = 2 →
        ∀ (va vc : Fin C.gates.length), gateConsumers C xa = {v₁, va} →
        vc ∈ gateConsumers C xc → va ≠ vc := by
      intro xa xb xc hxa hxb hxc hab hac hbc hra hrb hda hdb hdc va vc hcova hvc_c hEq; subst hEq
      let θ := ((PartialAssign.empty C.varCount).set ⟨xb, hvc ▸ hxb⟩ (gateBlockVal (C.gates[v₁.val]'v₁.isLt) xb)).set
        ⟨xc, hvc ▸ hxc⟩ (gateBlockVal (C.gates[va.val]'va.isLt) xc)
      have hcnt : θ.fixedCount + 2 * k ≤ n := by
        have := fixedCount_set_set_empty (⟨xb, hvc ▸ hxb⟩ : Fin C.varCount) ⟨xc, hvc ▸ hxc⟩
          (gateBlockVal (C.gates[v₁.val]'v₁.isLt) xb) (gateBlockVal (C.gates[va.val]'va.isLt) xc)
        dsimp only [θ]; omega
      have hθ_nd : ∀ y ∈ degVarFinset C, θ y = none :=
        set2_deg_none hred (x := ⟨xb, hvc ▸ hxb⟩) (y := ⟨xc, hvc ▸ hxc⟩)
          (by dsimp only; omega) (by dsimp only; omega) _ _
      have hxa_free : θ ⟨xa, hvc ▸ hxa⟩ = none := by
        simp [θ, PartialAssign.set, PartialAssign.empty,
          show (⟨xa, hvc ▸ hxa⟩ : Fin C.varCount) ≠ ⟨xb, hvc ▸ hxb⟩ from fun e => hab (congrArg Fin.val e),
          show (⟨xa, hvc ▸ hxa⟩ : Fin C.varCount) ≠ ⟨xc, hvc ▸ hxc⟩ from fun e => hac (congrArg Fin.val e)]
      have hpb : propWire C θ xb = some (gateBlockVal (C.gates[v₁.val]'v₁.isLt) xb) := by
        unfold propWire; simp [hvc ▸ hxb, θ, PartialAssign.set,
          show (⟨xb, hvc ▸ hxb⟩ : Fin C.varCount) ≠ ⟨xc, hvc ▸ hxc⟩ from fun e => hbc (congrArg Fin.val e)]
      have hpc : propWire C θ xc = some (gateBlockVal (C.gates[va.val]'va.isLt) xc) := by
        unfold propWire; simp [hvc ▸ hxc, θ, PartialAssign.set]
      have hpv1 := propWire_eq_gateBlockOut_of_blockVal hwf hred hu θ v₁.isLt hrb hpb
      have hpva := propWire_eq_gateBlockOut_of_blockVal hwf hred hu θ va.isLt (Finset.mem_filter.mp hvc_c).2 hpc
      obtain ⟨_, _, _, _, j, hj, _⟩ := exists_nd_consumer_of_closed_set hk2 (by omega) hstd hmin
        θ hcnt hθ_nd hxa_free (by dsimp only; omega) ∅ (fun _ h => by cases h) (fun m hrm _ => by
          have hm : m ∈ gateConsumers C xa := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrm⟩
          rw [hcova] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl; exact Or.inl (by rw [hpv1]; rfl); exact Or.inl (by rw [hpva]; rfl))
      exact Finset.notMem_empty j hj
    have h26 :=
      hno_23_67 x₁ x₂ x₄ hx1_lt hx2_lt hx4_lt hne12 hx4_n1.symm hx4_n2.symm (Or.inl rfl) (Or.inr rfl) hdeg1 hdeg2 hdeg4
      v₂ v₆ hcov1 hv6_4
    have h27 :=
      hno_23_67 x₁ x₂ x₅ hx1_lt hx2_lt hx5_lt hne12 hx5_n1.symm hx5_n2.symm (Or.inl rfl) (Or.inr rfl) hdeg1 hdeg2 hdeg5
      v₂ v₇ hcov1 hv7_5
    have h36 :=
      hno_23_67 x₂ x₁ x₄ hx2_lt hx1_lt hx4_lt hne12.symm hx4_n2.symm hx4_n1.symm (Or.inr rfl) (Or.inl rfl) hdeg2 hdeg1
      hdeg4 v₃ v₆ hcov2 hv6_4
    have h37 :=
      hno_23_67 x₂ x₁ x₅ hx2_lt hx1_lt hx5_lt hne12.symm hx5_n2.symm hx5_n1.symm (Or.inr rfl) (Or.inl rfl) hdeg2 hdeg1
      hdeg5 v₃ v₇ hcov2 hv7_5
    have hdist7 : ({v₁, v₂, v₃, v₄, v₅, v₆, v₇} : Finset (Fin C.gates.length)).card = 7 := by
      rw [Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h12, h13, h14, h15, h16, h17⟩),
        Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h23, h24, Ne.symm h52, h26, h27⟩),
        card_finset5 ⟨h34, Ne.symm h53, h36, h37⟩ ⟨h45, h46, h47⟩ ⟨h56, h57⟩ h67]
    have hdist7_R : ({v₅, v₆, v₇, v₄, v₁, v₂, v₃} : Finset (Fin C.gates.length)).card = 7 := by
      rw [finset7_swap_sides]; exact hdist7
    by_cases h442_1 : gateBlockOut (C.gates[v₁.val]'v₁.isLt) =
        gateBlockVal (C.gates[v₄.val]'v₄.isLt) (C.varCount + v₁.val)
    · exact im02_case_4_4_2 hk2 hn hstd hmin hx1_lt hx2_lt hx4_lt hx5_lt hne12 hv1_in hv5_in
        (Or.inl rfl) (Or.inl rfl) hcov1 hcov2 hcov4 hv1_cov hv5_cov hdist7 h442_1
    by_cases h442_5 : gateBlockOut (C.gates[v₅.val]'v₅.isLt) =
        gateBlockVal (C.gates[v₄.val]'v₄.isLt) (C.varCount + v₅.val)
    · exact im02_case_4_4_2 hk2 hn hstd hmin hx4_lt hx5_lt hx1_lt hx2_lt hne45 hv5_in hv1_in
        (Or.inl rfl) (Or.inl rfl) hcov4 hcov5 hcov1 hv5_cov hv1_cov hdist7_R h442_5
    by_cases h441_1 : gateBlockVal (C.gates[v₁.val]'v₁.isLt) x₁ = gateBlockVal (C.gates[v₂.val]'v₂.isLt) x₁
    · exact im02_case_4_4_1 hk2 hn hstd hmin hx1_lt hx2_lt hx4_lt hx5_lt hne12 hx4_n1.symm hx5_n1.symm
        hx4_n2.symm hx5_n2.symm hne45 hv1_in (Or.inl rfl) (Or.inl rfl) (Or.inr rfl)
        hcov1 hcov2 hcov4 hcov5 hv1_cov hv5_cov hdist7 h441_1
    by_cases h441_2 : gateBlockVal (C.gates[v₁.val]'v₁.isLt) x₂ = gateBlockVal (C.gates[v₃.val]'v₃.isLt) x₂
    · exact im02_case_4_4_1 hk2 hn hstd hmin hx2_lt hx1_lt hx4_lt hx5_lt hne12.symm hx4_n2.symm hx5_n2.symm
        hx4_n1.symm hx5_n1.symm hne45 hv1_in (Or.inr rfl) (Or.inl rfl) (Or.inr rfl)
        hcov2 hcov1 hcov4 hcov5 hv1_cov hv5_cov (by rw [finset7_swap_bc]; exact hdist7) h441_2
    by_cases h441_4 : gateBlockVal (C.gates[v₅.val]'v₅.isLt) x₄ = gateBlockVal (C.gates[v₆.val]'v₆.isLt) x₄
    · exact im02_case_4_4_1 hk2 hn hstd hmin hx4_lt hx5_lt hx1_lt hx2_lt hne45 hx4_n1 hx4_n2 hx5_n1 hx5_n2
        hne12 hv5_in (Or.inl rfl) (Or.inl rfl) (Or.inr rfl)
        hcov4 hcov5 hcov1 hcov2 hv5_cov hv1_cov hdist7_R h441_4
    by_cases h441_5 : gateBlockVal (C.gates[v₅.val]'v₅.isLt) x₅ = gateBlockVal (C.gates[v₇.val]'v₇.isLt) x₅
    · exact im02_case_4_4_1 hk2 hn hstd hmin hx5_lt hx4_lt hx1_lt hx2_lt hne45.symm hx5_n1 hx5_n2 hx4_n1 hx4_n2
        hne12 hv5_in (Or.inr rfl) (Or.inl rfl) (Or.inr rfl)
        hcov5 hcov4 hcov1 hcov2 hv5_cov hv1_cov (by rw [finset7_swap_sides_fg]; exact hdist7) h441_5
    -- **Case 4.4.3**: Neither 4.4.1 nor 4.4.2 holds! Pick consumer `v₁₀` of `v₄` and call `im02_case_4_4_one_side` on
    -- BOTH sides!
    obtain ⟨ba, bb, hpv1_f⟩ := exists_assign_force_inputGate hwf hred hu (PartialAssign.empty C.varCount)
      hv1_in.1 hv1_in.2 hne12 (Or.inl rfl) (Or.inr rfl)
      (gateBlockVal (C.gates[v₄.val]'v₄.isLt) (C.varCount + v₁.val))
    let θ4 := ((PartialAssign.empty C.varCount).set ⟨x₁, hv1_in.1⟩ ba).set ⟨x₂, hv1_in.2⟩ bb
    have hpv4_f := propWire_eq_gateBlockOut_of_blockVal hwf hred hu θ4 v₄.isLt hr4_1 hpv1_f
    have hv4_pos := (not_out_of_prop_const hk2 (by omega) hstd hmin θ4
      (by
        have := fixedCount_set_set_empty (⟨x₁, hv1_in.1⟩ : Fin C.varCount) ⟨x₂, hv1_in.2⟩ ba bb
        dsimp only [θ4]; omega)
      v₄.isLt hpv4_f).2
    obtain ⟨v₁₀, hv10_in⟩ := Finset.card_pos.mp (by rw [card_gateConsumers_eq_gateRefCount]; exact hv4_pos)
    rcases im02_case_4_4_one_side hk2 hn hstd hmin hv1_in.1 hv1_in.2 hv5_in.1 hv5_in.2 hne12 hne45
      (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) (Or.inr rfl) hcov1 hcov2 hcov4 hcov5 hv1_cov hv5_cov
      hv10_in hdist7 h441_1 h441_2 h441_4 h441_5 h442_1 h442_5 with hstep | hv10_left
    · exact hstep
    · rcases im02_case_4_4_one_side hk2 hn hstd hmin hv5_in.1 hv5_in.2 hv1_in.1 hv1_in.2 hne45 hne12
        (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) (Or.inr rfl) hcov4 hcov5 hcov1 hcov2 hv5_cov hv1_cov
        hv10_in hdist7_R h441_4 h441_5 h441_1 h441_2 h442_5 h442_1 with hstep | hv10_right
      · exact hstep
      · exfalso
        have hr10_4 := (Finset.mem_filter.mp hv10_in).2
        have hL : ∃ wL ∈ ({v₂, v₃} : Finset _), gateReads (C.gates[v₁₀.val]'v₁₀.isLt) (C.varCount + wL.val) := by
          rcases Finset.mem_union.mp hv10_left with h2 | h3
          · exact ⟨v₂, by simp, (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2⟩
          · exact ⟨v₃, by simp, (Finset.mem_filter.mp (Finset.mem_filter.mp h3).1).2⟩
        have hR : ∃ wR ∈ ({v₆, v₇} : Finset _), gateReads (C.gates[v₁₀.val]'v₁₀.isLt) (C.varCount + wR.val) := by
          rcases Finset.mem_union.mp hv10_right with h6 | h7
          · exact ⟨v₆, by simp, (Finset.mem_filter.mp (Finset.mem_filter.mp h6).1).2⟩
          · exact ⟨v₇, by simp, (Finset.mem_filter.mp (Finset.mem_filter.mp h7).1).2⟩
        obtain ⟨wL, hwL, hrL⟩ := hL; obtain ⟨wR, hwR, hrR⟩ := hR
        have hwL_ne4 : C.varCount + v₄.val ≠ C.varCount + wL.val := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hwL
          rcases hwL with rfl | rfl <;> intro e
          · exact h24 (Fin.ext (by omega)).symm
          · exact h34 (Fin.ext (by omega)).symm
        rcases gateReads_eq_or_eq hwL_ne4 hr10_4 hrL hrR with e4 | eL
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hwR
          rcases hwR with rfl | rfl
          · exact h46 (Fin.ext (by omega)).symm
          · exact h47 (Fin.ext (by omega)).symm
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hwL hwR
          rcases hwL with rfl | rfl <;> rcases hwR with rfl | rfl
          · exact h26 (Fin.ext (by omega)).symm
          · exact h27 (Fin.ext (by omega)).symm
          · exact h36 (Fin.ext (by omega)).symm
          · exact h37 (Fin.ext (by omega)).symm

/-! ## Section 4: Lemma 4.1 Dispatch, Headline Lower Bounds, & Tightness Witness -/

/-- **Complete Lemma 4.1 (`im02_lemma_4_1_step`):**
For every `(n, k)`-Strongly-Two-Dependent Boolean function (`2 ≤ k`, `2 * k + 5 ≤ n`) and
every `LexMinSD n f C` circuit, `IM02Step n f C` holds: either 1 variable eliminates `ΔSD ≥ 5`
or 2 variables eliminate `ΔSD ≥ 10`. Non-recursive 5-tier dispatch over all max-depth gates. -/
theorem im02_lemma_4_1_step {n k : Nat} {f : Word → Bool}
    (hk2 : 2 ≤ k) (hn : 2 * k + 5 ≤ n) (hstd : IsStronglyTwoDependent n k f)
    {C : B2Circuit} (hmin : LexMinSD n f C) : IM02Step n f C := by
  classical
  have hwf := hmin.1.1; have hvc := hmin.1.2.1; have hcomp := hmin.1.2.2.2; have hred := lexMinSD_reduced hmin
  have h2d := isStronglyTwoDependent_twoDep (by omega) hstd
  obtain ⟨j_out, _, hj_out, _⟩ := twoDep_out_is_gate (by omega) h2d hwf hvc hcomp
  obtain ⟨D, hmaxD, j₀, hj₀, hv0_D⟩ := exists_max_gateDistToOut (C := C) (by omega)
  let v₀ : Fin C.gates.length := ⟨j₀, hj₀⟩
  have hmax_props : ∀ u : Fin C.gates.length, gateDistToOut C u.val = D →
      (C.gates[u.val]'u.isLt).lhs < C.varCount ∧ (C.gates[u.val]'u.isLt).rhs < C.varCount ∧
      2 ≤ gateRefCount C (C.gates[u.val]'u.isLt).lhs ∧
      2 ≤ gateRefCount C (C.gates[u.val]'u.isLt).rhs ∧
      0 < gateRefCount C (C.varCount + u.val) := by
    intro u huD; have hin := maxDepth_gate_inputs_are_vars hwf hmaxD u.isLt huD
    have hp := inputGate_props hk2 (by omega) hstd hmin u.isLt hin.1 hin.2
    exact ⟨hin.1, hin.2, hp.1.1, hp.1.2, hp.2.2.1⟩
  -- Tier 1 (`Case 1`): some max-depth gate has an input of degree ≥ 4.
  by_cases hT1 : ∃ u : Fin C.gates.length, gateDistToOut C u.val = D ∧
      (4 ≤ gateRefCount C (C.gates[u.val]'u.isLt).lhs ∨ 4 ≤ gateRefCount C (C.gates[u.val]'u.isLt).rhs)
  · obtain ⟨u, huD, h4⟩ := hT1
    have hp := hmax_props u huD
    rcases h4 with h4l | h4r
    · exact im02Step_of_one (by omega) (im02_case_1 hk2 (by omega) hstd hmin hp.1 hp.2.1 (Or.inl rfl) h4l)
    · exact im02Step_of_one (by omega) (im02_case_1 hk2 (by omega) hstd hmin hp.1 hp.2.1 (Or.inr rfl) h4r)
  push Not at hT1
  -- Tier 2 (`Case 3`): some max-depth gate has degrees `(3, 2)` or `(2, 3)`.
  by_cases hT2 : ∃ u : Fin C.gates.length, gateDistToOut C u.val = D ∧
      ((gateRefCount C (C.gates[u.val]'u.isLt).lhs = 3 ∧
        gateRefCount C (C.gates[u.val]'u.isLt).rhs = 2) ∨
       (gateRefCount C (C.gates[u.val]'u.isLt).lhs = 2 ∧
        gateRefCount C (C.gates[u.val]'u.isLt).rhs = 3))
  · obtain ⟨u, huD, h32⟩ := hT2
    have hp := hmax_props u huD; have hne := (hred u.val u.isLt).2.1
    rcases h32 with ⟨hl3, hr2⟩ | ⟨hl2, hr3⟩
    · exact im02Step_of_one (by omega) (im02_case_3 hk2 (by omega) hstd hmin hp.1 hp.2.1 hne
        (Or.inl rfl) (Or.inr rfl) hl3 hr2)
    · exact im02Step_of_one (by omega) (im02_case_3 hk2 (by omega) hstd hmin hp.1 hp.2.1 hne.symm
        (Or.inr rfl) (Or.inl rfl) hr3 hl2)
  push Not at hT2
  -- Tier 3 (`deg(u) ≥ 2`): some max-depth gate has out-degree ≥ 2 (`Case 2.3.1` or `Case 4.1`).
  by_cases hT3 : ∃ u : Fin C.gates.length, gateDistToOut C u.val = D ∧ 2 ≤ gateRefCount C (C.varCount + u.val)
  · obtain ⟨u, huD, hdu2⟩ := hT3
    have hp := hmax_props u huD; have hne := (hred u.val u.isLt).2.1; have hlt4 := hT1 u huD; have hno32 := hT2 u huD
    by_cases hl3 : gateRefCount C (C.gates[u.val]'u.isLt).lhs = 3
    · have hr3 : gateRefCount C (C.gates[u.val]'u.isLt).rhs = 3 := by omega
      exact im02_case_2_high_fanout hk2 (by omega) hstd hmin hp.1 hp.2.1 hne
        (Or.inl rfl) (Or.inr rfl) hl3 hr3 (Or.inr hdu2)
    · have hl2 : gateRefCount C (C.gates[u.val]'u.isLt).lhs = 2 := by omega
      have hr2 : gateRefCount C (C.gates[u.val]'u.isLt).rhs = 2 := by omega
      exact im02_case_4_1 hk2 (by omega) hstd hmin hp.1 hp.2.1 hne (Or.inl rfl) (Or.inr rfl) hl2 hr2 hdu2
  push Not at hT3
  have hall_deg1 : ∀ u : Fin C.gates.length, gateDistToOut C u.val = D →
      gateRefCount C (C.varCount + u.val) = 1 := fun u huD => by
    have hp := hmax_props u huD; have hlt2 := hT3 u huD; omega
  -- Tier 4 (`Case 2`): some max-depth gate has degrees `(3, 3)`.
  by_cases hT4 : ∃ u : Fin C.gates.length, gateDistToOut C u.val = D ∧
      gateRefCount C (C.gates[u.val]'u.isLt).lhs = 3 ∧
      gateRefCount C (C.gates[u.val]'u.isLt).rhs = 3
  · obtain ⟨u, huD, hl3, hr3⟩ := hT4
    exact im02_case_2 hk2 hn hstd hmin hmaxD hall_deg1 huD (hred u.val u.isLt).2.1 (Or.inl rfl) (Or.inr rfl) hl3 hr3
  push Not at hT4
  -- Tier 5 (`Case 4`): every max-depth gate has degrees `(2, 2)` and out-degree `1`!
  have hall_22_1 : ∀ u : Fin C.gates.length, gateDistToOut C u.val = D →
      gateRefCount C (C.gates[u.val]'u.isLt).lhs = 2 ∧
      gateRefCount C (C.gates[u.val]'u.isLt).rhs = 2 ∧
      gateRefCount C (C.varCount + u.val) = 1 := fun u huD => by
    have hp := hmax_props u huD; have hlt4 := hT1 u huD; have hno32 := hT2 u huD; have hno33 := hT4 u huD
    exact ⟨by omega, by omega, hall_deg1 u huD⟩
  exact im02_case_4 hk2 hn hstd hmin hmaxD hall_22_1 (v₁ := v₀) hv0_D

/-- **Iwama–Morizumi (*MFCS* 2002, Theorem 4.2, `doi:10.1007/3-540-45687-2_29`):**
Every well-formed `U_2` circuit computing an `(n, k)`-Strongly-Two-Dependent Boolean function
(`2 ≤ k`) satisfies `5 * (n - (2 * k + 4)) ≤ C.size + k` (i.e., `C.size ≥ 5n - 11k - 20`). -/
theorem iwamaMorizumi02_stronglyTwoDep_five_n_lb {n k : Nat} {f : Word → Bool}
    (hk2 : 2 ≤ k) (hstd : IsStronglyTwoDependent n k f)
    {C : B2Circuit} (hwf : C.WellFormed) (hvc : C.varCount = n) (hu : C.IsU2)
    (hcomp : ∀ z, z.length = n → C.eval z = f z) :
    5 * (n - (2 * k + 4)) ≤ C.size + k := by
  have h := sd_induction_of_step (α := 1) (β := 5) (k := k) (by omega) hk2
    (fun _ _ _ hn' hstd' hmin' => im02_lemma_4_1_step hk2 hn' hstd' hmin') hstd hwf hvc hu hcomp
  simpa using h

/-- **Iwama–Morizumi `5n` Lower Bound for `r`-Mixed Boolean Functions:**
Every `(n, r)`-mixed Boolean function (`2 ≤ r ≤ n`) with `k = n - r + 2` satisfies
`5 * (n - (2 * (n - r + 2) + 4)) ≤ C.size + (n - r + 2)` over `U_2`. -/
theorem iwamaMorizumi02_kMixed_five_n_lb {n r : Nat} {f : Word → Bool}
    (hr2 : 2 ≤ r) (hrn : r ≤ n) (hmix : IsKMixed n r f)
    {C : B2Circuit} (hwf : C.WellFormed) (hvc : C.varCount = n) (hu : C.IsU2)
    (hcomp : ∀ z, z.length = n → C.eval z = f z) :
    5 * (n - (2 * (n - r + 2) + 4)) ≤ C.size + (n - r + 2) :=
  iwamaMorizumi02_stronglyTwoDep_five_n_lb (by omega)
    (isKMixed_implies_isStronglyTwoDependent hr2 hrn hmix) hwf hvc hu hcomp

/-- **Explicit `5n - o(n)` Unate-Basis Circuit Lower Bound (`iwamaMorizumi02_explicit_five_n_lb`):**
For every `n : Nat`, every `U_2` circuit computing `explicitSavickyZakFn n` satisfies
`5 * (n - (2 * szDepParam n + 4)) ≤ C.size + szDepParam n`, and for every `ε = ε_num / ε_den > 0`
there is an explicit `N₀` such that `(5 * ε_den - ε_num) * n ≤ ε_den * C.size` for all `n ≥ N₀`. -/
theorem iwamaMorizumi02_explicit_five_n_lb (n : Nat)
    {C : B2Circuit} (hwf : C.WellFormed) (hvc : C.varCount = n) (hu : C.IsU2)
    (hcomp : ∀ z, z.length = n → C.eval z = explicitSavickyZakFn n z) :
    5 * (n - (2 * szDepParam n + 4)) ≤ C.size + szDepParam n :=
  iwamaMorizumi02_stronglyTwoDep_five_n_lb (by dsimp [szDepParam]; omega)
    (explicitSavickyZakFn_stronglyTwoDependent n) hwf hvc hu hcomp

/-- **Asymptotic `5n - o(n)` Formulation on `explicitSavickyZakFn`:**
For every rational `ε = ε_num / ε_den > 0`, there exists `N₀` such that for all `n ≥ N₀` and
every `U_2` circuit `C` computing `explicitSavickyZakFn n`,
`(5 * ε_den - ε_num) * n ≤ ε_den * C.size`. -/
theorem iwamaMorizumi02_explicit_five_n_asymptotic {ε_num ε_den : Nat}
    (hnum : 1 ≤ ε_num) (hden : 1 ≤ ε_den) :
    ∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n → ∀ C : B2Circuit,
      C.WellFormed → C.varCount = n → C.IsU2 →
      (∀ z, z.length = n → C.eval z = explicitSavickyZakFn n z) →
      (5 * ε_den - ε_num) * n ≤ ε_den * C.size := by
  obtain ⟨N₁, hN₁⟩ := szDepParam_is_little_o (ε_num := ε_num) (ε_den := 22 * ε_den) hnum (by omega)
  refine ⟨max N₁ (40 * ε_den + 1), fun n hn C hwf hvc hu hcomp => ?_⟩
  have hlb := iwamaMorizumi02_explicit_five_n_lb n hwf hvc hu hcomp; have hk := hN₁ n (le_trans (le_max_left _ _) hn)
  have hn_ge : 40 * ε_den + 1 ≤ n := le_trans (le_max_right _ _) hn
  have h1 : 5 * ε_den * n ≤ ε_den * C.size + 11 * ε_den * szDepParam n + 20 * ε_den := by
    by_cases hsub : 2 * szDepParam n + 4 ≤ n
    · have h5 := Nat.mul_le_mul_left ε_den hlb
      have hmul : ε_den * (5 * (n - (2 * szDepParam n + 4))) +
          10 * ε_den * szDepParam n + 20 * ε_den = 5 * ε_den * n := by
        have h2 : n - (2 * szDepParam n + 4) + (2 * szDepParam n + 4) = n := Nat.sub_add_cancel hsub
        have h3 := congrArg (fun t => 5 * ε_den * t) h2
        linarith
      linarith
    · have hle_n : 5 * ε_den * n ≤ 10 * ε_den * szDepParam n + 20 * ε_den := by
        calc 5 * ε_den * n ≤ 5 * ε_den * (2 * szDepParam n + 4) := Nat.mul_le_mul_left _ (by omega)
          _ = 10 * ε_den * szDepParam n + 20 * ε_den := by ring
      linarith [Nat.zero_le (ε_den * C.size), Nat.zero_le (ε_den * szDepParam n)]
  have h2 : 11 * ε_den * szDepParam n + 20 * ε_den ≤ ε_num * n := by
    have h20 : 40 * ε_den ≤ ε_num * n := by
      calc 40 * ε_den ≤ 1 * n := by omega
        _ ≤ ε_num * n := Nat.mul_le_mul_right n hnum
    linarith
  have h3 : (5 * ε_den - ε_num) * n ≤ 5 * ε_den * n - ε_num * n := (by rw [Nat.sub_mul]); omega

/-- **Lachish–Raz (*STOC* 2001, `doi:10.1145/380752.380832`) `4.5n - o(n)` Lower Bound:**
Every well-formed `U_2` circuit computing an `(n, k)`-Strongly-Two-Dependent Boolean function
(`2 ≤ k`) satisfies `9 * (n - (2 * k + 4)) ≤ 2 * C.size + 2 * k` (i.e., `C.size ≥ 4.5n - o(n)`). -/
theorem lachishRaz01_stronglyTwoDep_fourPointFive_n_lb {n k : Nat} {f : Word → Bool}
    (hk2 : 2 ≤ k) (hstd : IsStronglyTwoDependent n k f)
    {C : B2Circuit} (hwf : C.WellFormed) (hvc : C.varCount = n) (hu : C.IsU2)
    (hcomp : ∀ z, z.length = n → C.eval z = f z) :
    9 * (n - (2 * k + 4)) ≤ 2 * C.size + 2 * k := by
  have h := iwamaMorizumi02_stronglyTwoDep_five_n_lb hk2 hstd hwf hvc hu hcomp; omega

/-- **Lachish–Raz Explicit `4.5n - o(n)` Lower Bound on `explicitSavickyZakFn`:**
Every `U_2` circuit computing `explicitSavickyZakFn n` satisfies
`9 * (n - (2 * szDepParam n + 4)) ≤ 2 * C.size + 2 * szDepParam n`. -/
theorem lachishRaz01_explicit_fourPointFive_n_lb (n : Nat)
    {C : B2Circuit} (hwf : C.WellFormed) (hvc : C.varCount = n) (hu : C.IsU2)
    (hcomp : ∀ z, z.length = n → C.eval z = explicitSavickyZakFn n z) :
    9 * (n - (2 * szDepParam n + 4)) ≤ 2 * C.size + 2 * szDepParam n :=
  lachishRaz01_stronglyTwoDep_fourPointFive_n_lb (by dsimp [szDepParam]; omega)
    (explicitSavickyZakFn_stronglyTwoDependent n) hwf hvc hu hcomp

end PNP.IwamaMorizumi5nUnateLBTheorem
