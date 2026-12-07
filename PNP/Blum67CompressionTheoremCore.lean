/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Blum67AxiomaticMeasureCore

/-!
# Blum (`1967`) Compression Theorem Core

Formalization of Manuel Blum's **Compression Theorem** (Theorem 8 of Manuel Blum,
*"A Machine-Independent Theory of the Complexity of Recursive Functions"*, *Journal of the ACM*
14(2):322–336, April 1967, `doi:10.1145/321386.321395`), together with its machine-independent
strict complexity hierarchy corollary.

## Main Contents

1. **Blum Measured Sets (`MeasuredSet`):**
   - A `MeasuredSet` is an indexed family `γ : ℕ → ℕ →. ℕ` of partial functions whose ternary graph
     `γ_i(x) = some y` is computably decidable (`graphCheck`, `graph_computablePred`).
   - Every measured set is automatically partial computable (`fn_partrec₂`), and every Blum
     complexity measure `M` yields a canonical measured set `M.toMeasuredSet` (`Φ_i` itself).
2. **Bounded-Lookback Diagonalization (`collectCancelled`, `compHistory`, `compCancelAt`,
   `compVal`):**
   - To make the upper bound `h(x, γ_i(x))` depend *only* on `(x, γ_i(x))` (and never on earlier
     values `γ_i(z)` for `z < x` that might be arbitrarily large), stage `x` only queries earlier
     cancellations at stages `z < x` satisfying `γ_i(z) ≤ x`.
   - Every index `e` cancelled at some stage `z₀` becomes permanently visible for all
     `x ≥ max (z₀ + 1) (g z₀)`, so every index is cancelled at most finitely many times.
3. **Flagship Theorem 1 (`blum67_compression_theorem`):**
   - For any Blum measure `M` and measured set `γ`, there exists a single total computable
     function `h : ℕ × ℕ → ℕ` (depending only on `M` and `γ`, independent of `i`, with
     `∀ x y, y ≤ h (x, y)`) such that for every index `i` with `γ_i` total (`∀ x, γ_i x = some
     (g x)`), there exists a total computable `0/1`-valued function `f_i : ℕ → ℕ` satisfying:
     * **Lower bound (`compression_lb`):** every program `e` computing `f_i` has `g x < Φ_e(x)`
       for all sufficiently large `x` (`f_i ∉ C_Φ(g)`).
     * **Upper bound (`compression_ub`):** there exists a program `e*` computing `f_i` with
       `Φ_{e*}(x) ≤ h(x, g x)` for all `x ≥ i` (`f_i ∈ C_Φ(fun x => h (x, g x))`).
4. **Immediate Hierarchy Corollary (`blum67_compression_strict_hierarchy`,
   `blum67_self_measured_strict_hierarchy`):**
   - For every measured total bound `g`, `C_Φ(g) ⊊ C_Φ(fun x => h (x, g x))`, specializing in
     particular to every total step-count function `t(x) = Φ_i(x)`.
-/

namespace PNP.Blum67

open Encodable Denumerable

/-! ## Section 1: Blum Measured Sets -/

/-- A **Blum measured set** of partial functions: a family `fn : ℕ → ℕ →. ℕ` whose graph
`fn i x = Part.some y` is computably decidable. -/
structure MeasuredSet where
  -- Indexed family of partial functions `γ_i(x)`.
  fn : ℕ → ℕ →. ℕ
  -- Effective Boolean decider for the graph relation `γ_i(x) = some y`.
  graphCheck : ℕ → ℕ → ℕ → Bool
  -- Computability of the graph decider.
  graphCheck_computable : Computable (fun p : (ℕ × ℕ) × ℕ => graphCheck p.1.1 p.1.2 p.2)
  -- Soundness and completeness of `graphCheck`.
  graphCheck_iff : ∀ i x y, graphCheck i x y = true ↔ fn i x = Part.some y

namespace MeasuredSet

/-- Composition helper for `graphCheck_computable`. -/
theorem graphCheck_computable_comp (γ : MeasuredSet) {α : Type*} [Primcodable α]
    {i x y : α → ℕ} (hi : Computable i) (hx : Computable x) (hy : Computable y) :
    Computable (fun a => γ.graphCheck (i a) (x a) (y a)) :=
  (γ.graphCheck_computable.comp ((hi.pair hx).pair hy)).of_eq fun _ => rfl

/-- The graph of any measured set is a `ComputablePred`. -/
theorem graph_computablePred (γ : MeasuredSet) :
    ComputablePred (fun p : (ℕ × ℕ) × ℕ => γ.fn p.1.1 p.1.2 = Part.some p.2) := by
  let dec : DecidablePred (fun p : (ℕ × ℕ) × ℕ => γ.fn p.1.1 p.1.2 = Part.some p.2) :=
    fun p => decidable_of_iff (γ.graphCheck p.1.1 p.1.2 p.2 = true) (γ.graphCheck_iff p.1.1 p.1.2 p.2)
  refine ⟨dec, γ.graphCheck_computable.of_eq fun p => ?_⟩
  cases h : γ.graphCheck p.1.1 p.1.2 p.2
  · simp [← γ.graphCheck_iff, h]
  · simp [← γ.graphCheck_iff, h]

/-- `γ.fn i x` is recovered by unbounded minimization over `γ.graphCheck i x`. -/
theorem fn_eq_rfind (γ : MeasuredSet) (i x : ℕ) :
    γ.fn i x = Nat.rfind (fun y => Part.some (γ.graphCheck i x y)) := by
  let p : ℕ →. Bool := fun y => Part.some (γ.graphCheck i x y)
  change γ.fn i x = Nat.rfind p
  apply Part.ext
  intro y
  rw [Nat.mem_rfind]
  constructor
  · intro hy
    have hsome : γ.fn i x = Part.some y := Part.eq_some_iff.mpr hy
    refine ⟨Part.mem_some_iff.mpr ((γ.graphCheck_iff i x y).mpr hsome).symm, fun {m} hm => ?_⟩
    apply Part.mem_some_iff.mpr
    symm
    by_contra hne
    have htrue : γ.graphCheck i x m = true := Bool.eq_true_of_not_eq_false hne
    have hm_some := (γ.graphCheck_iff i x m).mp htrue
    rw [hsome] at hm_some
    have hmy : y = m := by simpa [Part.some_inj] using hm_some
    omega
  · rintro ⟨hy, _⟩
    have htrue : γ.graphCheck i x y = true := (Part.mem_some_iff.mp hy).symm
    exact Part.eq_some_iff.mp ((γ.graphCheck_iff i x y).mp htrue)

/-- Every measured set is automatically partial computable (`Partrec₂`). -/
theorem fn_partrec₂ (γ : MeasuredSet) : Partrec₂ γ.fn := by
  have hcheck : Partrec₂ (fun (p : ℕ × ℕ) (y : ℕ) => Part.some (γ.graphCheck p.1 p.2 y)) :=
    γ.graphCheck_computable.partrec.to₂
  refine (Partrec.rfind hcheck).of_eq fun ⟨i, x⟩ => (γ.fn_eq_rfind i x).symm

/-- Bounded graph lookup: returns `some y` if `y ≤ B` and `γ_i(z) = some y`, else `none`. -/
def evalBoundBool (γ : MeasuredSet) (i z B : ℕ) : Option ℕ :=
  findBelow (fun (p : ℕ × ℕ) y => γ.graphCheck p.1 p.2 y) (i, z) (B + 1)

/-- Specification of `evalBoundBool`: returns `some t` iff `t ≤ B` and `γ_i(z) = some t`. -/
theorem evalBoundBool_eq_some_iff (γ : MeasuredSet) (i z B t : ℕ) :
    γ.evalBoundBool i z B = some t ↔ t ≤ B ∧ γ.fn i z = Part.some t := by
  rw [evalBoundBool, findBelow_eq_some_iff]
  constructor
  · rintro ⟨ht, hcheck, _⟩
    exact ⟨Nat.lt_succ_iff.mp ht, (γ.graphCheck_iff i z t).mp hcheck⟩
  · rintro ⟨ht, hfn⟩
    refine ⟨Nat.lt_succ_of_le ht, (γ.graphCheck_iff i z t).mpr hfn, fun j hj => ?_⟩
    by_contra hne
    have htrue : γ.graphCheck i z j = true := Bool.eq_true_of_not_eq_false hne
    have hj_fn := (γ.graphCheck_iff i z j).mp htrue
    rw [hfn] at hj_fn
    have htj : t = j := by simpa [Part.some_inj] using hj_fn
    omega

/-- `evalBoundBool` is computable. -/
theorem evalBoundBool_computable (γ : MeasuredSet) :
    Computable (fun p : (ℕ × ℕ) × ℕ => γ.evalBoundBool p.1.1 p.1.2 p.2) := by
  have hP : Computable₂ (fun (p : (ℕ × ℕ) × ℕ) (y : ℕ) => γ.graphCheck p.1.1 p.1.2 y) :=
    (γ.graphCheck_computable_comp
      (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).to_comp
      (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)).to_comp
      Primrec.snd.to_comp).of_eq fun _ => rfl
  have hn : Computable (fun p : (ℕ × ℕ) × ℕ => p.2 + 1) :=
    Primrec.succ.to_comp.comp Primrec.snd.to_comp
  refine (computable_findBelow hP hn).of_eq fun ⟨⟨i, z⟩, B⟩ => ?_
  change findBelow (fun (p : (ℕ × ℕ) × ℕ) y => γ.graphCheck p.1.1 p.1.2 y) ((i, z), B) (B + 1) =
    findBelow (fun (p : ℕ × ℕ) y => γ.graphCheck p.1 p.2 y) (i, z) (B + 1)
  induction (B + 1) with
  | zero => rfl
  | succ k ih => simp [findBelow, ih]

/-- Composition helper for `evalBoundBool_computable`. -/
theorem evalBoundBool_computable_comp (γ : MeasuredSet) {α : Type*} [Primcodable α]
    {i z B : α → ℕ} (hi : Computable i) (hz : Computable z) (hB : Computable B) :
    Computable (fun a => γ.evalBoundBool (i a) (z a) (B a)) :=
  (γ.evalBoundBool_computable.comp ((hi.pair hz).pair hB)).of_eq fun _ => rfl

end MeasuredSet

/-- Every Blum complexity measure `M` induces a canonical measured set `M.toMeasuredSet` with
`fn = M.step`. -/
def BlumMeasure.toMeasuredSet (M : BlumMeasure) : MeasuredSet where
  fn := M.step
  graphCheck := M.stepCheck
  graphCheck_computable := M.stepCheck_computable
  graphCheck_iff := M.stepCheck_iff

/-! ## Section 2: Bounded-Lookback Diagonalization for Compression -/

section CompressionCore

variable (M : BlumMeasure) (γ : MeasuredSet)

/-- Select the least candidate program `e ≤ z` not in `Sz` with `Φ_e(z) ≤ t`. -/
def compSelectCand (z t : ℕ) (Sz : List ℕ) : Option ℕ :=
  findBelow (fun (p : (ℕ × ℕ) × List ℕ) e => !p.2.elem e && M.stepLeBool e p.1.1 p.1.2)
    ((z, t), Sz) (z + 1)

/-- `compSelectCand` is computable. -/
theorem compSelectCand_computable :
    Computable (fun p : (ℕ × ℕ) × List ℕ => compSelectCand M p.1.1 p.1.2 p.2) := by
  have hz : Computable (fun q : ((ℕ × ℕ) × List ℕ) × ℕ => q.1.1.1) :=
    (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).to_comp
  have ht : Computable (fun q : ((ℕ × ℕ) × List ℕ) × ℕ => q.1.1.2) :=
    (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)).to_comp
  have hS : Computable (fun q : ((ℕ × ℕ) × List ℕ) × ℕ => q.1.2) :=
    (Primrec.snd.comp Primrec.fst).to_comp
  have he : Computable (fun q : ((ℕ × ℕ) × List ℕ) × ℕ => q.2) :=
    Primrec.snd.to_comp
  have helem : Computable (fun q : ((ℕ × ℕ) × List ℕ) × ℕ => q.1.2.elem q.2) :=
    primrec₂_list_elem.to_comp.comp hS he
  have hstep : Computable (fun q : ((ℕ × ℕ) × List ℕ) × ℕ => M.stepLeBool q.2 q.1.1.1 q.1.1.2) :=
    M.stepLeBool_computable_comp he hz ht
  have hP : Computable₂ (fun (p : (ℕ × ℕ) × List ℕ) (e : ℕ) =>
      !p.2.elem e && M.stepLeBool e p.1.1 p.1.2) :=
    (Primrec.and.to_comp.comp (Primrec.not.to_comp.comp helem) hstep).of_eq fun _ => rfl
  have hn : Computable (fun p : (ℕ × ℕ) × List ℕ => p.1.1 + 1) :=
    Primrec.succ.to_comp.comp (Primrec.fst.comp Primrec.fst).to_comp
  exact (computable_findBelow hP hn).of_eq fun ⟨⟨z, t⟩, Sz⟩ => rfl

/-- Composition helper for `compSelectCand_computable`. -/
theorem compSelectCand_computable_comp {α : Type*} [Primcodable α]
    {z t : α → ℕ} {Sz : α → List ℕ}
    (hz : Computable z) (ht : Computable t) (hS : Computable Sz) :
    Computable (fun a => compSelectCand M (z a) (t a) (Sz a)) :=
  ((compSelectCand_computable M).comp ((hz.pair ht).pair hS)).of_eq fun _ => rfl

/-- Collect all indices visibly cancelled at stages `z < k` under budget `x`, given the prefix
table `H` of earlier cancelled lists `[S_0, ..., S_{x-1}]`. -/
def collectCancelled (i x : ℕ) (H : List (List ℕ)) : ℕ → List ℕ
  | 0 => []
  | k + 1 =>
    let rest := collectCancelled i x H k
    let Sk := H[k]?.getD []
    match γ.evalBoundBool i k x with
    | none => rest
    | some t =>
      match compSelectCand M k t Sk with
      | none => rest
      | some e => e :: rest

/-- Specification of membership in `collectCancelled`. -/
theorem mem_collectCancelled_iff (i x : ℕ) (H : List (List ℕ)) (e : ℕ) :
    ∀ k : ℕ, e ∈ collectCancelled M γ i x H k ↔
      ∃ z < k, ∃ t ≤ x, γ.fn i z = Part.some t ∧ compSelectCand M z t (H[z]?.getD []) = some e
  | 0 => by simp [collectCancelled]
  | k + 1 => by
    simp only [collectCancelled]
    have ih := mem_collectCancelled_iff i x H e k
    cases hev : γ.evalBoundBool i k x with
    | none =>
      dsimp only
      rw [ih]
      constructor
      · rintro ⟨z, hz, t, ht, hfn, hsel⟩
        exact ⟨z, Nat.lt_succ_of_lt hz, t, ht, hfn, hsel⟩
      · rintro ⟨z, hz, t, ht, hfn, hsel⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hz with hlt | rfl
        · exact ⟨z, hlt, t, ht, hfn, hsel⟩
        · have hsome := (γ.evalBoundBool_eq_some_iff i z x t).mpr ⟨ht, hfn⟩
          rw [hev] at hsome
          cases hsome
    | some t₀ =>
      dsimp only
      have ht₀ := (γ.evalBoundBool_eq_some_iff i k x t₀).mp hev
      cases hcand : compSelectCand M k t₀ (H[k]?.getD []) with
      | none =>
        dsimp only
        rw [ih]
        constructor
        · rintro ⟨z, hz, t, ht, hfn, hsel⟩
          exact ⟨z, Nat.lt_succ_of_lt hz, t, ht, hfn, hsel⟩
        · rintro ⟨z, hz, t, ht, hfn, hsel⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hz with hlt | rfl
          · exact ⟨z, hlt, t, ht, hfn, hsel⟩
          · rw [ht₀.2] at hfn
            have htt : t₀ = t := by simpa [Part.some_inj] using hfn
            subst htt
            rw [hcand] at hsel
            cases hsel
      | some e₀ =>
        dsimp only
        simp only [List.mem_cons, ih]
        constructor
        · rintro (rfl | ⟨z, hz, t, ht, hfn, hsel⟩)
          · exact ⟨k, Nat.lt_succ_self k, t₀, ht₀.1, ht₀.2, hcand⟩
          · exact ⟨z, Nat.lt_succ_of_lt hz, t, ht, hfn, hsel⟩
        · rintro ⟨z, hz, t, ht, hfn, hsel⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hz with hlt | rfl
          · exact Or.inr ⟨z, hlt, t, ht, hfn, hsel⟩
          · rw [ht₀.2] at hfn
            have htt : t₀ = t := by simpa [Part.some_inj] using hfn
            subst htt
            rw [hcand] at hsel
            exact Or.inl (Option.some.inj hsel).symm

/-- `collectCancelled` is computable. -/
theorem collectCancelled_computable :
    Computable (fun p : ((ℕ × ℕ) × List (List ℕ)) × ℕ =>
      collectCancelled M γ p.1.1.1 p.1.1.2 p.1.2 p.2) := by
  have hi : Computable (fun q : ((ℕ × ℕ) × List (List ℕ)) × (ℕ × List ℕ) => q.1.1.1) :=
    (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).to_comp
  have hx : Computable (fun q : ((ℕ × ℕ) × List (List ℕ)) × (ℕ × List ℕ) => q.1.1.2) :=
    (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)).to_comp
  have hH : Computable (fun q : ((ℕ × ℕ) × List (List ℕ)) × (ℕ × List ℕ) => q.1.2) :=
    (Primrec.snd.comp Primrec.fst).to_comp
  have hk : Computable (fun q : ((ℕ × ℕ) × List (List ℕ)) × (ℕ × List ℕ) => q.2.1) :=
    (Primrec.fst.comp Primrec.snd).to_comp
  have hrest : Computable (fun q : ((ℕ × ℕ) × List (List ℕ)) × (ℕ × List ℕ) => q.2.2) :=
    (Primrec.snd.comp Primrec.snd).to_comp
  have hSk : Computable (fun q : ((ℕ × ℕ) × List (List ℕ)) × (ℕ × List ℕ) => q.1.2[q.2.1]?.getD []) :=
    Computable.option_getD
      (Primrec.list_getElem?.to_comp.comp hH hk)
      (Computable.const ([] : List ℕ))
  have hev : Computable (fun q : ((ℕ × ℕ) × List (List ℕ)) × (ℕ × List ℕ) =>
      γ.evalBoundBool q.1.1.1 q.2.1 q.1.1.2) :=
    γ.evalBoundBool_computable_comp hi hk hx
  have hinner_some : Computable (fun r : ((((ℕ × ℕ) × List (List ℕ)) × (ℕ × List ℕ)) × ℕ) × ℕ =>
      r.2 :: r.1.1.2.2) :=
    Primrec.list_cons.to_comp.comp Primrec.snd.to_comp
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))).to_comp
  have hinner_cand : Computable (fun r : (((ℕ × ℕ) × List (List ℕ)) × (ℕ × List ℕ)) × ℕ =>
      compSelectCand M r.1.2.1 r.2 (r.1.1.2[r.1.2.1]?.getD [])) :=
    compSelectCand_computable_comp M
      (hk.comp Primrec.fst.to_comp)
      Primrec.snd.to_comp
      (hSk.comp Primrec.fst.to_comp)
  have hsome_t : Computable (fun r : (((ℕ × ℕ) × List (List ℕ)) × (ℕ × List ℕ)) × ℕ =>
      Option.casesOn (motive := fun _ => List ℕ)
        (compSelectCand M r.1.2.1 r.2 (r.1.1.2[r.1.2.1]?.getD []))
        r.1.2.2 (fun e => e :: r.1.2.2)) :=
    Computable.option_casesOn hinner_cand (hrest.comp Primrec.fst.to_comp) hinner_some.to₂
  have hstep_base : Computable₂ (fun (a : (ℕ × ℕ) × List (List ℕ)) (p : ℕ × List ℕ) =>
      Option.casesOn (motive := fun _ => List ℕ)
        (γ.evalBoundBool a.1.1 p.1 a.1.2) p.2
        (fun t => Option.casesOn (motive := fun _ => List ℕ)
          (compSelectCand M p.1 t (a.2[p.1]?.getD [])) p.2 (fun e => e :: p.2))) :=
    (Computable.option_casesOn hev hrest hsome_t.to₂).of_eq fun _ => rfl
  have hstep : Computable₂ (fun (a : ((ℕ × ℕ) × List (List ℕ)) × ℕ) (p : ℕ × List ℕ) =>
      Option.casesOn (motive := fun _ => List ℕ)
        (γ.evalBoundBool a.1.1.1 p.1 a.1.1.2) p.2
        (fun t => Option.casesOn (motive := fun _ => List ℕ)
          (compSelectCand M p.1 t (a.1.2[p.1]?.getD [])) p.2 (fun e => e :: p.2))) :=
    (hstep_base.comp (Primrec.fst.comp Primrec.fst).to_comp Primrec.snd.to_comp).of_eq fun _ => rfl
  refine (Computable.nat_rec Primrec.snd.to_comp
      (Computable.const ([] : List ℕ)) hstep).of_eq fun ⟨⟨⟨i, x⟩, H⟩, k⟩ => ?_
  dsimp only
  induction k with
  | zero => rfl
  | succ m ih =>
    dsimp only at ih ⊢
    rw [ih]
    simp only [collectCancelled]
    cases γ.evalBoundBool i m x with
    | none => rfl
    | some t =>
      dsimp only
      cases compSelectCand M m t (H[m]?.getD []) <;> rfl

/-- Table of visibly cancelled index lists `[S_0, S_1, ..., S_{x-1}]` for measure index `i`. -/
def compHistory (i : ℕ) : ℕ → List (List ℕ)
  | 0 => []
  | x + 1 =>
    let H := compHistory i x
    H ++ [collectCancelled M γ i x H x]

/-- The list `S(i, x)` of indices visibly cancelled before stage `x`. -/
def compCancelled (i x : ℕ) : List ℕ :=
  collectCancelled M γ i x (compHistory M γ i x) x

/-- The index (if any) cancelled at stage `(i, x)` given bound value `y`. -/
def compCancelAt (i x y : ℕ) : Option ℕ :=
  compSelectCand M x y (compCancelled M γ i x)

/-- Length invariant: `(compHistory M γ i x).length = x`. -/
theorem compHistory_length (i : ℕ) : ∀ x : ℕ, (compHistory M γ i x).length = x
  | 0 => rfl
  | x + 1 => by simp [compHistory, compHistory_length i x]

/-- Lookup invariant: for all `z < x`, `(compHistory M γ i x)[z]? = some (compCancelled M γ i z)`. -/
theorem compHistory_getElem? (i : ℕ) :
    ∀ {x z : ℕ}, z < x → (compHistory M γ i x)[z]? = some (compCancelled M γ i z)
  | 0, _, hz => absurd hz (Nat.not_lt_zero _)
  | x + 1, z, hz => by
    simp only [compHistory]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hz with hlt | rfl
    · have hlen : z < (compHistory M γ i x).length := by
        rw [compHistory_length M γ i x]; exact hlt
      rw [List.getElem?_append_left hlen]
      exact compHistory_getElem? i hlt
    · have hlen : (compHistory M γ i z).length = z := compHistory_length M γ i z
      rw [List.getElem?_append_right (by omega)]
      simp [hlen, compCancelled]

/-- Exact characterization of `compCancelled M γ i x`: an index `e` is visibly cancelled before
stage `x` iff it was cancelled at some earlier stage `z < x` with `γ_i(z) ≤ x`. -/
theorem mem_compCancelled_iff (i x e : ℕ) :
    e ∈ compCancelled M γ i x ↔
      ∃ z < x, ∃ t ≤ x, γ.fn i z = Part.some t ∧ compCancelAt M γ i z t = some e := by
  rw [compCancelled, mem_collectCancelled_iff]
  constructor
  · rintro ⟨z, hz, t, ht, hfn, hsel⟩
    rw [compHistory_getElem? M γ i hz] at hsel
    exact ⟨z, hz, t, ht, hfn, hsel⟩
  · rintro ⟨z, hz, t, ht, hfn, hsel⟩
    refine ⟨z, hz, t, ht, hfn, ?_⟩
    rw [compHistory_getElem? M γ i hz]
    exact hsel

/-- `compHistory` is computable. -/
theorem compHistory_computable : Computable₂ (compHistory M γ) := by
  have qi : Computable (fun q : (ℕ × ℕ) × (ℕ × List (List ℕ)) => q.1.1) :=
    (Primrec.fst.comp Primrec.fst).to_comp
  have qk : Computable (fun q : (ℕ × ℕ) × (ℕ × List (List ℕ)) => q.2.1) :=
    (Primrec.fst.comp Primrec.snd).to_comp
  have qH : Computable (fun q : (ℕ × ℕ) × (ℕ × List (List ℕ)) => q.2.2) :=
    (Primrec.snd.comp Primrec.snd).to_comp
  have hcol : Computable (fun q : (ℕ × ℕ) × (ℕ × List (List ℕ)) =>
      collectCancelled M γ q.1.1 q.2.1 q.2.2 q.2.1) :=
    ((collectCancelled_computable M γ).comp (((qi.pair qk).pair qH).pair qk)).of_eq fun _ => rfl
  have hsingle : Computable (fun q : (ℕ × ℕ) × (ℕ × List (List ℕ)) =>
      [collectCancelled M γ q.1.1 q.2.1 q.2.2 q.2.1]) :=
    (Primrec.list_cons.to_comp.comp hcol (Computable.const ([] : List (List ℕ)))).of_eq fun _ => rfl
  have hstep : Computable₂ (fun (a : ℕ × ℕ) (p : ℕ × List (List ℕ)) =>
      p.2 ++ [collectCancelled M γ a.1 p.1 p.2 p.1]) :=
    (Primrec.list_append.to_comp.comp qH hsingle).of_eq fun _ => rfl
  show Computable (fun p : ℕ × ℕ => compHistory M γ p.1 p.2)
  refine (Computable.nat_rec Primrec.snd.to_comp
      (Computable.const ([] : List (List ℕ))) hstep).of_eq fun ⟨i, x⟩ => ?_
  dsimp only
  induction x with
  | zero => rfl
  | succ k ih =>
    dsimp only at ih ⊢
    rw [ih]
    rfl

/-- `compCancelled` is computable. -/
theorem compCancelled_computable : Computable₂ (compCancelled M γ) := by
  have hH : Computable (fun p : ℕ × ℕ => compHistory M γ p.1 p.2) := compHistory_computable M γ
  show Computable (fun p : ℕ × ℕ => compCancelled M γ p.1 p.2)
  exact ((collectCancelled_computable M γ).comp
    ((Computable.id.pair hH).pair Primrec.snd.to_comp)).of_eq fun ⟨i, x⟩ => rfl

/-- `compCancelAt` is computable. -/
theorem compCancelAt_computable :
    Computable (fun p : (ℕ × ℕ) × ℕ => compCancelAt M γ p.1.1 p.1.2 p.2) := by
  have hx : Computable (fun p : (ℕ × ℕ) × ℕ => p.1.2) := (Primrec.snd.comp Primrec.fst).to_comp
  have hy : Computable (fun p : (ℕ × ℕ) × ℕ => p.2) := Primrec.snd.to_comp
  have hS : Computable (fun p : (ℕ × ℕ) × ℕ => compCancelled M γ p.1.1 p.1.2) :=
    (compCancelled_computable M γ).comp (Primrec.fst.comp Primrec.fst).to_comp hx
  exact (compSelectCand_computable_comp M hx hy hS).of_eq fun ⟨⟨i, x⟩, y⟩ => rfl

/-- Diagonal `0/1` output value at `(i, x)` given bound value `y = γ_i(x)`. -/
noncomputable def compVal (i x y : ℕ) : ℕ :=
  match compCancelAt M γ i x y with
  | some e => if M.evalIfStepLe e x y = 0 then 1 else 0
  | none => 0

/-- `compVal` is always `0` or `1`. -/
theorem compVal_le_one (i x y : ℕ) : compVal M γ i x y ≤ 1 := by
  unfold compVal
  cases compCancelAt M γ i x y with
  | none => simp
  | some e => dsimp; split_ifs <;> simp

/-- `compVal` is computable. -/
theorem compVal_computable :
    Computable (fun p : (ℕ × ℕ) × ℕ => compVal M γ p.1.1 p.1.2 p.2) := by
  have hcand := compCancelAt_computable M γ
  have hr_e : Computable (fun r : ((ℕ × ℕ) × ℕ) × ℕ => r.2) := Primrec.snd.to_comp
  have hr_x : Computable (fun r : ((ℕ × ℕ) × ℕ) × ℕ => r.1.1.2) :=
    (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)).to_comp
  have hr_y : Computable (fun r : ((ℕ × ℕ) × ℕ) × ℕ => r.1.2) :=
    (Primrec.snd.comp Primrec.fst).to_comp
  have harg : Computable (fun r : ((ℕ × ℕ) × ℕ) × ℕ => ((r.2, r.1.1.2), r.1.2)) :=
    (hr_e.pair hr_x).pair hr_y
  have hev : Computable (fun r : ((ℕ × ℕ) × ℕ) × ℕ => M.evalIfStepLe r.2 r.1.1.2 r.1.2) :=
    (M.evalIfStepLe_computable.comp harg).of_eq fun _ => rfl
  have hzero : Computable (fun r : ((ℕ × ℕ) × ℕ) × ℕ =>
      decide (M.evalIfStepLe r.2 r.1.1.2 r.1.2 = 0)) :=
    ((Primrec.eq (α := ℕ)).computablePred.decide.comp (hev.pair (Computable.const 0))).of_eq
      fun _ => rfl
  have hsome : Computable (fun r : ((ℕ × ℕ) × ℕ) × ℕ =>
      if M.evalIfStepLe r.2 r.1.1.2 r.1.2 = 0 then 1 else 0) := by
    refine (Computable.cond hzero (Computable.const 1) (Computable.const 0)).of_eq fun r => ?_
    by_cases h : M.evalIfStepLe r.2 r.1.1.2 r.1.2 = 0 <;> simp [h]
  refine (Computable.option_casesOn hcand (Computable.const 0) hsome.to₂).of_eq fun ⟨⟨i, x⟩, y⟩ => ?_
  unfold compVal
  cases compCancelAt M γ i x y <;> rfl

/-- Partial computable family `F(⟨i, x⟩) = γ_i(x) >>= fun y => some (compVal M γ i x y)`. -/
noncomputable def compFamily (p : ℕ) : Part ℕ :=
  (γ.fn p.unpair.1 p.unpair.2).map (fun y => compVal M γ p.unpair.1 p.unpair.2 y)

/-- `compFamily` is partial computable (`Partrec`). -/
theorem compFamily_partrec : Partrec (compFamily M γ) := by
  have hfn : Partrec (fun p : ℕ => γ.fn p.unpair.1 p.unpair.2) :=
    γ.fn_partrec₂.comp (Primrec.fst.comp Primrec.unpair).to_comp
      (Primrec.snd.comp Primrec.unpair).to_comp
  have hval : Computable₂ (fun (p : ℕ) (y : ℕ) => compVal M γ p.unpair.1 p.unpair.2 y) :=
    ((compVal_computable M γ).comp
      ((Primrec.unpair.comp Primrec.fst).to_comp.pair Primrec.snd.to_comp)).of_eq fun _ => rfl
  exact hfn.map hval

/-- Every index `e` is cancelled at most finitely often for any total `γ_i = g`. -/
theorem compCancelAt_eventually_ne {i : ℕ} {g : ℕ → ℕ}
    (hg : ∀ x, γ.fn i x = Part.some (g x)) (e : ℕ) :
    ∃ B : ℕ, ∀ x ≥ B, compCancelAt M γ i x (g x) ≠ some e := by
  by_cases hex : ∃ z₀, compCancelAt M γ i z₀ (g z₀) = some e
  · rcases hex with ⟨z₀, hz₀⟩
    refine ⟨max (z₀ + 1) (g z₀), fun x hx hch => ?_⟩
    have hmem : e ∈ compCancelled M γ i x :=
      (mem_compCancelled_iff M γ i x e).mpr
        ⟨z₀, Nat.lt_of_succ_le (le_trans (le_max_left _ _) hx),
         g z₀, le_trans (le_max_right _ _) hx, hg z₀, hz₀⟩
    have hspec := (findBelow_eq_some_iff _ _ _ _).mp hch
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hspec
    have helem : (compCancelled M γ i x).elem e = true := List.elem_eq_true_of_mem hmem
    rw [helem] at hspec
    exact absurd hspec.2.1.1 (by decide)
  · push Not at hex
    exact ⟨0, fun x _ => hex x⟩

/-- Every finite prefix `{0, ..., k - 1}` of indices eventually ceases to be cancelled. -/
theorem compCancelAt_eventually_ne_lt {i : ℕ} {g : ℕ → ℕ}
    (hg : ∀ x, γ.fn i x = Part.some (g x)) :
    ∀ k : ℕ, ∃ N : ℕ, ∀ x ≥ N, ∀ e < k, compCancelAt M γ i x (g x) ≠ some e
  | 0 => ⟨0, fun _ _ _ he => absurd he (Nat.not_lt_zero _)⟩
  | k + 1 => by
    rcases compCancelAt_eventually_ne_lt hg k with ⟨N₁, hN₁⟩
    rcases compCancelAt_eventually_ne M γ hg k with ⟨B, hB⟩
    refine ⟨max N₁ B, fun x hx e he => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp he with hlt | rfl
    · exact hN₁ x (le_trans (le_max_left _ _) hx) e hlt
    · exact hB x (le_trans (le_max_right _ _) hx)

/-- Step-count extractor for the Compression Theorem: given a master code `e₀` computing
`compFamily M γ`, returns `M.step (smnCode e₀ i) x` whenever `γ.graphCheck i x y = true`, and
`0` otherwise. -/
noncomputable def compStepFor (e₀ : ℕ) (he₀ : phi e₀ = compFamily M γ) (i x y : ℕ) : ℕ :=
  if h : γ.graphCheck i x y = true then
    (M.step (smnCode e₀ i) x).get <| (M.dom_iff (smnCode e₀ i) x).mp <| by
      rw [phi_smnCode, he₀]
      simp [compFamily, (γ.graphCheck_iff i x y).mp h]
  else
    0

/-- `compStepFor` is computable. -/
theorem compStepFor_computable (e₀ : ℕ) (he₀ : phi e₀ = compFamily M γ) :
    Computable (fun p : (ℕ × ℕ) × ℕ => compStepFor M γ e₀ he₀ p.1.1 p.1.2 p.2) := by
  have hstep : Partrec (fun p : (ℕ × ℕ) × ℕ => M.step (smnCode e₀ p.1.1) p.1.2) :=
    M.step_partrec₂.comp
      (smnCode_primrec₂.to_comp.comp (Computable.const e₀) (Primrec.fst.comp Primrec.fst).to_comp)
      (Primrec.snd.comp Primrec.fst).to_comp
  have hpart : Partrec (fun p : (ℕ × ℕ) × ℕ =>
      if γ.graphCheck p.1.1 p.1.2 p.2 then M.step (smnCode e₀ p.1.1) p.1.2 else Part.some 0) :=
    partrec_ite γ.graphCheck_computable hstep (Computable.const 0).partrec
  refine hpart.of_eq_tot fun ⟨⟨i, x⟩, y⟩ => ?_
  dsimp only [compStepFor]
  split_ifs with h
  · simp [Part.get_mem]
  · simp

/-- Composition helper for `compStepFor_computable`. -/
theorem compStepFor_computable_comp (e₀ : ℕ) (he₀ : phi e₀ = compFamily M γ)
    {α : Type*} [Primcodable α] {i x y : α → ℕ}
    (hi : Computable i) (hx : Computable x) (hy : Computable y) :
    Computable (fun a => compStepFor M γ e₀ he₀ (i a) (x a) (y a)) :=
  ((compStepFor_computable M γ e₀ he₀).comp ((hi.pair hx).pair hy)).of_eq fun _ => rfl

/-- Universal compression overhead `h(x, y) = max y (max_{j ≤ x} compStepFor j x y)`, depending
ONLY on `M`, `γ`, and `e₀` (completely independent of the bound index `i`). -/
noncomputable def compOverhead (e₀ : ℕ) (he₀ : phi e₀ = compFamily M γ) (p : ℕ × ℕ) : ℕ :=
  max p.2 (maxBelow (fun (q : ℕ × ℕ) j => compStepFor M γ e₀ he₀ j q.1 q.2) p (p.1 + 1))

/-- `compOverhead` is computable. -/
theorem compOverhead_computable (e₀ : ℕ) (he₀ : phi e₀ = compFamily M γ) :
    Computable (compOverhead M γ e₀ he₀) := by
  have hj : Computable (fun q : (ℕ × ℕ) × ℕ => q.2) := Primrec.snd.to_comp
  have hx : Computable (fun q : (ℕ × ℕ) × ℕ => q.1.1) := (Primrec.fst.comp Primrec.fst).to_comp
  have hy : Computable (fun q : (ℕ × ℕ) × ℕ => q.1.2) := (Primrec.snd.comp Primrec.fst).to_comp
  have hinner : Computable₂ (fun (q : ℕ × ℕ) (j : ℕ) => compStepFor M γ e₀ he₀ j q.1 q.2) :=
    (compStepFor_computable_comp M γ e₀ he₀ hj hx hy).of_eq fun _ => rfl
  have hn : Computable (fun p : ℕ × ℕ => p.1 + 1) :=
    Primrec.succ.to_comp.comp Primrec.fst.to_comp
  exact (computable₂_max.comp Primrec.snd.to_comp (computable_maxBelow hinner hn)).of_eq
    fun ⟨x, y⟩ => rfl

/-! ## Section 3: Flagship Theorem 1 — Blum's Compression Theorem & Strict Hierarchy -/

/-- **Flagship Theorem 1 (`blum67_compression_theorem`, Blum 1967, Theorem 8):**
For every Blum complexity measure `M` and every measured set `γ`, there exists a single total
computable function `h : ℕ × ℕ → ℕ` (depending only on `M` and `γ`, independent of the index `i`,
and satisfying `y ≤ h (x, y)`) such that for every index `i` and total function `g : ℕ → ℕ` with
`∀ x, γ.fn i x = Part.some (g x)`, there exists a total computable `0/1`-valued function
`f : ℕ → ℕ` satisfying:
1. **Lower bound (`compression_lb`):** every program `e` computing `f` satisfies `g x < Φ_e(x)`
   for all sufficiently large `x` (so `f ∉ C_Φ(g)`), and
2. **Upper bound (`compression_ub`):** there exists a program `e*` computing `f` such that
   `Φ_{e*}(x) ≤ h(x, g x)` for all `x ≥ i` (so `f ∈ C_Φ(fun x => h (x, g x))`). -/
theorem blum67_compression_theorem :
    ∃ h : ℕ × ℕ → ℕ, Computable h ∧ (∀ x y, y ≤ h (x, y)) ∧
      ∀ (i : ℕ) (g : ℕ → ℕ), (∀ x, γ.fn i x = Part.some (g x)) →
        ∃ f : ℕ → ℕ, Computable f ∧ (∀ x, f x ≤ 1) ∧
          (∀ e : ℕ, (∀ x, phi e x = Part.some (f x)) →
            ∃ N : ℕ, ∀ x ≥ N, ∃ s, M.step e x = Part.some s ∧ g x < s) ∧
          f ∉ M.ComplexityClass g ∧
          (∃ eStar : ℕ, (∀ x, phi eStar x = Part.some (f x)) ∧
            ∃ N : ℕ, ∀ x ≥ N, ∃ s, M.step eStar x = Part.some s ∧ s ≤ h (x, g x)) ∧
          f ∈ M.ComplexityClass (fun x => h (x, g x)) := by
  rcases phi_exists_code (compFamily_partrec M γ) with ⟨e₀, he₀⟩
  refine ⟨compOverhead M γ e₀ he₀, compOverhead_computable M γ e₀ he₀,
    fun x y => le_max_left _ _, fun i g hg => ?_⟩
  let f : ℕ → ℕ := fun x => compVal M γ i x (g x)
  have hf_phi : ∀ x, phi (smnCode e₀ i) x = Part.some (f x) := by
    intro x
    rw [phi_smnCode, he₀]
    simp [compFamily, hg x, f]
  have hf_comp : Computable f :=
    (phi_partrec₂.comp (Computable.const (smnCode e₀ i)) Computable.id).of_eq_tot fun x => by
      simp [hf_phi x]
  have hf_zero_one : ∀ x, f x ≤ 1 := fun x => compVal_le_one M γ i x (g x)
  -- Lower bound: every program `e` computing `f` takes `> g x` steps almost everywhere.
  have hlb : ∀ e : ℕ, (∀ x, phi e x = Part.some (f x)) →
      ∃ N : ℕ, ∀ x ≥ N, ∃ s, M.step e x = Part.some s ∧ g x < s := by
    intro e he
    have hnever : ∀ x, compCancelAt M γ i x (g x) ≠ some e := by
      intro x hch
      have hspec := (findBelow_eq_some_iff _ _ _ _).mp hch
      simp only [Bool.and_eq_true] at hspec
      have heval : M.evalIfStepLe e x (g x) = f x :=
        M.evalIfStepLe_eq_of_stepLe hspec.2.1.2 (he x)
      have hdef : f x = if M.evalIfStepLe e x (g x) = 0 then 1 else 0 := by
        simp [f, compVal, hch]
      rw [heval] at hdef
      split_ifs at hdef with h0 <;> omega
    rcases compCancelAt_eventually_ne_lt M γ hg e with ⟨N, hN⟩
    refine ⟨max e N, fun x hx => ?_⟩
    have hdom : (M.step e x).Dom := (M.dom_iff e x).mp (by rw [he x]; exact Part.some_dom _)
    rcases Part.dom_iff_mem.mp hdom with ⟨s, hs⟩
    have hstep : M.step e x = Part.some s := Part.eq_some_iff.mpr hs
    refine ⟨s, hstep, ?_⟩
    by_contra hle
    have hsle : s ≤ g x := Nat.le_of_not_lt hle
    have hstepLe : M.stepLeBool e x (g x) = true := (M.stepLeBool_iff e x (g x)).mpr ⟨s, hsle, hstep⟩
    have hnotmem : e ∉ compCancelled M γ i x := by
      intro hmem
      rcases (mem_compCancelled_iff M γ i x e).mp hmem with ⟨z, _, t, _, hfn, hsel⟩
      rw [hg z] at hfn
      have htz : g z = t := by simpa [Part.some_inj] using hfn
      subst htz
      exact hnever z hsel
    have hcand_true : (!((compCancelled M γ i x).elem e) && M.stepLeBool e x (g x)) = true := by
      simp [hnotmem, hstepLe]
    have hlt : e < x + 1 := Nat.lt_succ_of_le (le_trans (le_max_left _ _) hx)
    cases hch : compCancelAt M γ i x (g x) with
    | none =>
      have hnone := (findBelow_eq_none_iff _ _ _).mp hch e hlt
      rw [hcand_true] at hnone
      exact absurd hnone (by decide)
    | some k =>
      have hk := (findBelow_eq_some_iff _ _ _ _).mp hch
      rcases lt_trichotomy k e with hlt' | rfl | hgt'
      · exact hN x (le_trans (le_max_right _ _) hx) k hlt' hch
      · exact hnever x hch
      · have hf' := hk.2.2 e hgt'
        rw [hcand_true] at hf'
        exact absurd hf' (by decide)
  have hnot_in : f ∉ M.ComplexityClass g := by
    rintro ⟨e, he, N₁, hN₁⟩
    rcases hlb e he with ⟨N₂, hN₂⟩
    let x := max N₁ N₂
    rcases hN₁ x (le_max_left _ _) with ⟨s₁, hs₁, hle₁⟩
    rcases hN₂ x (le_max_right _ _) with ⟨s₂, hs₂, hgt₂⟩
    rw [hs₁] at hs₂
    have heq : s₁ = s₂ := by simpa [Part.some_inj] using hs₂
    omega
  -- Upper bound: `e* = smnCode e₀ i` computes `f` within `compOverhead (x, g x)` for all `x ≥ i`.
  have hub : ∃ eStar : ℕ, (∀ x, phi eStar x = Part.some (f x)) ∧
      ∃ N : ℕ, ∀ x ≥ N, ∃ s, M.step eStar x = Part.some s ∧
        s ≤ compOverhead M γ e₀ he₀ (x, g x) := by
    refine ⟨smnCode e₀ i, hf_phi, i, fun x hx => ?_⟩
    have hdom : (M.step (smnCode e₀ i) x).Dom :=
      (M.dom_iff (smnCode e₀ i) x).mp (by rw [hf_phi x]; exact Part.some_dom _)
    rcases Part.dom_iff_mem.mp hdom with ⟨s, hs⟩
    have hstep : M.step (smnCode e₀ i) x = Part.some s := Part.eq_some_iff.mpr hs
    have hchk : γ.graphCheck i x (g x) = true := (γ.graphCheck_iff i x (g x)).mpr (hg x)
    have hsf : compStepFor M γ e₀ he₀ i x (g x) = s := by
      simp [compStepFor, hchk, hstep]
    refine ⟨s, hstep, ?_⟩
    calc
      s = compStepFor M γ e₀ he₀ i x (g x) := hsf.symm
      _ ≤ maxBelow (fun (q : ℕ × ℕ) j => compStepFor M γ e₀ he₀ j q.1 q.2) (x, g x) (x + 1) :=
          le_maxBelow (fun (q : ℕ × ℕ) j => compStepFor M γ e₀ he₀ j q.1 q.2) (x, g x)
            (Nat.lt_succ_of_le hx)
      _ ≤ compOverhead M γ e₀ he₀ (x, g x) := le_max_right _ _
  have hin : f ∈ M.ComplexityClass (fun x => compOverhead M γ e₀ he₀ (x, g x)) := hub
  exact ⟨f, hf_comp, hf_zero_one, hlb, hnot_in, hub, hin⟩

/-- **Immediate Hierarchy Corollary (`blum67_compression_strict_hierarchy`):**
For every Blum measure `M` and every measured set `γ`, there exists a single total computable
function `h : ℕ × ℕ → ℕ` such that for every total bound `g` enumerated in `γ`, the complexity
class `C_Φ(g)` is strictly contained in `C_Φ(fun x => h (x, g x))`. -/
theorem blum67_compression_strict_hierarchy :
    ∃ h : ℕ × ℕ → ℕ, Computable h ∧
      ∀ (i : ℕ) (g : ℕ → ℕ), (∀ x, γ.fn i x = Part.some (g x)) →
        M.ComplexityClass g ⊂ M.ComplexityClass (fun x => h (x, g x)) := by
  rcases blum67_compression_theorem M γ with ⟨h, hh, hle, hcomp⟩
  refine ⟨h, hh, fun i g hg => ?_⟩
  rcases hcomp i g hg with ⟨f, _, _, _, hnot, _, hin⟩
  refine ⟨fun u hu => ?_, fun hsub => hnot (hsub hin)⟩
  rcases hu with ⟨e, he, N, hN⟩
  refine ⟨e, he, N, fun x hx => ?_⟩
  rcases hN x hx with ⟨s, hs, hsle⟩
  exact ⟨s, hs, le_trans hsle (hle x (g x))⟩

/-- **Self-Measured Strict Hierarchy (`blum67_self_measured_strict_hierarchy`):**
Specializing `blum67_compression_strict_hierarchy` to the canonical measured set `M.toMeasuredSet`,
for every Blum measure `M` there exists a single total computable `h : ℕ × ℕ → ℕ` such that for
every total step-count function `t(x) = Φ_i(x)`, `C_Φ(t) ⊊ C_Φ(fun x => h (x, t x))`. -/
theorem blum67_self_measured_strict_hierarchy :
    ∃ h : ℕ × ℕ → ℕ, Computable h ∧
      ∀ (i : ℕ) (t : ℕ → ℕ), (∀ x, M.step i x = Part.some (t x)) →
        M.ComplexityClass t ⊂ M.ComplexityClass (fun x => h (x, t x)) :=
  blum67_compression_strict_hierarchy M M.toMeasuredSet

end CompressionCore

end PNP.Blum67
