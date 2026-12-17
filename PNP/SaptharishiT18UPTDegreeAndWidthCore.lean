/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.SaptharishiT18UPTDepthReductionCore

/-!
# Compilation to `NCFieldCircuit`, `NCABP` (`Corollary 3.7`), and `UPT-SML` (`Appendix C`)

This module bridges canonical and depth-reduced non-commutative `UPT` circuits from
`SaptharishiT18UPTDepthReductionCore` to general arithmetic circuits, layered algebraic branching
programs, and commutative set-multilinear `UPT` circuits, following Section 3 and Appendix C of
Ramprasad Saptharishi and Anamay Tengse, *"Quasipolynomial Hitting Sets for Circuits with
Restricted Parse Trees"* (*FSTTCS 2018*, LIPIcs Vol. 122, pp. 6:1–6:19,
`doi:10.4230/LIPIcs.FSTTCS.2018.6`; full version `arXiv:1709.03068v2`):

1. **`UPTCircuit.toNCFieldCircuit` (`Section 1`):**
   - Compiles any `UPTCircuit F n` into an `NCFieldCircuit F n` preserving `evalPoly`, with size
     `≤ C.size * (2 * w + 1)` (where `w` bounds sum fan-in) and depth `≤ 2 * uptDepth C`.
2. **Formula and ABP Compilation (`Corollary 3.7`, `Section 2`):**
   - Unfolds bounded-depth `UPTCircuit`s into `NCFormula F n` of size `≤ (4 * w + 3) ^ D` and
     compiles via `Nisan91NonCommABPCore.ncFormula_to_ncABP_of_isHomog` into layered `NCABP F n d`
     of total size `≤ (d + 1) * (4 * w + 3) ^ (5 * Nat.log 2 d + 1)`.
3. **Forbes–Shpilka `Φ`/`Ψ` Reduction and `UPT-SML` Circuits (`Lemma C.1`, `Obs C.2–C.3`):**
   - Defines `fsPsiShift`, `fsPsi` (`Ψ`), and the nilpotent matrix substitution `fsPhi` (`Φ`),
     proving `lemmaC1_noncomm_to_comm`, `obsC2_psi_mul`, and `fsPsi_injective_of_isHomog`.
   - Defines commutative set-multilinear `UPT` circuits `UPTSMLCircuit`, `TypedUPTSML`, and proves
     `obsC3_upt_to_uptSML`: any canonical `UPT` circuit computing `Δ_σ(f)` compiles directly
     (preserving shape, multiplicative depth, total depth, size, and preimage-width) to a
     `UPTSMLCircuit` computing `Ψ(f)`.
-/

set_option autoImplicit false

namespace PNP.SaptharishiT18UPTDegreeAndWidthCore

open scoped BigOperators
open PNP.Nisan91NonCommABPCore
open PNP.SaptharishiT18UPTFoundationsCore
open PNP.SaptharishiT18UPTDepthReductionCore

/-! ## Section 1: Compiling `UPTCircuit` to `NCFieldCircuit` -/

private theorem ncConst_mul_eq_smul_semiring {F : Type*} [Semiring F] {n : Nat}
    (c : F) (f : NCPoly F n) :
    (ncConst c : NCPoly F n) * f = c • f := by
  induction f using MonoidAlgebra.induction_linear with
  | zero => simp
  | add f₁ f₂ ih₁ ih₂ => rw [mul_add, smul_add, ih₁, ih₂]
  | single u a =>
      change ncMonomial [] c * ncMonomial (FreeMonoid.toList u) a =
        c • ncMonomial (FreeMonoid.toList u) a
      rw [ncMonomial_mul_ncMonomial, List.nil_append]
      simp [ncMonomial, MonoidAlgebra.smul_single]

private theorem uptDepthFuel_stable {F : Type*} {n : Nat}
    (gates ext : List (UPTGate F n))
    (hwf : ∀ {i : Nat} {g : UPTGate F n}, gates[i]? = some g → g.ValidBelow i) :
    ∀ i f₁ f₂, i < gates.length → i < f₁ → i < f₂ →
      uptMulDepthFuel (gates ++ ext) f₁ i = uptMulDepthFuel gates f₂ i ∧
      uptDepthFuel (gates ++ ext) f₁ i = uptDepthFuel gates f₂ i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h k ih =>
      intro f₁ f₂ hk hf₁ hf₂
      cases f₁ with
      | zero => omega
      | succ m₁ =>
          cases f₂ with
          | zero => omega
          | succ m₂ =>
              have hget : (gates ++ ext)[k]? = gates[k]? := List.getElem?_append_left hk
              simp only [uptMulDepthFuel, uptDepthFuel, hget]
              cases hg : gates[k]? with
              | none => exact ⟨rfl, rfl⟩
              | some gate =>
                  cases gate with
                  | var _ => exact ⟨rfl, rfl⟩
                  | sum terms =>
                      dsimp only
                      have hts : ∀ t ∈ terms,
                          uptMulDepthFuel (gates ++ ext) m₁ t.2 = uptMulDepthFuel gates m₂ t.2 ∧
                          uptDepthFuel (gates ++ ext) m₁ t.2 = uptDepthFuel gates m₂ t.2 := by
                        intro t ht
                        have hlt := hwf hg t ht
                        exact ih t.2 hlt m₁ m₂ (by omega) (by omega) (by omega)
                      refine ⟨?_, ?_⟩
                      · congr 1; exact List.map_congr_left fun t ht => (hts t ht).1
                      · congr 1; congr 1; exact List.map_congr_left fun t ht => (hts t ht).2
                  | mul l r =>
                      rcases hwf hg with ⟨hl, hr⟩
                      have ihl := ih l hl m₁ m₂ (by omega) (by omega) (by omega)
                      have ihr := ih r hr m₁ m₂ (by omega) (by omega) (by omega)
                      dsimp only; exact ⟨by rw [ihl.1, ihr.1], by rw [ihl.2, ihr.2]⟩

private theorem list_foldr_max_le' {α : Type*} (l : List α) (f : α → Nat) (M : Nat)
    (hf : ∀ x ∈ l, f x ≤ M) : (l.map f).foldr max 0 ≤ M := by
  induction l with
  | nil => simp
  | cons a as ih =>
      simp only [List.map_cons, List.foldr_cons]
      exact max_le (hf a List.mem_cons_self) (ih fun x hx => hf x (List.mem_cons_of_mem _ hx))

private def maxSumFanin {F : Type*} {n : Nat} (gates : List (UPTGate F n)) : Nat :=
  (gates.map fun
    | .sum terms => terms.length
    | _ => 0).foldr max 0

private theorem sum_length_le_maxSumFanin {F : Type*} {n : Nat} (gates : List (UPTGate F n))
    {i : Nat} {terms : List (F × Nat)} (h : gates[i]? = some (.sum terms)) :
    terms.length ≤ maxSumFanin gates := by
  have hmem : UPTGate.sum terms ∈ gates := List.mem_of_getElem? h
  clear h i
  unfold maxSumFanin
  induction gates with
  | nil => simp at hmem
  | cons g gs ih =>
      simp only [List.mem_cons] at hmem
      simp only [List.map_cons, List.foldr_cons]
      rcases hmem with rfl | hmem'
      · exact le_max_left _ _
      · exact le_trans (ih hmem') (le_max_right _ _)

private def compileSumTerms {F : Type*} {n : Nat} (idxMap : List Nat) :
    List (NCFieldGate F n) → List (F × Nat) → List (NCFieldGate F n) × List Nat
  | base, [] => (base, [])
  | base, (c, ch) :: rest =>
      let res := compileSumTerms idxMap
        (base ++ [.const c, .mul base.length (idxMap.getD ch 0)]) rest
      (res.1, (base.length + 1) :: res.2)

private theorem compileSumTerms_spec {F : Type*} [Semiring F] {n : Nat}
    (idxMap : List Nat) (terms : List (F × Nat)) :
    ∀ (base : List (NCFieldGate F n)),
      (∀ {i : Nat} {g : NCFieldGate F n}, base[i]? = some g → g.ValidBelow i) →
      (∀ c ch, (c, ch) ∈ terms → idxMap.getD ch 0 < base.length) →
      let res := compileSumTerms idxMap base terms
      (∃ ext, res.1 = base ++ ext ∧ ext.length = 2 * terms.length) ∧
      (∀ {i : Nat} {g : NCFieldGate F n}, res.1[i]? = some g → g.ValidBelow i) ∧
      (∀ idx ∈ res.2, idx < res.1.length) ∧
      res.2.length = terms.length := by
  induction terms with
  | nil =>
      intro base hwf _
      refine ⟨⟨[], by simp [compileSumTerms], rfl⟩, hwf,
        fun _ h => by simp [compileSumTerms] at h, rfl⟩
  | cons a rest ih =>
      rcases a with ⟨ca, cha⟩
      intro base hwf hbound
      let cIdx := base.length
      let mIdx := base.length + 1
      let chIdx := idxMap.getD cha 0
      let stepBase := base ++ [NCFieldGate.const ca, NCFieldGate.mul cIdx chIdx]
      have hch_lt : chIdx < base.length := hbound ca cha List.mem_cons_self
      have hwf_step :
          ∀ {i : Nat} {g : NCFieldGate F n}, stepBase[i]? = some g → g.ValidBelow i := by
        intro i g hg
        by_cases hi : i < base.length
        · rw [show stepBase[i]? = base[i]? from List.getElem?_append_left hi] at hg
          exact hwf hg
        · rw [show stepBase[i]? = ([NCFieldGate.const ca, .mul cIdx chIdx])[i - base.length]? from
            List.getElem?_append_right (by omega)] at hg
          have hi_lt : i - base.length < 2 := by
            have h1 := (List.getElem?_eq_some_iff.mp hg).1
            simp only [List.length_cons, List.length_nil] at h1; exact h1
          have hcases : i - base.length = 0 ∨ i - base.length = 1 := by omega
          rcases hcases with h0 | h1
          · simp [h0] at hg; subst hg; trivial
          · simp [h1] at hg; subst hg
            have hieq : i = base.length + 1 := by omega
            subst hieq; exact ⟨by dsimp [cIdx]; omega, by omega⟩
      have hbound_rest : ∀ c ch, (c, ch) ∈ rest → idxMap.getD ch 0 < stepBase.length := by
        intro c ch hm
        have := hbound c ch (List.mem_cons_of_mem _ hm)
        simp only [stepBase, List.length_append, List.length_cons, List.length_nil]
        omega
      rcases ih stepBase hwf_step hbound_rest with ⟨⟨ext', hext', hlen'⟩, hwf', hmem', hrl'⟩
      refine ⟨⟨[.const ca, .mul cIdx chIdx] ++ ext', ?_, ?_⟩, hwf', ?_, ?_⟩
      · unfold compileSumTerms; dsimp only
        change (compileSumTerms idxMap stepBase rest).1 = base ++ ([.const ca, .mul cIdx chIdx] ++ ext')
        rw [hext']; simp [stepBase, List.append_assoc]
      · simp [hlen']; omega
      · intro idx hidx
        unfold compileSumTerms at hidx; dsimp only at hidx
        rw [List.mem_cons] at hidx
        rcases hidx with rfl | hrest
        · have hlen_le : stepBase.length ≤ (compileSumTerms idxMap stepBase rest).1.length := by
            rw [hext']; simp
          have hm : mIdx < stepBase.length := by
            simp only [mIdx, stepBase, List.length_append, List.length_cons, List.length_nil]
            omega
          exact Nat.lt_of_lt_of_le hm hlen_le
        · exact hmem' idx hrest
      · unfold compileSumTerms; dsimp only; exact congrArg Nat.succ hrl'

private theorem compileSumTerms_eval {F : Type*} [Semiring F] {n : Nat}
    (idxMap : List Nat) (terms : List (F × Nat)) (base : List (NCFieldGate F n))
    (hwf : ∀ {i : Nat} {g : NCFieldGate F n}, base[i]? = some g → g.ValidBelow i)
    (hbound : ∀ c ch, (c, ch) ∈ terms → idxMap.getD ch 0 < base.length) :
    let res := compileSumTerms idxMap base terms
    (res.2.map (ncFieldEvalPolyFuel res.1 (res.1.length + 1))).sum =
      (terms.map fun (c, ch) =>
        c • ncFieldEvalPolyFuel base (base.length + 1) (idxMap.getD ch 0)).sum ∧
    (res.2.map (ncFieldDepthFuel res.1 (res.1.length + 1))).foldr max 0 ≤
      (terms.map fun (_, ch) =>
        ncFieldDepthFuel base (base.length + 1) (idxMap.getD ch 0)).foldr max 0 + 1 := by
  induction terms generalizing base with
  | nil => simp [compileSumTerms]
  | cons a rest ih =>
      rcases a with ⟨ca, cha⟩
      let cIdx := base.length
      let mIdx := base.length + 1
      let chIdx := idxMap.getD cha 0
      let stepBase := base ++ [NCFieldGate.const ca, NCFieldGate.mul cIdx chIdx]
      have hch_lt : chIdx < base.length := hbound ca cha List.mem_cons_self
      have hwf_step :
          ∀ {i : Nat} {g : NCFieldGate F n}, stepBase[i]? = some g → g.ValidBelow i := by
        intro i g hg
        by_cases hi : i < base.length
        · rw [show stepBase[i]? = base[i]? from List.getElem?_append_left hi] at hg
          exact hwf hg
        · rw [show stepBase[i]? = ([NCFieldGate.const ca, .mul cIdx chIdx])[i - base.length]? from
            List.getElem?_append_right (by omega)] at hg
          have hi_lt : i - base.length < 2 := by
            have h1 := (List.getElem?_eq_some_iff.mp hg).1
            simp only [List.length_cons, List.length_nil] at h1; exact h1
          have hcases : i - base.length = 0 ∨ i - base.length = 1 := by omega
          rcases hcases with h0 | h1
          · simp [h0] at hg; subst hg; trivial
          · simp [h1] at hg; subst hg
            have hieq : i = base.length + 1 := by omega
            subst hieq; exact ⟨by dsimp [cIdx]; omega, by omega⟩
      have hbound_rest : ∀ c ch, (c, ch) ∈ rest → idxMap.getD ch 0 < stepBase.length := by
        intro c ch hm
        have := hbound c ch (List.mem_cons_of_mem _ hm)
        simp only [stepBase, List.length_append, List.length_cons, List.length_nil]
        omega
      rcases compileSumTerms_spec idxMap rest stepBase hwf_step hbound_rest with
        ⟨⟨ext', hext', _⟩, _, _, _⟩
      have ih_res := ih stepBase hwf_step hbound_rest
      have hres_eq : (compileSumTerms idxMap base ((ca, cha) :: rest)).1 = stepBase ++ ext' := by
        unfold compileSumTerms; dsimp only; exact hext'
      have hm_lt : mIdx < stepBase.length := by simp [stepBase, mIdx]
      have hst_m := ncFieldFuel_stable (S := F) id (fun _ => 0) stepBase ext' hwf_step mIdx
        ((stepBase ++ ext').length + 1) (mIdx + 1) hm_lt (by simp; omega) (by omega)
      have hget_c : stepBase[cIdx]? = some (.const ca) := by simp [stepBase, cIdx]
      have hget_m : stepBase[mIdx]? = some (.mul cIdx chIdx) := by simp [stepBase, mIdx]
      have hst_c := ncFieldFuel_stable (S := F) id (fun _ => 0) base [.const ca, .mul cIdx chIdx]
        hwf chIdx (mIdx + 1) (base.length + 1) hch_lt (by dsimp [mIdx]; omega) (by omega)
      have hhead_eval :
          ncFieldEvalPolyFuel (stepBase ++ ext') ((stepBase ++ ext').length + 1) mIdx =
            ca • ncFieldEvalPolyFuel base (base.length + 1) chIdx := by
        rw [hst_m.1]
        conv_lhs => unfold ncFieldEvalPolyFuel
        rw [hget_m]
        dsimp only
        have hc_eval : ncFieldEvalPolyFuel stepBase mIdx cIdx = ncConst ca := by
          have : mIdx = cIdx + 1 := rfl
          rw [this]; unfold ncFieldEvalPolyFuel; rw [hget_c]
        have hm_eval : ncFieldEvalPolyFuel stepBase mIdx chIdx =
            ncFieldEvalPolyFuel base (base.length + 1) chIdx :=
          (ncFieldFuel_stable (S := F) id (fun _ => 0) base [.const ca, .mul cIdx chIdx]
            hwf chIdx mIdx (base.length + 1) hch_lt (by dsimp [mIdx]; omega) (by omega)).1
        rw [hc_eval, hm_eval, ncConst_mul_eq_smul_semiring]
      have hhead_depth :
          ncFieldDepthFuel (stepBase ++ ext') ((stepBase ++ ext').length + 1) mIdx =
            ncFieldDepthFuel base (base.length + 1) chIdx + 1 := by
        rw [hst_m.2.2]
        conv_lhs => unfold ncFieldDepthFuel
        rw [hget_m]
        dsimp only
        have hc_dep : ncFieldDepthFuel stepBase mIdx cIdx = 0 := by
          have : mIdx = cIdx + 1 := rfl
          rw [this]; unfold ncFieldDepthFuel; rw [hget_c]
        rw [hc_dep, Nat.zero_max]
        have hst_c' := (ncFieldFuel_stable (S := F) id (fun _ => 0) base
          [.const ca, .mul cIdx chIdx] hwf chIdx mIdx (base.length + 1) hch_lt
          (by dsimp [mIdx]; omega) (by omega)).2.2
        exact congrArg (· + 1) hst_c'
      have hstep_len : stepBase.length = base.length + 2 := by simp [stepBase]
      have hrest_depth :
          (rest.map fun (_, ch) =>
            ncFieldDepthFuel stepBase (stepBase.length + 1) (idxMap.getD ch 0)).foldr max 0 =
          (rest.map fun (_, ch) =>
            ncFieldDepthFuel base (base.length + 1) (idxMap.getD ch 0)).foldr max 0 := by
        congr 1; refine List.map_congr_left fun t ht => ?_
        have hlt := hbound t.1 t.2 (List.mem_cons_of_mem _ ht)
        exact (ncFieldFuel_stable (S := F) id (fun _ => 0) base [.const ca, .mul cIdx chIdx]
          hwf (idxMap.getD t.2 0) (stepBase.length + 1) (base.length + 1) hlt
          (by omega) (by omega)).2.2
      have hrest_eval :
          (rest.map fun (c, ch) =>
            c • ncFieldEvalPolyFuel stepBase (stepBase.length + 1) (idxMap.getD ch 0)).sum =
          (rest.map fun (c, ch) =>
            c • ncFieldEvalPolyFuel base (base.length + 1) (idxMap.getD ch 0)).sum := by
        congr 1; refine List.map_congr_left fun t ht => ?_
        rcases t with ⟨ct, cht⟩; dsimp only
        have hlt := hbound ct cht (List.mem_cons_of_mem _ ht)
        congr 1
        exact (ncFieldFuel_stable (S := F) id (fun _ => 0) base [.const ca, .mul cIdx chIdx]
          hwf (idxMap.getD cht 0) (stepBase.length + 1) (base.length + 1) hlt
          (by omega) (by omega)).1
      change (mIdx :: (compileSumTerms idxMap stepBase rest).2 |>.map
          (ncFieldEvalPolyFuel (compileSumTerms idxMap base ((ca, cha) :: rest)).1
            ((compileSumTerms idxMap base ((ca, cha) :: rest)).1.length + 1))).sum = _ ∧
        (mIdx :: (compileSumTerms idxMap stepBase rest).2 |>.map
          (ncFieldDepthFuel (compileSumTerms idxMap base ((ca, cha) :: rest)).1
            ((compileSumTerms idxMap base ((ca, cha) :: rest)).1.length + 1))).foldr max 0 ≤ _
      simp only [List.map_cons, List.sum_cons, List.foldr_cons]
      refine ⟨?_, ?_⟩
      · rw [hres_eq, hhead_eval]
        have h1 := ih_res.1
        rw [hext'] at h1
        change _ + ((compileSumTerms idxMap stepBase rest).2.map
            (ncFieldEvalPolyFuel (stepBase ++ ext') ((stepBase ++ ext').length + 1))).sum = _
        rw [h1, hrest_eval]
      · rw [hres_eq, hhead_depth]
        have h2 := ih_res.2
        rw [hext', hrest_depth] at h2
        have hm1 :
            ncFieldDepthFuel base (base.length + 1) chIdx + 1 ≤
              max (ncFieldDepthFuel base (base.length + 1) chIdx)
                ((rest.map fun (_, ch) =>
                  ncFieldDepthFuel base (base.length + 1) (idxMap.getD ch 0)).foldr max 0) + 1 :=
          Nat.succ_le_succ (le_max_left _ _)
        have hm2 :
            ((compileSumTerms idxMap stepBase rest).2.map
              (ncFieldDepthFuel (stepBase ++ ext') ((stepBase ++ ext').length + 1))).foldr max 0 ≤
              max (ncFieldDepthFuel base (base.length + 1) chIdx)
                ((rest.map fun (_, ch) =>
                  ncFieldDepthFuel base (base.length + 1) (idxMap.getD ch 0)).foldr max 0) + 1 :=
          le_trans h2 (Nat.succ_le_succ (le_max_right _ _))
        exact max_le hm1 hm2

private def compileUPTGate {F : Type*} {n : Nat}
    (acc : List (NCFieldGate F n)) (idxMap : List Nat) :
    UPTGate F n → List (NCFieldGate F n) × List Nat
  | .var v => (acc ++ [.var v], idxMap ++ [acc.length])
  | .sum terms =>
      let res := compileSumTerms idxMap acc terms
      (res.1 ++ [.sum res.2], idxMap ++ [res.1.length])
  | .mul l r => (acc ++ [.mul (idxMap.getD l 0) (idxMap.getD r 0)], idxMap ++ [acc.length])

private def compileUPTPrefix {F : Type*} {n : Nat} (gates : List (UPTGate F n)) :
    Nat → List (NCFieldGate F n) × List Nat
  | 0 => ([], [])
  | k + 1 =>
      let prev := compileUPTPrefix gates k
      match gates[k]? with
      | none => prev
      | some g => compileUPTGate prev.1 prev.2 g

private theorem mem_le_foldr_max {α : Type*} (f : α → Nat) :
    ∀ (xs : List α) (x : α), x ∈ xs → f x ≤ (xs.map f).foldr max 0
  | [], _, hx => by simp at hx
  | _ :: as, x, hx => by
      simp only [List.mem_cons] at hx
      simp only [List.map_cons, List.foldr_cons]
      rcases hx with rfl | hmem
      · exact le_max_left _ _
      · exact le_trans (mem_le_foldr_max f as x hmem) (le_max_right _ _)

private theorem compileUPTPrefix_spec {F : Type*} [Semiring F] {n : Nat}
    (gates : List (UPTGate F n))
    (hwf_in : ∀ {i : Nat} {g : UPTGate F n}, gates[i]? = some g → g.ValidBelow i)
    (w : Nat) (hfan : ∀ (i : Nat) (terms : List (F × Nat)),
      gates[i]? = some (UPTGate.sum terms) → terms.length ≤ w) :
    ∀ k ≤ gates.length,
      let res := compileUPTPrefix gates k
      res.2.length = k ∧
      res.1.length ≤ k * (2 * w + 1) ∧
      (∀ {i : Nat} {g : NCFieldGate F n}, res.1[i]? = some g → g.ValidBelow i) ∧
      (∀ j < k, res.2.getD j 0 < res.1.length) ∧
      (∀ j < k,
        ncFieldEvalPolyFuel res.1 (res.1.length + 1) (res.2.getD j 0) =
          uptEvalFuel gates (j + 1) j) ∧
      (∀ j < k,
        ncFieldDepthFuel res.1 (res.1.length + 1) (res.2.getD j 0) ≤
          2 * uptDepthFuel gates (j + 1) j) := by
  intro k
  induction k with
  | zero =>
      intro _
      refine ⟨rfl, by simp [compileUPTPrefix], fun {i} {g} hg => by simp [compileUPTPrefix] at hg,
        fun j hj => by omega, fun j hj => by omega, fun j hj => by omega⟩
  | succ k ih =>
      intro hk
      set prev := compileUPTPrefix gates k
      have hih :
          prev.2.length = k ∧
          prev.1.length ≤ k * (2 * w + 1) ∧
          (∀ {i : Nat} {g : NCFieldGate F n}, prev.1[i]? = some g → g.ValidBelow i) ∧
          (∀ j < k, prev.2.getD j 0 < prev.1.length) ∧
          (∀ j < k,
            ncFieldEvalPolyFuel prev.1 (prev.1.length + 1) (prev.2.getD j 0) =
              uptEvalFuel gates (j + 1) j) ∧
          (∀ j < k,
            ncFieldDepthFuel prev.1 (prev.1.length + 1) (prev.2.getD j 0) ≤
              2 * uptDepthFuel gates (j + 1) j) := ih (by omega)
      rcases hih with ⟨hlen_map, hlen_gates, hwf_prev, hlt_prev, heval_prev, hdep_prev⟩
      have hk_lt : k < gates.length := by omega
      cases hgk : gates[k]? with
      | none => exact absurd hgk (by simp [hk_lt])
      | some gate =>
          have hg_wf := hwf_in hgk
          have heval_k_eq : uptEvalFuel gates (k + 1) k =
              match gate with
              | .var v => ncVar F v
              | .sum terms => (terms.map fun (c, ch) => c • uptEvalFuel gates (ch + 1) ch).sum
              | .mul l r => uptEvalFuel gates (l + 1) l * uptEvalFuel gates (r + 1) r := by
            conv_lhs => unfold uptEvalFuel; simp only [hgk]
            cases gate with
            | var _ => rfl
            | sum terms =>
                dsimp only; congr 1; refine List.map_congr_left fun t ht => ?_
                congr 1
                have hlt := hg_wf t ht
                have hst := uptEvalFuel_stable gates [] hwf_in t.2 k (t.2 + 1) (by omega) hlt (by omega)
                simp only [List.append_nil] at hst; exact hst
            | mul l r =>
                rcases hg_wf with ⟨hl, hr⟩
                have hsl := uptEvalFuel_stable gates [] hwf_in l k (l + 1) (by omega) hl (by omega)
                have hsr := uptEvalFuel_stable gates [] hwf_in r k (r + 1) (by omega) hr (by omega)
                simp only [List.append_nil] at hsl hsr; dsimp only; rw [hsl, hsr]
          have hdep_k_eq : uptDepthFuel gates (k + 1) k =
              match gate with
              | .var _ => 0
              | .sum terms =>
                  (terms.map fun (_, ch) => uptDepthFuel gates (ch + 1) ch).foldr max 0 + 1
              | .mul l r =>
                  max (uptDepthFuel gates (l + 1) l) (uptDepthFuel gates (r + 1) r) + 1 := by
            conv_lhs => unfold uptDepthFuel; simp only [hgk]
            cases gate with
            | var _ => rfl
            | sum terms =>
                dsimp only; congr 1; congr 1; refine List.map_congr_left fun t ht => ?_
                have hlt := hg_wf t ht
                have hst := (uptDepthFuel_stable gates [] hwf_in t.2 k (t.2 + 1) (by omega)
                  hlt (by omega)).2
                simp only [List.append_nil] at hst; exact hst
            | mul l r =>
                rcases hg_wf with ⟨hl, hr⟩
                have hsl := (uptDepthFuel_stable gates [] hwf_in l k (l + 1) (by omega) hl
                  (by omega)).2
                have hsr := (uptDepthFuel_stable gates [] hwf_in r k (r + 1) (by omega) hr
                  (by omega)).2
                simp only [List.append_nil] at hsl hsr; dsimp only; rw [hsl, hsr]
          have hgetD_append : ∀ (l : List Nat) (x j : Nat),
              (l ++ [x]).getD j 0 =
                if j < l.length then l.getD j 0 else if j = l.length then x else 0 := by
            intro l x j
            simp only [List.getD_eq_getElem?_getD]
            by_cases hj : j < l.length
            · rw [List.getElem?_append_left hj, ite_eq_left hj]
            · rw [List.getElem?_append_right (by omega), ite_eq_right hj]
              by_cases heq : j = l.length
              · subst heq; simp
              · rw [ite_eq_right heq, List.getElem?_eq_none (by simp; omega)]; rfl
          cases gate with
          | var v =>
              have hwf_new :
                  ∀ {i : Nat} {g : NCFieldGate F n},
                    (prev.1 ++ [NCFieldGate.var v])[i]? = some g → g.ValidBelow i := by
                intro i g hg
                by_cases hi : i < prev.1.length
                · rw [List.getElem?_append_left hi] at hg; exact hwf_prev hg
                · rw [List.getElem?_append_right (by omega)] at hg
                  have h0 : i - prev.1.length = 0 := by
                    have h1 := (List.getElem?_eq_some_iff.mp hg).1
                    simp only [List.length_cons, List.length_nil] at h1; omega
                  simp [h0] at hg; subst hg; trivial
              have hres_eq : compileUPTPrefix gates (k + 1) =
                  (prev.1 ++ [NCFieldGate.var v], prev.2 ++ [prev.1.length]) := by
                conv_lhs => unfold compileUPTPrefix
                dsimp only; rw [hgk]; rfl
              dsimp only; rw [hres_eq]
              refine ⟨?_, ?_, hwf_new, ?_, ?_, ?_⟩
              · dsimp only; rw [List.length_append, List.length_singleton, hlen_map]
              · dsimp only
                simp only [List.length_append, List.length_cons, List.length_nil]
                nlinarith
              · intro j hj
                dsimp only
                rw [hgetD_append, hlen_map]
                by_cases hjk : j < k
                · rw [ite_eq_left hjk]
                  have := hlt_prev j hjk
                  simp only [List.length_append, List.length_cons, List.length_nil]; omega
                · have hjeq : j = k := by omega
                  subst hjeq; simp
              · intro j hj
                dsimp only
                rw [hgetD_append, hlen_map]
                by_cases hjk : j < k
                · rw [ite_eq_left hjk]
                  have hj_lt := hlt_prev j hjk
                  have hlen_p : (prev.1 ++ [NCFieldGate.var v]).length = prev.1.length + 1 := by simp
                  have hst := (ncFieldFuel_stable (S := F) id (fun _ => 0) prev.1
                    [NCFieldGate.var v] hwf_prev (prev.2.getD j 0)
                    ((prev.1 ++ [NCFieldGate.var v]).length + 1) (prev.1.length + 1)
                    hj_lt (by omega) (by omega)).1
                  rw [hst, heval_prev j hjk]
                · have hjeq : j = k := by omega
                  subst hjeq; simp only [lt_irrefl, ↓reduceIte]
                  rw [heval_k_eq]
                  have hst := (ncFieldFuel_stable (S := F) id (fun _ => 0)
                    (prev.1 ++ [NCFieldGate.var v]) [] hwf_new prev.1.length
                    ((prev.1 ++ [NCFieldGate.var v]).length + 1) (prev.1.length + 1)
                    (by simp) (by simp) (by omega)).1
                  simp only [List.append_nil] at hst; rw [hst]
                  conv_lhs => unfold ncFieldEvalPolyFuel
                  simp [ncVar]
              · intro j hj
                dsimp only
                rw [hgetD_append, hlen_map]
                by_cases hjk : j < k
                · rw [ite_eq_left hjk]
                  have hj_lt := hlt_prev j hjk
                  have hlen_p : (prev.1 ++ [NCFieldGate.var v]).length = prev.1.length + 1 := by simp
                  have hst := (ncFieldFuel_stable (S := F) id (fun _ => 0) prev.1
                    [NCFieldGate.var v] hwf_prev (prev.2.getD j 0)
                    ((prev.1 ++ [NCFieldGate.var v]).length + 1) (prev.1.length + 1)
                    hj_lt (by omega) (by omega)).2.2
                  rw [hst]; exact hdep_prev j hjk
                · have hjeq : j = k := by omega
                  subst hjeq; simp only [lt_irrefl, ↓reduceIte]
                  have hst := (ncFieldFuel_stable (S := F) id (fun _ => 0)
                    (prev.1 ++ [NCFieldGate.var v]) [] hwf_new prev.1.length
                    ((prev.1 ++ [NCFieldGate.var v]).length + 1) (prev.1.length + 1)
                    (by simp) (by simp) (by omega)).2.2
                  simp only [List.append_nil] at hst; rw [hst]
                  conv_lhs => unfold ncFieldDepthFuel
                  simp [hdep_k_eq]
          | mul l r =>
              rcases hg_wf with ⟨hl, hr⟩
              set lIdx := prev.2.getD l 0
              set rIdx := prev.2.getD r 0
              have hl_lt : lIdx < prev.1.length := hlt_prev l hl
              have hr_lt : rIdx < prev.1.length := hlt_prev r hr
              have hwf_new :
                  ∀ {i : Nat} {g : NCFieldGate F n},
                    (prev.1 ++ [.mul lIdx rIdx])[i]? = some g → g.ValidBelow i := by
                intro i g hg
                by_cases hi : i < prev.1.length
                · rw [List.getElem?_append_left hi] at hg; exact hwf_prev hg
                · rw [List.getElem?_append_right (by omega)] at hg
                  have h0 : i - prev.1.length = 0 := by
                    have h1 := (List.getElem?_eq_some_iff.mp hg).1
                    simp only [List.length_cons, List.length_nil] at h1; omega
                  have hieq : i = prev.1.length := by omega
                  simp [h0] at hg; subst hg; rw [hieq]; exact ⟨hl_lt, hr_lt⟩
              have hres_eq : compileUPTPrefix gates (k + 1) =
                  (prev.1 ++ [NCFieldGate.mul lIdx rIdx], prev.2 ++ [prev.1.length]) := by
                conv_lhs => unfold compileUPTPrefix
                dsimp only; rw [hgk]; rfl
              dsimp only; rw [hres_eq]
              refine ⟨?_, ?_, hwf_new, ?_, ?_, ?_⟩
              · dsimp only; rw [List.length_append, List.length_singleton, hlen_map]
              · dsimp only
                simp only [List.length_append, List.length_cons, List.length_nil]
                nlinarith
              · intro j hj
                dsimp only
                rw [hgetD_append, hlen_map]
                by_cases hjk : j < k
                · rw [ite_eq_left hjk]
                  have := hlt_prev j hjk
                  simp only [List.length_append, List.length_cons, List.length_nil]; omega
                · have hjeq : j = k := by omega
                  subst hjeq; simp
              · intro j hj
                dsimp only
                rw [hgetD_append, hlen_map]
                by_cases hjk : j < k
                · rw [ite_eq_left hjk]
                  have hj_lt := hlt_prev j hjk
                  have hlen_p : (prev.1 ++ [NCFieldGate.mul lIdx rIdx]).length = prev.1.length + 1 := by
                    simp
                  have hst := (ncFieldFuel_stable (S := F) id (fun _ => 0) prev.1
                    [NCFieldGate.mul lIdx rIdx] hwf_prev (prev.2.getD j 0)
                    ((prev.1 ++ [NCFieldGate.mul lIdx rIdx]).length + 1) (prev.1.length + 1)
                    hj_lt (by omega) (by omega)).1
                  rw [hst, heval_prev j hjk]
                · have hjeq : j = k := by omega
                  subst hjeq; simp only [lt_irrefl, ↓reduceIte]
                  rw [heval_k_eq]
                  have hst := (ncFieldFuel_stable (S := F) id (fun _ => 0)
                    (prev.1 ++ [NCFieldGate.mul lIdx rIdx]) [] hwf_new prev.1.length
                    ((prev.1 ++ [NCFieldGate.mul lIdx rIdx]).length + 1) (prev.1.length + 1)
                    (by simp) (by simp) (by omega)).1
                  simp only [List.append_nil] at hst; rw [hst]
                  conv_lhs => unfold ncFieldEvalPolyFuel
                  simp only [List.getElem?_concat_length]
                  have hsl := (ncFieldFuel_stable (S := F) id (fun _ => 0) prev.1
                    [NCFieldGate.mul lIdx rIdx] hwf_prev lIdx prev.1.length (prev.1.length + 1)
                    hl_lt (by omega) (by omega)).1
                  have hsr := (ncFieldFuel_stable (S := F) id (fun _ => 0) prev.1
                    [NCFieldGate.mul lIdx rIdx] hwf_prev rIdx prev.1.length (prev.1.length + 1)
                    hr_lt (by omega) (by omega)).1
                  rw [hsl, hsr, heval_prev l hl, heval_prev r hr]
              · intro j hj
                dsimp only
                rw [hgetD_append, hlen_map]
                by_cases hjk : j < k
                · rw [ite_eq_left hjk]
                  have hj_lt := hlt_prev j hjk
                  have hlen_p : (prev.1 ++ [NCFieldGate.mul lIdx rIdx]).length = prev.1.length + 1 := by
                    simp
                  have hst := (ncFieldFuel_stable (S := F) id (fun _ => 0) prev.1
                    [NCFieldGate.mul lIdx rIdx] hwf_prev (prev.2.getD j 0)
                    ((prev.1 ++ [NCFieldGate.mul lIdx rIdx]).length + 1) (prev.1.length + 1)
                    hj_lt (by omega) (by omega)).2.2
                  rw [hst]; exact hdep_prev j hjk
                · have hjeq : j = k := by omega
                  subst hjeq; simp only [lt_irrefl, ↓reduceIte]
                  rw [hdep_k_eq]
                  have hst := (ncFieldFuel_stable (S := F) id (fun _ => 0)
                    (prev.1 ++ [NCFieldGate.mul lIdx rIdx]) [] hwf_new prev.1.length
                    ((prev.1 ++ [NCFieldGate.mul lIdx rIdx]).length + 1) (prev.1.length + 1)
                    (by simp) (by simp) (by omega)).2.2
                  simp only [List.append_nil] at hst; rw [hst]
                  conv_lhs => unfold ncFieldDepthFuel
                  simp only [List.getElem?_concat_length]
                  have hsl := (ncFieldFuel_stable (S := F) id (fun _ => 0) prev.1
                    [NCFieldGate.mul lIdx rIdx] hwf_prev lIdx prev.1.length (prev.1.length + 1)
                    hl_lt (by omega) (by omega)).2.2
                  have hsr := (ncFieldFuel_stable (S := F) id (fun _ => 0) prev.1
                    [NCFieldGate.mul lIdx rIdx] hwf_prev rIdx prev.1.length (prev.1.length + 1)
                    hr_lt (by omega) (by omega)).2.2
                  rw [hsl, hsr]
                  have hdl : ncFieldDepthFuel prev.1 (prev.1.length + 1) lIdx ≤
                      2 * uptDepthFuel gates (l + 1) l := hdep_prev l hl
                  have hdr : ncFieldDepthFuel prev.1 (prev.1.length + 1) rIdx ≤
                      2 * uptDepthFuel gates (r + 1) r := hdep_prev r hr
                  omega
          | sum terms =>
              have hbound : ∀ c ch, (c, ch) ∈ terms → prev.2.getD ch 0 < prev.1.length :=
                fun c ch hm => hlt_prev ch (hg_wf (c, ch) hm)
              rcases compileSumTerms_spec prev.2 terms prev.1 hwf_prev hbound with
                ⟨⟨ext_s, hext_s, hlen_s⟩, hwf_s, hmem_s, _⟩
              have hev_s := compileSumTerms_eval prev.2 terms prev.1 hwf_prev hbound
              set res := compileSumTerms prev.2 prev.1 terms
              have hwf_new :
                  ∀ {i : Nat} {g : NCFieldGate F n},
                    (res.1 ++ [.sum res.2])[i]? = some g → g.ValidBelow i := by
                intro i g hg
                by_cases hi : i < res.1.length
                · rw [List.getElem?_append_left hi] at hg; exact hwf_s hg
                · rw [List.getElem?_append_right (by omega)] at hg
                  have h0 : i - res.1.length = 0 := by
                    have h1 := (List.getElem?_eq_some_iff.mp hg).1
                    simp only [List.length_cons, List.length_nil] at h1; omega
                  have hieq : i = res.1.length := by omega
                  simp [h0] at hg; subst hg; rw [hieq]; exact hmem_s
              have hterms_le : terms.length ≤ w := hfan k terms hgk
              have hlen_ext : res.1.length = prev.1.length + 2 * terms.length := by
                rw [hext_s]; simp [hlen_s]
              have hres_eq : compileUPTPrefix gates (k + 1) =
                  (res.1 ++ [NCFieldGate.sum res.2], prev.2 ++ [res.1.length]) := by
                conv_lhs => unfold compileUPTPrefix
                dsimp only; rw [hgk]; dsimp only [compileUPTGate]
              dsimp only; rw [hres_eq]
              refine ⟨?_, ?_, hwf_new, ?_, ?_, ?_⟩
              · dsimp only; rw [List.length_append, List.length_singleton, hlen_map]
              · dsimp only
                rw [List.length_append, List.length_singleton, hlen_ext]
                have hadd : 2 * terms.length + 1 ≤ 2 * w + 1 := by omega
                nlinarith
              · intro j hj
                dsimp only
                rw [hgetD_append, hlen_map]
                by_cases hjk : j < k
                · rw [ite_eq_left hjk]
                  have := hlt_prev j hjk
                  rw [List.length_append, List.length_singleton, hlen_ext]; omega
                · have hjeq : j = k := by omega
                  subst hjeq; simp
              · intro j hj
                dsimp only
                rw [hgetD_append, hlen_map]
                by_cases hjk : j < k
                · rw [ite_eq_left hjk]
                  have hj_lt := hlt_prev j hjk
                  have hlen_res_sum : (res.1 ++ [NCFieldGate.sum res.2]).length = res.1.length + 1 := by
                    simp only [List.length_append, List.length_singleton]
                  have hst := (ncFieldFuel_stable (S := F) id (fun _ => 0) prev.1
                    (ext_s ++ [NCFieldGate.sum res.2]) hwf_prev (prev.2.getD j 0)
                    ((res.1 ++ [NCFieldGate.sum res.2]).length + 1) (prev.1.length + 1)
                    hj_lt (by omega) (by omega)).1
                  rw [show prev.1 ++ (ext_s ++ [NCFieldGate.sum res.2]) =
                    res.1 ++ [NCFieldGate.sum res.2] by rw [hext_s, List.append_assoc]] at hst
                  rw [hst, heval_prev j hjk]
                · have hjeq : j = k := by omega
                  subst hjeq; simp only [lt_irrefl, ↓reduceIte]
                  rw [heval_k_eq]
                  have hst := (ncFieldFuel_stable (S := F) id (fun _ => 0)
                    (res.1 ++ [NCFieldGate.sum res.2]) [] hwf_new res.1.length
                    ((res.1 ++ [NCFieldGate.sum res.2]).length + 1) (res.1.length + 1)
                    (by simp) (by simp) (by omega)).1
                  simp only [List.append_nil] at hst; rw [hst]
                  conv_lhs => unfold ncFieldEvalPolyFuel
                  simp only [List.getElem?_concat_length]
                  have hmap_eq :
                      (res.2.map (ncFieldEvalPolyFuel
                        (res.1 ++ [NCFieldGate.sum res.2]) res.1.length)).sum =
                      (res.2.map (ncFieldEvalPolyFuel res.1 (res.1.length + 1))).sum := by
                    congr 1; refine List.map_congr_left fun idx hidx => ?_
                    have hidx_lt := hmem_s idx hidx
                    exact (ncFieldFuel_stable (S := F) id (fun _ => 0) res.1
                      [NCFieldGate.sum res.2] hwf_s idx res.1.length (res.1.length + 1)
                      hidx_lt (by omega) (by omega)).1
                  rw [hmap_eq, hev_s.1]
                  congr 1; refine List.map_congr_left fun t ht => ?_
                  rcases t with ⟨ct, cht⟩; dsimp only
                  congr 1; exact heval_prev cht (hg_wf (ct, cht) ht)
              · intro j hj
                dsimp only
                rw [hgetD_append, hlen_map]
                by_cases hjk : j < k
                · rw [ite_eq_left hjk]
                  have hj_lt := hlt_prev j hjk
                  have hlen_res_sum : (res.1 ++ [NCFieldGate.sum res.2]).length = res.1.length + 1 := by
                    simp only [List.length_append, List.length_singleton]
                  have hst := (ncFieldFuel_stable (S := F) id (fun _ => 0) prev.1
                    (ext_s ++ [NCFieldGate.sum res.2]) hwf_prev (prev.2.getD j 0)
                    ((res.1 ++ [NCFieldGate.sum res.2]).length + 1) (prev.1.length + 1)
                    hj_lt (by omega) (by omega)).2.2
                  rw [show prev.1 ++ (ext_s ++ [NCFieldGate.sum res.2]) =
                    res.1 ++ [NCFieldGate.sum res.2] by rw [hext_s, List.append_assoc]] at hst
                  rw [hst]; exact hdep_prev j hjk
                · have hjeq : j = k := by omega
                  subst hjeq; simp only [lt_irrefl, ↓reduceIte]
                  rw [hdep_k_eq]
                  have hst := (ncFieldFuel_stable (S := F) id (fun _ => 0)
                    (res.1 ++ [NCFieldGate.sum res.2]) [] hwf_new res.1.length
                    ((res.1 ++ [NCFieldGate.sum res.2]).length + 1) (res.1.length + 1)
                    (by simp) (by simp) (by omega)).2.2
                  simp only [List.append_nil] at hst; rw [hst]
                  conv_lhs => unfold ncFieldDepthFuel
                  simp only [List.getElem?_concat_length]
                  have hmap_eq :
                      (res.2.map (ncFieldDepthFuel
                        (res.1 ++ [NCFieldGate.sum res.2]) res.1.length)).foldr max 0 =
                      (res.2.map (ncFieldDepthFuel res.1 (res.1.length + 1))).foldr max 0 := by
                    congr 1; refine List.map_congr_left fun idx hidx => ?_
                    have hidx_lt := hmem_s idx hidx
                    exact (ncFieldFuel_stable (S := F) id (fun _ => 0) res.1
                      [NCFieldGate.sum res.2] hwf_s idx res.1.length (res.1.length + 1)
                      hidx_lt (by omega) (by omega)).2.2
                  rw [hmap_eq]
                  have h2 := hev_s.2
                  have hfold :
                      (terms.map fun (_, ch) =>
                        ncFieldDepthFuel prev.1 (prev.1.length + 1)
                          (prev.2.getD ch 0)).foldr max 0 ≤
                      2 * (terms.map fun (_, ch) => uptDepthFuel gates (ch + 1) ch).foldr max 0 := by
                    apply list_foldr_max_le'
                    intro x hx
                    rcases x with ⟨cx, chx⟩; dsimp only
                    have hle1 := hdep_prev chx (hg_wf (cx, chx) hx)
                    have hle2 := mem_le_foldr_max
                      (fun p : F × Nat => match p with | (_, ch) => uptDepthFuel gates (ch + 1) ch)
                      terms (cx, chx) hx
                    dsimp only at hle2
                    omega
                  have h2_le :
                      (res.2.map (ncFieldDepthFuel res.1 (res.1.length + 1))).foldr max 0 + 1 ≤
                      (terms.map fun (_, ch) =>
                        ncFieldDepthFuel prev.1 (prev.1.length + 1)
                          (prev.2.getD ch 0)).foldr max 0 + 2 := Nat.succ_le_succ h2
                  exact le_trans h2_le (by
                    change _ + 2 ≤ 2 * ((terms.map fun (_, ch) =>
                      uptDepthFuel gates (ch + 1) ch).foldr max 0 + 1)
                    omega)

/-- Compile a `UPTCircuit F n` into an equivalent `NCFieldCircuit F n`. -/
def uptToNCFieldCircuit {F : Type*} [Semiring F] {n : Nat}
    (C : UPTCircuit F n) : NCFieldCircuit F n :=
  let res := compileUPTPrefix C.gates C.gates.length
  have hspec := compileUPTPrefix_spec C.gates C.wf (maxSumFanin C.gates)
    (fun _ _ h => sum_length_le_maxSumFanin C.gates h) C.gates.length (le_refl _)
  { gates := res.1
    out := res.2.getD C.out 0
    out_lt := hspec.2.2.2.1 C.out C.out_lt
    wf := hspec.2.2.1 }

/-- `uptToNCFieldCircuit C` computes the exact polynomial `C.evalPoly`, with depth
`≤ 2 * uptDepth C`, and size `≤ C.size * (2 * w + 1)` whenever sum fan-in is `≤ w`. -/
theorem uptToNCFieldCircuit_spec {F : Type*} [Semiring F] {n : Nat}
    (C : UPTCircuit F n) (w : Nat)
    (hfan : ∀ (i : Nat) (terms : List (F × Nat)),
      C.gates[i]? = some (UPTGate.sum terms) → terms.length ≤ w) :
    (uptToNCFieldCircuit C).evalPoly = C.evalPoly ∧
    (uptToNCFieldCircuit C).depth ≤ 2 * uptDepth C ∧
    (uptToNCFieldCircuit C).size ≤ C.size * (2 * w + 1) := by
  have hspec0 := compileUPTPrefix_spec C.gates C.wf (maxSumFanin C.gates)
    (fun _ _ h => sum_length_le_maxSumFanin C.gates h) C.gates.length (le_refl _)
  have hspecw := compileUPTPrefix_spec C.gates C.wf w hfan C.gates.length (le_refl _)
  set res := compileUPTPrefix C.gates C.gates.length
  have hout_lt : res.2.getD C.out 0 < res.1.length := hspec0.2.2.2.1 C.out C.out_lt
  have hst := ncFieldFuel_stable (S := F) id (fun _ => 0) res.1 [] hspec0.2.2.1
    (res.2.getD C.out 0) (res.2.getD C.out 0 + 1) (res.1.length + 1) hout_lt (by omega) (by omega)
  simp only [List.append_nil] at hst
  refine ⟨?_, ?_, ?_⟩
  · change ncFieldEvalPolyFuel res.1 (res.2.getD C.out 0 + 1) (res.2.getD C.out 0) =
      uptEvalFuel C.gates (C.out + 1) C.out
    rw [hst.1]
    exact hspec0.2.2.2.2.1 C.out C.out_lt
  · change ncFieldDepthFuel res.1 (res.2.getD C.out 0 + 1) (res.2.getD C.out 0) ≤
      2 * uptDepthFuel C.gates (C.out + 1) C.out
    rw [hst.2.2]
    exact hspec0.2.2.2.2.2 C.out C.out_lt
  · exact hspecw.2.1

/-- Combining `Theorem 1.4` depth reduction with `uptToNCFieldCircuit` compiles any `UPT`
circuit of degree `d` and preimage-width `w` into an `O(d * w^4)`-size, `O(log d)`-depth
`NCFieldCircuit` computing a shuffling `Δ_σ(C.evalPoly)`. -/
theorem theorem14_to_ncFieldCircuit {F : Type*} [CommSemiring F] {n : Nat}
    (C : UPTCircuit F n) (T : ParseShape) (w : Nat)
    (hUPT : IsUPT C T w) (hout : ∃ pt, ValidPT C C.out pt) :
    ∃ (σ : Equiv.Perm (Fin T.leafCount)) (C_fc : NCFieldCircuit F n),
      C_fc.evalPoly = shufflePoly σ C.evalPoly ∧
      C_fc.depth ≤ 2 * (5 * Nat.log 2 T.leafCount + 1) ∧
      C_fc.size ≤ 5 * T.leafCount * w ^ 3 * (2 * w + 1) := by
  rcases theorem14_upt_depth_reduction C T w hUPT hout with
    ⟨σ, C', S', typeOf', _, _, hev, _, hd, _, hsz, hfan⟩
  refine ⟨σ, uptToNCFieldCircuit C', ?_, ?_, ?_⟩
  · have hs := uptToNCFieldCircuit_spec C' w hfan
    rw [hs.1, hev]
  · have hs := uptToNCFieldCircuit_spec C' w hfan
    exact le_trans hs.2.1 (Nat.mul_le_mul_left 2 hd)
  · have hs := uptToNCFieldCircuit_spec C' w hfan
    exact le_trans hs.2.2 (Nat.mul_le_mul_right (2 * w + 1) hsz)

/-! ## Section 2: Formula Unfolding and `NCABP` Compilation (`Corollary 3.7`) -/

private def sumTermsToNCFormula {F : Type*} [Zero F] {n : Nat} :
    List (F × NCFormula F n) → NCFormula F n
  | [] => .const 0
  | [(c, φ)] => .mul (.const c) φ
  | (c, φ) :: r :: rest => .add (.mul (.const c) φ) (sumTermsToNCFormula (r :: rest))

private theorem sumTermsToNCFormula_eval {F : Type*} [Semiring F] {n : Nat} :
    ∀ ts : List (F × NCFormula F n),
      (sumTermsToNCFormula ts).eval = (ts.map fun (c, φ) => c • φ.eval).sum
  | [] => by simp [sumTermsToNCFormula, NCFormula.eval, ncConst, ncMonomial]
  | [(c, φ)] => by
      simp [sumTermsToNCFormula, NCFormula.eval, ncConst_mul_eq_smul_semiring]
  | (c, φ) :: r :: rest => by
      have ih := sumTermsToNCFormula_eval (r :: rest)
      simp only [sumTermsToNCFormula, NCFormula.eval, List.map_cons, List.sum_cons]
      rw [ncConst_mul_eq_smul_semiring, ih]
      simp only [List.map_cons, List.sum_cons]

private theorem sumTermsToNCFormula_size_aux {F : Type*} [Zero F] {n : Nat} {M : Nat} :
    ∀ ts : List (F × NCFormula F n), ts ≠ [] → (∀ p ∈ ts, p.2.size ≤ M) →
      (sumTermsToNCFormula ts).size ≤ ts.length * (M + 3)
  | [], hne, _ => absurd rfl hne
  | [(c, φ)], _, hsz => by
      have hphi : φ.size ≤ M := hsz (c, φ) List.mem_cons_self
      simp [sumTermsToNCFormula, NCFormula.size]; omega
  | (c, φ) :: r :: rest, _, hsz => by
      have hc := hsz (c, φ) List.mem_cons_self
      have ih := sumTermsToNCFormula_size_aux (r :: rest) (by simp)
        (fun p hp => hsz p (List.mem_cons_of_mem _ hp))
      simp only [sumTermsToNCFormula, NCFormula.size, List.length_cons] at ih ⊢
      nlinarith

private theorem sumTermsToNCFormula_size {F : Type*} [Zero F] {n : Nat} {w M : Nat}
    (hM : 1 ≤ M) (ts : List (F × NCFormula F n)) (hw : ts.length ≤ w)
    (hsz : ∀ p ∈ ts, p.2.size ≤ M) :
    (sumTermsToNCFormula ts).size ≤ (4 * w + 3) * M := by
  cases ts with
  | nil => simp [sumTermsToNCFormula, NCFormula.size]; nlinarith
  | cons a rest =>
      have h1 := sumTermsToNCFormula_size_aux (a :: rest) (by simp) hsz
      have h2 : M + 3 ≤ 4 * M := by omega
      have h3 : (a :: rest).length * (M + 3) ≤ w * (4 * M) :=
        Nat.mul_le_mul hw h2
      have h4 : w * (4 * M) ≤ (4 * w + 3) * M := by nlinarith
      exact le_trans h1 (le_trans h3 h4)

private def uptToNCFormulaFuel {F : Type*} [Zero F] {n : Nat}
    (gates : List (UPTGate F n)) : Nat → Nat → NCFormula F n
  | 0, _ => .const 0
  | fuel + 1, i =>
      match gates[i]? with
      | some (.var v) => .var v
      | some (.sum terms) =>
          sumTermsToNCFormula (terms.map fun (c, ch) => (c, uptToNCFormulaFuel gates fuel ch))
      | some (.mul l r) =>
          .mul (uptToNCFormulaFuel gates fuel l) (uptToNCFormulaFuel gates fuel r)
      | none => .const 0

/-- Unfold a `UPTCircuit F n` into a binary non-commutative formula `NCFormula F n`. -/
def uptToNCFormula {F : Type*} [Zero F] {n : Nat} (C : UPTCircuit F n) : NCFormula F n :=
  uptToNCFormulaFuel C.gates (C.out + 1) C.out

private theorem uptToNCFormulaFuel_spec {F : Type*} [Semiring F] {n : Nat}
    (gates : List (UPTGate F n))
    (hwf : ∀ {i : Nat} {g : UPTGate F n}, gates[i]? = some g → g.ValidBelow i)
    (w : Nat) (hfan : ∀ (i : Nat) (terms : List (F × Nat)),
      gates[i]? = some (UPTGate.sum terms) → terms.length ≤ w) :
    ∀ fuel i, i < gates.length → i < fuel →
      (uptToNCFormulaFuel gates fuel i).eval = uptEvalFuel gates fuel i ∧
      (uptToNCFormulaFuel gates fuel i).size ≤ (4 * w + 3) ^ (uptDepthFuel gates fuel i) := by
  intro fuel
  induction fuel with
  | zero => intro i _ hf; omega
  | succ f ih =>
      intro i hi hf
      simp only [uptToNCFormulaFuel, uptEvalFuel, uptDepthFuel]
      cases hgi : gates[i]? with
      | none => exact absurd hgi (by simp [hi])
      | some gate =>
          have hg_wf := hwf hgi
          cases gate with
          | var v => simp [NCFormula.eval, NCFormula.size]
          | mul l r =>
              rcases hg_wf with ⟨hl, hr⟩
              have ihl := ih l (by omega) (by omega)
              have ihr := ih r (by omega) (by omega)
              simp only [NCFormula.eval, NCFormula.size]
              refine ⟨by rw [ihl.1, ihr.1], ?_⟩
              set d := max (uptDepthFuel gates f l) (uptDepthFuel gates f r)
              have hpow_l : (4 * w + 3) ^ uptDepthFuel gates f l ≤ (4 * w + 3) ^ d :=
                Nat.pow_le_pow_right (by omega) (le_max_left _ _)
              have hpow_r : (4 * w + 3) ^ uptDepthFuel gates f r ≤ (4 * w + 3) ^ d :=
                Nat.pow_le_pow_right (by omega) (le_max_right _ _)
              have hpos : 1 ≤ (4 * w + 3) ^ d := Nat.one_le_pow d (4 * w + 3) (by omega)
              have hsum : (uptToNCFormulaFuel gates f l).size +
                  (uptToNCFormulaFuel gates f r).size + 1 ≤ 3 * (4 * w + 3) ^ d := by
                have := ihl.2; have := ihr.2; omega
              have h3 : 3 * (4 * w + 3) ^ d ≤ (4 * w + 3) ^ (d + 1) := by
                rw [Nat.pow_succ']; exact Nat.mul_le_mul_right _ (by omega)
              exact le_trans hsum h3
          | sum terms =>
              dsimp only
              refine ⟨?_, ?_⟩
              · rw [sumTermsToNCFormula_eval, List.map_map]
                congr 1; refine List.map_congr_left fun t ht => ?_
                have hlt := hg_wf t ht
                dsimp only [Function.comp_def]
                rw [(ih t.2 (by omega) (by omega)).1]
              · set d := (terms.map fun (_, ch) => uptDepthFuel gates f ch).foldr max 0
                have hpos : 1 ≤ (4 * w + 3) ^ d := Nat.one_le_pow d (4 * w + 3) (by omega)
                have hsz : ∀ p ∈ terms.map (fun (c, ch) => (c, uptToNCFormulaFuel gates f ch)),
                    p.2.size ≤ (4 * w + 3) ^ d := by
                  intro p hp
                  simp only [List.mem_map] at hp
                  rcases hp with ⟨⟨c, ch⟩, hm, rfl⟩
                  have hlt := hg_wf (c, ch) hm
                  have hih := (ih ch (by omega) (by omega)).2
                  have hle_d : uptDepthFuel gates f ch ≤ d := by
                    dsimp [d]
                    clear ih hpos hih hlt hgi
                    induction terms with
                    | nil => simp at hm
                    | cons a as ihas =>
                        simp only [List.mem_cons] at hm
                        simp only [List.map_cons, List.foldr_cons]
                        rcases hm with rfl | hm'
                        · exact le_max_left _ _
                        · exact le_trans (ihas (fun t ht => hg_wf t (List.mem_cons_of_mem _ ht)) hm')
                            (le_max_right _ _)
                  exact le_trans hih (Nat.pow_le_pow_right (by omega) hle_d)
                have hlen : (terms.map fun (c, ch) => (c, uptToNCFormulaFuel gates f ch)).length ≤ w := by
                  simpa using hfan i terms hgi
                have hbound := sumTermsToNCFormula_size hpos _ hlen hsz
                rw [Nat.pow_succ']
                exact hbound

/-- Formula unfolding of a bounded-depth `UPTCircuit` preserves `evalPoly` and bounds formula
size by `(4 * w + 3) ^ D`. -/
theorem corollary37_depth_upt_to_ncformula {F : Type*} [Semiring F] {n : Nat}
    (C : UPTCircuit F n) (w D : Nat)
    (hfan : ∀ (i : Nat) (terms : List (F × Nat)),
      C.gates[i]? = some (UPTGate.sum terms) → terms.length ≤ w)
    (hdep : uptDepth C ≤ D) :
    (uptToNCFormula C).eval = C.evalPoly ∧
    (uptToNCFormula C).size ≤ (4 * w + 3) ^ D := by
  have hs := uptToNCFormulaFuel_spec C.gates C.wf w hfan (C.out + 1) C.out C.out_lt (Nat.lt_succ_self _)
  refine ⟨hs.1, le_trans hs.2 (Nat.pow_le_pow_right (by omega) hdep)⟩

/-- Compilation of any bounded-depth canonical `UPT` circuit to a layered `NCABP F n d` via
`Nisan91NonCommABPCore.ncFormula_to_ncABP_of_isHomog`. -/
theorem corollary37_depth_upt_to_ncabp {F : Type*} [CommSemiring F] {n : Nat}
    (C : UPTCircuit F n) (T : ParseShape) (typeOf : Nat → TreePos) (w_pt w D : Nat)
    (hT : TypedUPT C T typeOf w_pt)
    (hfan : ∀ (i : Nat) (terms : List (F × Nat)),
      C.gates[i]? = some (UPTGate.sum terms) → terms.length ≤ w)
    (hdep : uptDepth C ≤ D) :
    ∃ B : NCABP F n T.leafCount,
      B.evalPoly = C.evalPoly ∧
      B.totalSize ≤ (T.leafCount + 1) * (4 * w + 3) ^ D := by
  have hfm := corollary37_depth_upt_to_ncformula C w D hfan hdep
  have hhom : IsHomogNCPoly T.leafCount C.evalPoly := by
    have h := hT.evalGate_isHomog C.out C.out_lt
    change IsHomogNCPoly T.leafCount (C.evalGate C.out)
    simpa [hT.out_pos, ParseShape.degAt, ParseShape.subtree?] using h
  rcases ncFormula_to_ncABP_of_isHomog (uptToNCFormula C) hfm.1 hhom with ⟨B, hev, hsz⟩
  exact ⟨B, hev, le_trans hsz (Nat.mul_le_mul_left (T.leafCount + 1) hfm.2)⟩

private def castDegNCABP {F : Type*} {n d₁ d₂ : Nat} (h : d₁ = d₂) (B : NCABP F n d₁) :
    NCABP F n d₂ :=
  h ▸ B

private theorem castDegNCABP_spec {F : Type*} [Semiring F] {n d₁ d₂ : Nat} (h : d₁ = d₂)
    (B : NCABP F n d₁) :
    (castDegNCABP h B).evalPoly = B.evalPoly ∧ (castDegNCABP h B).totalSize = B.totalSize := by
  subst h; exact ⟨rfl, rfl⟩

/-- **`Corollary 3.7` (`cor:depth-reduction-uc-shuffing`, `[Nisan91]`):**
Every `UPT` circuit `C` of shape `T` (`d = T.leafCount`) and preimage-width `w` (with at least
one valid parse tree) admits a permutation `σ : Equiv.Perm (Fin d)` and a layered `NCABP F n d`
computing `Δ_σ(C.evalPoly)` of total size `≤ (d + 1) * (4 * w + 3) ^ (5 * Nat.log 2 d + 1)`. -/
theorem corollary37_upt_to_ncabp {F : Type*} [CommSemiring F] {n : Nat}
    (C : UPTCircuit F n) (T : ParseShape) (w : Nat)
    (hUPT : IsUPT C T w) (hout : ∃ pt, ValidPT C C.out pt) :
    ∃ (σ : Equiv.Perm (Fin T.leafCount)) (B : NCABP F n T.leafCount),
      B.evalPoly = shufflePoly σ C.evalPoly ∧
      B.totalSize ≤ (T.leafCount + 1) * (4 * w + 3) ^ (5 * Nat.log 2 T.leafCount + 1) := by
  rcases theorem14_upt_depth_reduction C T w hUPT hout with
    ⟨σ, C', S', typeOf', hSlc, hT', hev, _, hd, _, _, hfan⟩
  rcases corollary37_depth_upt_to_ncabp C' S' typeOf' (w ^ 3) w (5 * Nat.log 2 T.leafCount + 1)
    hT' hfan hd with ⟨B, hBev, hBsz⟩
  have hcast := castDegNCABP_spec hSlc B
  exact ⟨σ, castDegNCABP hSlc B, hcast.1.trans (hBev.trans hev),
    hcast.2.symm ▸ le_trans hBsz (by rw [hSlc])⟩

/-- Any `UPT` circuit of shape `T` has preimage-width bounded by `C.size`, yielding the
circuit-size form of `Corollary 3.7`: `B.totalSize ≤ (d + 1) * (4 * C.size + 3) ^ (5 * log2 d + 1)`. -/
theorem corollary37_upt_to_ncabp_of_size {F : Type*} [CommSemiring F] {n : Nat}
    (C : UPTCircuit F n) (T : ParseShape)
    (hshape : ∀ pt, ValidPT C C.out pt → pt.shape = T)
    (hout : ∃ pt, ValidPT C C.out pt) :
    ∃ (σ : Equiv.Perm (Fin T.leafCount)) (B : NCABP F n T.leafCount),
      B.evalPoly = shufflePoly σ C.evalPoly ∧
      B.totalSize ≤ (T.leafCount + 1) * (4 * C.size + 3) ^ (5 * Nat.log 2 T.leafCount + 1) := by
  have hUPT : IsUPT C T C.size := by
    refine ⟨hshape, fun pos => ?_⟩
    classical
    exact le_trans (Finset.card_filter_le _ _) (by simp [UPTCircuit.size])
  exact corollary37_upt_to_ncabp C T C.size hUPT hout

/-! ## Section 3: Forbes–Shpilka `Φ`/`Ψ` Reduction (`Lemma C.1`, `Obs C.2`) and `UPT-SML` (`Obs C.3`) -/

/-- Shifted Forbes–Shpilka non-commutative-to-commutative map `Ψ_a` on degree-`d` words inside
`Fin D × Fin n` (`a + d ≤ D`). -/
noncomputable def fsPsiShift (F : Type*) [CommSemiring F] (D a d : Nat) (had : a + d ≤ D)
    {n : Nat} (f : NCPoly F n) : MvPolynomial (Fin D × Fin n) F :=
  f.coeff.sum fun u c =>
    let w := FreeMonoid.toList u
    if hw : w.length = d then
      MvPolynomial.C c *
        ∏ k : Fin d, MvPolynomial.X (⟨a + k.val, by omega⟩, w[k.val]'(by omega))
    else 0

/-- Forbes–Shpilka non-commutative-to-commutative map `Ψ : F⟨x₀, …, x_{n-1}⟩ → F[y_{i, j}]`. -/
noncomputable def fsPsi (F : Type*) [CommSemiring F] (d n : Nat)
    (f : NCPoly F n) : MvPolynomial (Fin d × Fin n) F :=
  fsPsiShift F d 0 d (Nat.zero_add d).le f

/-- `fsPsiShift` sends `0` to `0`. -/
@[simp]
theorem fsPsiShift_zero (F : Type*) [CommSemiring F] (D a d : Nat) (had : a + d ≤ D)
    (n : Nat) : fsPsiShift F D a d had (0 : NCPoly F n) = 0 := by
  simp [fsPsiShift]

/-- `fsPsiShift` preserves addition. -/
@[simp]
theorem fsPsiShift_add (F : Type*) [CommSemiring F] (D a d : Nat) (had : a + d ≤ D)
    {n : Nat} (f g : NCPoly F n) :
    fsPsiShift F D a d had (f + g) = fsPsiShift F D a d had f + fsPsiShift F D a d had g := by
  classical
  unfold fsPsiShift
  rw [MonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ x y => by
    dsimp only; split_ifs <;> simp [map_add, add_mul])

/-- `fsPsiShift` preserves finite sums. -/
theorem fsPsiShift_sum (F : Type*) [CommSemiring F] (D a d : Nat) (had : a + d ≤ D)
    {n : Nat} {ι : Type*} (s : Finset ι) (g : ι → NCPoly F n) :
    fsPsiShift F D a d had (∑ i ∈ s, g i) = ∑ i ∈ s, fsPsiShift F D a d had (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, fsPsiShift_add, ih]

/-- `fsPsiShift` evaluates on a single monomial `ncMonomial w c`. -/
theorem fsPsiShift_ncMonomial (F : Type*) [CommSemiring F] (D a d : Nat) (had : a + d ≤ D)
    {n : Nat} (w : List (Fin n)) (c : F) :
    fsPsiShift F D a d had (ncMonomial w c) =
      if hw : w.length = d then
        MvPolynomial.C c *
          ∏ k : Fin d, MvPolynomial.X (⟨a + k.val, by omega⟩, w[k.val]'(by omega))
      else 0 := by
  classical
  unfold fsPsiShift ncMonomial
  rw [MonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
  rfl

/-- `fsPsiShift` preserves scalar multiplication. -/
@[simp]
theorem fsPsiShift_smul (F : Type*) [CommSemiring F] (D a d : Nat) (had : a + d ≤ D)
    {n : Nat} (c : F) (f : NCPoly F n) :
    fsPsiShift F D a d had (c • f) = c • fsPsiShift F D a d had f := by
  classical
  induction f using MonoidAlgebra.induction_linear with
  | zero => simp
  | add f₁ f₂ ih₁ ih₂ => rw [smul_add, fsPsiShift_add, ih₁, ih₂, fsPsiShift_add, smul_add]
  | single u x =>
      change fsPsiShift F D a d had (c • ncMonomial (FreeMonoid.toList u) x) =
        c • fsPsiShift F D a d had (ncMonomial (FreeMonoid.toList u) x)
      have hsm : c • ncMonomial (FreeMonoid.toList u) x =
          ncMonomial (FreeMonoid.toList u) (c * x) := by
        simp [ncMonomial, MonoidAlgebra.smul_single]
      rw [hsm, fsPsiShift_ncMonomial, fsPsiShift_ncMonomial]
      split_ifs with hlen
      · simp [Algebra.smul_def, MvPolynomial.algebraMap_eq, mul_assoc]
      · simp

private theorem fsPsiShift_congr {F : Type*} [CommSemiring F] (D : Nat) {n : Nat}
    {a₁ a₂ d₁ d₂ : Nat} (ha : a₁ = a₂) (hd : d₁ = d₂)
    (h₁ : a₁ + d₁ ≤ D) (h₂ : a₂ + d₂ ≤ D) (f : NCPoly F n) :
    fsPsiShift F D a₁ d₁ h₁ f = fsPsiShift F D a₂ d₂ h₂ f := by
  subst ha; subst hd; rfl

private theorem ncPoly_eq_sum_support' {F : Type*} [Semiring F] {n : Nat} (f : NCPoly F n) :
    f = ∑ u ∈ f.coeff.support, ncMonomial (FreeMonoid.toList u) (f.coeff u) := by
  classical
  apply ncCoeff_ext; intro w
  rw [ncCoeff_sum]
  simp_rw [ncCoeff_ncMonomial]
  have hcongr :
      (∑ u ∈ f.coeff.support, if FreeMonoid.toList u = w then f.coeff u else 0) =
      ∑ u ∈ f.coeff.support, if FreeMonoid.ofList w = u then f.coeff u else 0 := by
    refine Finset.sum_congr rfl fun u _ => ?_
    have hu : FreeMonoid.toList u = w ↔ FreeMonoid.ofList w = u := by
      constructor
      · intro h; rw [← h, FreeMonoid.ofList_toList]
      · intro h; rw [← h, FreeMonoid.toList_ofList]
    simp only [hu]
  rw [hcongr]
  change f.coeff (FreeMonoid.ofList w) = _
  by_cases h : FreeMonoid.ofList w ∈ f.coeff.support
  · rw [Finset.sum_eq_single (FreeMonoid.ofList w)]
    · simp
    · intro b _ hb; simp [hb.symm]
    · intro hmem; exact absurd h hmem
  · have h0 : f.coeff (FreeMonoid.ofList w) = 0 := Finsupp.notMem_support_iff.mp h
    rw [h0]
    symm
    refine Finset.sum_eq_zero fun b hb => ?_
    have hne : FreeMonoid.ofList w ≠ b := fun heq => h (heq.symm ▸ hb)
    simp [hne]

/-- **`Observation C.2` (`obsC2_psi_mul`):**
For homogeneous polynomials `f` of degree `d₁` and `g` of degree `d₂`,
`Ψ_a(f * g) = Ψ_a(f) * Ψ_{a + d₁}(g)`. -/
theorem obsC2_psi_mul {F : Type*} [CommSemiring F] {D a d₁ d₂ n : Nat}
    (had : a + (d₁ + d₂) ≤ D) {f g : NCPoly F n}
    (hf : IsHomogNCPoly d₁ f) (hg : IsHomogNCPoly d₂ g) :
    fsPsiShift F D a (d₁ + d₂) had (f * g) =
      fsPsiShift F D a d₁ (by omega) f * fsPsiShift F D (a + d₁) d₂ (by omega) g := by
  classical
  conv_lhs => rw [ncPoly_eq_sum_support' f, ncPoly_eq_sum_support' g, Finset.sum_mul, fsPsiShift_sum]
  conv_rhs => rw [ncPoly_eq_sum_support' f, ncPoly_eq_sum_support' g, fsPsiShift_sum,
    fsPsiShift_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [Finset.mul_sum, fsPsiShift_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v hv => ?_
  have hlu : (FreeMonoid.toList u).length = d₁ :=
    hf _ (by simpa [ncCoeff, Finsupp.mem_support_iff] using hu)
  have hlv : (FreeMonoid.toList v).length = d₂ :=
    hg _ (by simpa [ncCoeff, Finsupp.mem_support_iff] using hv)
  rw [ncMonomial_mul_ncMonomial, fsPsiShift_ncMonomial, fsPsiShift_ncMonomial, fsPsiShift_ncMonomial]
  have hluv : (FreeMonoid.toList u ++ FreeMonoid.toList v).length = d₁ + d₂ := by
    simp [hlu, hlv]
  simp only [hluv, hlu, hlv, ↓reduceDIte]
  rw [Fin.prod_univ_add]
  have hL :
      (∏ k : Fin d₁, (MvPolynomial.X ((⟨a + (Fin.castAdd d₂ k).val, by omega⟩ : Fin D),
        (FreeMonoid.toList u ++ FreeMonoid.toList v)[(Fin.castAdd d₂ k).val]'(by omega)) :
          MvPolynomial (Fin D × Fin n) F)) =
      ∏ k : Fin d₁, (MvPolynomial.X ((⟨a + k.val, by omega⟩ : Fin D),
        (FreeMonoid.toList u)[k.val]'(by omega)) : MvPolynomial (Fin D × Fin n) F) := by
    refine Finset.prod_congr rfl fun k _ => ?_
    simp only [Fin.val_castAdd]
    rw [List.getElem_append_left (by rw [hlu]; exact k.isLt)]
  have hR :
      (∏ k : Fin d₂, (MvPolynomial.X ((⟨a + (Fin.natAdd d₁ k).val, by omega⟩ : Fin D),
        (FreeMonoid.toList u ++ FreeMonoid.toList v)[(Fin.natAdd d₁ k).val]'(by omega)) :
          MvPolynomial (Fin D × Fin n) F)) =
      ∏ k : Fin d₂, (MvPolynomial.X ((⟨(a + d₁) + k.val, by omega⟩ : Fin D),
        (FreeMonoid.toList v)[k.val]'(by omega)) : MvPolynomial (Fin D × Fin n) F) := by
    refine Finset.prod_congr rfl fun k _ => ?_
    simp only [Fin.val_natAdd]
    have hidx : (⟨a + (d₁ + k.val), by omega⟩ : Fin D) = ⟨(a + d₁) + k.val, by omega⟩ :=
      Fin.ext (by simp [Nat.add_assoc])
    have hel :
        (FreeMonoid.toList u ++ FreeMonoid.toList v)[d₁ + k.val]'(by
            rw [List.length_append, hlu, hlv]; omega) =
        (FreeMonoid.toList v)[k.val]'(by rw [hlv]; exact k.isLt) := by
      rw [List.getElem_append_right (by rw [hlu]; omega)]
      congr 1; omega
    rw [hidx, hel]
  rw [hL, hR, map_mul]
  ring

/-- Canonical commutative monomial encoding a length-`d` word `w : Fin d → Fin n`. -/
noncomputable def smlWordMonomial {d n : Nat} (w : Fin d → Fin n) : Fin d × Fin n →₀ Nat :=
  ∑ k : Fin d, Finsupp.single (k, w k) 1

private theorem smlWordMonomial_apply {d n : Nat} (w : Fin d → Fin n) (i : Fin d) (j : Fin n) :
    smlWordMonomial w (i, j) = if j = w i then 1 else 0 := by
  classical
  unfold smlWordMonomial
  rw [Finsupp.coe_finsetSum, Finset.sum_apply]
  rw [Finset.sum_eq_single i]
  · simp only [Finsupp.single_apply, Prod.mk.injEq, true_and, eq_comm]
  · intro k _ hk
    simp [hk]
  · intro h; exact absurd (Finset.mem_univ i) h

private theorem smlWordMonomial_inj {d n : Nat} {w₁ w₂ : Fin d → Fin n}
    (h : smlWordMonomial w₁ = smlWordMonomial w₂) : w₁ = w₂ := by
  funext i
  have h1 := congrFun (congrArg DFunLike.coe h) (i, w₁ i)
  rw [smlWordMonomial_apply, smlWordMonomial_apply] at h1
  simp only [↓reduceIte] at h1
  split_ifs at h1 with h2
  exact h2

private theorem prod_X_eq_smlWordMonomial {F : Type*} [CommSemiring F] {d n : Nat}
    (w : Fin d → Fin n) :
    (∏ k : Fin d, (MvPolynomial.X (k, w k) : MvPolynomial (Fin d × Fin n) F)) =
      MvPolynomial.monomial (smlWordMonomial w) 1 := by
  classical
  unfold smlWordMonomial
  have h : ∀ s : Finset (Fin d),
      (∏ k ∈ s, (MvPolynomial.X (k, w k) : MvPolynomial (Fin d × Fin n) F)) =
        MvPolynomial.monomial (∑ k ∈ s, Finsupp.single (k, w k) 1) 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        simp only [Finset.prod_empty, Finset.sum_empty, MvPolynomial.monomial_zero', map_one]
    | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X,
          MvPolynomial.monomial_mul_monomial, mul_one]
  exact h Finset.univ

/-- Coefficient of `smlWordMonomial w` in `fsPsi F d n f` equals `ncCoeff (List.ofFn w) f`
for any homogeneous degree-`d` polynomial `f`. -/
theorem coeff_fsPsi_smlWordMonomial {F : Type*} [CommSemiring F] {d n : Nat}
    {f : NCPoly F n} (hf : IsHomogNCPoly d f) (w : Fin d → Fin n) :
    (fsPsi F d n f).coeff (smlWordMonomial w) = ncCoeff (List.ofFn w) f := by
  classical
  have hsum : fsPsi F d n f =
      ∑ u ∈ f.coeff.support, fsPsi F d n (ncMonomial (FreeMonoid.toList u) (f.coeff u)) := by
    conv_lhs => rw [ncPoly_eq_sum_support' f]
    exact fsPsiShift_sum F d 0 d (Nat.zero_add d).le f.coeff.support _
  rw [hsum, MvPolynomial.coeff_sum]
  have hterm : ∀ u ∈ f.coeff.support,
      (fsPsi F d n (ncMonomial (FreeMonoid.toList u) (f.coeff u))).coeff (smlWordMonomial w) =
      ncCoeff (List.ofFn w) (ncMonomial (FreeMonoid.toList u) (f.coeff u)) := by
    intro u hu
    have hlu : (FreeMonoid.toList u).length = d :=
      hf _ (by simpa [ncCoeff, Finsupp.mem_support_iff] using hu)
    let w' : Fin d → Fin n := fun k => (FreeMonoid.toList u)[k.val]'(by omega)
    have hu_eq : FreeMonoid.toList u = List.ofFn w' := by
      apply List.ext_getElem (by simp [hlu])
      intro i hi1 _; simp [w']
    rw [fsPsi, fsPsiShift_ncMonomial]
    simp only [hlu, ↓reduceDIte]
    have hprod :
        (∏ k : Fin d, (MvPolynomial.X (⟨0 + k.val, by omega⟩,
          (FreeMonoid.toList u)[k.val]'(by omega)) : MvPolynomial (Fin d × Fin n) F)) =
        MvPolynomial.monomial (smlWordMonomial w') 1 := by
      have hx : ∀ k : Fin d,
          (⟨0 + k.val, by omega⟩ : Fin d) = k := fun k => Fin.ext (by simp)
      simp_rw [hx]
      exact prod_X_eq_smlWordMonomial w'
    rw [hprod, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial,
      ncCoeff_ncMonomial, hu_eq]
    have hiff : smlWordMonomial w' = smlWordMonomial w ↔ List.ofFn w' = List.ofFn w :=
      ⟨fun h => congrArg List.ofFn (smlWordMonomial_inj h),
       fun h => congrArg smlWordMonomial (List.ofFn_injective h)⟩
    simp only [hiff]
  rw [Finset.sum_congr rfl hterm]
  conv_rhs => rw [ncPoly_eq_sum_support' f, ncCoeff_sum]

/-- `fsPsi` is injective on homogeneous degree-`d` non-commutative polynomials. -/
theorem fsPsi_injective_of_isHomog {F : Type*} [CommSemiring F] {d n : Nat}
    {f : NCPoly F n} (hf : IsHomogNCPoly d f) (hz : fsPsi F d n f = 0) : f = 0 := by
  apply eq_of_isHomog_of_ncCoeff_ofFn hf (isHomogNCPoly_zero d)
  intro w
  have h0 := coeff_fsPsi_smlWordMonomial hf w
  rw [hz, show (0 : MvPolynomial (Fin d × Fin n) F).coeff (smlWordMonomial w) = 0 from rfl] at h0
  exact h0.symm

/-- `fsPsi` commutes with permutation shuffling via `MvPolynomial.rename (Prod.map σ id)`. -/
theorem fsPsi_shufflePoly {F : Type*} [CommSemiring F] {d n : Nat}
    (σ : Equiv.Perm (Fin d)) {f : NCPoly F n} (hf : IsHomogNCPoly d f) :
    MvPolynomial.rename (Prod.map σ id) (fsPsi F d n (shufflePoly σ f)) = fsPsi F d n f := by
  classical
  conv_lhs => rw [ncPoly_eq_sum_support' f, shufflePoly_sum, fsPsi, fsPsiShift_sum, map_sum]
  conv_rhs => rw [ncPoly_eq_sum_support' f, fsPsi, fsPsiShift_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hlu : (FreeMonoid.toList u).length = d :=
    hf _ (by simpa [ncCoeff, Finsupp.mem_support_iff] using hu)
  rw [shufflePoly_ncMonomial, fsPsiShift_ncMonomial, fsPsiShift_ncMonomial]
  have hshl : (shuffleWord σ (FreeMonoid.toList u)).length = d := by simp [shuffleWord_length, hlu]
  simp only [hshl, hlu, ↓reduceDIte, map_mul, MvPolynomial.rename_C, map_prod, MvPolynomial.rename_X]
  congr 1
  refine Fintype.prod_equiv σ _ _ fun k => ?_
  simp only [Prod.map_apply, id_eq]
  have heq_w :
      (shuffleWord σ (FreeMonoid.toList u))[k.val]'(by rw [hshl]; exact k.isLt) =
      (FreeMonoid.toList u)[(σ k).val]'(by rw [hlu]; exact (σ k).isLt) := by
    unfold shuffleWord; simp [hlu]
  have hk0 : (⟨0 + k.val, by omega⟩ : Fin d) = k := Fin.ext (by simp)
  have hs0 : (⟨0 + (σ k).val, by omega⟩ : Fin d) = σ k := Fin.ext (by simp)
  rw [hk0, hs0, heq_w]

/-- Forbes–Shpilka nilpotent `(d + 1) × (d + 1)` matrix substitution `Φ(x_j)`. -/
noncomputable def fsPhi (F : Type*) [CommSemiring F] (d n : Nat) (j : Fin n) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) (MvPolynomial (Fin d × Fin n) F) :=
  Matrix.of fun p q =>
    if h : q.val = p.val + 1 then MvPolynomial.X (⟨p.val, by omega⟩, j) else 0

/-- Evaluate a non-commutative polynomial over any `n`-tuple of square matrices. -/
noncomputable def evalNCMat {F : Type*} [CommSemiring F] {n m : Nat}
    (M : Fin n → Matrix (Fin m) (Fin m) F) :
    NCPoly F n →ₐ[F] Matrix (Fin m) (Fin m) F :=
  MonoidAlgebra.lift F (Matrix (Fin m) (Fin m) F) (FreeMonoid (Fin n)) (FreeMonoid.lift M)

/-- Evaluate a non-commutative polynomial over `F` using Forbes–Shpilka matrices `Φ`. -/
noncomputable def evalFSPhi (F : Type*) [CommSemiring F] (d n : Nat) :
    NCPoly F n →ₐ[F] Matrix (Fin (d + 1)) (Fin (d + 1)) (MvPolynomial (Fin d × Fin n) F) :=
  MonoidAlgebra.lift F
    (Matrix (Fin (d + 1)) (Fin (d + 1)) (MvPolynomial (Fin d × Fin n) F))
    (FreeMonoid (Fin n))
    (FreeMonoid.lift (fsPhi F d n))

private theorem prod_fsPhi_apply {F : Type*} [CommSemiring F] (d n : Nat) :
    ∀ (w : List (Fin n)) (p q : Fin (d + 1)),
      ((w.map (fsPhi F d n)).prod) p q =
        if h : q.val = p.val + w.length then
          ∏ k : Fin w.length, MvPolynomial.X (⟨p.val + k.val, by omega⟩, w[k.val]'(by omega))
        else 0
  | [], p, q => by
      simp only [List.map_nil, List.prod_nil, List.length_nil, add_zero, Matrix.one_apply]
      by_cases h : p = q
      · subst h; simp
      · have hv : q.val ≠ p.val := fun heq => h (Fin.ext heq.symm)
        simp [h, hv]
  | a :: u, p, q => by
      rw [List.map_cons, List.prod_cons, Matrix.mul_apply]
      by_cases hp : p.val + 1 ≤ d
      · let r0 : Fin (d + 1) := ⟨p.val + 1, by omega⟩
        rw [Finset.sum_eq_single r0]
        · have hphi : fsPhi F d n a p r0 = MvPolynomial.X (⟨p.val, by omega⟩, a) := by
            simp [fsPhi, r0]
          rw [hphi, prod_fsPhi_apply d n u r0 q]
          by_cases hq : q.val = r0.val + u.length
          · have hq' : q.val = p.val + (a :: u).length := by
              simp only [List.length_cons, r0] at hq ⊢; omega
            conv_lhs => simp only [hq, ↓reduceDIte]
            conv_rhs => simp only [hq', ↓reduceDIte, List.length_cons]; rw [Fin.prod_univ_succ]
            congr 1
            refine Finset.prod_congr rfl fun k _ => ?_
            have h1 : (⟨r0.val + k.val, by omega⟩ : Fin d) =
                ⟨p.val + k.succ.val, by have := k.isLt; have := q.isLt; simp [r0] at hq; omega⟩ := by
              apply Fin.ext; simp [r0]; omega
            rw [h1]; rfl
          · have hq' : q.val ≠ p.val + (a :: u).length := by
              simp only [List.length_cons, r0] at hq ⊢; omega
            conv_lhs => simp only [hq, ↓reduceDIte]
            conv_rhs => simp only [hq', ↓reduceDIte]
            rw [mul_zero]
        · intro r _ hr
          have hne : r.val ≠ p.val + 1 := fun heq => hr (Fin.ext heq)
          simp [fsPhi, hne]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · have hzero : ∀ r : Fin (d + 1), fsPhi F d n a p r * ((u.map (fsPhi F d n)).prod) r q = 0 := by
          intro r
          have hne : r.val ≠ p.val + 1 := by omega
          simp [fsPhi, hne]
        have hq' : q.val ≠ p.val + (a :: u).length := by simp; omega
        rw [Finset.sum_eq_zero (fun r _ => hzero r)]
        conv_rhs => simp only [hq', ↓reduceDIte]

/-- **`Lemma C.1` (`lemmaC1_noncomm_to_comm`):**
For any homogeneous degree-`d` polynomial `f : NCPoly F n`, evaluating `f` at the Forbes–Shpilka
nilpotent matrices `fsPhi F d n` yields the `(d + 1) × (d + 1)` matrix with `fsPsi F d n f` at
entry `(0, d)` and `0` everywhere else. -/
theorem lemmaC1_noncomm_to_comm {F : Type*} [CommSemiring F] {d n : Nat}
    {f : NCPoly F n} (hf : IsHomogNCPoly d f) (p q : Fin (d + 1)) :
    evalFSPhi F d n f p q = if p.val = 0 ∧ q.val = d then fsPsi F d n f else 0 := by
  classical
  have hf_sum : f = ∑ u ∈ f.coeff.support, ncMonomial (FreeMonoid.toList u) (f.coeff u) :=
    ncPoly_eq_sum_support' f
  conv_lhs => rw [hf_sum, map_sum]
  rw [Matrix.sum_apply]
  have hterm : ∀ u ∈ f.coeff.support,
      evalFSPhi F d n (ncMonomial (FreeMonoid.toList u) (f.coeff u)) p q =
        if p.val = 0 ∧ q.val = d then
          fsPsi F d n (ncMonomial (FreeMonoid.toList u) (f.coeff u))
        else 0 := by
    intro u hu
    have hlu : (FreeMonoid.toList u).length = d :=
      hf _ (by simpa [ncCoeff, Finsupp.mem_support_iff] using hu)
    have hlift :
        evalFSPhi F d n (ncMonomial (FreeMonoid.toList u) (f.coeff u)) =
          (MvPolynomial.C (f.coeff u) : MvPolynomial (Fin d × Fin n) F) •
            ((FreeMonoid.toList u).map (fsPhi F d n)).prod := by
      unfold evalFSPhi ncMonomial
      rw [MonoidAlgebra.lift_single]
      have hfree :
          FreeMonoid.lift (fsPhi F d n) (FreeMonoid.ofList (FreeMonoid.toList u)) =
            ((FreeMonoid.toList u).map (fsPhi F d n)).prod := by
        induction FreeMonoid.toList u with
        | nil => rfl
        | cons x xs ih =>
            have : FreeMonoid.ofList (x :: xs) = FreeMonoid.of x * FreeMonoid.ofList xs := rfl
            rw [this, map_mul, FreeMonoid.lift_eval_of, List.map_cons, List.prod_cons, ih]
      rw [hfree]
      ext i j
      rw [Matrix.smul_apply, Matrix.smul_apply, Algebra.smul_def, MvPolynomial.algebraMap_eq,
        smul_eq_mul]
    rw [hlift, Matrix.smul_apply, prod_fsPhi_apply, fsPsi, fsPsiShift_ncMonomial]
    simp only [hlu, ↓reduceDIte]
    by_cases hpq : p.val = 0 ∧ q.val = d
    · simp only [hpq, zero_add, ↓reduceDIte, smul_eq_mul]
      congr 1
      refine Fintype.prod_equiv (finCongr hlu) _ _ fun k => ?_
      simp
    · have hq_d : q.val ≠ p.val + d := by omega
      simp only [hpq, hq_d, ↓reduceIte, ↓reduceDIte, smul_zero]
  rw [Finset.sum_congr rfl hterm]
  by_cases hpq : p.val = 0 ∧ q.val = d
  · rw [ite_eq_left hpq, fsPsi]
    conv_rhs => rw [hf_sum, fsPsiShift_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp [fsPsi, hpq]
  · simp only [ite_eq_right hpq, Finset.sum_const_zero]

/-- Scalar `(d + 1) × (d + 1)` matrix tuple obtained by evaluating `fsPhi` at a point
`pt : Fin d × Fin n → F`. -/
def fsScalarMat {F : Type*} [CommSemiring F] {d n : Nat}
    (pt : Fin d × Fin n → F) (j : Fin n) : Matrix (Fin (d + 1)) (Fin (d + 1)) F :=
  Matrix.of fun p q => if h : q.val = p.val + 1 then pt (⟨p.val, by omega⟩, j) else 0

/-- Evaluating a homogeneous degree-`d` non-commutative polynomial `f` on `fsScalarMat pt` yields
`MvPolynomial.eval pt (fsPsi F d n f)` in entry `(0, d)`. -/
theorem evalNCMat_fsScalarMat {F : Type*} [CommSemiring F] {d n : Nat}
    (pt : Fin d × Fin n → F) {f : NCPoly F n} (hf : IsHomogNCPoly d f) :
    evalNCMat (fsScalarMat pt) f ⟨0, Nat.zero_lt_succ d⟩ ⟨d, Nat.lt_succ_self d⟩ =
      MvPolynomial.eval pt (fsPsi F d n f) := by
  have hmap : ∀ g : NCPoly F n,
      evalNCMat (fsScalarMat pt) g = (evalFSPhi F d n g).map (MvPolynomial.eval pt) := by
    intro g
    induction g using MonoidAlgebra.induction_linear with
    | zero => simp
    | add g₁ g₂ ih₁ ih₂ =>
        rw [map_add, map_add, ih₁, ih₂]
        ext i j; simp
    | single u c =>
        unfold evalNCMat evalFSPhi
        rw [MonoidAlgebra.lift_single, MonoidAlgebra.lift_single]
        have hfr_list : ∀ l : List (Fin n),
            FreeMonoid.lift (fsScalarMat pt) (FreeMonoid.ofList l) =
              (FreeMonoid.lift (fsPhi F d n) (FreeMonoid.ofList l)).map (MvPolynomial.eval pt) := by
          intro l
          induction l with
          | nil => ext i j; simp [FreeMonoid.ofList_nil, Matrix.one_apply]
          | cons x xs ih =>
              change FreeMonoid.lift (fsScalarMat pt) (FreeMonoid.of x * FreeMonoid.ofList xs) =
                (FreeMonoid.lift (fsPhi F d n) (FreeMonoid.of x * FreeMonoid.ofList xs)).map
                  (MvPolynomial.eval pt)
              rw [map_mul, map_mul, FreeMonoid.lift_eval_of, FreeMonoid.lift_eval_of, ih]
              have hfx : fsScalarMat pt x = (fsPhi F d n x).map (MvPolynomial.eval pt) := by
                ext i j; simp [fsScalarMat, fsPhi]; split_ifs <;> simp
              rw [hfx]
              ext i j; simp [Matrix.mul_apply, map_sum, map_mul]
        have hfr := hfr_list (FreeMonoid.toList u)
        rw [FreeMonoid.ofList_toList] at hfr
        rw [hfr]
        ext i j
        simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
        rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul, MvPolynomial.eval_C]
  rw [hmap f, Matrix.map_apply, lemmaC1_noncomm_to_comm hf]
  simp

/-- Gates of a commutative set-multilinear `UPT` circuit (`UPTSMLCircuit`). -/
inductive UPTSMLGate (F : Type*) (d n : Nat) : Type _ where
  -- Variable leaf `y_{i, j}` in block `i : Fin d`, index `j : Fin n`.
  | var (i : Fin d) (j : Fin n)
  -- `F`-linear combination of earlier gates.
  | sum (terms : List (F × Nat))
  -- Binary commutative product of earlier gates.
  | mul (l r : Nat)
  deriving DecidableEq, Repr

/-- Topological acyclicity predicate for `UPTSMLGate` at index `k`. -/
def UPTSMLGate.ValidBelow {F : Type*} {d n : Nat} (k : Nat) : UPTSMLGate F d n → Prop
  | .var _ _ => True
  | .sum terms => ∀ t ∈ terms, t.2 < k
  | .mul l r => l < k ∧ r < k

/-- Commutative `UPT-SML` circuit over `F[y_{0,0}, …, y_{d-1, n-1}]`. -/
structure UPTSMLCircuit (F : Type*) (d n : Nat) : Type _ where
  -- Topologically sorted gate array.
  gates : List (UPTSMLGate F d n)
  -- Output gate index.
  out : Nat
  -- Output gate index is in bounds.
  out_lt : out < gates.length
  -- Every gate references strictly earlier gates.
  wf : ∀ {i : Nat} {g : UPTSMLGate F d n}, gates[i]? = some g → g.ValidBelow i

/-- Fuel-bounded polynomial evaluator for `UPTSMLGate` lists. -/
noncomputable def uptSmlEvalFuel {F : Type*} [CommSemiring F] {d n : Nat}
    (gates : List (UPTSMLGate F d n)) : Nat → Nat → MvPolynomial (Fin d × Fin n) F
  | 0, _ => 0
  | fuel + 1, i =>
      match gates[i]? with
      | some (.var p j) => MvPolynomial.X (p, j)
      | some (.sum terms) => (terms.map fun (c, ch) => c • uptSmlEvalFuel gates fuel ch).sum
      | some (.mul l r) => uptSmlEvalFuel gates fuel l * uptSmlEvalFuel gates fuel r
      | none => 0

/-- Fuel-bounded multiplicative depth evaluator for `UPTSMLGate` lists. -/
def uptSmlMulDepthFuel {F : Type*} {d n : Nat} (gates : List (UPTSMLGate F d n)) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, i =>
      match gates[i]? with
      | some (.var _ _) | none => 0
      | some (.sum terms) => (terms.map fun (_, ch) => uptSmlMulDepthFuel gates fuel ch).foldr max 0
      | some (.mul l r) => max (uptSmlMulDepthFuel gates fuel l) (uptSmlMulDepthFuel gates fuel r) + 1

/-- Fuel-bounded total depth evaluator for `UPTSMLGate` lists. -/
def uptSmlDepthFuel {F : Type*} {d n : Nat} (gates : List (UPTSMLGate F d n)) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, i =>
      match gates[i]? with
      | some (.var _ _) | none => 0
      | some (.sum terms) => (terms.map fun (_, ch) => uptSmlDepthFuel gates fuel ch).foldr max 0 + 1
      | some (.mul l r) => max (uptSmlDepthFuel gates fuel l) (uptSmlDepthFuel gates fuel r) + 1

/-- Polynomial evaluated at gate `i` of a `UPTSMLCircuit`. -/
noncomputable def UPTSMLCircuit.evalGate {F : Type*} [CommSemiring F] {d n : Nat}
    (C : UPTSMLCircuit F d n) (i : Nat) : MvPolynomial (Fin d × Fin n) F :=
  uptSmlEvalFuel C.gates (i + 1) i

/-- Polynomial evaluated at the output gate of a `UPTSMLCircuit`. -/
noncomputable def UPTSMLCircuit.evalPoly {F : Type*} [CommSemiring F] {d n : Nat}
    (C : UPTSMLCircuit F d n) : MvPolynomial (Fin d × Fin n) F :=
  C.evalGate C.out

/-- Multiplicative depth of a `UPTSMLCircuit`. -/
def UPTSMLCircuit.mulDepth {F : Type*} {d n : Nat} (C : UPTSMLCircuit F d n) : Nat :=
  uptSmlMulDepthFuel C.gates (C.out + 1) C.out

/-- Total depth of a `UPTSMLCircuit`. -/
def UPTSMLCircuit.depth {F : Type*} {d n : Nat} (C : UPTSMLCircuit F d n) : Nat :=
  uptSmlDepthFuel C.gates (C.out + 1) C.out

/-- Gate count of a `UPTSMLCircuit`. -/
def UPTSMLCircuit.size {F : Type*} {d n : Nat} (C : UPTSMLCircuit F d n) : Nat :=
  C.gates.length

private theorem uptSmlFuel_stable {F : Type*} [CommSemiring F] {d n : Nat}
    (gates ext : List (UPTSMLGate F d n))
    (hwf : ∀ {i : Nat} {g : UPTSMLGate F d n}, gates[i]? = some g → g.ValidBelow i) :
    ∀ i f₁ f₂, i < gates.length → i < f₁ → i < f₂ →
      uptSmlEvalFuel (gates ++ ext) f₁ i = uptSmlEvalFuel gates f₂ i ∧
      uptSmlMulDepthFuel (gates ++ ext) f₁ i = uptSmlMulDepthFuel gates f₂ i ∧
      uptSmlDepthFuel (gates ++ ext) f₁ i = uptSmlDepthFuel gates f₂ i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h k ih =>
      intro f₁ f₂ hk hf₁ hf₂
      cases f₁ with
      | zero => omega
      | succ m₁ =>
          cases f₂ with
          | zero => omega
          | succ m₂ =>
              have hget : (gates ++ ext)[k]? = gates[k]? := List.getElem?_append_left hk
              simp only [uptSmlEvalFuel, uptSmlMulDepthFuel, uptSmlDepthFuel, hget]
              cases hg : gates[k]? with
              | none => exact ⟨rfl, rfl, rfl⟩
              | some gate =>
                  cases gate with
                  | var _ _ => exact ⟨rfl, rfl, rfl⟩
                  | sum terms =>
                      dsimp only
                      have hts : ∀ t ∈ terms,
                          uptSmlEvalFuel (gates ++ ext) m₁ t.2 = uptSmlEvalFuel gates m₂ t.2 ∧
                          uptSmlMulDepthFuel (gates ++ ext) m₁ t.2 =
                            uptSmlMulDepthFuel gates m₂ t.2 ∧
                          uptSmlDepthFuel (gates ++ ext) m₁ t.2 = uptSmlDepthFuel gates m₂ t.2 := by
                        intro t ht
                        have hlt := hwf hg t ht
                        exact ih t.2 hlt m₁ m₂ (by omega) (by omega) (by omega)
                      refine ⟨?_, ?_, ?_⟩
                      · congr 1; exact List.map_congr_left fun t ht => by rw [(hts t ht).1]
                      · congr 1; exact List.map_congr_left fun t ht => (hts t ht).2.1
                      · congr 1; congr 1; exact List.map_congr_left fun t ht => (hts t ht).2.2
                  | mul l r =>
                      rcases hwf hg with ⟨hl, hr⟩
                      have ihl := ih l hl m₁ m₂ (by omega) (by omega) (by omega)
                      have ihr := ih r hr m₁ m₂ (by omega) (by omega) (by omega)
                      dsimp only
                      exact ⟨by rw [ihl.1, ihr.1], by rw [ihl.2.1, ihr.2.1],
                        by rw [ihl.2.2, ihr.2.2]⟩

/-- One-step evaluation equation for `UPTSMLCircuit.evalGate`. -/
theorem UPTSMLCircuit.evalGate_eq {F : Type*} [CommSemiring F] {d n : Nat}
    (C : UPTSMLCircuit F d n) {i : Nat} (hi : i < C.gates.length) :
    C.evalGate i =
      match C.gates[i]? with
      | some (.var p j) => MvPolynomial.X (p, j)
      | some (.sum terms) => (terms.map fun (c, ch) => c • C.evalGate ch).sum
      | some (.mul l r) => C.evalGate l * C.evalGate r
      | none => 0 := by
  unfold UPTSMLCircuit.evalGate; conv_lhs => unfold uptSmlEvalFuel
  cases hg : C.gates[i]? with
  | none => rfl
  | some gate =>
      cases gate with
      | var _ _ => rfl
      | sum terms =>
          dsimp only; congr 1; refine List.map_congr_left fun t ht => ?_
          have hlt := C.wf hg t ht
          have hst := (uptSmlFuel_stable C.gates [] C.wf t.2 i (t.2 + 1) (by omega) hlt (by omega)).1
          simp only [List.append_nil] at hst; rw [hst]
      | mul l r =>
          rcases C.wf hg with ⟨hl, hr⟩
          have hsl := (uptSmlFuel_stable C.gates [] C.wf l i (l + 1) (by omega) hl (by omega)).1
          have hsr := (uptSmlFuel_stable C.gates [] C.wf r i (r + 1) (by omega) hr (by omega)).1
          simp only [List.append_nil] at hsl hsr; dsimp only; rw [hsl, hsr]

/-- A monomial `m : Fin d × Fin n →₀ Nat` is set-multilinear over block set `S : Finset (Fin d)`
if it uses degree `1` in each block `i ∈ S` and degree `0` in every block `i ∉ S`. -/
def IsSMLMonomial {d n : Nat} (S : Finset (Fin d)) (m : Fin d × Fin n →₀ Nat) : Prop :=
  (∀ i ∈ S, ∑ j : Fin n, m (i, j) = 1) ∧ (∀ i ∉ S, ∀ j : Fin n, m (i, j) = 0)

/-- A commutative polynomial `f` is set-multilinear over `S` if every monomial in `f.support` is
`IsSMLMonomial S`. -/
def SetMultilinear {F : Type*} [CommSemiring F] {d n : Nat} (S : Finset (Fin d))
    (f : MvPolynomial (Fin d × Fin n) F) : Prop :=
  ∀ m ∈ f.support, IsSMLMonomial S m

/-- Canonical typed `UPT-SML` invariant (`Definition 5.1`) pairing each position `pos` of `T`
with a partition subset `partAt pos : Finset (Fin d)`. -/
structure TypedUPTSML {F : Type*} {d n : Nat} (C : UPTSMLCircuit F d n) (T : ParseShape)
    (typeOf : Nat → TreePos) (partAt : TreePos → Finset (Fin d)) (w : Nat) : Prop where
  -- Output gate sits at the root position `[]`.
  out_pos : typeOf C.out = []
  -- Root covers all `d` variable blocks.
  part_root : partAt [] = Finset.univ
  -- Every gate has a valid position in `T`.
  gate_validPos : ∀ g < C.gates.length, T.ValidPos (typeOf g)
  -- Variable gates sit at leaf positions matching the singleton block `{p}`.
  var_leaf : ∀ g p j, C.gates[g]? = some (.var p j) →
    T.subtree? (typeOf g) = some .leaf ∧ partAt (typeOf g) = {p}
  -- Sum gates preserve the block subset and wire to `.sumChild`.
  sum_step : ∀ g terms, C.gates[g]? = some (.sum terms) →
    (∃ S, T.subtree? (typeOf g) = some (.sum S)) ∧
    (∀ t ∈ terms, typeOf t.2 = typeOf g ++ [.sumChild]) ∧
    partAt (typeOf g ++ [.sumChild]) = partAt (typeOf g)
  -- Multiplication gates partition `partAt (typeOf g)` disjointly across left and right children.
  mul_step : ∀ g l r, C.gates[g]? = some (.mul l r) →
    (∃ L R, T.subtree? (typeOf g) = some (.mul L R)) ∧
    typeOf l = typeOf g ++ [.mulLeft] ∧ typeOf r = typeOf g ++ [.mulRight] ∧
    Disjoint (partAt (typeOf g ++ [.mulLeft])) (partAt (typeOf g ++ [.mulRight])) ∧
    partAt (typeOf g) = partAt (typeOf g ++ [.mulLeft]) ∪ partAt (typeOf g ++ [.mulRight])
  -- Preimage-width bound `≤ w` at every position.
  width_bound : ∀ pos : TreePos,
    (Finset.range C.gates.length |>.filter (fun g => typeOf g = pos)).card ≤ w

/-- Set-multilinearity is closed under zero, addition, scalar multiplication, and disjoint products. -/
theorem setMultilinear_add {F : Type*} [CommSemiring F] {d n : Nat} {S : Finset (Fin d)}
    {f g : MvPolynomial (Fin d × Fin n) F} (hf : SetMultilinear S f) (hg : SetMultilinear S g) :
    SetMultilinear S (f + g) := by
  intro m hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1 | h2
  · exact hf m h1
  · exact hg m h2

/-- Set-multilinearity is closed under scalar multiplication. -/
theorem setMultilinear_smul {F : Type*} [CommSemiring F] {d n : Nat} {S : Finset (Fin d)}
    (c : F) {f : MvPolynomial (Fin d × Fin n) F} (hf : SetMultilinear S f) :
    SetMultilinear S (c • f) := by
  intro m hm
  exact hf m (MvPolynomial.support_smul hm)

/-- Set-multilinearity is preserved under products over disjoint block subsets. -/
theorem setMultilinear_mul {F : Type*} [CommSemiring F] {d n : Nat} {S₁ S₂ : Finset (Fin d)}
    (hdisj : Disjoint S₁ S₂) {f g : MvPolynomial (Fin d × Fin n) F}
    (hf : SetMultilinear S₁ f) (hg : SetMultilinear S₂ g) :
    SetMultilinear (S₁ ∪ S₂) (f * g) := by
  classical
  intro m hm
  rcases Finset.mem_add.mp (MvPolynomial.support_mul f g hm) with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
  have h1 := hf m₁ hm₁
  have h2 := hg m₂ hm₂
  constructor
  · intro i hi
    simp only [Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib]
    rcases Finset.mem_union.mp hi with hi1 | hi2
    · have hi2 : i ∉ S₂ := Finset.disjoint_left.mp hdisj hi1
      rw [h1.1 i hi1, Finset.sum_eq_zero (fun j _ => h2.2 i hi2 j), add_zero]
    · have hi1 : i ∉ S₁ := Finset.disjoint_right.mp hdisj hi2
      rw [Finset.sum_eq_zero (fun j _ => h1.2 i hi1 j), zero_add, h2.1 i hi2]
  · intro i hi j
    simp only [Finsupp.coe_add, Pi.add_apply]
    have hi1 : i ∉ S₁ := fun h => hi (Finset.mem_union_left S₂ h)
    have hi2 : i ∉ S₂ := fun h => hi (Finset.mem_union_right S₁ h)
    rw [h1.2 i hi1 j, h2.2 i hi2 j, add_zero]

/-- Every gate `g` of a `TypedUPTSML` circuit computes a set-multilinear polynomial over
`partAt (typeOf g)`. -/
theorem TypedUPTSML.evalGate_setMultilinear {F : Type*} [CommSemiring F] {d n : Nat}
    {C : UPTSMLCircuit F d n} {T : ParseShape} {typeOf : Nat → TreePos}
    {partAt : TreePos → Finset (Fin d)} {w : Nat}
    (hT : TypedUPTSML C T typeOf partAt w) :
    ∀ g, g < C.gates.length → SetMultilinear (partAt (typeOf g)) (C.evalGate g) := by
  intro g
  induction g using Nat.strong_induction_on with
  | h k ih =>
      intro hk
      rw [C.evalGate_eq hk]
      cases hcg : C.gates[k]? with
      | none => exact absurd hcg (by simp [hk])
      | some gate =>
          cases gate with
          | var p j =>
              have hpart := (hT.var_leaf k p j hcg).2
              rw [hpart]
              intro m hm
              have hm_eq : m = Finsupp.single (p, j) 1 := by
                change m ∈ (MvPolynomial.monomial (Finsupp.single (p, j) 1) (1 : F)).support at hm
                exact Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)
              subst hm_eq
              constructor
              · intro i hi
                rw [Finset.mem_singleton.mp hi]
                rw [Finset.sum_eq_single j]
                · simp
                · intro j' _ hj'; simp [hj']
                · intro hmem; exact absurd (Finset.mem_univ j) hmem
              · intro i hi j'
                have hne : i ≠ p := fun heq => hi (Finset.mem_singleton.mpr heq)
                simp [hne]
          | sum terms =>
              rcases hT.sum_step k terms hcg with ⟨_, hch, hpart⟩
              have hts : ∀ ts : List (F × Nat), (∀ t ∈ ts, t ∈ terms) →
                  SetMultilinear (partAt (typeOf k))
                    ((ts.map fun (c, ch) => c • C.evalGate ch).sum) := by
                intro ts hsub
                induction ts with
                | nil => intro m hm; simp at hm
                | cons a as ihas =>
                    rcases a with ⟨ca, cha⟩
                    have hm := hsub (ca, cha) List.mem_cons_self
                    have hcha_lt : cha < k := C.wf hcg (ca, cha) hm
                    have hih := ih cha hcha_lt (by omega)
                    rw [hch (ca, cha) hm, hpart] at hih
                    simp only [List.map_cons, List.sum_cons]
                    exact setMultilinear_add (setMultilinear_smul ca hih)
                      (ihas fun t ht => hsub t (List.mem_cons_of_mem _ ht))
              exact hts terms fun _ ht => ht
          | mul l r =>
              rcases C.wf hcg with ⟨hl, hr⟩
              rcases hT.mul_step k l r hcg with ⟨_, htl, htr, hdisj, hpart⟩
              have hihl := ih l hl (by omega)
              have hihr := ih r hr (by omega)
              rw [htl] at hihl; rw [htr] at hihr
              rw [hpart]
              exact setMultilinear_mul hdisj hihl hihr

private def compileUPTToSMLGateAt {F : Type*} {n : Nat}
    (T : ParseShape) (typeOf : Nat → TreePos) (σ : Equiv.Perm (Fin T.leafCount))
    (gates : List (UPTGate F n)) (g : Nat) : UPTSMLGate F T.leafCount n :=
  match gates[g]? with
  | some (.var j) =>
      if h : T.leftLeaves (typeOf g) < T.leafCount then
        .var (σ ⟨T.leftLeaves (typeOf g), h⟩) j
      else .var ⟨0, T.leafCount_pos⟩ j
  | some (.sum terms) => .sum terms
  | some (.mul l r) => .mul l r
  | none => .sum []

private def compileUPTToSML {F : Type*} {n : Nat}
    (C : UPTCircuit F n) (T : ParseShape) (typeOf : Nat → TreePos)
    (σ : Equiv.Perm (Fin T.leafCount)) : UPTSMLCircuit F T.leafCount n where
  gates := (List.range C.gates.length).map (compileUPTToSMLGateAt T typeOf σ C.gates)
  out := C.out
  out_lt := by simp [C.out_lt]
  wf := by
    intro i g hg
    simp only [List.getElem?_map] at hg
    cases hr : (List.range C.gates.length)[i]? with
    | none => simp [hr] at hg
    | some idx =>
        have hlt : i < C.gates.length := by
          have := (List.getElem?_eq_some_iff.mp hr).1; simp at this; exact this
        have hidx : idx = i := by
          rw [List.getElem?_range hlt] at hr; injection hr with h; exact h.symm
        subst idx
        rw [hr] at hg; simp only [Option.map_some, Option.some.injEq] at hg
        subst hg; dsimp only [compileUPTToSMLGateAt]
        cases hcg : C.gates[i]? with
        | none => exact absurd hcg (by simp [hlt])
        | some gate =>
            have hwf := C.wf hcg
            cases gate with
            | var _ => dsimp only; split_ifs <;> trivial
            | sum terms => exact hwf
            | mul l r => exact hwf

private def smlPartAt (T : ParseShape) (σ : Equiv.Perm (Fin T.leafCount))
    (pos : TreePos) : Finset (Fin T.leafCount) :=
  Finset.univ.filter fun k : Fin T.leafCount =>
    T.leftLeaves pos ≤ (σ⁻¹ k).val ∧ (σ⁻¹ k).val < T.leftLeaves pos + T.degAt pos

private theorem compileUPTToSML_depths {F : Type*} {n : Nat}
    (C : UPTCircuit F n) (T : ParseShape) (typeOf : Nat → TreePos)
    (σ : Equiv.Perm (Fin T.leafCount)) :
    ∀ fuel i, i < C.gates.length →
      uptSmlMulDepthFuel (compileUPTToSML C T typeOf σ).gates fuel i =
        uptMulDepthFuel C.gates fuel i ∧
      uptSmlDepthFuel (compileUPTToSML C T typeOf σ).gates fuel i =
        uptDepthFuel C.gates fuel i := by
  intro fuel
  induction fuel with
  | zero => intro _ _; exact ⟨rfl, rfl⟩
  | succ f ih =>
      intro i hi
      have hget : (compileUPTToSML C T typeOf σ).gates[i]? =
          some (compileUPTToSMLGateAt T typeOf σ C.gates i) := by
        simp [compileUPTToSML, List.getElem?_map, List.getElem?_range hi]
      simp only [uptSmlMulDepthFuel, uptSmlDepthFuel, uptMulDepthFuel, uptDepthFuel, hget,
        compileUPTToSMLGateAt]
      cases hcg : C.gates[i]? with
      | none => exact absurd hcg (by simp [hi])
      | some gate =>
          have hwf := C.wf hcg
          cases gate with
          | var _ => dsimp only; split_ifs <;> exact ⟨rfl, rfl⟩
          | sum terms =>
              dsimp only
              have hts : ∀ t ∈ terms,
                  uptSmlMulDepthFuel (compileUPTToSML C T typeOf σ).gates f t.2 =
                    uptMulDepthFuel C.gates f t.2 ∧
                  uptSmlDepthFuel (compileUPTToSML C T typeOf σ).gates f t.2 =
                    uptDepthFuel C.gates f t.2 := by
                intro t ht; exact ih t.2 (by have := hwf t ht; omega)
              refine ⟨?_, ?_⟩
              · congr 1; exact List.map_congr_left fun t ht => (hts t ht).1
              · congr 1; congr 1; exact List.map_congr_left fun t ht => (hts t ht).2
          | mul l r =>
              rcases hwf with ⟨hl, hr⟩
              dsimp only
              have ihl := ih l (by omega); have ihr := ih r (by omega)
              exact ⟨by rw [ihl.1, ihr.1], by rw [ihl.2, ihr.2]⟩

private theorem compileUPTToSML_typed {F : Type*} {n : Nat}
    {C : UPTCircuit F n} {T : ParseShape} {typeOf : Nat → TreePos} {w : Nat}
    (hT : TypedUPT C T typeOf w) (σ : Equiv.Perm (Fin T.leafCount)) :
    TypedUPTSML (compileUPTToSML C T typeOf σ) T typeOf (smlPartAt T σ) w := by
  have hlen : (compileUPTToSML C T typeOf σ).gates.length = C.gates.length := by
    simp [compileUPTToSML]
  refine ⟨hT.out_pos, ?_, fun g hg => hT.gate_validPos g (hlen ▸ hg), ?_, ?_, ?_, ?_⟩
  · ext k
    simp only [smlPartAt, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have hl0 : T.leftLeaves [] = 0 := by cases T <;> rfl
    have hd0 : T.degAt [] = T.leafCount := by simp [ParseShape.degAt, ParseShape.subtree?]
    rw [hl0, hd0, zero_add]
    exact ⟨Nat.zero_le _, (σ⁻¹ k).isLt⟩
  · intro g p j hgp
    simp only [compileUPTToSML, List.getElem?_map] at hgp
    cases hr : (List.range C.gates.length)[g]? with
    | none => simp [hr] at hgp
    | some idx =>
        have hg_lt : g < C.gates.length := by
          have := (List.getElem?_eq_some_iff.mp hr).1; simp at this; exact this
        have hidx : idx = g := by
          rw [List.getElem?_range hg_lt] at hr; injection hr with h; exact h.symm
        subst idx; rw [hr] at hgp; simp only [Option.map_some, Option.some.injEq] at hgp
        dsimp only [compileUPTToSMLGateAt] at hgp
        cases hcg : C.gates[g]? with
        | none => exact absurd hcg (by simp [hg_lt])
        | some gate =>
            cases gate with
            | sum _ | mul _ _ => rw [hcg] at hgp; cases hgp
            | var j' =>
                rw [hcg] at hgp
                have hleaf := hT.var_leaf g j' hcg
                have hdeg : T.degAt (typeOf g) = 1 := by
                  simp [ParseShape.degAt, hleaf, ParseShape.leafCount]
                have hbd := T.leftLeaves_add_degAt_le (typeOf g) (hT.gate_validPos g hg_lt)
                have hlt_ll : T.leftLeaves (typeOf g) < T.leafCount := by omega
                dsimp only at hgp; simp only [hlt_ll, ↓reduceDIte] at hgp
                injection hgp with hp _
                refine ⟨hleaf, ?_⟩
                ext k
                simp only [smlPartAt, Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.mem_singleton, hdeg]
                constructor
                · intro ⟨h1, h2⟩
                  rw [Equiv.Perm.inv_def] at h1 h2
                  have heq : σ.symm k = ⟨T.leftLeaves (typeOf g), hlt_ll⟩ :=
                    Fin.ext (by dsimp; omega)
                  rw [← hp, ← heq, Equiv.apply_symm_apply]
                · intro hk; subst hk; simp [← hp]
  · intro g terms hgs
    simp only [compileUPTToSML, List.getElem?_map] at hgs
    cases hr : (List.range C.gates.length)[g]? with
    | none => simp [hr] at hgs
    | some idx =>
        have hg_lt : g < C.gates.length := by
          have := (List.getElem?_eq_some_iff.mp hr).1; simp at this; exact this
        have hidx : idx = g := by
          rw [List.getElem?_range hg_lt] at hr; injection hr with h; exact h.symm
        subst idx; rw [hr] at hgs; simp only [Option.map_some, Option.some.injEq] at hgs
        dsimp only [compileUPTToSMLGateAt] at hgs
        cases hcg : C.gates[g]? with
        | none => exact absurd hcg (by simp [hg_lt])
        | some gate =>
            cases gate with
            | var _ => rw [hcg] at hgs; dsimp only at hgs; split_ifs at hgs
            | mul _ _ => rw [hcg] at hgs; cases hgs
            | sum terms' =>
                rw [hcg] at hgs; injection hgs with hteq; subst hteq
                rcases hT.sum_step g terms' hcg with ⟨⟨S', hS'⟩, hch⟩
                refine ⟨⟨S', hS'⟩, hch, ?_⟩
                have hll : T.leftLeaves (typeOf g ++ [.sumChild]) = T.leftLeaves (typeOf g) :=
                  T.leftLeaves_sumChild _
                have hdg : T.degAt (typeOf g ++ [.sumChild]) = T.degAt (typeOf g) := by
                  rw [ParseShape.degAt, ParseShape.degAt, ParseShape.subtree?_append, hS']
                  simp [ParseShape.subtree?, ParseShape.leafCount]
                ext k; simp [smlPartAt, hll, hdg]
  · intro g l r hgm
    simp only [compileUPTToSML, List.getElem?_map] at hgm
    cases hr : (List.range C.gates.length)[g]? with
    | none => simp [hr] at hgm
    | some idx =>
        have hg_lt : g < C.gates.length := by
          have := (List.getElem?_eq_some_iff.mp hr).1; simp at this; exact this
        have hidx : idx = g := by
          rw [List.getElem?_range hg_lt] at hr; injection hr with h; exact h.symm
        subst idx; rw [hr] at hgm; simp only [Option.map_some, Option.some.injEq] at hgm
        dsimp only [compileUPTToSMLGateAt] at hgm
        cases hcg : C.gates[g]? with
        | none => exact absurd hcg (by simp [hg_lt])
        | some gate =>
            cases gate with
            | var _ => rw [hcg] at hgm; dsimp only at hgm; split_ifs at hgm
            | sum _ => rw [hcg] at hgm; cases hgm
            | mul l' r' =>
                rw [hcg] at hgm; injection hgm with hleq hreq; subst hleq hreq
                rcases hT.mul_step g l' r' hcg with ⟨⟨L, R, hLR⟩, htl, htr⟩
                have hll_l : T.leftLeaves (typeOf g ++ [.mulLeft]) = T.leftLeaves (typeOf g) :=
                  T.leftLeaves_mulLeft _
                have hll_r : T.leftLeaves (typeOf g ++ [.mulRight]) =
                    T.leftLeaves (typeOf g) + L.leafCount :=
                  T.leftLeaves_mulRight _ hLR
                have hdg_l : T.degAt (typeOf g ++ [.mulLeft]) = L.leafCount := by
                  rw [ParseShape.degAt, ParseShape.subtree?_append, hLR]; simp [ParseShape.subtree?]
                have hdg_r : T.degAt (typeOf g ++ [.mulRight]) = R.leafCount := by
                  rw [ParseShape.degAt, ParseShape.subtree?_append, hLR]; simp [ParseShape.subtree?]
                have hdg : T.degAt (typeOf g) = L.leafCount + R.leafCount := by
                  simp [ParseShape.degAt, hLR, ParseShape.leafCount]
                refine ⟨⟨L, R, hLR⟩, htl, htr, ?_, ?_⟩
                · rw [Finset.disjoint_left]
                  intro k hk1 hk2
                  simp only [smlPartAt, Finset.mem_filter, Finset.mem_univ, true_and,
                    hll_l, hdg_l, hll_r, hdg_r] at hk1 hk2
                  omega
                · ext k
                  simp only [smlPartAt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
                    true_and, hll_l, hdg_l, hll_r, hdg_r, hdg]
                  omega
  · intro pos; rw [hlen]; exact hT.width_bound pos

private theorem compileUPTToSML_eval {F : Type*} [CommSemiring F] {n : Nat}
    {C : UPTCircuit F n} {T : ParseShape} {typeOf : Nat → TreePos} {w : Nat}
    (hT : TypedUPT C T typeOf w) (σ : Equiv.Perm (Fin T.leafCount)) :
    ∀ g, (hg : g < C.gates.length) →
      (compileUPTToSML C T typeOf σ).evalGate g =
        MvPolynomial.rename (Prod.map σ id)
          (fsPsiShift F T.leafCount (T.leftLeaves (typeOf g)) (T.degAt (typeOf g))
            (T.leftLeaves_add_degAt_le (typeOf g) (hT.gate_validPos g hg))
            (C.evalGate g)) := by
  intro g
  induction g using Nat.strong_induction_on with
  | h k ih =>
      intro hk
      have hk_sml : k < (compileUPTToSML C T typeOf σ).gates.length := by
        simpa [compileUPTToSML] using hk
      rw [(compileUPTToSML C T typeOf σ).evalGate_eq hk_sml, C.evalGate_eq hk]
      have hget_sml : (compileUPTToSML C T typeOf σ).gates[k]? =
          some (compileUPTToSMLGateAt T typeOf σ C.gates k) := by
        simp [compileUPTToSML, List.getElem?_map, List.getElem?_range hk]
      rw [hget_sml]; dsimp only [compileUPTToSMLGateAt]
      cases hcg : C.gates[k]? with
      | none => exact absurd hcg (by simp [hk])
      | some gate =>
          cases gate with
          | var j =>
              dsimp only
              have hleaf := hT.var_leaf k j hcg
              have hdeg : T.degAt (typeOf k) = 1 := by
                simp [ParseShape.degAt, hleaf, ParseShape.leafCount]
              have hbd := T.leftLeaves_add_degAt_le (typeOf k) (hT.gate_validPos k hk)
              have hlt_ll : T.leftLeaves (typeOf k) < T.leafCount := by omega
              simp only [hlt_ll, ↓reduceDIte]
              have hdeg_eq : (ncVar F j : NCPoly F n) = ncMonomial [j] 1 := rfl
              rw [hdeg_eq, fsPsiShift_ncMonomial]
              have hlen1 : ([j] : List (Fin n)).length = T.degAt (typeOf k) := by simp [hdeg]
              simp only [hlen1, ↓reduceDIte]
              simp only [map_one, one_mul, map_prod, MvPolynomial.rename_X]
              have h1 : ∀ m : Fin (T.degAt (typeOf k)),
                  (MvPolynomial.X (Prod.map σ id (⟨T.leftLeaves (typeOf k) + m.val, by omega⟩,
                    [j][m.val]'(by have := m.isLt; simp; omega))) :
                    MvPolynomial (Fin T.leafCount × Fin n) F) =
                  MvPolynomial.X (σ ⟨T.leftLeaves (typeOf k), hlt_ll⟩, j) := by
                intro m
                have hm0 : m.val = 0 := by omega
                simp only [Prod.map_apply, id_eq, hm0, add_zero]
                rfl
              rw [Finset.prod_congr rfl (fun m _ => h1 m), Finset.prod_const, Finset.card_fin,
                hdeg, pow_one]
          | sum terms =>
              dsimp only
              rcases hT.sum_step k terms hcg with ⟨⟨S', hS'⟩, hch⟩
              have hll : ∀ t ∈ terms, T.leftLeaves (typeOf t.2) = T.leftLeaves (typeOf k) := by
                intro t ht; rw [hch t ht, T.leftLeaves_sumChild]
              have hdg : ∀ t ∈ terms, T.degAt (typeOf t.2) = T.degAt (typeOf k) := by
                intro t ht
                rw [hch t ht, ParseShape.degAt, ParseShape.degAt, ParseShape.subtree?_append, hS']
                simp [ParseShape.subtree?, ParseShape.leafCount]
              have hts : ∀ ts : List (F × Nat), (∀ t ∈ ts, t ∈ terms) →
                  (ts.map fun (c, ch) => c • (compileUPTToSML C T typeOf σ).evalGate ch).sum =
                  MvPolynomial.rename (Prod.map σ id)
                    (fsPsiShift F T.leafCount (T.leftLeaves (typeOf k)) (T.degAt (typeOf k))
                      (T.leftLeaves_add_degAt_le (typeOf k) (hT.gate_validPos k hk))
                      ((ts.map fun (c, ch) => c • C.evalGate ch).sum)) := by
                intro ts hsub
                induction ts with
                | nil => simp
                | cons a as ihas =>
                    rcases a with ⟨ca, cha⟩
                    have hm := hsub (ca, cha) List.mem_cons_self
                    have hcha_lt : cha < k := C.wf hcg (ca, cha) hm
                    have hih := ih cha hcha_lt (by omega)
                    have hrest := ihas fun t ht => hsub t (List.mem_cons_of_mem _ ht)
                    simp only [List.map_cons, List.sum_cons, fsPsiShift_add, fsPsiShift_smul,
                      map_add, map_smul, hrest]
                    congr 1
                    rw [hih]
                    congr 1; congr 1
                    have h1 : T.leftLeaves (typeOf cha) = T.leftLeaves (typeOf k) := hll _ hm
                    have h2 : T.degAt (typeOf cha) = T.degAt (typeOf k) := hdg _ hm
                    exact fsPsiShift_congr _ h1 h2 _ _ _
              exact hts terms fun _ ht => ht
          | mul l r =>
              dsimp only
              rcases C.wf hcg with ⟨hl, hr⟩
              rcases hT.mul_step k l r hcg with ⟨⟨L, R, hLR⟩, htl, htr⟩
              have hihl := ih l hl (by omega)
              have hihr := ih r hr (by omega)
              have hll_l : T.leftLeaves (typeOf l) = T.leftLeaves (typeOf k) := by
                rw [htl, T.leftLeaves_mulLeft]
              have hll_r : T.leftLeaves (typeOf r) = T.leftLeaves (typeOf k) + L.leafCount := by
                rw [htr, T.leftLeaves_mulRight _ hLR]
              have hdg_l : T.degAt (typeOf l) = L.leafCount := by
                rw [htl, ParseShape.degAt, ParseShape.subtree?_append, hLR]; simp [ParseShape.subtree?]
              have hdg_r : T.degAt (typeOf r) = R.leafCount := by
                rw [htr, ParseShape.degAt, ParseShape.subtree?_append, hLR]; simp [ParseShape.subtree?]
              have hdg_k : T.degAt (typeOf k) = L.leafCount + R.leafCount := by
                simp [ParseShape.degAt, hLR, ParseShape.leafCount]
              have hhom_l : IsHomogNCPoly L.leafCount (C.evalGate l) := by
                simpa [hdg_l] using hT.evalGate_isHomog l (by omega)
              have hhom_r : IsHomogNCPoly R.leafCount (C.evalGate r) := by
                simpa [hdg_r] using hT.evalGate_isHomog r (by omega)
              have hbd_k := T.leftLeaves_add_degAt_le (typeOf k) (hT.gate_validPos k hk)
              have hpsi_mul := obsC2_psi_mul (D := T.leafCount) (a := T.leftLeaves (typeOf k))
                (by omega) hhom_l hhom_r
              have hleft_eq :
                  fsPsiShift F T.leafCount (T.leftLeaves (typeOf l)) (T.degAt (typeOf l))
                    (T.leftLeaves_add_degAt_le (typeOf l) (hT.gate_validPos l (by omega)))
                    (C.evalGate l) =
                  fsPsiShift F T.leafCount (T.leftLeaves (typeOf k)) L.leafCount (by omega)
                    (C.evalGate l) :=
                fsPsiShift_congr _ hll_l hdg_l _ _ _
              have hright_eq :
                  fsPsiShift F T.leafCount (T.leftLeaves (typeOf r)) (T.degAt (typeOf r))
                    (T.leftLeaves_add_degAt_le (typeOf r) (hT.gate_validPos r (by omega)))
                    (C.evalGate r) =
                  fsPsiShift F T.leafCount (T.leftLeaves (typeOf k) + L.leafCount) R.leafCount
                    (by omega) (C.evalGate r) :=
                fsPsiShift_congr _ hll_r hdg_r _ _ _
              have htop_eq :
                  fsPsiShift F T.leafCount (T.leftLeaves (typeOf k)) (T.degAt (typeOf k)) hbd_k
                    (C.evalGate l * C.evalGate r) =
                  fsPsiShift F T.leafCount (T.leftLeaves (typeOf k)) (L.leafCount + R.leafCount)
                    (by omega) (C.evalGate l * C.evalGate r) :=
                fsPsiShift_congr _ rfl hdg_k _ _ _
              rw [hihl, hihr, hleft_eq, hright_eq, ← map_mul, ← hpsi_mul, ← htop_eq]

/-- **`Observation C.3` (`obsC3_upt_to_uptSML`):**
Every canonical `UPT` circuit `C` computing `Δ_σ(f)` compiles directly (preserving parse-tree
shape, multiplicative depth, total depth, gate count, sum fan-in, and preimage-width) to a
canonical `TypedUPTSML` circuit computing `fsPsi F d n f`. -/
theorem obsC3_upt_to_uptSML {F : Type*} [CommSemiring F] {n : Nat}
    (C : UPTCircuit F n) (T : ParseShape) (typeOf : Nat → TreePos) (w : Nat)
    (hT : TypedUPT C T typeOf w) (σ : Equiv.Perm (Fin T.leafCount))
    {f : NCPoly F n} (hf : IsHomogNCPoly T.leafCount f)
    (hev : C.evalPoly = shufflePoly σ f) :
    ∃ (C_sml : UPTSMLCircuit F T.leafCount n) (partAt : TreePos → Finset (Fin T.leafCount)),
      TypedUPTSML C_sml T typeOf partAt w ∧
      C_sml.evalPoly = fsPsi F T.leafCount n f ∧
      C_sml.mulDepth = uptMulDepth C ∧
      C_sml.depth = uptDepth C ∧
      C_sml.size = C.size ∧
      (∀ (w_sum : Nat),
        (∀ (i : Nat) (terms : List (F × Nat)),
          C.gates[i]? = some (UPTGate.sum terms) → terms.length ≤ w_sum) →
        ∀ (i : Nat) (terms : List (F × Nat)),
          C_sml.gates[i]? = some (UPTSMLGate.sum terms) → terms.length ≤ w_sum) := by
  let C_sml := compileUPTToSML C T typeOf σ
  refine ⟨C_sml, smlPartAt T σ, compileUPTToSML_typed hT σ, ?_, ?_, ?_, ?_, ?_⟩
  · have he := compileUPTToSML_eval hT σ C.out C.out_lt
    have hl0 : T.leftLeaves (typeOf C.out) = 0 := by rw [hT.out_pos]; cases T <;> rfl
    have hd0 : T.degAt (typeOf C.out) = T.leafCount := by
      rw [hT.out_pos]; simp [ParseShape.degAt, ParseShape.subtree?]
    have hpsi :
        fsPsiShift F T.leafCount (T.leftLeaves (typeOf C.out)) (T.degAt (typeOf C.out))
          (T.leftLeaves_add_degAt_le (typeOf C.out) (hT.gate_validPos C.out C.out_lt))
          (C.evalGate C.out) = fsPsi F T.leafCount n C.evalPoly := by
      unfold fsPsi
      exact fsPsiShift_congr _ hl0 hd0 _ _ _
    change C_sml.evalGate C.out = _
    rw [he, hpsi, hev, fsPsi_shufflePoly σ hf]
  · exact (compileUPTToSML_depths C T typeOf σ (C.out + 1) C.out C.out_lt).1
  · exact (compileUPTToSML_depths C T typeOf σ (C.out + 1) C.out C.out_lt).2
  · simp [C_sml, compileUPTToSML, UPTSMLCircuit.size, UPTCircuit.size]
  · intro w_sum hfan i terms hgi
    simp only [C_sml, compileUPTToSML, List.getElem?_map] at hgi
    cases hr : (List.range C.gates.length)[i]? with
    | none => simp [hr] at hgi
    | some idx =>
        have hi_lt : i < C.gates.length := by
          have := (List.getElem?_eq_some_iff.mp hr).1; simp at this; exact this
        have hidx : idx = i := by rw [List.getElem?_range hi_lt] at hr; injection hr with h; exact h.symm
        subst idx; rw [hr] at hgi; simp only [Option.map_some, Option.some.injEq] at hgi
        dsimp only [compileUPTToSMLGateAt] at hgi
        cases hcg : C.gates[i]? with
        | none => exact absurd hcg (by simp [hi_lt])
        | some gate =>
            cases gate with
            | var _ => rw [hcg] at hgi; dsimp only at hgi; split_ifs at hgi
            | mul _ _ => rw [hcg] at hgi; cases hgi
            | sum terms' =>
                rw [hcg] at hgi; injection hgi with hteq; subst hteq
                exact hfan i terms' hcg

private theorem obsC3_cast {F : Type*} [CommSemiring F] {n d₂ : Nat}
    (C' : UPTCircuit F n) (S' : ParseShape) (typeOf' : Nat → TreePos) (w : Nat)
    (hT' : TypedUPT C' S' typeOf' w) (hSlc : S'.leafCount = d₂)
    (σ : Equiv.Perm (Fin d₂)) {f : NCPoly F n} (hf : IsHomogNCPoly d₂ f)
    (hev' : C'.evalPoly = shufflePoly σ f) :
    ∃ (C_sml : UPTSMLCircuit F d₂ n) (partAt : TreePos → Finset (Fin d₂)),
      TypedUPTSML C_sml S' typeOf' partAt w ∧
      C_sml.evalPoly = fsPsi F d₂ n f ∧
      C_sml.mulDepth = uptMulDepth C' ∧
      C_sml.depth = uptDepth C' ∧
      C_sml.size = C'.size ∧
      (∀ (w_sum : Nat),
        (∀ (i : Nat) (terms : List (F × Nat)),
          C'.gates[i]? = some (UPTGate.sum terms) → terms.length ≤ w_sum) →
        ∀ (i : Nat) (terms : List (F × Nat)),
          C_sml.gates[i]? = some (UPTSMLGate.sum terms) → terms.length ≤ w_sum) := by
  subst d₂
  exact obsC3_upt_to_uptSML C' S' typeOf' w hT' σ hf hev'

/-- End-to-end compilation from any `UPT` circuit `C` of shape `T` and preimage-width `w`
to a depth-reduced `TypedUPTSML` circuit computing `fsPsi F T.leafCount n C.evalPoly`. -/
theorem theorem14_to_uptSML {F : Type*} [CommSemiring F] {n : Nat}
    (C : UPTCircuit F n) (T : ParseShape) (w : Nat)
    (hUPT : IsUPT C T w) (hout : ∃ pt, ValidPT C C.out pt) :
    ∃ (C_sml : UPTSMLCircuit F T.leafCount n) (S : ParseShape) (typeOf : Nat → TreePos)
      (partAt : TreePos → Finset (Fin T.leafCount)),
      S.leafCount = T.leafCount ∧
      TypedUPTSML C_sml S typeOf partAt (w ^ 3) ∧
      C_sml.evalPoly = fsPsi F T.leafCount n C.evalPoly ∧
      C_sml.mulDepth ≤ 4 * Nat.log 2 T.leafCount ∧
      C_sml.depth ≤ 5 * Nat.log 2 T.leafCount + 1 ∧
      C_sml.size ≤ 5 * T.leafCount * w ^ 3 ∧
      (∀ (i : Nat) (terms : List (F × Nat)),
        C_sml.gates[i]? = some (UPTSMLGate.sum terms) → terms.length ≤ w) := by
  have hhom : IsHomogNCPoly T.leafCount C.evalPoly := by
    rcases lemma27_canonical_wlog C T w hUPT hout with ⟨C_can, typeOf_can, hT_can, hev_can⟩
    rw [← hev_can]
    have h := hT_can.evalGate_isHomog C_can.out C_can.out_lt
    change IsHomogNCPoly T.leafCount (C_can.evalGate C_can.out)
    simpa [hT_can.out_pos, ParseShape.degAt, ParseShape.subtree?] using h
  rcases theorem14_upt_depth_reduction C T w hUPT hout with
    ⟨σ, C', S', typeOf', hSlc, hT', hev', hmd', hd', _, hsz', hfan'⟩
  rcases obsC3_cast C' S' typeOf' (w ^ 3) hT' hSlc σ hhom hev' with
    ⟨C_sml, partAt, hTsml, hev_sml, hmd_sml, hd_sml, hsz_sml, hfan_sml⟩
  exact ⟨C_sml, S', typeOf', partAt, hSlc, hTsml, hev_sml,
    by rw [hmd_sml]; exact hmd', by rw [hd_sml]; exact hd',
    by rw [hsz_sml]; exact hsz', hfan_sml w hfan'⟩

end PNP.SaptharishiT18UPTDegreeAndWidthCore


