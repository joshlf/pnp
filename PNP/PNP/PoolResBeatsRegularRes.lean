/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.PigeonholeTreeResolution
import PNP.DAGResolutionWidthSize
import PNP.BoundedDepthFregeAndInterpolation
import PNP.BussFregePHPPolyProof
import PNP.TC0FregeParitySim
import PNP.RegularResAndROBP
import PNP.OrderingPrincipleSeparation
import PNP.RegularVsDAGResolution
import PNP.PoolResolutionCore
import PNP.PoolResStageElim
import PNP.PoolResLemmaExtract

/-!
# Exponential Separation of Pool Resolution over Regular Resolution (`RegularRes ⊊_p PoolRes`)

This module constructs polynomial-size (`O(k^6)`) pool resolution refutations of the guarded
ordering principle `ajpuGtCNF k` (Alekhnovich–Johannsen–Pitassi–Urquhart; Bonet, Buss, and
Johannsen, *JAIR* 2014), complementing executable SAT/LRUP certificate checking in the Lean
ecosystem with the formal proof-complexity upper-bound and separation theory:

* `ordPoolInvExcept_elimOne` and `ordPoolInvExcept_elimTwo`: uniform invariant preservation lemmas
  for single-vertex and two-vertex minimal-set elimination (`S1`–`S5`).
* `solvePoolGamma`, `solvePoolBeta`, and `solvePool`: recursive pool-resolution refutation builder
  splitting on minimal-set collisions with `remPool` termination fuel.
* `ajpuGtCNF_poolRes_poly_refutation`: explicit `≤ 7000000000 * k^6` `PoolResProof (ajpuGtCNF k)`.
* `cnfSize_ajpuGtCNF_le`, `poolRes_exp_separates_regularRes`, and
  `regularRes_strictly_p_dominated_by_poolRes`: unconditional exponential separation establishing
  `RegularRes ⊊_p PoolRes`.

All definitions and theorems are constructive up to standard Lean axioms (`0` `sorry`).
-/

namespace PNP.PoolResBeatsRegularRes

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.RegularResAndROBP hiding treeResSystem
open PNP.OrderingPrincipleSeparation
open PNP.RegularVsDAGResolution
open PNP.BussFregePHP (PSimulates cnfSize cnfSize_le cnfSize_append exp_dominates_poly)
open PNP.PoolResolution
open PNP.PoolResStageElim
open PNP.PoolResLemmaExtract

/-! ## Section 1: Minimal-Set Elimination Invariants and Bounds -/

private def mkElimPairs {k : Nat} (M : List (Fin (ajpuN k)))
    (J : Fin (ajpuN k) → Fin (ajpuN k)) (elim : List (Fin (ajpuN k))) :
    List (Fin (ajpuN k) × Fin (ajpuN k)) :=
  ((List.finRange (ajpuN k)).filter (fun w => !memBool w M && memBool (J w) elim)).map
    fun w => (w, J w)

private theorem mkElimPairs_nodup {k : Nat} (M : List (Fin (ajpuN k)))
    (J : Fin (ajpuN k) → Fin (ajpuN k)) (elim : List (Fin (ajpuN k))) :
    ((mkElimPairs M J elim).map Prod.fst).Nodup := by
  dsimp only [mkElimPairs]
  rw [List.map_map, show Prod.fst ∘ (fun w => (w, J w)) = id from rfl, List.map_id]
  exact (List.nodup_finRange (ajpuN k)).filter _

private theorem mkElimPairs_len_le {k : Nat} (M : List (Fin (ajpuN k)))
    (J : Fin (ajpuN k) → Fin (ajpuN k)) (elim : List (Fin (ajpuN k))) :
    (mkElimPairs M J elim).length ≤ ajpuN k := by
  dsimp only [mkElimPairs]
  rw [List.length_map]
  have hsub : ∀ x ∈ (List.finRange (ajpuN k)).filter (fun w => !memBool w M && memBool (J w) elim),
      x ∈ List.finRange (ajpuN k) := fun x hx => (List.mem_filter.mp hx).1
  have hnd := (List.nodup_finRange (ajpuN k)).filter (fun w => !memBool w M && memBool (J w) elim)
  exact Nat.le_trans (nodup_length_le_of_subset _ _ hnd hsub) (by simp)

private theorem mem_mkElimPairs_iff {k : Nat} {M : List (Fin (ajpuN k))}
    {J : Fin (ajpuN k) → Fin (ajpuN k)} {elim : List (Fin (ajpuN k))}
    {w mid : Fin (ajpuN k)} :
    (w, mid) ∈ mkElimPairs M J elim ↔ w ∉ M ∧ mid = J w ∧ J w ∈ elim := by
  dsimp only [mkElimPairs]
  rw [List.mem_map]
  constructor
  · rintro ⟨w', hw', hpair⟩
    cases hpair
    simp only [List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true,
      Bool.not_eq_true', pool_memBool_iff] at hw'
    have hw_nm : w ∉ M := fun h => by
      rw [pool_memBool_iff.mpr h] at hw'; cases hw'.1
    exact ⟨hw_nm, rfl, hw'.2⟩
  · rintro ⟨hw_nm, rfl, hw_el⟩
    refine ⟨w, ?_, rfl⟩
    simp only [List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true,
      Bool.not_eq_true', pool_memBool_iff]
    refine ⟨?_, hw_el⟩
    cases h : memBool w M with
    | false => rfl
    | true => exact absurd (pool_memBool_iff.mp h) hw_nm

private theorem ordPoolInv_gamma_S1 {k : Nat} {M : List (Fin (ajpuN k))}
    {J : Fin (ajpuN k) → Fin (ajpuN k)} {ρ : PartialAssign (ajpuN k * ajpuN k)}
    (hinv : OrdPoolInv k M J ρ) {u : Fin (ajpuN k)}
    (i : Fin (ajpuN k)) (hu_nm : u ∉ M) :
    OrdPoolInv k M J (assignSet ρ (gtVar (ajpuN k) i u) false) where
  M_ne := hinv.M_ne
  M_nodup := hinv.M_nodup
  J_witness := fun w hw => by
    have hne : gtVar (ajpuN k) w (J w) ≠ gtVar (ajpuN k) i u := fun h =>
      hu_nm ((gtVar_injective h).2 ▸ (hinv.J_witness w hw).1)
    exact ⟨(hinv.J_witness w hw).1, by rw [assignSet_ne ρ hne]; exact (hinv.J_witness w hw).2⟩
  M_free := fun a ha b hb hab => by
    have hne : gtVar (ajpuN k) a b ≠ gtVar (ajpuN k) i u := fun h =>
      hu_nm ((gtVar_injective h).2 ▸ hb)
    rw [assignSet_ne ρ hne]
    exact hinv.M_free a ha b hb hab
  M_no_true := fun a ha v => by
    by_cases heq : gtVar (ajpuN k) a v = gtVar (ajpuN k) i u
    · rw [heq, assignSet_self]; decide
    · rw [assignSet_ne ρ heq]; exact hinv.M_no_true a ha v

private theorem ordPoolInvExcept_elimOne {k : Nat} {M : List (Fin (ajpuN k))}
    {J : Fin (ajpuN k) → Fin (ajpuN k)} {ρ ρ' : PartialAssign (ajpuN k * ajpuN k)}
    (hinv : OrdPoolInv k M J ρ) {e tgt : Fin (ajpuN k)}
    (heM : e ∈ M) (htgtM : tgt ∈ M) (hne : tgt ≠ e)
    (hout : ∀ w v : Fin (ajpuN k), w ∉ M → ρ' (gtVar (ajpuN k) w v) = ρ (gtVar (ajpuN k) w v))
    (het : ρ' (gtVar (ajpuN k) e tgt) = some true)
    (hM_free : ∀ a ∈ M.erase e, ∀ b ∈ M.erase e, a ≠ b → ρ' (gtVar (ajpuN k) a b) = none)
    (hM_notrue : ∀ a ∈ M.erase e, ∀ v : Fin (ajpuN k), ρ' (gtVar (ajpuN k) a v) ≠ some true) :
    OrdPoolInvExcept k (M.erase e) (fun v => if v = e ∨ J v = e then tgt else J v) tgt
      (mkElimPairs M J [e]) ρ' := by
  have htgtM' : tgt ∈ M.erase e := (List.mem_erase_of_ne hne).mpr htgtM
  refine
    { M_ne := List.ne_nil_of_mem htgtM'
      M_nodup := hinv.M_nodup.erase e
      tgt_mem := htgtM'
      pairs_nodup := mkElimPairs_nodup M J [e]
      pairs_spec := fun w mid hmem => by
        obtain ⟨hw_nm, rfl, hmid⟩ := mem_mkElimPairs_iff.mp hmem
        simp only [List.mem_singleton] at hmid
        have hwe : w ≠ e := fun h => hw_nm (h ▸ heM)
        have hwtgt : w ≠ tgt := fun h => hw_nm (h ▸ htgtM)
        refine ⟨fun h => hw_nm (List.mem_of_mem_erase h), ?_, by rw [hmid]; exact hwe,
          by rw [hmid]; exact hne.symm, hwtgt, ?_, ?_⟩
        · simp only [hmid, or_true, ite_true]
        · rw [hout w (J w) hw_nm]; exact (hinv.J_witness w hw_nm).2
        · rw [hmid]; exact het
      J_witness := fun v hv => by
        by_cases hve : v = e
        · rcases hve with rfl
          have hJeq : (if v = v ∨ J v = v then tgt else J v) = tgt := by simp
          refine Or.inr ⟨?_, ?_⟩
          · rw [hJeq]; exact htgtM'
          · rw [hJeq]; exact het
        · have hv_nm : v ∉ M := fun h => hv ((List.mem_erase_of_ne hve).mpr h)
          by_cases hJe : J v = e
          · exact Or.inl (List.mem_map.mpr ⟨(v, e), mem_mkElimPairs_iff.mpr ⟨hv_nm, hJe.symm,
              List.mem_singleton.mpr hJe⟩, rfl⟩)
          · have hJeq : (if v = e ∨ J v = e then tgt else J v) = J v := by simp [hve, hJe]
            rw [hJeq]
            refine Or.inr ⟨(List.mem_erase_of_ne hJe).mpr (hinv.J_witness v hv_nm).1,
              by rw [hout v (J v) hv_nm]; exact (hinv.J_witness v hv_nm).2⟩
      M_free := hM_free
      M_no_true := hM_notrue }

private theorem ordPoolInvExcept_elimTwo {k : Nat} {M : List (Fin (ajpuN k))}
    {J : Fin (ajpuN k) → Fin (ajpuN k)} {ρ ρ' : PartialAssign (ajpuN k * ajpuN k)}
    (hinv : OrdPoolInv k M J ρ) {e₁ e₂ tgt : Fin (ajpuN k)}
    (he₁M : e₁ ∈ M) (he₂M : e₂ ∈ M) (htgtM : tgt ∈ M)
    (he₁t : tgt ≠ e₁) (he₂t : tgt ≠ e₂)
    (hout : ∀ w v : Fin (ajpuN k), w ∉ M → ρ' (gtVar (ajpuN k) w v) = ρ (gtVar (ajpuN k) w v))
    (h1t : ρ' (gtVar (ajpuN k) e₁ tgt) = some true)
    (h2t : ρ' (gtVar (ajpuN k) e₂ tgt) = some true)
    (hM_free : ∀ x ∈ (M.erase e₁).erase e₂, ∀ y ∈ (M.erase e₁).erase e₂,
      x ≠ y → ρ' (gtVar (ajpuN k) x y) = none)
    (hM_notrue : ∀ x ∈ (M.erase e₁).erase e₂, ∀ v : Fin (ajpuN k),
      ρ' (gtVar (ajpuN k) x v) ≠ some true) :
    OrdPoolInvExcept k ((M.erase e₁).erase e₂)
      (fun v => if v = e₁ ∨ v = e₂ ∨ J v = e₁ ∨ J v = e₂ then tgt else J v)
      tgt (mkElimPairs M J [e₁, e₂]) ρ' := by
  have htgtM' : tgt ∈ (M.erase e₁).erase e₂ :=
    (List.mem_erase_of_ne he₂t).mpr ((List.mem_erase_of_ne he₁t).mpr htgtM)
  refine
    { M_ne := List.ne_nil_of_mem htgtM'
      M_nodup := (hinv.M_nodup.erase e₁).erase e₂
      tgt_mem := htgtM'
      pairs_nodup := mkElimPairs_nodup M J [e₁, e₂]
      pairs_spec := fun w mid hmem => by
        obtain ⟨hw_nm, rfl, hmid⟩ := mem_mkElimPairs_iff.mp hmem
        have hwM' : w ∉ (M.erase e₁).erase e₂ :=
          fun h => hw_nm (List.mem_of_mem_erase (List.mem_of_mem_erase h))
        have hwtgt : w ≠ tgt := fun h => hw_nm (h ▸ htgtM)
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmid
        rcases hmid with hJ1 | hJ2
        · have hw1 : w ≠ e₁ := fun h => hw_nm (h ▸ he₁M)
          refine ⟨hwM', ?_, by rw [hJ1]; exact hw1, by rw [hJ1]; exact he₁t.symm, hwtgt, ?_, ?_⟩
          · simp only [hJ1, or_true, true_or, ite_true]
          · rw [hout w (J w) hw_nm]; exact (hinv.J_witness w hw_nm).2
          · rw [hJ1]; exact h1t
        · have hw2 : w ≠ e₂ := fun h => hw_nm (h ▸ he₂M)
          refine ⟨hwM', ?_, by rw [hJ2]; exact hw2, by rw [hJ2]; exact he₂t.symm, hwtgt, ?_, ?_⟩
          · simp only [hJ2, or_true, ite_true]
          · rw [hout w (J w) hw_nm]; exact (hinv.J_witness w hw_nm).2
          · rw [hJ2]; exact h2t
      J_witness := fun v hv => by
        by_cases hv1 : v = e₁
        · rcases hv1 with rfl
          have hJeq : (if v = v ∨ v = e₂ ∨ J v = v ∨ J v = e₂ then tgt else J v) = tgt := by simp
          refine Or.inr ⟨?_, ?_⟩
          · rw [hJeq]; exact htgtM'
          · rw [hJeq]; exact h1t
        · by_cases hv2 : v = e₂
          · rcases hv2 with rfl
            have hJeq : (if v = e₁ ∨ v = v ∨ J v = e₁ ∨ J v = v then tgt else J v) = tgt := by simp
            refine Or.inr ⟨?_, ?_⟩
            · rw [hJeq]; exact htgtM'
            · rw [hJeq]; exact h2t
          · have hv_nm : v ∉ M := fun h =>
              hv ((List.mem_erase_of_ne hv2).mpr ((List.mem_erase_of_ne hv1).mpr h))
            by_cases hJ12 : J v = e₁ ∨ J v = e₂
            · refine Or.inl (List.mem_map.mpr ⟨(v, J v), mem_mkElimPairs_iff.mpr ⟨hv_nm, rfl, ?_⟩, rfl⟩)
              simp only [List.mem_cons, List.mem_nil_iff, or_false]; exact hJ12
            · have hJ12' := not_or.mp hJ12
              have hJeq : (if v = e₁ ∨ v = e₂ ∨ J v = e₁ ∨ J v = e₂ then tgt else J v) = J v := by
                simp [hv1, hv2, hJ12'.1, hJ12'.2]
              rw [hJeq]
              exact Or.inr ⟨(List.mem_erase_of_ne hJ12'.2).mpr
                ((List.mem_erase_of_ne hJ12'.1).mpr (hinv.J_witness v hv_nm).1),
                by rw [hout v (J v) hv_nm]; exact (hinv.J_witness v hv_nm).2⟩
      M_free := hM_free
      M_no_true := hM_notrue }

private theorem ne_of_mem_erase_nodup {α : Type} [DecidableEq α] :
    ∀ {l : List α} {a x : α}, l.Nodup → x ∈ l.erase a → x ≠ a
  | [], _, _, _, hx => by cases hx
  | y :: ys, a, x, hnd, hx => by
    have ⟨hyn, hys⟩ := List.nodup_cons.mp hnd
    simp only [List.erase_cons] at hx
    split at hx
    · rename_i hya
      have heq : y = a := beq_iff_eq.mp hya
      intro rfl; exact hyn (heq ▸ hx)
    · rename_i hya
      rcases List.mem_cons.mp hx with rfl | hmem
      · intro hxa; exact hya (beq_iff_eq.mpr hxa)
      · exact ne_of_mem_erase_nodup hys hmem

private theorem ordPoolInvExcept_gamma_S2 {k : Nat} {M : List (Fin (ajpuN k))}
    {J : Fin (ajpuN k) → Fin (ajpuN k)} {ρ : PartialAssign (ajpuN k * ajpuN k)}
    (hinv : OrdPoolInv k M J ρ) {i u j : Fin (ajpuN k)}
    (hiM : i ∈ M) (_hu_nm : u ∉ M) (hjM : j ∈ M) (hji : j ≠ i) :
    let x_iu := gtVar (ajpuN k) i u
    let x_ji := gtVar (ajpuN k) j i
    let x_ij := gtVar (ajpuN k) i j
    let ρ₂ := assignSet (assignSet (assignSet ρ x_iu true) x_ji false) x_ij true
    let M₂ := M.erase i
    let J₂ := fun v => if v = i ∨ J v = i then j else J v
    OrdPoolInvExcept k M₂ J₂ j (mkElimPairs M J [i]) ρ₂ := by
  intro x_iu x_ji x_ij ρ₂ M₂ J₂
  refine ordPoolInvExcept_elimOne hinv hiM hjM hji
    (fun w v hw => by
      have h1 : gtVar (ajpuN k) w v ≠ x_ij := fun h => hw ((gtVar_injective h).1 ▸ hiM)
      have h2 : gtVar (ajpuN k) w v ≠ x_ji := fun h => hw ((gtVar_injective h).1 ▸ hjM)
      have h3 : gtVar (ajpuN k) w v ≠ x_iu := fun h => hw ((gtVar_injective h).1 ▸ hiM)
      dsimp only [ρ₂]; rw [assignSet_ne _ h1, assignSet_ne _ h2, assignSet_ne _ h3])
    (by dsimp only [ρ₂, x_ij]; rw [assignSet_self])
    (fun a ha b hb hab => by
      have haM := List.mem_of_mem_erase ha
      have hbM := List.mem_of_mem_erase hb
      have hai : a ≠ i := ne_of_mem_erase_nodup hinv.M_nodup ha
      have hbi : b ≠ i := ne_of_mem_erase_nodup hinv.M_nodup hb
      have h1 : gtVar (ajpuN k) a b ≠ x_ij := fun h => hai (gtVar_injective h).1
      have h2 : gtVar (ajpuN k) a b ≠ x_ji := fun h => hbi (gtVar_injective h).2
      have h3 : gtVar (ajpuN k) a b ≠ x_iu := fun h => hai (gtVar_injective h).1
      dsimp only [ρ₂]; rw [assignSet_ne _ h1, assignSet_ne _ h2, assignSet_ne _ h3]
      exact hinv.M_free a haM b hbM hab)
    (fun a ha v => by
      have haM := List.mem_of_mem_erase ha
      have hai : a ≠ i := ne_of_mem_erase_nodup hinv.M_nodup ha
      have h1 : gtVar (ajpuN k) a v ≠ x_ij := fun h => hai (gtVar_injective h).1
      have h3 : gtVar (ajpuN k) a v ≠ x_iu := fun h => hai (gtVar_injective h).1
      by_cases h2 : gtVar (ajpuN k) a v = x_ji
      · dsimp only [ρ₂]; rw [assignSet_ne _ h1, h2, assignSet_self]
        intro heq; cases heq
      · dsimp only [ρ₂]; rw [assignSet_ne _ h1, assignSet_ne _ h2, assignSet_ne _ h3]
        exact hinv.M_no_true a haM v)

private theorem ordPoolInvExcept_beta_S3 {k : Nat} {M : List (Fin (ajpuN k))}
    {J : Fin (ajpuN k) → Fin (ajpuN k)} {ρ : PartialAssign (ajpuN k * ajpuN k)}
    (hinv : OrdPoolInv k M J ρ) {a b c : Fin (ajpuN k)}
    (haM : a ∈ M) (hbM : b ∈ M) (hcM : c ∈ M) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    let x_ab := gtVar (ajpuN k) a b
    let x_bc := gtVar (ajpuN k) b c
    let x_ca := gtVar (ajpuN k) c a
    let x_ac := gtVar (ajpuN k) a c
    let ρ₃ := assignSet (assignSet (assignSet (assignSet ρ x_ab true) x_bc true) x_ca false) x_ac true
    let M₃ := (M.erase a).erase b
    let J₃ := fun v => if v = a ∨ v = b ∨ J v = a ∨ J v = b then c else J v
    OrdPoolInvExcept k M₃ J₃ c (mkElimPairs M J [a, b]) ρ₃ := by
  intro x_ab x_bc x_ca x_ac ρ₃ M₃ J₃
  have hne_ac_bc : x_ac ≠ x_bc := fun h => hab (gtVar_injective h).1
  have hne_ca_bc : x_ca ≠ x_bc := fun h => hbc.symm (gtVar_injective h).1
  refine ordPoolInvExcept_elimTwo hinv haM hbM hcM hac.symm hbc.symm
    (fun w v hw => by
      have h1 : gtVar (ajpuN k) w v ≠ x_ac := fun h => hw ((gtVar_injective h).1 ▸ haM)
      have h2 : gtVar (ajpuN k) w v ≠ x_ca := fun h => hw ((gtVar_injective h).1 ▸ hcM)
      have h3 : gtVar (ajpuN k) w v ≠ x_bc := fun h => hw ((gtVar_injective h).1 ▸ hbM)
      have h4 : gtVar (ajpuN k) w v ≠ x_ab := fun h => hw ((gtVar_injective h).1 ▸ haM)
      dsimp only [ρ₃]; rw [assignSet_ne _ h1, assignSet_ne _ h2, assignSet_ne _ h3, assignSet_ne _ h4])
    (by dsimp only [ρ₃, x_ac]; rw [assignSet_self])
    (by dsimp only [ρ₃]; rw [assignSet_ne _ hne_ac_bc.symm, assignSet_ne _ hne_ca_bc.symm, assignSet_self])
    (fun x hx y hy hxy => by
      have hxM := List.mem_of_mem_erase (List.mem_of_mem_erase hx)
      have hyM := List.mem_of_mem_erase (List.mem_of_mem_erase hy)
      have hxb : x ≠ b := ne_of_mem_erase_nodup (hinv.M_nodup.erase a) hx
      have hxa : x ≠ a := ne_of_mem_erase_nodup hinv.M_nodup (List.mem_of_mem_erase hx)
      have hya : y ≠ a := ne_of_mem_erase_nodup hinv.M_nodup (List.mem_of_mem_erase hy)
      have h1 : gtVar (ajpuN k) x y ≠ x_ac := fun h => hxa (gtVar_injective h).1
      have h2 : gtVar (ajpuN k) x y ≠ x_ca := fun h => hya (gtVar_injective h).2
      have h3 : gtVar (ajpuN k) x y ≠ x_bc := fun h => hxb (gtVar_injective h).1
      have h4 : gtVar (ajpuN k) x y ≠ x_ab := fun h => hxa (gtVar_injective h).1
      dsimp only [ρ₃]; rw [assignSet_ne _ h1, assignSet_ne _ h2, assignSet_ne _ h3, assignSet_ne _ h4]
      exact hinv.M_free x hxM y hyM hxy)
    (fun x hx v => by
      have hxM := List.mem_of_mem_erase (List.mem_of_mem_erase hx)
      have hxb : x ≠ b := ne_of_mem_erase_nodup (hinv.M_nodup.erase a) hx
      have hxa : x ≠ a := ne_of_mem_erase_nodup hinv.M_nodup (List.mem_of_mem_erase hx)
      have h1 : gtVar (ajpuN k) x v ≠ x_ac := fun h => hxa (gtVar_injective h).1
      have h3 : gtVar (ajpuN k) x v ≠ x_bc := fun h => hxb (gtVar_injective h).1
      have h4 : gtVar (ajpuN k) x v ≠ x_ab := fun h => hxa (gtVar_injective h).1
      by_cases h2 : gtVar (ajpuN k) x v = x_ca
      · dsimp only [ρ₃]; rw [assignSet_ne _ h1, h2, assignSet_self]
        intro heq; cases heq
      · dsimp only [ρ₃]; rw [assignSet_ne _ h1, assignSet_ne _ h2, assignSet_ne _ h3, assignSet_ne _ h4]
        exact hinv.M_no_true x hxM v)

private theorem ordPoolInvExcept_beta_S4 {k : Nat} {M : List (Fin (ajpuN k))}
    {J : Fin (ajpuN k) → Fin (ajpuN k)} {ρ : PartialAssign (ajpuN k * ajpuN k)}
    (hinv : OrdPoolInv k M J ρ) {a b c : Fin (ajpuN k)}
    (haM : a ∈ M) (hbM : b ∈ M) (hcM : c ∈ M) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    let x_ab := gtVar (ajpuN k) a b
    let x_bc := gtVar (ajpuN k) b c
    let x_cb := gtVar (ajpuN k) c b
    let ρ₄ := assignSet (assignSet (assignSet ρ x_ab true) x_bc false) x_cb true
    let M₄ := (M.erase a).erase c
    let J₄ := fun v => if v = a ∨ v = c ∨ J v = a ∨ J v = c then b else J v
    OrdPoolInvExcept k M₄ J₄ b (mkElimPairs M J [a, c]) ρ₄ := by
  intro x_ab x_bc x_cb ρ₄ M₄ J₄
  have hne_cb_ab : x_cb ≠ x_ab := fun h => hac.symm (gtVar_injective h).1
  have hne_bc_ab : x_bc ≠ x_ab := fun h => hab.symm (gtVar_injective h).1
  refine ordPoolInvExcept_elimTwo hinv haM hcM hbM hab.symm hbc
    (fun w v hw => by
      have h1 : gtVar (ajpuN k) w v ≠ x_cb := fun h => hw ((gtVar_injective h).1 ▸ hcM)
      have h2 : gtVar (ajpuN k) w v ≠ x_bc := fun h => hw ((gtVar_injective h).1 ▸ hbM)
      have h3 : gtVar (ajpuN k) w v ≠ x_ab := fun h => hw ((gtVar_injective h).1 ▸ haM)
      dsimp only [ρ₄]; rw [assignSet_ne _ h1, assignSet_ne _ h2, assignSet_ne _ h3])
    (by dsimp only [ρ₄]; rw [assignSet_ne _ hne_cb_ab.symm, assignSet_ne _ hne_bc_ab.symm, assignSet_self])
    (by dsimp only [ρ₄, x_cb]; rw [assignSet_self])
    (fun x hx y hy hxy => by
      have hxM := List.mem_of_mem_erase (List.mem_of_mem_erase hx)
      have hyM := List.mem_of_mem_erase (List.mem_of_mem_erase hy)
      have hxc : x ≠ c := ne_of_mem_erase_nodup (hinv.M_nodup.erase a) hx
      have hxa : x ≠ a := ne_of_mem_erase_nodup hinv.M_nodup (List.mem_of_mem_erase hx)
      have hyc : y ≠ c := ne_of_mem_erase_nodup (hinv.M_nodup.erase a) hy
      have h1 : gtVar (ajpuN k) x y ≠ x_cb := fun h => hxc (gtVar_injective h).1
      have h2 : gtVar (ajpuN k) x y ≠ x_bc := fun h => hyc (gtVar_injective h).2
      have h3 : gtVar (ajpuN k) x y ≠ x_ab := fun h => hxa (gtVar_injective h).1
      dsimp only [ρ₄]; rw [assignSet_ne _ h1, assignSet_ne _ h2, assignSet_ne _ h3]
      exact hinv.M_free x hxM y hyM hxy)
    (fun x hx v => by
      have hxM := List.mem_of_mem_erase (List.mem_of_mem_erase hx)
      have hxc : x ≠ c := ne_of_mem_erase_nodup (hinv.M_nodup.erase a) hx
      have hxa : x ≠ a := ne_of_mem_erase_nodup hinv.M_nodup (List.mem_of_mem_erase hx)
      have h1 : gtVar (ajpuN k) x v ≠ x_cb := fun h => hxc (gtVar_injective h).1
      have h3 : gtVar (ajpuN k) x v ≠ x_ab := fun h => hxa (gtVar_injective h).1
      by_cases h2 : gtVar (ajpuN k) x v = x_bc
      · dsimp only [ρ₄]; rw [assignSet_ne _ h1, h2, assignSet_self]
        intro heq; cases heq
      · dsimp only [ρ₄]; rw [assignSet_ne _ h1, assignSet_ne _ h2, assignSet_ne _ h3]
        exact hinv.M_no_true x hxM v)

private theorem ordPoolInvExcept_beta_S5 {k : Nat} {M : List (Fin (ajpuN k))}
    {J : Fin (ajpuN k) → Fin (ajpuN k)} {ρ : PartialAssign (ajpuN k * ajpuN k)}
    (hinv : OrdPoolInv k M J ρ) {a b : Fin (ajpuN k)}
    (haM : a ∈ M) (hbM : b ∈ M) (hab : a ≠ b) :
    let x_ab := gtVar (ajpuN k) a b
    let x_ba := gtVar (ajpuN k) b a
    let ρ₅ := assignSet (assignSet ρ x_ab false) x_ba true
    let M₅ := M.erase b
    let J₅ := fun v => if v = b ∨ J v = b then a else J v
    OrdPoolInvExcept k M₅ J₅ a (mkElimPairs M J [b]) ρ₅ := by
  intro x_ab x_ba ρ₅ M₅ J₅
  refine ordPoolInvExcept_elimOne hinv hbM haM hab
    (fun w v hw => by
      have h1 : gtVar (ajpuN k) w v ≠ x_ba := fun h => hw ((gtVar_injective h).1 ▸ hbM)
      have h2 : gtVar (ajpuN k) w v ≠ x_ab := fun h => hw ((gtVar_injective h).1 ▸ haM)
      dsimp only [ρ₅]; rw [assignSet_ne _ h1, assignSet_ne _ h2])
    (by dsimp only [ρ₅, x_ba]; rw [assignSet_self])
    (fun x hx y hy hxy => by
      have hxM := List.mem_of_mem_erase hx
      have hyM := List.mem_of_mem_erase hy
      have hxb : x ≠ b := ne_of_mem_erase_nodup hinv.M_nodup hx
      have hyb : y ≠ b := ne_of_mem_erase_nodup hinv.M_nodup hy
      have h1 : gtVar (ajpuN k) x y ≠ x_ba := fun h => hxb (gtVar_injective h).1
      have h2 : gtVar (ajpuN k) x y ≠ x_ab := fun h => hyb (gtVar_injective h).2
      dsimp only [ρ₅]; rw [assignSet_ne _ h1, assignSet_ne _ h2]
      exact hinv.M_free x hxM y hyM hxy)
    (fun x hx v => by
      have hxM := List.mem_of_mem_erase hx
      have hxb : x ≠ b := ne_of_mem_erase_nodup hinv.M_nodup hx
      have h1 : gtVar (ajpuN k) x v ≠ x_ba := fun h => hxb (gtVar_injective h).1
      by_cases h2 : gtVar (ajpuN k) x v = x_ab
      · dsimp only [ρ₅]; rw [assignSet_ne _ h1, h2, assignSet_self]
        intro heq; cases heq
      · dsimp only [ρ₅]; rw [assignSet_ne _ h1, assignSet_ne _ h2]
        exact hinv.M_no_true x hxM v)

private theorem ajpuN_bounds (k : Nat) (hk : 1 ≤ k) :
    27 ≤ ajpuN k ∧ ajpuN k ≤ (ajpuN k) ^ 3 ∧ 27 * ajpuN k ≤ (ajpuN k) ^ 3 := by
  have hN : 27 ≤ ajpuN k := by dsimp only [ajpuN]; omega
  have hN2 : ajpuN k ≤ ajpuN k * ajpuN k := Nat.le_mul_self _
  have hpow : (ajpuN k) ^ 3 = (ajpuN k) * ((ajpuN k) * ajpuN k) := by
    simp [Nat.pow_succ, Nat.mul_assoc]
  have hN_pos : 0 < ajpuN k := by omega
  have h27N : 27 * ajpuN k ≤ ajpuN k * ajpuN k := Nat.mul_le_mul_right _ hN
  have hN_pow : ajpuN k ≤ (ajpuN k) ^ 3 := by
    rw [hpow, ← Nat.mul_assoc]
    exact Nat.le_trans hN2 (Nat.le_mul_of_pos_right _ hN_pos)
  have h27N_pow : 27 * ajpuN k ≤ (ajpuN k) ^ 3 := by
    rw [hpow]
    calc 27 * ajpuN k ≤ ajpuN k * ajpuN k := h27N
      _ ≤ (ajpuN k * ajpuN k) * ajpuN k := Nat.le_mul_of_pos_right _ hN_pos
      _ = ajpuN k * (ajpuN k * ajpuN k) := by ac_rfl
  exact ⟨hN, hN_pow, h27N_pow⟩

private theorem remPool_pos_of_cycNone {k : Nat} {st : PoolState k}
    {a b c : Fin (ajpuN k)} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hnone : st.cycMap (canonCyclicTriple a b c).1 (canonCyclicTriple a b c).2.1
      (canonCyclicTriple a b c).2.2 = none) : 0 < remPool st := by
  have hprops := canonCyclicTriple_props hab hbc hac
  have hmem : canonCyclicTriple a b c ∈ canonTriples k :=
    mem_canonTriples_iff.mpr ⟨hprops.1, hprops.2.1, hprops.2.2.1⟩
  exact List.countP_pos_iff.mpr ⟨canonCyclicTriple a b c, hmem, by simp [hnone]⟩

/-! ## Section 2: Collision Steps `solvePoolGamma`, `solvePoolBeta`, and `solvePool` -/

private def solvePoolGamma {k : Nat} (go : SolverFn k) (st : PoolState k)
    (M : List (Fin (ajpuN k))) (J : Fin (ajpuN k) → Fin (ajpuN k))
    (ρ : PartialAssign (ajpuN k * ajpuN k)) (hinv : OrdPoolInv k M J ρ)
    (i u j : Fin (ajpuN k)) (hiM : i ∈ M) (hu_nm : u ∉ M) (hjM : j ∈ M) (hji : j ≠ i)
    (hcm : st.cycMap (canonCyclicTriple i u j).1 (canonCyclicTriple i u j).2.1
      (canonCyclicTriple i u j).2.2 = none)
    (hr_none : ρ (ajpuRho k (canonCyclicTriple i u j).1 (canonCyclicTriple i u j).2.1
      (canonCyclicTriple i u j).2.2) = none) : PoolResult k st :=
  let hiu : i ≠ u := fun h => hu_nm (h ▸ hiM)
  let huj : u ≠ j := fun h => hu_nm (h.symm ▸ hjM)
  let rCyc := deriveCycLemma st i u j hiu huj hji.symm hcm
  have hcyc := deriveCycLemma_spec st ρ i u j hiu huj hji.symm hcm hr_none
  let st₁ := rCyc.1
  let cycIdx := rCyc.2
  let x_iu := gtVar (ajpuN k) i u
  let x_ji := gtVar (ajpuN k) j i
  let x_ij := gtVar (ajpuN k) i j
  let ρ₂ := assignSet (assignSet (assignSet ρ x_iu true) x_ji false) x_ij true
  let M₂ := M.erase i
  let J₂ := fun v => if v = i ∨ J v = i then j else J v
  let rS2 := processWList go st₁ M₂ J₂ j (mkElimPairs M J [i]) ρ₂
    (ordPoolInvExcept_gamma_S2 hinv hiM hu_nm hjM hji)
  let rS1 := go rS2.stOut M J (assignSet ρ x_iu false) (ordPoolInv_gamma_S1 hinv i hu_nm)
  let b0 := rS1.stOut.builder
  let b1 := b0.pushLeaf (gtTotClause (ajpuN k) i j) (gtTotClause_mem_ajpuGtCNF hji.symm)
  let iTot := b0.nodes.length
  have hiTot : iTot < b1.nodes.length := by simp [iTot, b1, PoolBuilder.pushLeaf]
  have hlen1 : b1.nodes.length = b0.nodes.length + 1 := by simp [b1, PoolBuilder.pushLeaf]
  have hS2_0 : rS2.idx < b0.nodes.length := Nat.lt_of_lt_of_le rS2.idx_lt (extends_len_le rS1.ext)
  have hS2_1 : rS2.idx < b1.nodes.length := by omega
  let b2 := resolveOnPivot b1 x_ij iTot rS2.idx true hiTot hS2_1
  let iR1 := b1.nodes.length
  have hiR1_2 : iR1 < b2.nodes.length := by simp [iR1, b2, resolveOnPivot_length]
  have hlen2 : b2.nodes.length = b1.nodes.length + 1 :=
    resolveOnPivot_length b1 x_ij iTot rS2.idx true hiTot hS2_1
  have hc_0 : cycIdx < b0.nodes.length :=
    Nat.lt_of_lt_of_le hcyc.2.2.2.1 (extends_len_le (PoolBuilder.extends_trans rS2.ext rS1.ext))
  have hc_2 : cycIdx < b2.nodes.length := by omega
  let b3 := resolveOnPivot b2 x_ji iR1 cycIdx false hiR1_2 hc_2
  let iR2 := b2.nodes.length
  have hiR2_3 : iR2 < b3.nodes.length := by simp [iR2, b3, resolveOnPivot_length]
  have hlen3 : b3.nodes.length = b2.nodes.length + 1 :=
    resolveOnPivot_length b2 x_ji iR1 cycIdx false hiR1_2 hc_2
  have hS1_0 : rS1.idx < b0.nodes.length := rS1.idx_lt
  have hS1_3 : rS1.idx < b3.nodes.length := by omega
  let b4 := resolveOnPivot b3 x_iu rS1.idx iR2 false hS1_3 hiR2_3
  have hlen4 : b4.nodes.length = b3.nodes.length + 1 :=
    resolveOnPivot_length b3 x_iu rS1.idx iR2 false hS1_3 hiR2_3
  have hext04 : b0.Extends b4 :=
    PoolBuilder.extends_trans (b0.pushLeaf_extends _ _)
      (PoolBuilder.extends_trans (resolveOnPivot_extends b1 x_ij iTot rS2.idx true hiTot hS2_1)
        (PoolBuilder.extends_trans (resolveOnPivot_extends b2 x_ji iR1 cycIdx false hiR1_2 hc_2)
          (resolveOnPivot_extends b3 x_iu rS1.idx iR2 false hS1_3 hiR2_3)))
  have hext_all := PoolBuilder.extends_trans hcyc.1
    (PoolBuilder.extends_trans rS2.ext (PoolBuilder.extends_trans rS1.ext hext04))
  ⟨poolStateExtendBuilder rS1.stOut b4 hext04, b3.nodes.length, hext_all,
    by dsimp only [poolStateExtendBuilder]; omega⟩

private theorem solvePoolGamma_spec {k : Nat} (hk : 1 ≤ k) (go : SolverFn k) (st : PoolState k)
    (M : List (Fin (ajpuN k))) (J : Fin (ajpuN k) → Fin (ajpuN k))
    (ρ : PartialAssign (ajpuN k * ajpuN k)) (hinv : OrdPoolInv k M J ρ)
    (hgo : ∀ (st' : PoolState k) (M' : List (Fin (ajpuN k))) (J' : Fin (ajpuN k) → Fin (ajpuN k))
      (ρ' : PartialAssign (ajpuN k * ajpuN k)) (hinv' : OrdPoolInv k M' J' ρ'),
      remPool st' ≤ remPool st - 1 → SolverValid k st' ρ' (go st' M' J' ρ' hinv'))
    (i u j : Fin (ajpuN k)) (hiM : i ∈ M) (hu_nm : u ∉ M) (hjM : j ∈ M) (hji : j ≠ i)
    (hiu_none : ρ (gtVar (ajpuN k) i u) = none)
    (huj_true : ρ (gtVar (ajpuN k) u j) = some true)
    (hcm : st.cycMap (canonCyclicTriple i u j).1 (canonCyclicTriple i u j).2.1
      (canonCyclicTriple i u j).2.2 = none)
    (hr_none : ρ (ajpuRho k (canonCyclicTriple i u j).1 (canonCyclicTriple i u j).2.1
      (canonCyclicTriple i u j).2.2) = none) :
    let res := solvePoolGamma go st M J ρ hinv i u j hiM hu_nm hjM hji hcm hr_none
    remPool res.stOut ≤ remPool st - 1 ∧ SolverValid k st ρ res := by
  have hiu : i ≠ u := fun h => hu_nm (h ▸ hiM)
  have huj : u ≠ j := fun h => hu_nm (h.symm ▸ hjM)
  have hrem_pos : 0 < remPool st := remPool_pos_of_cycNone hiu huj hji.symm hcm
  have hNb := ajpuN_bounds k hk
  dsimp only [solvePoolGamma]
  set rCyc := deriveCycLemma st i u j hiu huj hji.symm hcm
  have hcyc := deriveCycLemma_spec st ρ i u j hiu huj hji.symm hcm hr_none
  set st₁ := rCyc.1
  set cycIdx := rCyc.2
  have hrem1 : remPool st₁ ≤ remPool st - 1 := hcyc.2.2.1
  let x_iu := gtVar (ajpuN k) i u
  let x_ji := gtVar (ajpuN k) j i
  let x_ij := gtVar (ajpuN k) i j
  let ρ₂ := assignSet (assignSet (assignSet ρ x_iu true) x_ji false) x_ij true
  let M₂ := M.erase i
  let J₂ := fun v => if v = i ∨ J v = i then j else J v
  have hinv₂ := ordPoolInvExcept_gamma_S2 hinv hiM hu_nm hjM hji
  set rS2 := processWList go st₁ M₂ J₂ j (mkElimPairs M J [i]) ρ₂ hinv₂
  have hrS2 := processWList_spec go st₁
    (fun st' M' J' ρ' hinv' hrem' => hgo st' M' J' ρ' hinv' (Nat.le_trans hrem' hrem1))
    (mkElimPairs M J [i]) M₂ J₂ j ρ₂ hinv₂
  let ρ₁ := assignSet ρ x_iu false
  have hinv₁ := ordPoolInv_gamma_S1 hinv i hu_nm
  set rS1 := go rS2.stOut M J ρ₁ hinv₁
  have hrS1 := hgo rS2.stOut M J ρ₁ hinv₁ (Nat.le_trans hrS2.1 hrem1)
  let b0 := rS1.stOut.builder
  let b1 := b0.pushLeaf (gtTotClause (ajpuN k) i j) (gtTotClause_mem_ajpuGtCNF hji.symm)
  let iTot := b0.nodes.length
  have hiTot : iTot < b1.nodes.length := by simp [iTot, b1, PoolBuilder.pushLeaf]
  have hc_0 : cycIdx < b0.nodes.length := Nat.lt_of_lt_of_le hcyc.2.2.2.1
    (extends_len_le (PoolBuilder.extends_trans rS2.ext rS1.ext))
  have hS2_0 : rS2.idx < b0.nodes.length := Nat.lt_of_lt_of_le rS2.idx_lt (extends_len_le rS1.ext)
  have hS1_0 : rS1.idx < b0.nodes.length := rS1.idx_lt
  have hlen1 : b1.nodes.length = b0.nodes.length + 1 := by simp [b1, PoolBuilder.pushLeaf]
  have hS2_1 : rS2.idx < b1.nodes.length := by omega
  let b2 := resolveOnPivot b1 x_ij iTot rS2.idx true hiTot hS2_1
  let iR1 := b1.nodes.length
  have hiR1_2 : iR1 < b2.nodes.length := by simp [iR1, b2, resolveOnPivot_length]
  have hlen2 : b2.nodes.length = b0.nodes.length + 2 := by
    rw [resolveOnPivot_length, hlen1]
  have hc_2 : cycIdx < b2.nodes.length := by omega
  let b3 := resolveOnPivot b2 x_ji iR1 cycIdx false hiR1_2 hc_2
  let iR2 := b2.nodes.length
  have hiR2_3 : iR2 < b3.nodes.length := by simp [iR2, b3, resolveOnPivot_length]
  have hlen3 : b3.nodes.length = b0.nodes.length + 3 := by
    rw [resolveOnPivot_length, hlen2]
  have hS1_3 : rS1.idx < b3.nodes.length := by omega
  let b4 := resolveOnPivot b3 x_iu rS1.idx iR2 false hS1_3 hiR2_3
  have hext01 : b0.Extends b1 := b0.pushLeaf_extends _ _
  have hext12 : b1.Extends b2 := resolveOnPivot_extends b1 x_ij iTot rS2.idx true hiTot hS2_1
  have hext23 : b2.Extends b3 := resolveOnPivot_extends b2 x_ji iR1 cycIdx false hiR1_2 hc_2
  have hext34 : b3.Extends b4 := resolveOnPivot_extends b3 x_iu rS1.idx iR2 false hS1_3 hiR2_3
  have hext04 : b0.Extends b4 :=
    PoolBuilder.extends_trans hext01 (PoolBuilder.extends_trans hext12
      (PoolBuilder.extends_trans hext23 hext34))
  have hlen4 : b4.nodes.length = b0.nodes.length + 4 := by rw [resolveOnPivot_length, hlen3]
  have hne_ij_ji : x_ij ≠ x_ji := fun h => hji.symm (gtVar_injective h).1
  have hne_ij_iu : x_ij ≠ x_iu := fun h => hu_nm ((gtVar_injective h).2 ▸ hjM)
  have hne_ji_iu : x_ji ≠ x_iu := fun h => hji (gtVar_injective h).1
  have h_of_sub : ∀ {lt : Lit (ajpuN k * ajpuN k)},
      litFalsified ρ₂ lt → lt ≠ ⟨x_ij, false⟩ → lt ≠ ⟨x_ji, true⟩ → lt ≠ ⟨x_iu, false⟩ →
      litFalsified ρ lt := by
    intro lt hf h1 h2 h3
    dsimp only [litFalsified, ρ₂] at hf ⊢
    have hn1 : lt.var ≠ x_ij := fun heq => by
      rw [heq, assignSet_self] at hf
      rcases lt with ⟨lv, ls⟩; dsimp only at heq hf; subst heq
      cases ls <;> [exact h1 rfl; cases hf]
    have hn2 : lt.var ≠ x_ji := fun heq => by
      rw [assignSet_ne _ hn1, heq, assignSet_self] at hf
      rcases lt with ⟨lv, ls⟩; dsimp only at heq hf; subst heq
      cases ls <;> [cases hf; exact h2 rfl]
    have hn3 : lt.var ≠ x_iu := fun heq => by
      rw [assignSet_ne _ hn1, assignSet_ne _ hn2, heq, assignSet_self] at hf
      rcases lt with ⟨lv, ls⟩; dsimp only at heq hf; subst heq
      cases ls <;> [exact h3 rfl; cases hf]
    rwa [assignSet_ne _ hn1, assignSet_ne _ hn2, assignSet_ne _ hn3] at hf
  have hR1_cl : ∀ lt ∈ b2.clauses.getD iR1 [],
      litFalsified ρ lt ∨ lt = ⟨x_ji, true⟩ ∨ lt = ⟨x_iu, false⟩ := by
    intro lt hlt
    rcases resolveOnPivot_clause_sub b1 x_ij iTot rS2.idx true hiTot hS2_1 lt hlt with
        ⟨hlL, hneL⟩ | ⟨hlR, hneR⟩
    · rw [b0.pushLeaf_clause] at hlL
      simp only [gtTotClause, List.mem_cons, List.mem_nil_iff, or_false] at hlL
      rcases hlL with rfl | rfl
      · exact absurd rfl hneL
      · exact Or.inr (Or.inl rfl)
    · rw [PoolBuilder.clause_getD_eq_of_extends (PoolBuilder.extends_trans rS1.ext hext01) rS2.idx_lt] at hlR
      have hf := hrS2.2.2.1 lt hlR
      by_cases h2 : lt = ⟨x_ji, true⟩
      · exact Or.inr (Or.inl h2)
      · by_cases h3 : lt = ⟨x_iu, false⟩
        · exact Or.inr (Or.inr h3)
        · exact Or.inl (h_of_sub hf hneR h2 h3)
  have hR2_cl : ∀ lt ∈ b3.clauses.getD iR2 [],
      litFalsified ρ lt ∨ lt = ⟨x_iu, false⟩ := by
    intro lt hlt
    rcases resolveOnPivot_clause_sub b2 x_ji iR1 cycIdx false hiR1_2 hc_2 lt hlt with
        ⟨hlL, hneL⟩ | ⟨hlR, hneR⟩
    · rcases hR1_cl lt hlL with hf | rfl | rfl
      · exact Or.inl hf
      · exact absurd rfl hneL
      · exact Or.inr rfl
    · rw [PoolBuilder.clause_getD_eq_of_extends (PoolBuilder.extends_trans rS2.ext
          (PoolBuilder.extends_trans rS1.ext (PoolBuilder.extends_trans hext01 hext12)))
          hcyc.2.2.2.1] at hlR
      have hcl := hcyc.2.2.2.2.2.1 lt hlR
      simp only [cycClause, List.mem_cons, List.mem_nil_iff, or_false] at hcl
      rcases hcl with rfl | rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl huj_true
      · exact absurd rfl hneR
  have hsub_mem : ∀ (bExt : PoolBuilder (ajpuGtCNF k)) {poolIn : List Nat},
      b4.Extends bExt → PoolClosed bExt.nodes poolIn → st.pool ⊆ poolIn →
      b3.nodes.length ∈ poolIn → rS1.stOut.pool ⊆ poolIn := by
    intro bExt poolIn hext hcl hsub hmem
    have chRoot := resolveOnPivot_pool_child b3 bExt x_iu rS1.idx iR2 false hS1_3 hiR2_3 hext hcl hmem
    have chR2 := resolveOnPivot_pool_child b2 bExt x_ji iR1 cycIdx false hiR1_2 hc_2
      (PoolBuilder.extends_trans hext34 hext) hcl chRoot.2
    have chR1 := resolveOnPivot_pool_child b1 bExt x_ij iTot rS2.idx true hiTot hS2_1
      (PoolBuilder.extends_trans hext23 (PoolBuilder.extends_trans hext34 hext)) hcl chR2.1
    have hextCycE := PoolBuilder.extends_trans rS2.ext (PoolBuilder.extends_trans rS1.ext
      (PoolBuilder.extends_trans hext04 hext))
    have hst1_in : st₁.pool ⊆ poolIn := by
      obtain ⟨pool', hdfs', _, _, hst'⟩ := hcyc.2.2.2.2.2.2 bExt hextCycE
        (pv := []) (Nat.le_refl st₁.builder.nodes.length) hcl hsub (fun _ h => by cases h)
      have hf0 : st₁.builder.nodes.length = (st₁.builder.nodes.length - 1) + 1 :=
        (Nat.sub_add_cancel (Nat.lt_of_le_of_lt (Nat.zero_le _) hcyc.2.2.2.1)).symm
      have hsame : poolDFSCheck bExt.nodes st₁.builder.nodes.length [] poolIn cycIdx = some poolIn := by
        rw [hf0]; simp [poolDFSCheck, chR2.2]
      rw [hsame] at hdfs'
      cases hdfs'
      exact hst'
    have hst2_in : rS2.stOut.pool ⊆ poolIn :=
      hrS2.2.2.2.1 bExt (PoolBuilder.extends_trans rS1.ext (PoolBuilder.extends_trans hext04 hext))
        hcl hst1_in chR1.2
    exact hrS1.2.2.2.1 bExt (PoolBuilder.extends_trans hext04 hext) hcl hst2_in chRoot.1
  refine ⟨?_, ?_, ?_, ?_, fun bExt poolIn hext hcl hsub hmem => hsub_mem bExt hext hcl hsub hmem, ?_⟩
  · rw [remPool_extendBuilder]
    exact Nat.le_trans hrS1.1 (Nat.le_trans hrS2.1 hrem1)
  · rw [remPool_extendBuilder]
    exact Nat.le_trans hrS1.1 (Nat.le_trans hrS2.1 (Nat.le_trans hrem1 (Nat.sub_le _ _)))
  · rw [remPool_extendBuilder]
    change b4.nodes.length ≤ st.builder.nodes.length +
      8 * (ajpuN k) ^ 3 * (4 * (remPool st - remPool rS1.stOut) + 1)
    rw [hlen4]
    have hC1 : st₁.builder.nodes.length ≤ st.builder.nodes.length + 3 := hcyc.2.1
    have hC2 : rS2.stOut.builder.nodes.length ≤ st₁.builder.nodes.length +
        6 * (mkElimPairs M J [i]).length +
        8 * (ajpuN k) ^ 3 * (4 * (remPool st₁ - remPool rS2.stOut) + 1) := hrS2.2.1
    have hC3 : b0.nodes.length ≤ rS2.stOut.builder.nodes.length +
        8 * (ajpuN k) ^ 3 * (4 * (remPool rS2.stOut - remPool rS1.stOut) + 1) := hrS1.2.1
    have hPl : (mkElimPairs M J [i]).length ≤ ajpuN k := mkElimPairs_len_le M J [i]
    have hsmall : 3 + 6 * ajpuN k + 4 ≤ 8 * (ajpuN k) ^ 3 := by omega
    have h_d2 : remPool rS2.stOut ≤ remPool st₁ := hrS2.1
    have h_d1 : remPool rS1.stOut ≤ remPool rS2.stOut := hrS1.1
    have hmul : 8 * (ajpuN k) ^ 3 * (4 * (remPool st₁ - remPool rS2.stOut) + 1) +
        8 * (ajpuN k) ^ 3 * (4 * (remPool rS2.stOut - remPool rS1.stOut) + 1) +
        8 * (ajpuN k) ^ 3 ≤
        8 * (ajpuN k) ^ 3 * (4 * (remPool st - remPool rS1.stOut) + 1) := by
      have hadd : (4 * (remPool st₁ - remPool rS2.stOut) + 1) +
          (4 * (remPool rS2.stOut - remPool rS1.stOut) + 1) + 1 ≤
          4 * (remPool st - remPool rS1.stOut) + 1 := by omega
      calc _ = 8 * (ajpuN k) ^ 3 * ((4 * (remPool st₁ - remPool rS2.stOut) + 1) +
                (4 * (remPool rS2.stOut - remPool rS1.stOut) + 1) + 1) := by
              simp only [Nat.mul_add, Nat.mul_one]
        _ ≤ 8 * (ajpuN k) ^ 3 * (4 * (remPool st - remPool rS1.stOut) + 1) :=
              Nat.mul_le_mul_left _ hadd
    omega
  · intro lt hlt
    dsimp only [poolStateExtendBuilder] at hlt
    rcases resolveOnPivot_clause_sub b3 x_iu rS1.idx iR2 false hS1_3 hiR2_3 lt hlt with
        ⟨hlL, hneL⟩ | ⟨hlR, hneR⟩
    · rw [PoolBuilder.clause_getD_eq_of_extends (PoolBuilder.extends_trans hext01
          (PoolBuilder.extends_trans hext12 hext23)) hS1_0] at hlL
      have hf := hrS1.2.2.1 lt hlL
      have hn_iu : lt.var ≠ x_iu := fun heq => by
        dsimp only [litFalsified, ρ₁] at hf
        rw [heq, assignSet_self] at hf
        rcases lt with ⟨lv, ls⟩; dsimp only at heq hf; subst heq
        cases ls <;> [cases hf; exact hneL rfl]
      dsimp only [litFalsified, ρ₁] at hf ⊢
      rwa [assignSet_ne ρ hn_iu] at hf
    · rcases hR2_cl lt hlR with hf | rfl
      · exact hf
      · exact absurd rfl hneR
  · intro bExt hextExt fuel0 pv poolIn hfuel hclN hsub hpv
    have hnin_iu : x_iu ∉ pv := fun h => hpv x_iu h hiu_none
    have hnin_ji : x_ji ∉ x_iu :: pv := fun h => by
      rcases List.mem_cons.mp h with heq | hmem
      · exact hji (gtVar_injective heq).1
      · exact hpv x_ji hmem (hinv.M_free j hjM i hiM hji)
    have hnin_ij : x_ij ∉ x_ji :: x_iu :: pv := fun h => by
      rcases List.mem_cons.mp h with heq | h1
      · exact hji.symm (gtVar_injective heq).1
      · rcases List.mem_cons.mp h1 with heq | hmem
        · exact hu_nm ((gtVar_injective heq).2 ▸ hjM)
        · exact hpv x_ij hmem (hinv.M_free i hiM j hjM hji.symm)
    have hfuel3 : b3.nodes.length + 1 ≤ fuel0 := by
      change b4.nodes.length ≤ fuel0 at hfuel
      rw [hlen4] at hfuel
      omega
    exact resolveOnPivot_dfs_with b3 x_iu rS1.idx iR2 false hS1_3 hiR2_3 bExt hextExt
      hfuel3 hnin_iu hclN
      (P := fun p => rS2.stOut.pool ⊆ p) (Q := fun p => rS1.stOut.pool ⊆ p)
      (fun hmem => hsub_mem bExt hextExt hclN hsub hmem)
      (fun _ => by
        have hfuel2 : b2.nodes.length + 1 ≤ fuel0 - 1 := by omega
        exact resolveOnPivot_dfs_with b2 x_ji iR1 cycIdx false hiR1_2 hc_2 bExt
          (PoolBuilder.extends_trans hext34 hextExt) hfuel2 hnin_ji hclN
          (P := fun p => st₁.pool ⊆ p) (Q := fun p => rS2.stOut.pool ⊆ p)
          (fun hmem2 => by
            have hchR2 := resolveOnPivot_pool_child b2 bExt x_ji iR1 cycIdx false hiR1_2 hc_2
              (PoolBuilder.extends_trans hext34 hextExt) hclN hmem2
            obtain ⟨poolC, hdfsC, hclC, hsubC, hst1C⟩ :=
              hcyc.2.2.2.2.2.2 bExt (PoolBuilder.extends_trans rS2.ext
                (PoolBuilder.extends_trans rS1.ext (PoolBuilder.extends_trans hext04 hextExt)))
                (pv := []) (Nat.le_refl st₁.builder.nodes.length)
                hclN hsub (fun _ h => by cases h)
            have hsub_pool1 : poolC = poolIn := by
              have hf0 : st₁.builder.nodes.length = (st₁.builder.nodes.length - 1) + 1 :=
                (Nat.sub_add_cancel (Nat.lt_of_le_of_lt (Nat.zero_le _) hcyc.2.2.2.1)).symm
              have hsame : poolDFSCheck bExt.nodes st₁.builder.nodes.length []
                  poolIn cycIdx = some poolIn := by
                rw [hf0]; simp [poolDFSCheck, hchR2.2]
              rw [hsame] at hdfsC; cases hdfsC; rfl
            have hr2_ext := PoolBuilder.extends_trans hext23 (PoolBuilder.extends_trans hext34 hextExt)
            have hchR1 := resolveOnPivot_pool_child b1 bExt x_ij iTot rS2.idx true hiTot hS2_1
              hr2_ext hclN hchR2.1
            exact hrS2.2.2.2.1 bExt (PoolBuilder.extends_trans rS1.ext
              (PoolBuilder.extends_trans hext04 hextExt)) hclN (hsub_pool1 ▸ hst1C) hchR1.2)
          (fun _ => by
            have h_c0 : st₁.builder.nodes.length ≤ b0.nodes.length :=
              extends_len_le (PoolBuilder.extends_trans rS2.ext rS1.ext)
            have hle_cyc : st₁.builder.nodes.length ≤ fuel0 - 1 - 1 := by omega
            exact hcyc.2.2.2.2.2.2 bExt (PoolBuilder.extends_trans rS2.ext
              (PoolBuilder.extends_trans rS1.ext (PoolBuilder.extends_trans hext04 hextExt)))
              (fuel := fuel0 - 1 - 1) (pv := x_ji :: x_iu :: pv)
              hle_cyc hclN hsub (fun v hv => by
                rcases List.mem_cons.mp hv with rfl | h1
                · exact Or.inr (Or.inr (Or.inl rfl))
                · rcases List.mem_cons.mp h1 with rfl | hmem
                  · exact Or.inl rfl
                  · exact Or.inr (Or.inr (Or.inr (hpv v hmem)))))
          (fun poolC hclC _ hst1C => by
            show ∃ pool2,
              poolDFSCheck bExt.nodes (fuel0 - 1 - 1) (x_ji :: x_iu :: pv) poolC b1.nodes.length =
                some pool2 ∧
              PoolClosed bExt.nodes pool2 ∧ poolC ⊆ pool2 ∧ rS2.stOut.pool ⊆ pool2
            have hfuel1 : b1.nodes.length + 1 ≤ fuel0 - 1 - 1 := by omega
            exact resolveOnPivot_dfs_with b1 x_ij iTot rS2.idx true hiTot hS2_1 bExt
              (PoolBuilder.extends_trans hext23 (PoolBuilder.extends_trans hext34 hextExt))
              hfuel1 hnin_ij hclC
              (P := fun p => st₁.pool ⊆ p) (Q := fun p => rS2.stOut.pool ⊆ p)
              (fun hmem1 => by
                have hch1 := resolveOnPivot_pool_child b1 bExt x_ij iTot rS2.idx true hiTot hS2_1
                  (PoolBuilder.extends_trans hext23 (PoolBuilder.extends_trans hext34 hextExt))
                  hclC hmem1
                exact hrS2.2.2.2.1 bExt (PoolBuilder.extends_trans rS1.ext
                  (PoolBuilder.extends_trans hext04 hextExt)) hclC hst1C hch1.2)
              (fun _ => by
                try dsimp only
                obtain ⟨poolT, hdfsT, hclT, hsubT⟩ :=
                  leafPair_dfs b0 b1 bExt _ _ rfl
                    (PoolBuilder.extends_trans hext12 (PoolBuilder.extends_trans hext23
                      (PoolBuilder.extends_trans hext34 hextExt)))
                    iTot rfl (fuel := fuel0 - 1 - 1 - 1) (by omega) hclC
                exact ⟨poolT, hdfsT, hclT, hsubT, fun x hx => hsubT (hst1C hx)⟩)
              (fun poolT hclT _ hst1T => by
                try dsimp only
                have h_s2 : rS2.stOut.builder.nodes.length ≤ b0.nodes.length := extends_len_le rS1.ext
                have hle_s2 : rS2.stOut.builder.nodes.length ≤ fuel0 - 1 - 1 - 1 := by omega
                exact hrS2.2.2.2.2 bExt (PoolBuilder.extends_trans rS1.ext
                  (PoolBuilder.extends_trans hext04 hextExt)) hle_s2 hclT hst1T (fun v hv => by
                    rcases List.mem_cons.mp hv with rfl | h1
                    · simp [ρ₂, assignSet_self]
                    · rcases List.mem_cons.mp h1 with rfl | h2
                      · simp [ρ₂, assignSet_ne _ hne_ij_ji.symm, assignSet_self]
                      · rcases List.mem_cons.mp h2 with rfl | hmem
                        · simp [ρ₂, assignSet_ne _ hne_ij_iu.symm,
                            assignSet_ne _ hne_ji_iu.symm, assignSet_self]
                        · have hv1 : v ≠ x_ij := fun heq => hpv v hmem
                            (heq ▸ hinv.M_free i hiM j hjM hji.symm)
                          have hv2 : v ≠ x_ji := fun heq => hpv v hmem
                            (heq ▸ hinv.M_free j hjM i hiM hji)
                          have hv3 : v ≠ x_iu := fun heq => hpv v hmem
                            (heq ▸ hiu_none)
                          simp only [ρ₂, assignSet_ne _ hv1, assignSet_ne _ hv2, assignSet_ne _ hv3]
                          exact hpv v hmem))
              (fun _ hq x hx => List.mem_cons_of_mem _ (hq hx)))
          (fun _ hq x hx => List.mem_cons_of_mem _ (hq hx)))
      (fun poolR2 hclR2 _ hr2_pool => by
        have h_s1 : rS1.stOut.builder.nodes.length = b0.nodes.length := rfl
        have hle_s1 : rS1.stOut.builder.nodes.length ≤ fuel0 - 1 := by omega
        exact hrS1.2.2.2.2 bExt (PoolBuilder.extends_trans hext04 hextExt) hle_s1 hclR2
          hr2_pool (fun v hv => by
            rcases List.mem_cons.mp hv with rfl | hmem
            · simp [ρ₁, assignSet_self]
            · have hv1 : v ≠ x_iu := fun heq => hpv v hmem (heq ▸ hiu_none)
              dsimp only [ρ₁]; rw [assignSet_ne ρ hv1]; exact hpv v hmem))
      (fun _ hq x hx => List.mem_cons_of_mem _ (hq hx))

private structure BetaNodes {k : Nat} (a b c : Fin (ajpuN k))
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (b0 : PoolBuilder (ajpuGtCNF k)) (cycIdx i3 i4 i5 : Nat) where
  b1 : PoolBuilder (ajpuGtCNF k)
  b2 : PoolBuilder (ajpuGtCNF k)
  b3 : PoolBuilder (ajpuGtCNF k)
  b4 : PoolBuilder (ajpuGtCNF k)
  b5 : PoolBuilder (ajpuGtCNF k)
  b6 : PoolBuilder (ajpuGtCNF k)
  b7 : PoolBuilder (ajpuGtCNF k)
  b8 : PoolBuilder (ajpuGtCNF k)
  b9 : PoolBuilder (ajpuGtCNF k)
  hext01 : b0.Extends b1
  hext12 : b1.Extends b2
  hext23 : b2.Extends b3
  hext03 : b0.Extends b3
  hext34 : b3.Extends b4
  hext45 : b4.Extends b5
  hext56 : b5.Extends b6
  hext36 : b3.Extends b6
  hext67 : b6.Extends b7
  hext78 : b7.Extends b8
  hext89 : b8.Extends b9
  hext69 : b6.Extends b9
  hext09 : b0.Extends b9
  hlen1 : b1.nodes.length = b0.nodes.length + 1
  hlen2 : b2.nodes.length = b0.nodes.length + 2
  hlen3 : b3.nodes.length = b0.nodes.length + 3
  hlen4 : b4.nodes.length = b0.nodes.length + 4
  hlen5 : b5.nodes.length = b0.nodes.length + 5
  hlen6 : b6.nodes.length = b0.nodes.length + 6
  hlen7 : b7.nodes.length = b0.nodes.length + 7
  hlen8 : b8.nodes.length = b0.nodes.length + 8
  hlen9 : b9.nodes.length = b0.nodes.length + 9
  hTac_1 : b0.nodes.length < b1.nodes.length
  h3_1 : i3 < b1.nodes.length
  hc_2 : cycIdx < b2.nodes.length
  hiRs3_2 : b1.nodes.length < b2.nodes.length
  hTcb_4 : b3.nodes.length < b4.nodes.length
  h4_4 : i4 < b4.nodes.length
  hiRs4_5 : b4.nodes.length < b5.nodes.length
  hiRca_5 : b2.nodes.length < b5.nodes.length
  hTba_7 : b6.nodes.length < b7.nodes.length
  h5_7 : i5 < b7.nodes.length
  hiRs5_8 : b7.nodes.length < b8.nodes.length
  hiRbc_8 : b5.nodes.length < b8.nodes.length
  b1_eq : b1 = b0.pushLeaf (gtTotClause (ajpuN k) a c) (gtTotClause_mem_ajpuGtCNF hac)
  b2_eq : b2 = resolveOnPivot b1 (gtVar (ajpuN k) a c) b0.nodes.length i3 true hTac_1 h3_1
  b3_eq : b3 = resolveOnPivot b2 (gtVar (ajpuN k) c a) b1.nodes.length cycIdx false hiRs3_2 hc_2
  b4_eq : b4 = b3.pushLeaf (gtTotClause (ajpuN k) c b) (gtTotClause_mem_ajpuGtCNF hbc.symm)
  b5_eq : b5 = resolveOnPivot b4 (gtVar (ajpuN k) c b) b3.nodes.length i4 true hTcb_4 h4_4
  b6_eq : b6 = resolveOnPivot b5 (gtVar (ajpuN k) b c) b4.nodes.length b2.nodes.length false hiRs4_5 hiRca_5
  b7_eq : b7 = b6.pushLeaf (gtTotClause (ajpuN k) b a) (gtTotClause_mem_ajpuGtCNF hab.symm)
  b8_eq : b8 = resolveOnPivot b7 (gtVar (ajpuN k) b a) b6.nodes.length i5 true hTba_7 h5_7
  b9_eq : b9 = resolveOnPivot b8 (gtVar (ajpuN k) a b) b7.nodes.length b5.nodes.length false hiRs5_8 hiRbc_8

private def mkBetaNodes {k : Nat} (a b c : Fin (ajpuN k))
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (b0 : PoolBuilder (ajpuGtCNF k)) (cycIdx i3 i4 i5 : Nat)
    (hc_0 : cycIdx < b0.nodes.length) (h3_0 : i3 < b0.nodes.length)
    (h4_0 : i4 < b0.nodes.length) (h5_0 : i5 < b0.nodes.length) :
    BetaNodes a b c hab hbc hac b0 cycIdx i3 i4 i5 :=
  let b1 := b0.pushLeaf (gtTotClause (ajpuN k) a c) (gtTotClause_mem_ajpuGtCNF hac)
  have hTac_1 : b0.nodes.length < b1.nodes.length := by simp [b1, PoolBuilder.pushLeaf]
  have hlen1 : b1.nodes.length = b0.nodes.length + 1 := by simp [b1, PoolBuilder.pushLeaf]
  have h3_1 : i3 < b1.nodes.length := by omega
  let b2 := resolveOnPivot b1 (gtVar (ajpuN k) a c) b0.nodes.length i3 true hTac_1 h3_1
  have hiRs3_2 : b1.nodes.length < b2.nodes.length := by simp [b2, resolveOnPivot_length]
  have hlen2 : b2.nodes.length = b0.nodes.length + 2 := by rw [resolveOnPivot_length, hlen1]
  have hc_2 : cycIdx < b2.nodes.length := by omega
  let b3 := resolveOnPivot b2 (gtVar (ajpuN k) c a) b1.nodes.length cycIdx false hiRs3_2 hc_2
  have hlen3 : b3.nodes.length = b0.nodes.length + 3 := by rw [resolveOnPivot_length, hlen2]
  let b4 := b3.pushLeaf (gtTotClause (ajpuN k) c b) (gtTotClause_mem_ajpuGtCNF hbc.symm)
  have hTcb_4 : b3.nodes.length < b4.nodes.length := by simp [b4, PoolBuilder.pushLeaf]
  have hlen4 : b4.nodes.length = b0.nodes.length + 4 := by simp [b4, PoolBuilder.pushLeaf, hlen3]
  have h4_4 : i4 < b4.nodes.length := by omega
  let b5 := resolveOnPivot b4 (gtVar (ajpuN k) c b) b3.nodes.length i4 true hTcb_4 h4_4
  have hiRs4_5 : b4.nodes.length < b5.nodes.length := by simp [b5, resolveOnPivot_length]
  have hlen5 : b5.nodes.length = b0.nodes.length + 5 := by rw [resolveOnPivot_length, hlen4]
  have hiRca_5 : b2.nodes.length < b5.nodes.length := by omega
  let b6 := resolveOnPivot b5 (gtVar (ajpuN k) b c) b4.nodes.length b2.nodes.length false hiRs4_5 hiRca_5
  have hlen6 : b6.nodes.length = b0.nodes.length + 6 := by rw [resolveOnPivot_length, hlen5]
  let b7 := b6.pushLeaf (gtTotClause (ajpuN k) b a) (gtTotClause_mem_ajpuGtCNF hab.symm)
  have hTba_7 : b6.nodes.length < b7.nodes.length := by simp [b7, PoolBuilder.pushLeaf]
  have hlen7 : b7.nodes.length = b0.nodes.length + 7 := by simp [b7, PoolBuilder.pushLeaf, hlen6]
  have h5_7 : i5 < b7.nodes.length := by omega
  let b8 := resolveOnPivot b7 (gtVar (ajpuN k) b a) b6.nodes.length i5 true hTba_7 h5_7
  have hiRs5_8 : b7.nodes.length < b8.nodes.length := by simp [b8, resolveOnPivot_length]
  have hlen8 : b8.nodes.length = b0.nodes.length + 8 := by rw [resolveOnPivot_length, hlen7]
  have hiRbc_8 : b5.nodes.length < b8.nodes.length := by omega
  let b9 := resolveOnPivot b8 (gtVar (ajpuN k) a b) b7.nodes.length b5.nodes.length false hiRs5_8 hiRbc_8
  have hlen9 : b9.nodes.length = b0.nodes.length + 9 := by rw [resolveOnPivot_length, hlen8]
  have hext01 : b0.Extends b1 := b0.pushLeaf_extends _ _
  have hext12 : b1.Extends b2 := resolveOnPivot_extends _ _ _ _ _ _ _
  have hext23 : b2.Extends b3 := resolveOnPivot_extends _ _ _ _ _ _ _
  have hext03 : b0.Extends b3 := PoolBuilder.extends_trans hext01 (PoolBuilder.extends_trans hext12 hext23)
  have hext34 : b3.Extends b4 := b3.pushLeaf_extends _ _
  have hext45 : b4.Extends b5 := resolveOnPivot_extends _ _ _ _ _ _ _
  have hext56 : b5.Extends b6 := resolveOnPivot_extends _ _ _ _ _ _ _
  have hext36 : b3.Extends b6 := PoolBuilder.extends_trans hext34 (PoolBuilder.extends_trans hext45 hext56)
  have hext67 : b6.Extends b7 := b6.pushLeaf_extends _ _
  have hext78 : b7.Extends b8 := resolveOnPivot_extends _ _ _ _ _ _ _
  have hext89 : b8.Extends b9 := resolveOnPivot_extends _ _ _ _ _ _ _
  have hext69 : b6.Extends b9 := PoolBuilder.extends_trans hext67 (PoolBuilder.extends_trans hext78 hext89)
  have hext09 : b0.Extends b9 := PoolBuilder.extends_trans hext03 (PoolBuilder.extends_trans hext36 hext69)
  ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9,
   hext01, hext12, hext23, hext03, hext34, hext45, hext56, hext36, hext67, hext78, hext89, hext69, hext09,
   hlen1, hlen2, hlen3, hlen4, hlen5, hlen6, hlen7, hlen8, hlen9,
   hTac_1, h3_1, hc_2, hiRs3_2, hTcb_4, h4_4, hiRs4_5, hiRca_5, hTba_7, h5_7, hiRs5_8, hiRbc_8,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private def solvePoolBeta {k : Nat} (go : SolverFn k) (st : PoolState k)
    (M : List (Fin (ajpuN k))) (J : Fin (ajpuN k) → Fin (ajpuN k))
    (ρ : PartialAssign (ajpuN k * ajpuN k)) (hinv : OrdPoolInv k M J ρ)
    (a b c : Fin (ajpuN k)) (haM : a ∈ M) (hbM : b ∈ M) (hcM : c ∈ M)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hcm : st.cycMap (canonCyclicTriple a b c).1 (canonCyclicTriple a b c).2.1
      (canonCyclicTriple a b c).2.2 = none)
    (_hr_none : ρ (ajpuRho k (canonCyclicTriple a b c).1 (canonCyclicTriple a b c).2.1
      (canonCyclicTriple a b c).2.2) = none) : PoolResult k st :=
  let rCyc := deriveCycLemma st a b c hab hbc hac hcm
  have hcyc := deriveCycLemma_spec st ρ a b c hab hbc hac hcm _hr_none
  let st₁ := rCyc.1
  let cycIdx := rCyc.2
  let x_ab := gtVar (ajpuN k) a b
  let x_bc := gtVar (ajpuN k) b c
  let x_ca := gtVar (ajpuN k) c a
  let x_ac := gtVar (ajpuN k) a c
  let x_cb := gtVar (ajpuN k) c b
  let x_ba := gtVar (ajpuN k) b a
  let ρ₃ := assignSet (assignSet (assignSet (assignSet ρ x_ab true) x_bc true) x_ca false) x_ac true
  let M₃ := (M.erase a).erase b
  let J₃ := fun v => if v = a ∨ v = b ∨ J v = a ∨ J v = b then c else J v
  let rS3 := processWList go st₁ M₃ J₃ c (mkElimPairs M J [a, b]) ρ₃
    (ordPoolInvExcept_beta_S3 hinv haM hbM hcM hab hbc hac)
  let ρ₄ := assignSet (assignSet (assignSet ρ x_ab true) x_bc false) x_cb true
  let M₄ := (M.erase a).erase c
  let J₄ := fun v => if v = a ∨ v = c ∨ J v = a ∨ J v = c then b else J v
  let rS4 := processWList go rS3.stOut M₄ J₄ b (mkElimPairs M J [a, c]) ρ₄
    (ordPoolInvExcept_beta_S4 hinv haM hbM hcM hab hbc hac)
  let ρ₅ := assignSet (assignSet ρ x_ab false) x_ba true
  let M₅ := M.erase b
  let J₅ := fun v => if v = b ∨ J v = b then a else J v
  let rS5 := processWList go rS4.stOut M₅ J₅ a (mkElimPairs M J [b]) ρ₅
    (ordPoolInvExcept_beta_S5 hinv haM hbM hab)
  let b0 := rS5.stOut.builder
  have hc_0 : cycIdx < b0.nodes.length := Nat.lt_of_lt_of_le hcyc.2.2.2.1
    (extends_len_le (PoolBuilder.extends_trans rS3.ext (PoolBuilder.extends_trans rS4.ext rS5.ext)))
  have hS3_0 : rS3.idx < b0.nodes.length := Nat.lt_of_lt_of_le rS3.idx_lt
    (extends_len_le (PoolBuilder.extends_trans rS4.ext rS5.ext))
  have hS4_0 : rS4.idx < b0.nodes.length := Nat.lt_of_lt_of_le rS4.idx_lt (extends_len_le rS5.ext)
  have hS5_0 : rS5.idx < b0.nodes.length := rS5.idx_lt
  let bn := mkBetaNodes a b c hab hbc hac b0 cycIdx rS3.idx rS4.idx rS5.idx hc_0 hS3_0 hS4_0 hS5_0
  have hext_all := PoolBuilder.extends_trans hcyc.1
    (PoolBuilder.extends_trans rS3.ext (PoolBuilder.extends_trans rS4.ext
      (PoolBuilder.extends_trans rS5.ext bn.hext09)))
  ⟨poolStateExtendBuilder rS5.stOut bn.b9 bn.hext09, bn.b8.nodes.length, hext_all,
    by dsimp only [poolStateExtendBuilder]; have h8 := bn.hlen8; have h9 := bn.hlen9; omega⟩

private theorem solvePoolBeta_clauses {k : Nat} (go : SolverFn k) (st : PoolState k)
    (M : List (Fin (ajpuN k))) (J : Fin (ajpuN k) → Fin (ajpuN k))
    (ρ : PartialAssign (ajpuN k * ajpuN k)) (hinv : OrdPoolInv k M J ρ)
    (hgo : ∀ (st' : PoolState k) (M' : List (Fin (ajpuN k))) (J' : Fin (ajpuN k) → Fin (ajpuN k))
      (ρ' : PartialAssign (ajpuN k * ajpuN k)) (hinv' : OrdPoolInv k M' J' ρ'),
      remPool st' ≤ remPool st - 1 → SolverValid k st' ρ' (go st' M' J' ρ' hinv'))
    (a b c : Fin (ajpuN k)) (haM : a ∈ M) (hbM : b ∈ M) (hcM : c ∈ M)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hcm : st.cycMap (canonCyclicTriple a b c).1 (canonCyclicTriple a b c).2.1
      (canonCyclicTriple a b c).2.2 = none)
    (hr_none : ρ (ajpuRho k (canonCyclicTriple a b c).1 (canonCyclicTriple a b c).2.1
      (canonCyclicTriple a b c).2.2) = none) :
    let res := solvePoolBeta go st M J ρ hinv a b c haM hbM hcM hab hbc hac hcm hr_none
    (∀ lt ∈ res.stOut.builder.clauses.getD res.idx [], litFalsified ρ lt) ∧
    (∀ (bExt : PoolBuilder (ajpuGtCNF k)) {poolIn : List Nat},
      res.stOut.builder.Extends bExt → PoolClosed bExt.nodes poolIn → st.pool ⊆ poolIn →
      res.idx ∈ poolIn → res.stOut.pool ⊆ poolIn) := by
  dsimp only [solvePoolBeta]
  set rCyc := deriveCycLemma st a b c hab hbc hac hcm
  have hcyc := deriveCycLemma_spec st ρ a b c hab hbc hac hcm hr_none
  set st₁ := rCyc.1
  set cycIdx := rCyc.2
  have hrem1 : remPool st₁ ≤ remPool st - 1 := hcyc.2.2.1
  let x_ab := gtVar (ajpuN k) a b
  let x_bc := gtVar (ajpuN k) b c
  let x_ca := gtVar (ajpuN k) c a
  let x_ac := gtVar (ajpuN k) a c
  let x_cb := gtVar (ajpuN k) c b
  let x_ba := gtVar (ajpuN k) b a
  let ρ₃ := assignSet (assignSet (assignSet (assignSet ρ x_ab true) x_bc true) x_ca false) x_ac true
  let M₃ := (M.erase a).erase b
  let J₃ := fun v => if v = a ∨ v = b ∨ J v = a ∨ J v = b then c else J v
  set rS3 := processWList go st₁ M₃ J₃ c (mkElimPairs M J [a, b]) ρ₃
    (ordPoolInvExcept_beta_S3 hinv haM hbM hcM hab hbc hac)
  have hrS3 := processWList_spec go st₁
    (fun st' M' J' ρ' hinv' hrem' => hgo st' M' J' ρ' hinv' (Nat.le_trans hrem' hrem1))
    (mkElimPairs M J [a, b]) M₃ J₃ c ρ₃
    (ordPoolInvExcept_beta_S3 hinv haM hbM hcM hab hbc hac)
  have hrem3 : remPool rS3.stOut ≤ remPool st - 1 := Nat.le_trans hrS3.1 hrem1
  let ρ₄ := assignSet (assignSet (assignSet ρ x_ab true) x_bc false) x_cb true
  let M₄ := (M.erase a).erase c
  let J₄ := fun v => if v = a ∨ v = c ∨ J v = a ∨ J v = c then b else J v
  set rS4 := processWList go rS3.stOut M₄ J₄ b (mkElimPairs M J [a, c]) ρ₄
    (ordPoolInvExcept_beta_S4 hinv haM hbM hcM hab hbc hac)
  have hrS4 := processWList_spec go rS3.stOut
    (fun st' M' J' ρ' hinv' hrem' => hgo st' M' J' ρ' hinv' (Nat.le_trans hrem' hrem3))
    (mkElimPairs M J [a, c]) M₄ J₄ b ρ₄
    (ordPoolInvExcept_beta_S4 hinv haM hbM hcM hab hbc hac)
  let ρ₅ := assignSet (assignSet ρ x_ab false) x_ba true
  let M₅ := M.erase b
  let J₅ := fun v => if v = b ∨ J v = b then a else J v
  set rS5 := processWList go rS4.stOut M₅ J₅ a (mkElimPairs M J [b]) ρ₅
    (ordPoolInvExcept_beta_S5 hinv haM hbM hab)
  have hrS5 := processWList_spec go rS4.stOut
    (fun st' M' J' ρ' hinv' hrem' => hgo st' M' J' ρ' hinv' (Nat.le_trans hrem' (Nat.le_trans hrS4.1 hrem3)))
    (mkElimPairs M J [b]) M₅ J₅ a ρ₅
    (ordPoolInvExcept_beta_S5 hinv haM hbM hab)
  let b0 := rS5.stOut.builder
  have hc_0 : cycIdx < b0.nodes.length := Nat.lt_of_lt_of_le hcyc.2.2.2.1
    (extends_len_le (PoolBuilder.extends_trans rS3.ext (PoolBuilder.extends_trans rS4.ext rS5.ext)))
  have hS3_0 : rS3.idx < b0.nodes.length := Nat.lt_of_lt_of_le rS3.idx_lt
    (extends_len_le (PoolBuilder.extends_trans rS4.ext rS5.ext))
  have hS4_0 : rS4.idx < b0.nodes.length := Nat.lt_of_lt_of_le rS4.idx_lt (extends_len_le rS5.ext)
  have hS5_0 : rS5.idx < b0.nodes.length := rS5.idx_lt
  set bn := mkBetaNodes a b c hab hbc hac b0 cycIdx rS3.idx rS4.idx rS5.idx hc_0 hS3_0 hS4_0 hS5_0
  have hRs3_cl : ∀ lt ∈ bn.b2.clauses.getD bn.b1.nodes.length [],
      litFalsified ρ lt ∨ lt = ⟨x_ca, true⟩ ∨ lt = ⟨x_bc, false⟩ ∨ lt = ⟨x_ab, false⟩ := by
    intro lt hlt
    rw [bn.b2_eq] at hlt
    rcases resolveOnPivot_clause_sub bn.b1 x_ac b0.nodes.length rS3.idx true bn.hTac_1 bn.h3_1 lt hlt with
        ⟨hlL, hneL⟩ | ⟨hlR, hneR⟩
    · rw [bn.b1_eq, b0.pushLeaf_clause] at hlL
      simp only [gtTotClause, List.mem_cons, List.mem_nil_iff, or_false] at hlL
      rcases hlL with rfl | rfl
      · exact absurd rfl hneL
      · exact Or.inr (Or.inl rfl)
    · rw [PoolBuilder.clause_getD_eq_of_extends
          (PoolBuilder.extends_trans rS4.ext (PoolBuilder.extends_trans rS5.ext bn.hext01)) rS3.idx_lt] at hlR
      have hf := hrS3.2.2.1 lt hlR
      by_cases hca : lt = ⟨x_ca, true⟩
      · exact Or.inr (Or.inl hca)
      · by_cases hbc' : lt = ⟨x_bc, false⟩
        · exact Or.inr (Or.inr (Or.inl hbc'))
        · by_cases hab' : lt = ⟨x_ab, false⟩
          · exact Or.inr (Or.inr (Or.inr hab'))
          · refine Or.inl ?_
            dsimp only [litFalsified, ρ₃] at hf ⊢
            have hn1 : lt.var ≠ x_ac := fun heq => by
              rw [heq, assignSet_self] at hf
              rcases lt with ⟨lv, ls⟩; dsimp only at heq hf; subst heq
              cases ls <;> [exact hneR rfl; cases hf]
            have hn2 : lt.var ≠ x_ca := fun heq => by
              rw [assignSet_ne _ hn1, heq, assignSet_self] at hf
              rcases lt with ⟨lv, ls⟩; dsimp only at heq hf; subst heq
              cases ls <;> [cases hf; exact hca rfl]
            have hn3 : lt.var ≠ x_bc := fun heq => by
              rw [assignSet_ne _ hn1, assignSet_ne _ hn2, heq, assignSet_self] at hf
              rcases lt with ⟨lv, ls⟩; dsimp only at heq hf; subst heq
              cases ls <;> [exact hbc' rfl; cases hf]
            have hn4 : lt.var ≠ x_ab := fun heq => by
              rw [assignSet_ne _ hn1, assignSet_ne _ hn2, assignSet_ne _ hn3, heq, assignSet_self] at hf
              rcases lt with ⟨lv, ls⟩; dsimp only at heq hf; subst heq
              cases ls <;> [exact hab' rfl; cases hf]
            rwa [assignSet_ne _ hn1, assignSet_ne _ hn2, assignSet_ne _ hn3, assignSet_ne _ hn4] at hf
  have hRca_cl : ∀ lt ∈ bn.b3.clauses.getD bn.b2.nodes.length [],
      litFalsified ρ lt ∨ lt = ⟨x_bc, false⟩ ∨ lt = ⟨x_ab, false⟩ := by
    intro lt hlt
    rw [bn.b3_eq] at hlt
    rcases resolveOnPivot_clause_sub bn.b2 x_ca bn.b1.nodes.length cycIdx false
        bn.hiRs3_2 bn.hc_2 lt hlt with ⟨hlL, hneL⟩ | ⟨hlR, hneR⟩
    · rcases hRs3_cl lt hlL with hf | rfl | rfl | rfl
      · exact Or.inl hf
      · exact absurd rfl hneL
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rw [PoolBuilder.clause_getD_eq_of_extends (PoolBuilder.extends_trans rS3.ext
          (PoolBuilder.extends_trans rS4.ext (PoolBuilder.extends_trans rS5.ext
            (PoolBuilder.extends_trans bn.hext01 bn.hext12)))) hcyc.2.2.2.1] at hlR
      have hcl := hcyc.2.2.2.2.2.1 lt hlR
      simp only [cycClause, List.mem_cons, List.mem_nil_iff, or_false] at hcl
      rcases hcl with rfl | rfl | rfl
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl rfl)
      · exact absurd rfl hneR
  have hRs4_cl : ∀ lt ∈ bn.b5.clauses.getD bn.b4.nodes.length [],
      litFalsified ρ lt ∨ lt = ⟨x_bc, true⟩ ∨ lt = ⟨x_ab, false⟩ := by
    intro lt hlt
    rw [bn.b5_eq] at hlt
    rcases resolveOnPivot_clause_sub bn.b4 x_cb bn.b3.nodes.length rS4.idx true
        bn.hTcb_4 bn.h4_4 lt hlt with ⟨hlL, hneL⟩ | ⟨hlR, hneR⟩
    · rw [bn.b4_eq, bn.b3.pushLeaf_clause] at hlL
      simp only [gtTotClause, List.mem_cons, List.mem_nil_iff, or_false] at hlL
      rcases hlL with rfl | rfl
      · exact absurd rfl hneL
      · exact Or.inr (Or.inl rfl)
    · rw [PoolBuilder.clause_getD_eq_of_extends
          (PoolBuilder.extends_trans rS5.ext (PoolBuilder.extends_trans bn.hext03 bn.hext34)) rS4.idx_lt] at hlR
      have hf := hrS4.2.2.1 lt hlR
      by_cases hbc' : lt = ⟨x_bc, true⟩
      · exact Or.inr (Or.inl hbc')
      · by_cases hab' : lt = ⟨x_ab, false⟩
        · exact Or.inr (Or.inr hab')
        · refine Or.inl ?_
          dsimp only [litFalsified, ρ₄] at hf ⊢
          have hn1 : lt.var ≠ x_cb := fun heq => by
            rw [heq, assignSet_self] at hf
            rcases lt with ⟨lv, ls⟩; dsimp only at heq hf; subst heq
            cases ls <;> [exact hneR rfl; cases hf]
          have hn2 : lt.var ≠ x_bc := fun heq => by
            rw [assignSet_ne _ hn1, heq, assignSet_self] at hf
            rcases lt with ⟨lv, ls⟩; dsimp only at heq hf; subst heq
            cases ls <;> [cases hf; exact hbc' rfl]
          have hn3 : lt.var ≠ x_ab := fun heq => by
            rw [assignSet_ne _ hn1, assignSet_ne _ hn2, heq, assignSet_self] at hf
            rcases lt with ⟨lv, ls⟩; dsimp only at heq hf; subst heq
            cases ls <;> [exact hab' rfl; cases hf]
          rwa [assignSet_ne _ hn1, assignSet_ne _ hn2, assignSet_ne _ hn3] at hf
  have hRbc_cl : ∀ lt ∈ bn.b6.clauses.getD bn.b5.nodes.length [],
      litFalsified ρ lt ∨ lt = ⟨x_ab, false⟩ := by
    intro lt hlt
    rw [bn.b6_eq] at hlt
    rcases resolveOnPivot_clause_sub bn.b5 x_bc bn.b4.nodes.length bn.b2.nodes.length false
        bn.hiRs4_5 bn.hiRca_5 lt hlt with ⟨hlL, hneL⟩ | ⟨hlR, hneR⟩
    · rcases hRs4_cl lt hlL with hf | rfl | rfl
      · exact Or.inl hf
      · exact absurd rfl hneL
      · exact Or.inr rfl
    · rw [PoolBuilder.clause_getD_eq_of_extends (PoolBuilder.extends_trans bn.hext34 bn.hext45)
          (by have := bn.hlen2; have := bn.hlen3; omega)] at hlR
      rcases hRca_cl lt hlR with hf | rfl | rfl
      · exact Or.inl hf
      · exact absurd rfl hneR
      · exact Or.inr rfl
  have hRs5_cl : ∀ lt ∈ bn.b8.clauses.getD bn.b7.nodes.length [],
      litFalsified ρ lt ∨ lt = ⟨x_ab, true⟩ := by
    intro lt hlt
    rw [bn.b8_eq] at hlt
    rcases resolveOnPivot_clause_sub bn.b7 x_ba bn.b6.nodes.length rS5.idx true
        bn.hTba_7 bn.h5_7 lt hlt with ⟨hlL, hneL⟩ | ⟨hlR, hneR⟩
    · rw [bn.b7_eq, bn.b6.pushLeaf_clause] at hlL
      simp only [gtTotClause, List.mem_cons, List.mem_nil_iff, or_false] at hlL
      rcases hlL with rfl | rfl
      · exact absurd rfl hneL
      · exact Or.inr rfl
    · rw [PoolBuilder.clause_getD_eq_of_extends
          (PoolBuilder.extends_trans bn.hext03 (PoolBuilder.extends_trans bn.hext36 bn.hext67)) rS5.idx_lt] at hlR
      have hf := hrS5.2.2.1 lt hlR
      by_cases hab' : lt = ⟨x_ab, true⟩
      · exact Or.inr hab'
      · refine Or.inl ?_
        dsimp only [litFalsified, ρ₅] at hf ⊢
        have hn1 : lt.var ≠ x_ba := fun heq => by
          rw [heq, assignSet_self] at hf
          rcases lt with ⟨lv, ls⟩; dsimp only at heq hf; subst heq
          cases ls <;> [exact hneR rfl; cases hf]
        have hn2 : lt.var ≠ x_ab := fun heq => by
          rw [assignSet_ne _ hn1, heq, assignSet_self] at hf
          rcases lt with ⟨lv, ls⟩; dsimp only at heq hf; subst heq
          cases ls <;> [cases hf; exact hab' rfl]
        rwa [assignSet_ne _ hn1, assignSet_ne _ hn2] at hf
  constructor
  · intro lt hlt
    dsimp only [poolStateExtendBuilder] at hlt
    rw [bn.b9_eq] at hlt
    rcases resolveOnPivot_clause_sub bn.b8 x_ab bn.b7.nodes.length bn.b5.nodes.length false
        bn.hiRs5_8 bn.hiRbc_8 lt hlt with ⟨hlL, hneL⟩ | ⟨hlR, hneR⟩
    · rcases hRs5_cl lt hlL with hf | rfl
      · exact hf
      · exact absurd rfl hneL
    · rw [PoolBuilder.clause_getD_eq_of_extends (PoolBuilder.extends_trans bn.hext67 bn.hext78)
          (by have := bn.hlen5; have := bn.hlen6; omega)] at hlR
      rcases hRbc_cl lt hlR with hf | rfl
      · exact hf
      · exact absurd rfl hneR
  · intro bExt poolIn hext hcl hsub hmem
    dsimp only [poolStateExtendBuilder] at hext ⊢
    have chRoot := resolveOnPivot_pool_child bn.b8 bExt x_ab bn.b7.nodes.length bn.b5.nodes.length
      false bn.hiRs5_8 bn.hiRbc_8 (by rw [← bn.b9_eq]; exact hext) hcl hmem
    have chRs5 := resolveOnPivot_pool_child bn.b7 bExt x_ba bn.b6.nodes.length rS5.idx true
      bn.hTba_7 bn.h5_7 (by rw [← bn.b8_eq]; exact PoolBuilder.extends_trans bn.hext89 hext) hcl chRoot.1
    have chRbc := resolveOnPivot_pool_child bn.b5 bExt x_bc bn.b4.nodes.length bn.b2.nodes.length
      false bn.hiRs4_5 bn.hiRca_5 (by rw [← bn.b6_eq]; exact PoolBuilder.extends_trans bn.hext69 hext) hcl chRoot.2
    have chRs4 := resolveOnPivot_pool_child bn.b4 bExt x_cb bn.b3.nodes.length rS4.idx true
      bn.hTcb_4 bn.h4_4
      (by rw [← bn.b5_eq]; exact (PoolBuilder.extends_trans bn.hext56 (PoolBuilder.extends_trans bn.hext69 hext)))
      hcl chRbc.1
    have chRca := resolveOnPivot_pool_child bn.b2 bExt x_ca bn.b1.nodes.length cycIdx false
      bn.hiRs3_2 bn.hc_2
      (by rw [← bn.b3_eq]; exact (PoolBuilder.extends_trans bn.hext36 (PoolBuilder.extends_trans bn.hext69 hext)))
      hcl chRbc.2
    have chRs3 := resolveOnPivot_pool_child bn.b1 bExt x_ac b0.nodes.length rS3.idx true
      bn.hTac_1 bn.h3_1
      (by rw [← bn.b2_eq]; exact (PoolBuilder.extends_trans bn.hext23
        (PoolBuilder.extends_trans bn.hext36 (PoolBuilder.extends_trans bn.hext69 hext))))
      hcl chRca.1
    have hextCycE := PoolBuilder.extends_trans rS3.ext (PoolBuilder.extends_trans rS4.ext
      (PoolBuilder.extends_trans rS5.ext (PoolBuilder.extends_trans bn.hext09 hext)))
    have hst1_in : st₁.pool ⊆ poolIn := by
      obtain ⟨pool', hdfs', _, _, hst'⟩ := hcyc.2.2.2.2.2.2 bExt hextCycE
        (pv := []) (Nat.le_refl st₁.builder.nodes.length) hcl hsub (fun _ h => by cases h)
      have hf0 : st₁.builder.nodes.length = (st₁.builder.nodes.length - 1) + 1 :=
        (Nat.sub_add_cancel (Nat.lt_of_le_of_lt (Nat.zero_le _) hcyc.2.2.2.1)).symm
      have hsame : poolDFSCheck bExt.nodes st₁.builder.nodes.length [] poolIn cycIdx = some poolIn := by
        rw [hf0]; simp [poolDFSCheck, chRca.2]
      rw [hsame] at hdfs'; cases hdfs'; exact hst'
    have hst2_in : rS3.stOut.pool ⊆ poolIn := hrS3.2.2.2.1 bExt
      (PoolBuilder.extends_trans rS4.ext (PoolBuilder.extends_trans rS5.ext
        (PoolBuilder.extends_trans bn.hext09 hext))) hcl hst1_in chRs3.2
    have hst3_in : rS4.stOut.pool ⊆ poolIn := hrS4.2.2.2.1 bExt
      (PoolBuilder.extends_trans rS5.ext (PoolBuilder.extends_trans bn.hext09 hext))
      hcl hst2_in chRs4.2
    exact hrS5.2.2.2.1 bExt (PoolBuilder.extends_trans bn.hext09 hext) hcl hst3_in chRs5.2

private theorem solvePoolBeta_dfs {k : Nat} (go : SolverFn k) (st : PoolState k)
    (M : List (Fin (ajpuN k))) (J : Fin (ajpuN k) → Fin (ajpuN k))
    (ρ : PartialAssign (ajpuN k * ajpuN k)) (hinv : OrdPoolInv k M J ρ)
    (hgo : ∀ (st' : PoolState k) (M' : List (Fin (ajpuN k))) (J' : Fin (ajpuN k) → Fin (ajpuN k))
      (ρ' : PartialAssign (ajpuN k * ajpuN k)) (hinv' : OrdPoolInv k M' J' ρ'),
      remPool st' ≤ remPool st - 1 → SolverValid k st' ρ' (go st' M' J' ρ' hinv'))
    (a b c : Fin (ajpuN k)) (haM : a ∈ M) (hbM : b ∈ M) (hcM : c ∈ M)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hcm : st.cycMap (canonCyclicTriple a b c).1 (canonCyclicTriple a b c).2.1
      (canonCyclicTriple a b c).2.2 = none)
    (hr_none : ρ (ajpuRho k (canonCyclicTriple a b c).1 (canonCyclicTriple a b c).2.1
      (canonCyclicTriple a b c).2.2) = none)
    (hsub_mem : ∀ (bExt : PoolBuilder (ajpuGtCNF k)) {poolIn : List Nat},
      (solvePoolBeta go st M J ρ hinv a b c haM hbM hcM hab hbc hac hcm hr_none).stOut.builder.Extends bExt →
      PoolClosed bExt.nodes poolIn → st.pool ⊆ poolIn →
      (solvePoolBeta go st M J ρ hinv a b c haM hbM hcM hab hbc hac hcm hr_none).idx ∈ poolIn →
      (solvePoolBeta go st M J ρ hinv a b c haM hbM hcM hab hbc hac hcm hr_none).stOut.pool ⊆ poolIn) :
    let res := solvePoolBeta go st M J ρ hinv a b c haM hbM hcM hab hbc hac hcm hr_none
    ∀ (bExt : PoolBuilder (ajpuGtCNF k)), res.stOut.builder.Extends bExt →
      ∀ {fuel : Nat} {pv : List (Fin (ajpuN k * ajpuN k))} {poolIn : List Nat},
        res.stOut.builder.nodes.length ≤ fuel → PoolClosed bExt.nodes poolIn → st.pool ⊆ poolIn →
        (∀ v ∈ pv, ρ v ≠ none) →
        ∃ pool', poolDFSCheck bExt.nodes fuel pv poolIn res.idx = some pool' ∧
          PoolClosed bExt.nodes pool' ∧ poolIn ⊆ pool' ∧ res.stOut.pool ⊆ pool' := by
  dsimp only [solvePoolBeta] at hsub_mem ⊢
  set rCyc := deriveCycLemma st a b c hab hbc hac hcm
  have hcyc := deriveCycLemma_spec st ρ a b c hab hbc hac hcm hr_none
  set st₁ := rCyc.1
  set cycIdx := rCyc.2
  have hrem1 : remPool st₁ ≤ remPool st - 1 := hcyc.2.2.1
  let x_ab := gtVar (ajpuN k) a b
  let x_bc := gtVar (ajpuN k) b c
  let x_ca := gtVar (ajpuN k) c a
  let x_ac := gtVar (ajpuN k) a c
  let x_cb := gtVar (ajpuN k) c b
  let x_ba := gtVar (ajpuN k) b a
  let ρ₃ := assignSet (assignSet (assignSet (assignSet ρ x_ab true) x_bc true) x_ca false) x_ac true
  let M₃ := (M.erase a).erase b
  let J₃ := fun v => if v = a ∨ v = b ∨ J v = a ∨ J v = b then c else J v
  set rS3 := processWList go st₁ M₃ J₃ c (mkElimPairs M J [a, b]) ρ₃
    (ordPoolInvExcept_beta_S3 hinv haM hbM hcM hab hbc hac)
  have hrS3 := processWList_spec go st₁
    (fun st' M' J' ρ' hinv' hrem' => hgo st' M' J' ρ' hinv' (Nat.le_trans hrem' hrem1))
    (mkElimPairs M J [a, b]) M₃ J₃ c ρ₃
    (ordPoolInvExcept_beta_S3 hinv haM hbM hcM hab hbc hac)
  have hrem3 : remPool rS3.stOut ≤ remPool st - 1 := Nat.le_trans hrS3.1 hrem1
  let ρ₄ := assignSet (assignSet (assignSet ρ x_ab true) x_bc false) x_cb true
  let M₄ := (M.erase a).erase c
  let J₄ := fun v => if v = a ∨ v = c ∨ J v = a ∨ J v = c then b else J v
  set rS4 := processWList go rS3.stOut M₄ J₄ b (mkElimPairs M J [a, c]) ρ₄
    (ordPoolInvExcept_beta_S4 hinv haM hbM hcM hab hbc hac)
  have hrS4 := processWList_spec go rS3.stOut
    (fun st' M' J' ρ' hinv' hrem' => hgo st' M' J' ρ' hinv' (Nat.le_trans hrem' hrem3))
    (mkElimPairs M J [a, c]) M₄ J₄ b ρ₄
    (ordPoolInvExcept_beta_S4 hinv haM hbM hcM hab hbc hac)
  let ρ₅ := assignSet (assignSet ρ x_ab false) x_ba true
  let M₅ := M.erase b
  let J₅ := fun v => if v = b ∨ J v = b then a else J v
  set rS5 := processWList go rS4.stOut M₅ J₅ a (mkElimPairs M J [b]) ρ₅
    (ordPoolInvExcept_beta_S5 hinv haM hbM hab)
  have hrS5 := processWList_spec go rS4.stOut
    (fun st' M' J' ρ' hinv' hrem' => hgo st' M' J' ρ' hinv' (Nat.le_trans hrem' (Nat.le_trans hrS4.1 hrem3)))
    (mkElimPairs M J [b]) M₅ J₅ a ρ₅
    (ordPoolInvExcept_beta_S5 hinv haM hbM hab)
  let b0 := rS5.stOut.builder
  have hc_0 : cycIdx < b0.nodes.length := Nat.lt_of_lt_of_le hcyc.2.2.2.1
    (extends_len_le (PoolBuilder.extends_trans rS3.ext (PoolBuilder.extends_trans rS4.ext rS5.ext)))
  have hS3_0 : rS3.idx < b0.nodes.length := Nat.lt_of_lt_of_le rS3.idx_lt
    (extends_len_le (PoolBuilder.extends_trans rS4.ext rS5.ext))
  have hS4_0 : rS4.idx < b0.nodes.length := Nat.lt_of_lt_of_le rS4.idx_lt (extends_len_le rS5.ext)
  have hS5_0 : rS5.idx < b0.nodes.length := rS5.idx_lt
  set bn := mkBetaNodes a b c hab hbc hac b0 cycIdx rS3.idx rS4.idx rS5.idx hc_0 hS3_0 hS4_0 hS5_0
  have hne_ac_ca : x_ac ≠ x_ca := fun h => hac (gtVar_injective h).1
  have hne_ac_bc : x_ac ≠ x_bc := fun h => hab (gtVar_injective h).1
  have hne_ac_ab : x_ac ≠ x_ab := fun h => hbc.symm (gtVar_injective h).2
  have hne_ca_bc : x_ca ≠ x_bc := fun h => hbc.symm (gtVar_injective h).1
  have hne_ca_ab : x_ca ≠ x_ab := fun h => hac.symm (gtVar_injective h).1
  have hne_bc_ab : x_bc ≠ x_ab := fun h => hab.symm (gtVar_injective h).1
  have hne_cb_bc : x_cb ≠ x_bc := fun h => hbc.symm (gtVar_injective h).1
  have hne_cb_ab : x_cb ≠ x_ab := fun h => hac.symm (gtVar_injective h).1
  have hne_ba_ab : x_ba ≠ x_ab := fun h => hab.symm (gtVar_injective h).1
  intro bExt hextExt fuel0 pv poolIn hfuel hclN hsub hpv
  have hnin_ab : x_ab ∉ pv := fun h => hpv x_ab h (hinv.M_free a haM b hbM hab)
  have hnin_bc : x_bc ∉ x_ab :: pv := fun h => by
    rcases List.mem_cons.mp h with heq | hmem
    · exact hab.symm (gtVar_injective heq).1
    · exact hpv x_bc hmem (hinv.M_free b hbM c hcM hbc)
  have hnin_ca : x_ca ∉ x_bc :: x_ab :: pv := fun h => by
    rcases List.mem_cons.mp h with heq | h1
    · exact hbc.symm (gtVar_injective heq).1
    · rcases List.mem_cons.mp h1 with heq | hmem
      · exact hac.symm (gtVar_injective heq).1
      · exact hpv x_ca hmem (hinv.M_free c hcM a haM hac.symm)
  have hnin_ac : x_ac ∉ x_ca :: x_bc :: x_ab :: pv := fun h => by
    rcases List.mem_cons.mp h with heq | h1
    · exact hac (gtVar_injective heq).1
    · rcases List.mem_cons.mp h1 with heq | h2
      · exact hab (gtVar_injective heq).1
      · rcases List.mem_cons.mp h2 with heq | hmem
        · exact hbc.symm (gtVar_injective heq).2
        · exact hpv x_ac hmem (hinv.M_free a haM c hcM hac)
  have hnin_cb : x_cb ∉ x_bc :: x_ab :: pv := fun h => by
    rcases List.mem_cons.mp h with heq | h1
    · exact hbc.symm (gtVar_injective heq).1
    · rcases List.mem_cons.mp h1 with heq | hmem
      · exact hac.symm (gtVar_injective heq).1
      · exact hpv x_cb hmem (hinv.M_free c hcM b hbM hbc.symm)
  have hnin_ba : x_ba ∉ x_ab :: pv := fun h => by
    rcases List.mem_cons.mp h with heq | hmem
    · exact hab.symm (gtVar_injective heq).1
    · exact hpv x_ba hmem (hinv.M_free b hbM a haM hab.symm)
  have hfuel8 : bn.b8.nodes.length + 1 ≤ fuel0 := by
    change bn.b9.nodes.length ≤ fuel0 at hfuel
    have := bn.hlen8; have := bn.hlen9; omega
  dsimp only [poolStateExtendBuilder] at hextExt ⊢
  exact resolveOnPivot_dfs_with bn.b8 x_ab bn.b7.nodes.length bn.b5.nodes.length false
    bn.hiRs5_8 bn.hiRbc_8 bExt (by rw [← bn.b9_eq]; exact hextExt)
    hfuel8 hnin_ab hclN
    (P := fun p => rS4.stOut.pool ⊆ p) (Q := fun p => rS5.stOut.pool ⊆ p)
    (fun hmem => hsub_mem bExt hextExt hclN hsub hmem)
    (fun _ => by
      show ∃ pool1,
        poolDFSCheck bExt.nodes (fuel0 - 1) (x_ab :: pv) poolIn bn.b5.nodes.length = some pool1 ∧
        PoolClosed bExt.nodes pool1 ∧ poolIn ⊆ pool1 ∧ rS4.stOut.pool ⊆ pool1
      have hfuel5 : bn.b5.nodes.length + 1 ≤ fuel0 - 1 := by
        have := bn.hlen5; have := bn.hlen8; omega
      exact resolveOnPivot_dfs_with bn.b5 x_bc bn.b4.nodes.length bn.b2.nodes.length false
        bn.hiRs4_5 bn.hiRca_5 bExt
        (by rw [← bn.b6_eq]; exact PoolBuilder.extends_trans bn.hext69 hextExt)
        hfuel5 hnin_bc hclN
        (P := fun p => rS3.stOut.pool ⊆ p) (Q := fun p => rS4.stOut.pool ⊆ p)
        (fun hmem5 => by
          have hchRbc := resolveOnPivot_pool_child bn.b5 bExt x_bc bn.b4.nodes.length
            bn.b2.nodes.length false bn.hiRs4_5 bn.hiRca_5
            (by rw [← bn.b6_eq]; exact PoolBuilder.extends_trans bn.hext69 hextExt) hclN hmem5
          have hchRs4 := resolveOnPivot_pool_child bn.b4 bExt x_cb bn.b3.nodes.length rS4.idx true
            bn.hTcb_4 bn.h4_4
            (by
              rw [← bn.b5_eq]
              exact PoolBuilder.extends_trans bn.hext56 (PoolBuilder.extends_trans bn.hext69 hextExt))
            hclN hchRbc.1
          have hchRca := resolveOnPivot_pool_child bn.b2 bExt x_ca bn.b1.nodes.length cycIdx false
            bn.hiRs3_2 bn.hc_2
            (by
              rw [← bn.b3_eq]
              exact PoolBuilder.extends_trans bn.hext36 (PoolBuilder.extends_trans bn.hext69 hextExt))
            hclN hchRbc.2
          have hchRs3 := resolveOnPivot_pool_child bn.b1 bExt x_ac b0.nodes.length rS3.idx true
            bn.hTac_1 bn.h3_1
            (by
              rw [← bn.b2_eq]
              exact PoolBuilder.extends_trans bn.hext23
                (PoolBuilder.extends_trans bn.hext36 (PoolBuilder.extends_trans bn.hext69 hextExt)))
            hclN hchRca.1
          have hextCycE := PoolBuilder.extends_trans rS3.ext (PoolBuilder.extends_trans rS4.ext
            (PoolBuilder.extends_trans rS5.ext (PoolBuilder.extends_trans bn.hext09 hextExt)))
          obtain ⟨poolC, hdfsC, _, _, hst1C⟩ := hcyc.2.2.2.2.2.2 bExt hextCycE
            (pv := []) (Nat.le_refl st₁.builder.nodes.length) hclN hsub (fun _ h => by cases h)
          have hf0 : st₁.builder.nodes.length = (st₁.builder.nodes.length - 1) + 1 :=
            (Nat.sub_add_cancel (Nat.lt_of_le_of_lt (Nat.zero_le _) hcyc.2.2.2.1)).symm
          have hsame : poolDFSCheck bExt.nodes st₁.builder.nodes.length [] poolIn cycIdx =
              some poolIn := by
            rw [hf0]; simp [poolDFSCheck, hchRca.2]
          rw [hsame] at hdfsC; cases hdfsC
          have hst3 := hrS3.2.2.2.1 bExt (PoolBuilder.extends_trans rS4.ext
            (PoolBuilder.extends_trans rS5.ext (PoolBuilder.extends_trans bn.hext09 hextExt)))
            hclN hst1C hchRs3.2
          exact hrS4.2.2.2.1 bExt (PoolBuilder.extends_trans rS5.ext
            (PoolBuilder.extends_trans bn.hext09 hextExt)) hclN hst3 hchRs4.2)
        (fun _ => by
          show ∃ pool1,
            poolDFSCheck bExt.nodes (fuel0 - 1 - 1) (x_bc :: x_ab :: pv) poolIn
              bn.b2.nodes.length = some pool1 ∧
            PoolClosed bExt.nodes pool1 ∧ poolIn ⊆ pool1 ∧ rS3.stOut.pool ⊆ pool1
          have hfuel2 : bn.b2.nodes.length + 1 ≤ fuel0 - 1 - 1 := by
            have := bn.hlen2; have := bn.hlen5; omega
          exact resolveOnPivot_dfs_with bn.b2 x_ca bn.b1.nodes.length cycIdx false
            bn.hiRs3_2 bn.hc_2 bExt
            (by
              rw [← bn.b3_eq]
              exact PoolBuilder.extends_trans bn.hext36 (PoolBuilder.extends_trans bn.hext69 hextExt))
            hfuel2 hnin_ca hclN
            (P := fun p => st₁.pool ⊆ p) (Q := fun p => rS3.stOut.pool ⊆ p)
            (fun hmem2 => by
              have hchRca := resolveOnPivot_pool_child bn.b2 bExt x_ca bn.b1.nodes.length cycIdx
                false bn.hiRs3_2 bn.hc_2
                (by
                  rw [← bn.b3_eq]
                  exact PoolBuilder.extends_trans bn.hext36
                    (PoolBuilder.extends_trans bn.hext69 hextExt))
                hclN hmem2
              have hchRs3 := resolveOnPivot_pool_child bn.b1 bExt x_ac b0.nodes.length rS3.idx true
                bn.hTac_1 bn.h3_1
                (by
                  rw [← bn.b2_eq]
                  exact PoolBuilder.extends_trans bn.hext23
                    (PoolBuilder.extends_trans bn.hext36 (PoolBuilder.extends_trans bn.hext69 hextExt)))
                hclN hchRca.1
              have hextCycE := PoolBuilder.extends_trans rS3.ext (PoolBuilder.extends_trans rS4.ext
                (PoolBuilder.extends_trans rS5.ext (PoolBuilder.extends_trans bn.hext09 hextExt)))
              obtain ⟨poolC, hdfsC, _, _, hst1C⟩ := hcyc.2.2.2.2.2.2 bExt hextCycE
                (pv := []) (Nat.le_refl st₁.builder.nodes.length) hclN hsub (fun _ h => by cases h)
              have hf0 : st₁.builder.nodes.length = (st₁.builder.nodes.length - 1) + 1 :=
                (Nat.sub_add_cancel (Nat.lt_of_le_of_lt (Nat.zero_le _) hcyc.2.2.2.1)).symm
              have hsame : poolDFSCheck bExt.nodes st₁.builder.nodes.length [] poolIn cycIdx =
                  some poolIn := by
                rw [hf0]; simp [poolDFSCheck, hchRca.2]
              rw [hsame] at hdfsC; cases hdfsC
              exact hrS3.2.2.2.1 bExt (PoolBuilder.extends_trans rS4.ext
                (PoolBuilder.extends_trans rS5.ext (PoolBuilder.extends_trans bn.hext09 hextExt)))
                hclN hst1C hchRs3.2)
            (fun _ => by
              show ∃ pool1,
                poolDFSCheck bExt.nodes (fuel0 - 1 - 1 - 1) (x_ca :: x_bc :: x_ab :: pv)
                  poolIn cycIdx = some pool1 ∧
                PoolClosed bExt.nodes pool1 ∧ poolIn ⊆ pool1 ∧ st₁.pool ⊆ pool1
              have h_c0 : st₁.builder.nodes.length ≤ b0.nodes.length :=
                extends_len_le (PoolBuilder.extends_trans rS3.ext
                  (PoolBuilder.extends_trans rS4.ext rS5.ext))
              have := bn.hlen2
              have hle_cyc : st₁.builder.nodes.length ≤ fuel0 - 1 - 1 - 1 := by omega
              exact hcyc.2.2.2.2.2.2 bExt (PoolBuilder.extends_trans rS3.ext
                (PoolBuilder.extends_trans rS4.ext
                  (PoolBuilder.extends_trans rS5.ext (PoolBuilder.extends_trans bn.hext09 hextExt))))
                (fuel := fuel0 - 1 - 1 - 1) (pv := x_ca :: x_bc :: x_ab :: pv)
                hle_cyc hclN hsub (fun v hv => by
                  rcases List.mem_cons.mp hv with rfl | h1
                  · exact Or.inr (Or.inr (Or.inl rfl))
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · exact Or.inr (Or.inl rfl)
                    · rcases List.mem_cons.mp h2 with rfl | hmem
                      · exact Or.inl rfl
                      · exact Or.inr (Or.inr (Or.inr (hpv v hmem)))))
            (fun poolC hclC _ hst1C => by
              show ∃ pool2,
                poolDFSCheck bExt.nodes (fuel0 - 1 - 1 - 1) (x_ca :: x_bc :: x_ab :: pv) poolC
                  bn.b1.nodes.length = some pool2 ∧
                PoolClosed bExt.nodes pool2 ∧ poolC ⊆ pool2 ∧ rS3.stOut.pool ⊆ pool2
              have := bn.hlen1; have := bn.hlen2
              have hfuel1 : bn.b1.nodes.length + 1 ≤ fuel0 - 1 - 1 - 1 := by omega
              exact resolveOnPivot_dfs_with bn.b1 x_ac b0.nodes.length rS3.idx true bn.hTac_1
                bn.h3_1 bExt
                (by
                  rw [← bn.b2_eq]
                  exact PoolBuilder.extends_trans bn.hext23
                    (PoolBuilder.extends_trans bn.hext36 (PoolBuilder.extends_trans bn.hext69 hextExt)))
                hfuel1 hnin_ac hclC
                (P := fun p => st₁.pool ⊆ p) (Q := fun p => rS3.stOut.pool ⊆ p)
                (fun hmem1 => by
                  have hch := resolveOnPivot_pool_child bn.b1 bExt x_ac b0.nodes.length rS3.idx true
                    bn.hTac_1 bn.h3_1
                    (by
                      rw [← bn.b2_eq]
                      exact PoolBuilder.extends_trans bn.hext23
                        (PoolBuilder.extends_trans bn.hext36 (PoolBuilder.extends_trans bn.hext69 hextExt)))
                    hclC hmem1
                  exact hrS3.2.2.2.1 bExt (PoolBuilder.extends_trans rS4.ext
                    (PoolBuilder.extends_trans rS5.ext (PoolBuilder.extends_trans bn.hext09 hextExt)))
                    hclC hst1C hch.2)
                (fun _ => by
                  show ∃ pool1,
                    poolDFSCheck bExt.nodes (fuel0 - 1 - 1 - 1 - 1)
                      (x_ac :: x_ca :: x_bc :: x_ab :: pv) poolC b0.nodes.length = some pool1 ∧
                    PoolClosed bExt.nodes pool1 ∧ poolC ⊆ pool1 ∧ st₁.pool ⊆ pool1
                  obtain ⟨poolT, hdfsT, hclT, hsubT⟩ :=
                    leafPair_dfs b0 bn.b1 bExt _ _ bn.b1_eq
                      (PoolBuilder.extends_trans bn.hext12 (PoolBuilder.extends_trans bn.hext23
                        (PoolBuilder.extends_trans bn.hext36 (PoolBuilder.extends_trans bn.hext69 hextExt))))
                      b0.nodes.length rfl (fuel := fuel0 - 1 - 1 - 1 - 1) (by omega) hclC
                  exact ⟨poolT, hdfsT, hclT, hsubT, fun x hx => hsubT (hst1C hx)⟩)
                (fun poolT hclT _ hst1T => by
                  show ∃ pool2,
                    poolDFSCheck bExt.nodes (fuel0 - 1 - 1 - 1 - 1)
                      (x_ac :: x_ca :: x_bc :: x_ab :: pv) poolT rS3.idx = some pool2 ∧
                    PoolClosed bExt.nodes pool2 ∧ poolT ⊆ pool2 ∧ rS3.stOut.pool ⊆ pool2
                  have h_s3 : rS3.stOut.builder.nodes.length ≤ b0.nodes.length :=
                    extends_len_le (PoolBuilder.extends_trans rS4.ext rS5.ext)
                  have hle_s3 : rS3.stOut.builder.nodes.length ≤ fuel0 - 1 - 1 - 1 - 1 := by omega
                  exact hrS3.2.2.2.2 bExt (PoolBuilder.extends_trans rS4.ext
                    (PoolBuilder.extends_trans rS5.ext (PoolBuilder.extends_trans bn.hext09 hextExt)))
                    hle_s3 hclT hst1T (fun v hv => by
                      rcases List.mem_cons.mp hv with rfl | h1
                      · simp [ρ₃, assignSet_self]
                      · rcases List.mem_cons.mp h1 with rfl | h2
                        · simp [ρ₃, assignSet_ne _ hne_ac_ca.symm, assignSet_self]
                        · rcases List.mem_cons.mp h2 with rfl | h3
                          · simp [ρ₃, assignSet_ne _ hne_ac_bc.symm,
                              assignSet_ne _ hne_ca_bc.symm, assignSet_self]
                          · rcases List.mem_cons.mp h3 with rfl | hmem
                            · simp [ρ₃, assignSet_ne _ hne_ac_ab.symm,
                                assignSet_ne _ hne_ca_ab.symm, assignSet_ne _ hne_bc_ab.symm, assignSet_self]
                            · have hv1 : v ≠ x_ac := fun heq => hpv v hmem
                                (heq ▸ hinv.M_free a haM c hcM hac)
                              have hv2 : v ≠ x_ca := fun heq => hpv v hmem
                                (heq ▸ hinv.M_free c hcM a haM hac.symm)
                              have hv3 : v ≠ x_bc := fun heq => hpv v hmem
                                (heq ▸ hinv.M_free b hbM c hcM hbc)
                              have hv4 : v ≠ x_ab := fun heq => hpv v hmem
                                (heq ▸ hinv.M_free a haM b hbM hab)
                              simp only [ρ₃, assignSet_ne _ hv1, assignSet_ne _ hv2,
                                assignSet_ne _ hv3, assignSet_ne _ hv4]
                              exact hpv v hmem))
                (fun _ hq x hx => List.mem_cons_of_mem _ (hq hx)))
            (fun _ hq x hx => List.mem_cons_of_mem _ (hq hx)))
        (fun poolRca hclRca _ hr3_pool => by
          show ∃ pool2,
            poolDFSCheck bExt.nodes (fuel0 - 1 - 1) (x_bc :: x_ab :: pv) poolRca
              bn.b4.nodes.length = some pool2 ∧
            PoolClosed bExt.nodes pool2 ∧ poolRca ⊆ pool2 ∧ rS4.stOut.pool ⊆ pool2
          have := bn.hlen4; have := bn.hlen5
          have hfuel4 : bn.b4.nodes.length + 1 ≤ fuel0 - 1 - 1 := by omega
          exact resolveOnPivot_dfs_with bn.b4 x_cb bn.b3.nodes.length rS4.idx true
            bn.hTcb_4 bn.h4_4 bExt
            (by
              rw [← bn.b5_eq]
              exact PoolBuilder.extends_trans bn.hext56 (PoolBuilder.extends_trans bn.hext69 hextExt))
            hfuel4 hnin_cb hclRca
            (P := fun p => rS3.stOut.pool ⊆ p) (Q := fun p => rS4.stOut.pool ⊆ p)
            (fun hmem4 => by
              have hch := resolveOnPivot_pool_child bn.b4 bExt x_cb bn.b3.nodes.length rS4.idx
                true bn.hTcb_4 bn.h4_4
                (by
                  rw [← bn.b5_eq]
                  exact PoolBuilder.extends_trans bn.hext56
                    (PoolBuilder.extends_trans bn.hext69 hextExt))
                hclRca hmem4
              exact hrS4.2.2.2.1 bExt (PoolBuilder.extends_trans rS5.ext
                (PoolBuilder.extends_trans bn.hext09 hextExt)) hclRca hr3_pool hch.2)
            (fun _ => by
              show ∃ pool1,
                poolDFSCheck bExt.nodes (fuel0 - 1 - 1 - 1) (x_cb :: x_bc :: x_ab :: pv) poolRca
                  bn.b3.nodes.length = some pool1 ∧
                PoolClosed bExt.nodes pool1 ∧ poolRca ⊆ pool1 ∧ rS3.stOut.pool ⊆ pool1
              obtain ⟨poolT, hdfsT, hclT, hsubT⟩ :=
                leafPair_dfs bn.b3 bn.b4 bExt _ _ bn.b4_eq
                  (PoolBuilder.extends_trans bn.hext45 (PoolBuilder.extends_trans bn.hext56
                    (PoolBuilder.extends_trans bn.hext69 hextExt)))
                  bn.b3.nodes.length rfl (fuel := fuel0 - 1 - 1 - 1)
                    (by have := bn.hlen3; omega) hclRca
              exact ⟨poolT, hdfsT, hclT, hsubT, fun x hx => hsubT (hr3_pool hx)⟩)
            (fun poolT hclT _ hr3T => by
              show ∃ pool2,
                poolDFSCheck bExt.nodes (fuel0 - 1 - 1 - 1) (x_cb :: x_bc :: x_ab :: pv) poolT
                  rS4.idx = some pool2 ∧
                PoolClosed bExt.nodes pool2 ∧ poolT ⊆ pool2 ∧ rS4.stOut.pool ⊆ pool2
              have h_s4 : rS4.stOut.builder.nodes.length ≤ b0.nodes.length := extends_len_le rS5.ext
              have := bn.hlen3
              have hle_s4 : rS4.stOut.builder.nodes.length ≤ fuel0 - 1 - 1 - 1 := by omega
              exact hrS4.2.2.2.2 bExt (PoolBuilder.extends_trans rS5.ext
                (PoolBuilder.extends_trans bn.hext09 hextExt)) hle_s4 hclT hr3T (fun v hv => by
                  rcases List.mem_cons.mp hv with rfl | h1
                  · simp [ρ₄, assignSet_self]
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · simp [ρ₄, assignSet_ne _ hne_cb_bc.symm, assignSet_self]
                    · rcases List.mem_cons.mp h2 with rfl | hmem
                      · simp [ρ₄, assignSet_ne _ hne_cb_ab.symm,
                          assignSet_ne _ hne_bc_ab.symm, assignSet_self]
                      · have hv1 : v ≠ x_cb := fun heq => hpv v hmem
                          (heq ▸ hinv.M_free c hcM b hbM hbc.symm)
                        have hv2 : v ≠ x_bc := fun heq => hpv v hmem
                          (heq ▸ hinv.M_free b hbM c hcM hbc)
                        have hv3 : v ≠ x_ab := fun heq => hpv v hmem
                          (heq ▸ hinv.M_free a haM b hbM hab)
                        simp only [ρ₄, assignSet_ne _ hv1, assignSet_ne _ hv2, assignSet_ne _ hv3]
                        exact hpv v hmem))
            (fun _ hq x hx => List.mem_cons_of_mem _ (hq hx)))
        (fun _ hq x hx => List.mem_cons_of_mem _ (hq hx)))
    (fun poolRbc hclRbc _ hr4_pool => by
      show ∃ pool2,
        poolDFSCheck bExt.nodes (fuel0 - 1) (x_ab :: pv) poolRbc bn.b7.nodes.length =
          some pool2 ∧
        PoolClosed bExt.nodes pool2 ∧ poolRbc ⊆ pool2 ∧ rS5.stOut.pool ⊆ pool2
      have := bn.hlen7; have := bn.hlen8
      have hfuel7 : bn.b7.nodes.length + 1 ≤ fuel0 - 1 := by omega
      exact resolveOnPivot_dfs_with bn.b7 x_ba bn.b6.nodes.length rS5.idx true
        bn.hTba_7 bn.h5_7 bExt
        (by rw [← bn.b8_eq]; exact PoolBuilder.extends_trans bn.hext89 hextExt)
        hfuel7 hnin_ba hclRbc
        (P := fun p => rS4.stOut.pool ⊆ p) (Q := fun p => rS5.stOut.pool ⊆ p)
        (fun hmem7 => by
          have hch := resolveOnPivot_pool_child bn.b7 bExt x_ba bn.b6.nodes.length rS5.idx true
            bn.hTba_7 bn.h5_7
            (by rw [← bn.b8_eq]; exact PoolBuilder.extends_trans bn.hext89 hextExt)
            hclRbc hmem7
          exact hrS5.2.2.2.1 bExt (PoolBuilder.extends_trans bn.hext09 hextExt) hclRbc hr4_pool hch.2)
        (fun _ => by
          show ∃ pool1,
            poolDFSCheck bExt.nodes (fuel0 - 1 - 1) (x_ba :: x_ab :: pv) poolRbc
              bn.b6.nodes.length = some pool1 ∧
            PoolClosed bExt.nodes pool1 ∧ poolRbc ⊆ pool1 ∧ rS4.stOut.pool ⊆ pool1
          obtain ⟨poolT, hdfsT, hclT, hsubT⟩ :=
            leafPair_dfs bn.b6 bn.b7 bExt _ _ bn.b7_eq
              (PoolBuilder.extends_trans bn.hext78 (PoolBuilder.extends_trans bn.hext89 hextExt))
              bn.b6.nodes.length rfl (fuel := fuel0 - 1 - 1)
                (by have := bn.hlen6; omega) hclRbc
          exact ⟨poolT, hdfsT, hclT, hsubT, fun x hx => hsubT (hr4_pool hx)⟩)
        (fun poolT hclT _ hr4T => by
          show ∃ pool2,
            poolDFSCheck bExt.nodes (fuel0 - 1 - 1) (x_ba :: x_ab :: pv) poolT rS5.idx =
              some pool2 ∧
            PoolClosed bExt.nodes pool2 ∧ poolT ⊆ pool2 ∧ rS5.stOut.pool ⊆ pool2
          have h_s5 : rS5.stOut.builder.nodes.length = b0.nodes.length := rfl
          have := bn.hlen6
          have hle_s5 : rS5.stOut.builder.nodes.length ≤ fuel0 - 1 - 1 := by omega
          exact hrS5.2.2.2.2 bExt (PoolBuilder.extends_trans bn.hext09 hextExt) hle_s5 hclT hr4T
            (fun v hv => by
              rcases List.mem_cons.mp hv with rfl | h1
              · simp [ρ₅, assignSet_self]
              · rcases List.mem_cons.mp h1 with rfl | hmem
                · simp [ρ₅, assignSet_ne _ hne_ba_ab.symm, assignSet_self]
                · have hv1 : v ≠ x_ba := fun heq => hpv v hmem
                    (heq ▸ hinv.M_free b hbM a haM hab.symm)
                  have hv2 : v ≠ x_ab := fun heq => hpv v hmem
                    (heq ▸ hinv.M_free a haM b hbM hab)
                  simp only [ρ₅, assignSet_ne _ hv1, assignSet_ne _ hv2]
                  exact hpv v hmem))
        (fun _ hq x hx => List.mem_cons_of_mem _ (hq hx)))
    (fun _ hq x hx => List.mem_cons_of_mem _ (hq hx))

private theorem solvePoolBeta_spec {k : Nat} (hk : 1 ≤ k) (go : SolverFn k) (st : PoolState k)
    (M : List (Fin (ajpuN k))) (J : Fin (ajpuN k) → Fin (ajpuN k))
    (ρ : PartialAssign (ajpuN k * ajpuN k)) (hinv : OrdPoolInv k M J ρ)
    (hgo : ∀ (st' : PoolState k) (M' : List (Fin (ajpuN k))) (J' : Fin (ajpuN k) → Fin (ajpuN k))
      (ρ' : PartialAssign (ajpuN k * ajpuN k)) (hinv' : OrdPoolInv k M' J' ρ'),
      remPool st' ≤ remPool st - 1 → SolverValid k st' ρ' (go st' M' J' ρ' hinv'))
    (a b c : Fin (ajpuN k)) (haM : a ∈ M) (hbM : b ∈ M) (hcM : c ∈ M)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hcm : st.cycMap (canonCyclicTriple a b c).1 (canonCyclicTriple a b c).2.1
      (canonCyclicTriple a b c).2.2 = none)
    (hr_none : ρ (ajpuRho k (canonCyclicTriple a b c).1 (canonCyclicTriple a b c).2.1
      (canonCyclicTriple a b c).2.2) = none) :
    let res := solvePoolBeta go st M J ρ hinv a b c haM hbM hcM hab hbc hac hcm hr_none
    remPool res.stOut ≤ remPool st - 1 ∧ SolverValid k st ρ res := by
  have hrem_pos : 0 < remPool st := remPool_pos_of_cycNone hab hbc hac hcm
  have hNb := ajpuN_bounds k hk
  have hcl_mem := solvePoolBeta_clauses go st M J ρ hinv hgo a b c haM hbM hcM hab hbc hac hcm hr_none
  have hdfs := solvePoolBeta_dfs go st M J ρ hinv hgo a b c haM hbM hcM hab hbc hac hcm hr_none hcl_mem.2
  dsimp only [solvePoolBeta] at hcl_mem hdfs ⊢
  set rCyc := deriveCycLemma st a b c hab hbc hac hcm
  have hcyc := deriveCycLemma_spec st ρ a b c hab hbc hac hcm hr_none
  set st₁ := rCyc.1
  set cycIdx := rCyc.2
  have hrem1 : remPool st₁ ≤ remPool st - 1 := hcyc.2.2.1
  let x_ab := gtVar (ajpuN k) a b
  let x_bc := gtVar (ajpuN k) b c
  let x_ca := gtVar (ajpuN k) c a
  let x_ac := gtVar (ajpuN k) a c
  let x_cb := gtVar (ajpuN k) c b
  let x_ba := gtVar (ajpuN k) b a
  let ρ₃ := assignSet (assignSet (assignSet (assignSet ρ x_ab true) x_bc true) x_ca false) x_ac true
  let M₃ := (M.erase a).erase b
  let J₃ := fun v => if v = a ∨ v = b ∨ J v = a ∨ J v = b then c else J v
  set rS3 := processWList go st₁ M₃ J₃ c (mkElimPairs M J [a, b]) ρ₃
    (ordPoolInvExcept_beta_S3 hinv haM hbM hcM hab hbc hac)
  have hrS3 := processWList_spec go st₁
    (fun st' M' J' ρ' hinv' hrem' => hgo st' M' J' ρ' hinv' (Nat.le_trans hrem' hrem1))
    (mkElimPairs M J [a, b]) M₃ J₃ c ρ₃
    (ordPoolInvExcept_beta_S3 hinv haM hbM hcM hab hbc hac)
  have hrem3 : remPool rS3.stOut ≤ remPool st - 1 := Nat.le_trans hrS3.1 hrem1
  let ρ₄ := assignSet (assignSet (assignSet ρ x_ab true) x_bc false) x_cb true
  let M₄ := (M.erase a).erase c
  let J₄ := fun v => if v = a ∨ v = c ∨ J v = a ∨ J v = c then b else J v
  set rS4 := processWList go rS3.stOut M₄ J₄ b (mkElimPairs M J [a, c]) ρ₄
    (ordPoolInvExcept_beta_S4 hinv haM hbM hcM hab hbc hac)
  have hrS4 := processWList_spec go rS3.stOut
    (fun st' M' J' ρ' hinv' hrem' => hgo st' M' J' ρ' hinv' (Nat.le_trans hrem' hrem3))
    (mkElimPairs M J [a, c]) M₄ J₄ b ρ₄
    (ordPoolInvExcept_beta_S4 hinv haM hbM hcM hab hbc hac)
  let ρ₅ := assignSet (assignSet ρ x_ab false) x_ba true
  let M₅ := M.erase b
  let J₅ := fun v => if v = b ∨ J v = b then a else J v
  set rS5 := processWList go rS4.stOut M₅ J₅ a (mkElimPairs M J [b]) ρ₅
    (ordPoolInvExcept_beta_S5 hinv haM hbM hab)
  have hrS5 := processWList_spec go rS4.stOut
    (fun st' M' J' ρ' hinv' hrem' => hgo st' M' J' ρ' hinv' (Nat.le_trans hrem' (Nat.le_trans hrS4.1 hrem3)))
    (mkElimPairs M J [b]) M₅ J₅ a ρ₅
    (ordPoolInvExcept_beta_S5 hinv haM hbM hab)
  let b0 := rS5.stOut.builder
  have hc_0 : cycIdx < b0.nodes.length := Nat.lt_of_lt_of_le hcyc.2.2.2.1
    (extends_len_le (PoolBuilder.extends_trans rS3.ext (PoolBuilder.extends_trans rS4.ext rS5.ext)))
  have hS3_0 : rS3.idx < b0.nodes.length := Nat.lt_of_lt_of_le rS3.idx_lt
    (extends_len_le (PoolBuilder.extends_trans rS4.ext rS5.ext))
  have hS4_0 : rS4.idx < b0.nodes.length := Nat.lt_of_lt_of_le rS4.idx_lt (extends_len_le rS5.ext)
  have hS5_0 : rS5.idx < b0.nodes.length := rS5.idx_lt
  set bn := mkBetaNodes a b c hab hbc hac b0 cycIdx rS3.idx rS4.idx rS5.idx hc_0 hS3_0 hS4_0 hS5_0
  refine ⟨?_, ?_, ?_, hcl_mem.1, fun bExt poolIn hext hcl hsub hmem => hcl_mem.2 bExt hext hcl hsub hmem,
    fun bExt hextExt fuel0 pv poolIn hfuel hclN hsub hpv =>
      hdfs bExt hextExt hfuel hclN hsub hpv⟩
  · rw [remPool_extendBuilder]
    exact Nat.le_trans hrS5.1 (Nat.le_trans hrS4.1 (Nat.le_trans hrS3.1 hrem1))
  · rw [remPool_extendBuilder]
    exact Nat.le_trans hrS5.1 (Nat.le_trans hrS4.1 (Nat.le_trans hrS3.1 (Nat.le_trans hrem1 (Nat.sub_le _ _))))
  · rw [remPool_extendBuilder]
    change bn.b9.nodes.length ≤ st.builder.nodes.length +
      8 * (ajpuN k) ^ 3 * (4 * (remPool st - remPool rS5.stOut) + 1)
    rw [bn.hlen9]
    have hC1 : st₁.builder.nodes.length ≤ st.builder.nodes.length + 3 := hcyc.2.1
    have hC3 : rS3.stOut.builder.nodes.length ≤ st₁.builder.nodes.length +
        6 * (mkElimPairs M J [a, b]).length +
        8 * (ajpuN k) ^ 3 * (4 * (remPool st₁ - remPool rS3.stOut) + 1) := hrS3.2.1
    have hC4 : rS4.stOut.builder.nodes.length ≤ rS3.stOut.builder.nodes.length +
        6 * (mkElimPairs M J [a, c]).length +
        8 * (ajpuN k) ^ 3 * (4 * (remPool rS3.stOut - remPool rS4.stOut) + 1) := hrS4.2.1
    have hC5 : b0.nodes.length ≤ rS4.stOut.builder.nodes.length +
        6 * (mkElimPairs M J [b]).length +
        8 * (ajpuN k) ^ 3 * (4 * (remPool rS4.stOut - remPool rS5.stOut) + 1) := hrS5.2.1
    have hp3 := mkElimPairs_len_le M J [a, b]
    have hp4 := mkElimPairs_len_le M J [a, c]
    have hp5 := mkElimPairs_len_le M J [b]
    have hsmall : 3 + 6 * ajpuN k + 6 * ajpuN k + 6 * ajpuN k + 9 ≤ 8 * (ajpuN k) ^ 3 := by omega
    have h_d3 : remPool rS3.stOut ≤ remPool st₁ := hrS3.1
    have h_d4 : remPool rS4.stOut ≤ remPool rS3.stOut := hrS4.1
    have h_d5 : remPool rS5.stOut ≤ remPool rS4.stOut := hrS5.1
    have hmul : 8 * (ajpuN k) ^ 3 * (4 * (remPool st₁ - remPool rS3.stOut) + 1) +
        8 * (ajpuN k) ^ 3 * (4 * (remPool rS3.stOut - remPool rS4.stOut) + 1) +
        8 * (ajpuN k) ^ 3 * (4 * (remPool rS4.stOut - remPool rS5.stOut) + 1) +
        8 * (ajpuN k) ^ 3 ≤
        8 * (ajpuN k) ^ 3 * (4 * (remPool st - remPool rS5.stOut) + 1) := by
      have hadd : (4 * (remPool st₁ - remPool rS3.stOut) + 1) +
          (4 * (remPool rS3.stOut - remPool rS4.stOut) + 1) +
          (4 * (remPool rS4.stOut - remPool rS5.stOut) + 1) + 1 ≤
          4 * (remPool st - remPool rS5.stOut) + 1 := by omega
      calc _ = 8 * (ajpuN k) ^ 3 * ((4 * (remPool st₁ - remPool rS3.stOut) + 1) +
                (4 * (remPool rS3.stOut - remPool rS4.stOut) + 1) +
                (4 * (remPool rS4.stOut - remPool rS5.stOut) + 1) + 1) := by
              simp only [Nat.mul_add, Nat.mul_one]
        _ ≤ 8 * (ajpuN k) ^ 3 * (4 * (remPool st - remPool rS5.stOut) + 1) :=
              Nat.mul_le_mul_left _ hadd
    omega

private def solvePool (k : Nat) (hk : 1 ≤ k) :
    Nat → (st : PoolState k) → (M : List (Fin (ajpuN k))) →
      (J : Fin (ajpuN k) → Fin (ajpuN k)) →
      (ρ : PartialAssign (ajpuN k * ajpuN k)) → OrdPoolInv k M J ρ → PoolResult k st
  | fuel, st, M, J, ρ, hinv =>
    match hcoll : findCollision st M J ρ with
    | none =>
      let r := buildPPi st M J ρ hinv st.builder st.builder.extends_refl
      have hr := buildPPi_spec hk st M J ρ hinv hcoll st.builder st.builder.extends_refl
      ⟨poolStateExtendBuilder st r.1 hr.1, r.2, hr.1, hr.2.2.1⟩
    | some col =>
      match fuel with
      | 0 =>
        have hN : 1 < ajpuN k := by dsimp only [ajpuN]; omega
        let i0 : Fin (ajpuN k) := ⟨0, by omega⟩
        let i1 : Fin (ajpuN k) := ⟨1, hN⟩
        have hmem : gtAsymClause (ajpuN k) i0 i1 ∈ ajpuGtCNF k :=
          gtAsymClause_mem_ajpuGtCNF (by
            intro h
            have hval : i0.val = i1.val := congrArg Fin.val h
            dsimp only [i0, i1] at hval
            omega)
        let b1 := st.builder.pushLeaf (gtAsymClause (ajpuN k) i0 i1) hmem
        have hext01 := st.builder.pushLeaf_extends (gtAsymClause (ajpuN k) i0 i1) hmem
        ⟨poolStateExtendBuilder st b1 hext01, st.builder.nodes.length, hext01,
          by dsimp only [poolStateExtendBuilder]; simp [b1, PoolBuilder.pushLeaf]⟩
      | f + 1 =>
        match col with
        | .gamma i u j =>
          have hcs := findCollision_some_spec hinv hcoll
          solvePoolGamma (solvePool k hk f) st M J ρ hinv i u j hcs.1 hcs.2.1 hcs.2.2.2.1
            hcs.2.2.2.2.1 hcs.2.2.2.2.2.2.2.1 hcs.2.2.2.2.2.2.2.2
        | .beta a b c =>
          have hcs := findCollision_some_spec hinv hcoll
          solvePoolBeta (solvePool k hk f) st M J ρ hinv a b c hcs.1 hcs.2.1 hcs.2.2.1
            hcs.2.2.2.1 hcs.2.2.2.2.1 hcs.2.2.2.2.2.1 hcs.2.2.2.2.2.2.1 hcs.2.2.2.2.2.2.2

private theorem remPool_pos_of_findCollision {k : Nat} {st : PoolState k}
    {M : List (Fin (ajpuN k))} {J : Fin (ajpuN k) → Fin (ajpuN k)}
    {ρ : PartialAssign (ajpuN k * ajpuN k)} (hinv : OrdPoolInv k M J ρ)
    {col : CollisionInfo k} (hcoll : findCollision st M J ρ = some col) :
    0 < remPool st := by
  have hcs := findCollision_some_spec hinv hcoll
  cases col with
  | gamma i u j =>
    exact remPool_pos_of_cycNone (a := i) (b := u) (c := j) (fun h => hcs.2.1 (h ▸ hcs.1))
      (fun h => hcs.2.1 (h.symm ▸ hcs.2.2.2.1)) hcs.2.2.2.2.1.symm hcs.2.2.2.2.2.2.2.1
  | beta a b c =>
    exact remPool_pos_of_cycNone (a := a) (b := b) (c := c)
      hcs.2.2.2.1 hcs.2.2.2.2.1 hcs.2.2.2.2.2.1 hcs.2.2.2.2.2.2.1

private theorem solvePool_spec (k : Nat) (hk : 1 ≤ k) :
    ∀ (fuel : Nat) (st : PoolState k) (M : List (Fin (ajpuN k)))
      (J : Fin (ajpuN k) → Fin (ajpuN k)) (ρ : PartialAssign (ajpuN k * ajpuN k))
      (hinv : OrdPoolInv k M J ρ),
      remPool st ≤ fuel → SolverValid k st ρ (solvePool k hk fuel st M J ρ hinv) := by
  intro fuel
  induction fuel with
  | zero =>
    intro st M J ρ hinv hrem
    unfold solvePool
    split
    · rename_i hcoll
      have hp := buildPPi_spec hk st M J ρ hinv hcoll st.builder st.builder.extends_refl
      dsimp only
      refine ⟨Nat.le_refl _, ?_, hp.2.2.2.1, fun _ _ _ _ hsub _ => hsub, ?_⟩
      · have hle : (buildPPi st M J ρ hinv st.builder st.builder.extends_refl).1.nodes.length ≤
            st.builder.nodes.length + 7 * (ajpuN k) ^ 3 := hp.2.1
        rw [remPool_extendBuilder]
        dsimp only [poolStateExtendBuilder]
        simp only [Nat.sub_self, Nat.mul_zero, Nat.zero_add, Nat.mul_one]
        omega
      · intro bExt hextExt fuel0 pv poolIn hfuel hclN hsub hpv
        obtain ⟨pool', hdfs', hcl', hsub'⟩ := hp.2.2.2.2 bExt hextExt hfuel hclN hsub hpv
        exact ⟨pool', hdfs', hcl', hsub', fun x hx => hsub' (hsub hx)⟩
    · rename_i col hcoll
      exact absurd (remPool_pos_of_findCollision hinv hcoll) (by omega)
  | succ f ih =>
    intro st M J ρ hinv hrem
    unfold solvePool
    split
    · rename_i hcoll
      have hp := buildPPi_spec hk st M J ρ hinv hcoll st.builder st.builder.extends_refl
      dsimp only
      refine ⟨Nat.le_refl _, ?_, hp.2.2.2.1, fun _ _ _ _ hsub _ => hsub, ?_⟩
      · have hle : (buildPPi st M J ρ hinv st.builder st.builder.extends_refl).1.nodes.length ≤
            st.builder.nodes.length + 7 * (ajpuN k) ^ 3 := hp.2.1
        rw [remPool_extendBuilder]
        dsimp only [poolStateExtendBuilder]
        simp only [Nat.sub_self, Nat.mul_zero, Nat.zero_add, Nat.mul_one]
        omega
      · intro bExt hextExt fuel0 pv poolIn hfuel hclN hsub hpv
        obtain ⟨pool', hdfs', hcl', hsub'⟩ := hp.2.2.2.2 bExt hextExt hfuel hclN hsub hpv
        exact ⟨pool', hdfs', hcl', hsub', fun x hx => hsub' (hsub hx)⟩
    · rename_i col hcoll
      have hgo : ∀ (st' : PoolState k) (M' : List (Fin (ajpuN k)))
          (J' : Fin (ajpuN k) → Fin (ajpuN k)) (ρ' : PartialAssign (ajpuN k * ajpuN k))
          (hinv' : OrdPoolInv k M' J' ρ'),
          remPool st' ≤ remPool st - 1 → SolverValid k st' ρ' (solvePool k hk f st' M' J' ρ' hinv') :=
        fun st' M' J' ρ' hinv' hrem' => ih st' M' J' ρ' hinv' (by omega)
      dsimp only
      rcases col with ⟨i, u, j⟩ | ⟨a, b, c⟩
      · dsimp only
        have hcs := findCollision_some_spec hinv hcoll
        exact (solvePoolGamma_spec hk (solvePool k hk f) st M J ρ hinv hgo i u j hcs.1 hcs.2.1
          hcs.2.2.2.1 hcs.2.2.2.2.1 hcs.2.2.2.2.2.1 hcs.2.2.2.2.2.2.1
          hcs.2.2.2.2.2.2.2.1 hcs.2.2.2.2.2.2.2.2).2
      · dsimp only
        have hcs := findCollision_some_spec hinv hcoll
        exact (solvePoolBeta_spec hk (solvePool k hk f) st M J ρ hinv hgo a b c hcs.1 hcs.2.1
          hcs.2.2.1 hcs.2.2.2.1 hcs.2.2.2.2.1 hcs.2.2.2.2.2.1
          hcs.2.2.2.2.2.2.1 hcs.2.2.2.2.2.2.2).2

/-- Constructive polynomial-size `PoolResProof (ajpuGtCNF k)` (`≤ 7000000000 * k^6`) for all `k ≥ 1`. -/
theorem ajpuGtCNF_poolRes_poly_refutation (k : Nat) (hk : 1 ≤ k) :
    ∃ π : PoolResProof (ajpuGtCNF k), π.size ≤ 7000000000 * k ^ 6 := by
  let st₀ : PoolState k :=
    { builder := PoolBuilder.empty (ajpuGtCNF k)
      pool := []
      cycMap := fun _ _ _ => none
      transMap := fun _ _ _ => none
      pool_lt := fun _ h => by cases h
      pool_closed := fun _ h => by cases h
      cyc_ok := fun _ _ _ _ h => by cases h
      trans_ok := fun _ _ _ _ h => by cases h }
  let M₀ := List.finRange (ajpuN k)
  let ρ₀ := emptyAssign (ajpuN k * ajpuN k)
  have hN_pos : 0 < ajpuN k := by dsimp only [ajpuN]; omega
  have hM₀_ne : M₀ ≠ [] := List.ne_nil_of_length_pos (by simp [M₀, hN_pos])
  have hinv₀ : OrdPoolInv k M₀ id ρ₀ :=
    { M_ne := hM₀_ne
      M_nodup := List.nodup_finRange _
      J_witness := fun u hu => absurd (List.mem_finRange u) hu
      M_free := fun _ _ _ _ _ => rfl
      M_no_true := fun _ _ _ h => by cases h }
  let fuel₀ := (canonTriples k).length
  let res := solvePool k hk fuel₀ st₀ M₀ id ρ₀ hinv₀
  have hval := solvePool_spec k hk fuel₀ st₀ M₀ id ρ₀ hinv₀ (remPool_le_canon st₀)
  have hcl_nil : res.stOut.builder.clauses.getD res.idx [] = [] := by
    cases hc : res.stOut.builder.clauses.getD res.idx [] with
    | nil => rfl
    | cons lt _ =>
      have hf := hval.2.2.1 lt (by rw [hc]; exact List.mem_cons_self)
      cases hf
  have hdfs : ∃ pool',
      poolDFSCheck res.stOut.builder.nodes res.stOut.builder.nodes.length [] [] res.idx = some pool' := by
    obtain ⟨pool', hp, _⟩ := hval.2.2.2.2 res.stOut.builder res.stOut.builder.extends_refl
      (Nat.le_refl _) (fun _ h => absurd h List.not_mem_nil) (fun _ h => absurd h List.not_mem_nil)
      (fun _ h => absurd h List.not_mem_nil)
    exact ⟨pool', hp⟩
  let bNorm := duplicateAtEnd res.stOut.builder res.idx res.idx_lt hcl_nil hdfs
  obtain ⟨hne, hlen_norm, hlast, h_dfs⟩ := bNorm.2
  refine ⟨bNorm.1.toProof hne hlast h_dfs, ?_⟩
  have hcan3 : 3 * (canonTriples k).length ≤ (ajpuN k) ^ 3 := by
    have h := canonTriples_length_le_third k
    have hpow3 : (ajpuN k) ^ 3 = ajpuN k * ajpuN k * ajpuN k := by simp [Nat.pow_succ]
    omega
  have hrem0 : remPool st₀ - remPool res.stOut ≤ (canonTriples k).length :=
    Nat.le_trans (Nat.sub_le _ _) (remPool_le_canon st₀)
  have h4 : 4 * (remPool st₀ - remPool res.stOut) + 1 ≤ 2 * (ajpuN k) ^ 3 := by
    have hN27 : 27 ≤ ajpuN k := by dsimp only [ajpuN]; omega
    have hpow3 : (ajpuN k) ^ 3 = ajpuN k * ajpuN k * ajpuN k := by simp [Nat.pow_succ]
    have hN3_ge : 19683 ≤ (ajpuN k) ^ 3 :=
      Nat.le_trans (by decide) (Nat.pow_le_pow_left hN27 3)
    omega
  have hlen_res : res.stOut.builder.nodes.length ≤
      8 * (ajpuN k) ^ 3 * (2 * (ajpuN k) ^ 3) := by
    have h1 := hval.2.1
    have h0 : st₀.builder.nodes.length = 0 := rfl
    rw [h0, Nat.zero_add] at h1
    exact Nat.le_trans h1 (Nat.mul_le_mul_left _ h4)
  have hpow6 : (ajpuN k) ^ 3 * (ajpuN k) ^ 3 = 27 ^ 6 * k ^ 6 := by
    dsimp only [ajpuN]
    rw [← Nat.pow_add, show 3 + 3 = 6 by rfl, Nat.mul_pow]
  have hconst : 16 * 27 ^ 6 + 1 ≤ 7000000000 := by decide
  have hk6 : 1 ≤ k ^ 6 := Nat.one_le_pow 6 k hk
  calc (bNorm.1.toProof hne hlast h_dfs).size
      = bNorm.1.nodes.length := rfl
    _ ≤ res.stOut.builder.nodes.length + 1 := hlen_norm
    _ ≤ 16 * ((ajpuN k) ^ 3 * (ajpuN k) ^ 3) + 1 := by
        have hmul : 8 * (ajpuN k) ^ 3 * (2 * (ajpuN k) ^ 3) =
            16 * ((ajpuN k) ^ 3 * (ajpuN k) ^ 3) := by
          calc 8 * (ajpuN k) ^ 3 * (2 * (ajpuN k) ^ 3)
              = (8 * 2) * ((ajpuN k) ^ 3 * (ajpuN k) ^ 3) := by ac_rfl
            _ = 16 * ((ajpuN k) ^ 3 * (ajpuN k) ^ 3) := rfl
        omega
    _ = 16 * 27 ^ 6 * k ^ 6 + 1 := by rw [hpow6, Nat.mul_assoc]
    _ ≤ 7000000000 * k ^ 6 := by
        calc 16 * 27 ^ 6 * k ^ 6 + 1 ≤ 16 * 27 ^ 6 * k ^ 6 + k ^ 6 := by omega
          _ = (16 * 27 ^ 6 + 1) * k ^ 6 := by rw [Nat.add_mul, Nat.one_mul]
          _ ≤ 7000000000 * k ^ 6 := Nat.mul_le_mul_right _ hconst

/-! ## Section 3: `cnfSize` Bound and Exponential Separation `RegularRes ⊊_p PoolRes` -/

private theorem flatMap_len_le {α β : Type} (f : α → List β) (B : Nat)
    (hf : ∀ x, (f x).length ≤ B) : ∀ xs : List α, (xs.flatMap f).length ≤ xs.length * B
  | [] => by simp
  | x :: xs => by
    have ih := flatMap_len_le f B hf xs
    have hx := hf x
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- Explicit polynomial CNF encoding size upper bound for `ajpuGtCNF k`. -/
theorem cnfSize_ajpuGtCNF_le (k : Nat) (hk : 1 ≤ k) :
    cnfSize (ajpuGtCNF k) ≤ 300000 * k ^ 3 := by
  let N := ajpuN k
  have hN27 : 27 ≤ N := by dsimp only [N, ajpuN]; omega
  have h_asym_len : (gtAsymClauses N).length ≤ N * N := by
    dsimp only [gtAsymClauses]
    have h1 := flatMap_len_le
      (fun i : Fin N => ((List.finRange N).filter (fun j => decide (j ≠ i))).map (gtAsymClause N i))
      N (fun i => by
        rw [List.length_map]
        have hnd := (List.nodup_finRange N).filter (fun j => decide (j ≠ i))
        exact Nat.le_trans (nodup_length_le_of_subset _ _ hnd (fun _ hx => (List.mem_filter.mp hx).1))
          (by simp))
      (List.finRange N)
    simpa using h1
  have h_asym : cnfSize (gtAsymClauses N) ≤ 3 * (N * N) := by
    have h := cnfSize_le 3 (gtAsymClauses N) (fun c hc => by
      dsimp only [gtAsymClauses] at hc
      obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hc
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
      simp [gtAsymClause])
    exact Nat.le_trans h (by rw [Nat.mul_comm 3]; exact Nat.mul_le_mul_right 3 h_asym_len)
  have h_tot_len : (gtTotClauses N).length ≤ N * N := by
    dsimp only [gtTotClauses]
    have h1 := flatMap_len_le
      (fun i : Fin N => ((List.finRange N).filter (fun j => decide (j ≠ i))).map (gtTotClause N i))
      N (fun i => by
        rw [List.length_map]
        have hnd := (List.nodup_finRange N).filter (fun j => decide (j ≠ i))
        exact Nat.le_trans (nodup_length_le_of_subset _ _ hnd (fun _ hx => (List.mem_filter.mp hx).1))
          (by simp))
      (List.finRange N)
    simpa using h1
  have h_tot : cnfSize (gtTotClauses N) ≤ 3 * (N * N) := by
    have h := cnfSize_le 3 (gtTotClauses N) (fun c hc => by
      dsimp only [gtTotClauses] at hc
      obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hc
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
      simp [gtTotClause])
    exact Nat.le_trans h (by rw [Nat.mul_comm 3]; exact Nat.mul_le_mul_right 3 h_tot_len)
  have h_nomax : cnfSize (gtNoMaxClauses N) ≤ N * (N + 1) := by
    have h := cnfSize_le (N + 1) (gtNoMaxClauses N) (fun c hc => by
      dsimp only [gtNoMaxClauses] at hc
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
      dsimp only [gtNoMaxClause]
      rw [List.length_map]
      have hnd := (List.nodup_finRange N).filter (fun j => decide (j ≠ i))
      have hle := nodup_length_le_of_subset _ _ hnd (fun _ hx => (List.mem_filter.mp hx).1)
      simp only [List.length_finRange] at hle
      omega)
    simpa [gtNoMaxClauses] using h
  have h_cyc_len : (ajpuCycleClauses k).length ≤ 2 * (N * (N * N)) := by
    dsimp only [ajpuCycleClauses]
    have h1 := flatMap_len_le
      (fun a : Fin N => ((List.finRange N).filter (fun b => decide (a.val < b.val))).flatMap fun b =>
        ((List.finRange N).filter (fun c => decide (a.val < c.val) && decide (b ≠ c))).flatMap
          fun c => [ajpuCyclePos k a b c, ajpuCycleNeg k a b c])
      (N * (2 * N))
      (fun a => by
        have h2 := flatMap_len_le
          (fun b : Fin N =>
            ((List.finRange N).filter (fun c => decide (a.val < c.val) && decide (b ≠ c))).flatMap
              fun c => [ajpuCyclePos k a b c, ajpuCycleNeg k a b c])
          (2 * N)
          (fun b => by
            have h3 := flatMap_len_le
              (fun c : Fin N => [ajpuCyclePos k a b c, ajpuCycleNeg k a b c])
              2 (fun _ => by simp)
              ((List.finRange N).filter (fun c => decide (a.val < c.val) && decide (b ≠ c)))
            have hnd3 := (List.nodup_finRange N).filter (fun c => decide (a.val < c.val) && decide (b ≠ c))
            have hlen3 := nodup_length_le_of_subset _ _ hnd3 (fun _ hx => (List.mem_filter.mp hx).1)
            simp only [List.length_finRange] at hlen3
            exact Nat.le_trans h3 (by rw [Nat.mul_comm 2]; exact Nat.mul_le_mul_right 2 hlen3))
          ((List.finRange N).filter (fun b => decide (a.val < b.val)))
        have hnd2 := (List.nodup_finRange N).filter (fun b => decide (a.val < b.val))
        have hlen2 := nodup_length_le_of_subset _ _ hnd2 (fun _ hx => (List.mem_filter.mp hx).1)
        simp only [List.length_finRange] at hlen2
        exact Nat.le_trans h2 (Nat.mul_le_mul_right _ hlen2))
      (List.finRange N)
    simp only [List.length_finRange] at h1
    calc (ajpuCycleClauses k).length ≤ N * (N * (2 * N)) := h1
      _ = 2 * (N * (N * N)) := by ac_rfl
  have h_cyc : cnfSize (ajpuCycleClauses k) ≤ 10 * (N * (N * N)) := by
    have h := cnfSize_le 5 (ajpuCycleClauses k) (fun c hc => by
      dsimp only [ajpuCycleClauses] at hc
      obtain ⟨a, _, ha⟩ := List.mem_flatMap.mp hc
      obtain ⟨b, _, hb⟩ := List.mem_flatMap.mp ha
      obtain ⟨d, _, hd⟩ := List.mem_flatMap.mp hb
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
      rcases hd with rfl | rfl <;> simp [ajpuCyclePos, ajpuCycleNeg])
    calc cnfSize (ajpuCycleClauses k) ≤ (ajpuCycleClauses k).length * 5 := h
      _ ≤ 2 * (N * (N * N)) * 5 := Nat.mul_le_mul_right 5 h_cyc_len
      _ = 10 * (N * (N * N)) := by omega
  have hN_le : N ≤ N * N := Nat.le_mul_self N
  have hNN : N * N ≤ N * (N * N) := Nat.mul_le_mul_left N hN_le
  have h7 : 7 * (N * N) + N ≤ N * (N * N) := by
    have h8 : 8 * (N * N) ≤ N * (N * N) := by
      have hmul : 8 * (N * N) = (N * N) * 8 := Nat.mul_comm _ _
      have hmul2 : N * (N * N) = (N * N) * N := by ac_rfl
      rw [hmul, hmul2]
      exact Nat.mul_le_mul_left (N * N) (by omega)
    omega
  have hpow3 : N * (N * N) = 27 ^ 3 * k ^ 3 := by
    have h3 : N * (N * N) = N ^ 3 := by simp [Nat.pow_succ, Nat.mul_assoc]
    rw [h3]
    dsimp only [N, ajpuN]
    exact Nat.mul_pow 27 k 3
  have hk3 : 1 ≤ k ^ 3 := Nat.one_le_pow 3 k hk
  calc cnfSize (ajpuGtCNF k)
      = cnfSize (gtAsymClauses N) + cnfSize (gtTotClauses N) +
          cnfSize (gtNoMaxClauses N) + cnfSize (ajpuCycleClauses k) := by
          dsimp only [ajpuGtCNF]
          simp only [cnfSize_append]
          rfl
    _ ≤ 3 * (N * N) + 3 * (N * N) + N * (N + 1) + 10 * (N * (N * N)) := by omega
    _ ≤ 11 * (N * (N * N)) := by
        have hnm : N * (N + 1) = N * N + N := by rw [Nat.mul_add, Nat.mul_one]
        omega
    _ = 11 * 27 ^ 3 * k ^ 3 := by rw [hpow3, Nat.mul_assoc]
    _ ≤ 300000 * k ^ 3 := Nat.mul_le_mul_right _ (by decide)

/-- Explicit exponential separation: for every polynomial bound `c * (...)^d`, an `ajpuGtCNF k`
instance has a `≤ 7000000000 * k^6` `PoolResProof` while every `RegularResProof` requires size
strictly exceeding `c * (7000000000 * k^6 + cnfSize (ajpuGtCNF k) + (ajpuN k)^2 + 2)^d`. -/
theorem poolRes_exp_separates_regularRes (c d : Nat) :
    ∃ k : Nat, 1 ≤ k ∧
      (ajpuGtCNF k).Unsatisfiable ∧
      OptimalProofSystems.unSatWord (SATCertificate.encodeFormula (ajpuGtFormula k)) = true ∧
      (∃ πp : PoolResProof (ajpuGtCNF k), πp.size ≤ 7000000000 * k ^ 6) ∧
      (∀ πr : RegularResProof (ajpuGtCNF k),
        c * (7000000000 * k ^ 6 + cnfSize (ajpuGtCNF k) + ajpuN k * ajpuN k + 2) ^ d < πr.size) := by
  obtain ⟨m, _, hm⟩ := exp_dominates_poly (6 * d) (c * 8000000000 ^ d * 6 ^ (6 * d))
  let k := 6 * m + 4
  have hk1 : 1 ≤ k := by omega
  obtain ⟨hunsat, hword⟩ := ajpuGtCNF_unsat k hk1
  refine ⟨k, hk1, hunsat, hword, ajpuGtCNF_poolRes_poly_refutation k hk1, fun πr => ?_⟩
  have hcnf := cnfSize_ajpuGtCNF_le k hk1
  have hk3 : k ^ 3 ≤ k ^ 6 := Nat.pow_le_pow_right hk1 (by decide)
  have hk2 : k ^ 2 ≤ k ^ 6 := Nat.pow_le_pow_right hk1 (by decide)
  have hk0 : 1 ≤ k ^ 6 := Nat.one_le_pow 6 k hk1
  have hn2 : ajpuN k * ajpuN k = 729 * k ^ 2 := by
    dsimp only [ajpuN]
    calc (27 * k) * (27 * k) = (27 * 27) * (k * k) := by ac_rfl
      _ = 729 * (k * k) := rfl
      _ = 729 * k ^ 2 := by rw [← Nat.pow_two]
  have hcnf6 : cnfSize (ajpuGtCNF k) ≤ 300000 * k ^ 6 :=
    Nat.le_trans hcnf (Nat.mul_le_mul_left _ hk3)
  have hn26 : ajpuN k * ajpuN k ≤ 729 * k ^ 6 := by
    rw [hn2]; exact Nat.mul_le_mul_left _ hk2
  have hsum : 7000000000 * k ^ 6 + cnfSize (ajpuGtCNF k) + ajpuN k * ajpuN k + 2 ≤
      8000000000 * k ^ 6 := by omega
  have hpow_sum : (7000000000 * k ^ 6 + cnfSize (ajpuGtCNF k) + ajpuN k * ajpuN k + 2) ^ d ≤
      8000000000 ^ d * k ^ (6 * d) := by
    calc _ ≤ (8000000000 * k ^ 6) ^ d := Nat.pow_le_pow_left hsum d
      _ = 8000000000 ^ d * (k ^ 6) ^ d := Nat.mul_pow _ _ _
      _ = 8000000000 ^ d * k ^ (6 * d) := by rw [← Nat.pow_mul]
  have hk_le : k ≤ 6 * (m + 2) := by omega
  have hpow_k : k ^ (6 * d) ≤ 6 ^ (6 * d) * (m + 2) ^ (6 * d) := by
    calc k ^ (6 * d) ≤ (6 * (m + 2)) ^ (6 * d) := Nat.pow_le_pow_left hk_le _
      _ = 6 ^ (6 * d) * (m + 2) ^ (6 * d) := Nat.mul_pow _ _ _
  have hpoly : c * (7000000000 * k ^ 6 + cnfSize (ajpuGtCNF k) + ajpuN k * ajpuN k + 2) ^ d < 2 ^ m := by
    calc c * (7000000000 * k ^ 6 + cnfSize (ajpuGtCNF k) + ajpuN k * ajpuN k + 2) ^ d
        ≤ c * (8000000000 ^ d * k ^ (6 * d)) := Nat.mul_le_mul_left c hpow_sum
      _ ≤ c * (8000000000 ^ d * (6 ^ (6 * d) * (m + 2) ^ (6 * d))) :=
          Nat.mul_le_mul_left c (Nat.mul_le_mul_left _ hpow_k)
      _ = (c * 8000000000 ^ d * 6 ^ (6 * d)) * (m + 2) ^ (6 * d) := by ac_rfl
      _ < 2 ^ m := hm
  have hdiv : (k - 4) / 6 = m := by dsimp only [k]; omega
  have hlb := ajpuGtCNF_regularRes_exp_lower_bound k πr
  rw [hdiv] at hlb
  exact Nat.lt_of_lt_of_le hpoly hlb

/-- **Strict `p`-simulation separation (`RegularRes ⊊_p PoolRes`)**:
`poolResSystem` polynomially simulates `regularResSystem`, whereas `regularResSystem` does not
polynomially simulate `poolResSystem`. -/
theorem regularRes_strictly_p_dominated_by_poolRes :
    PSimulates poolResSystem regularResSystem ∧
    ¬ PSimulates regularResSystem poolResSystem := by
  refine ⟨poolRes_p_simulates_regularRes, ?_⟩
  intro ⟨c, d, hsim⟩
  obtain ⟨k, _, _, _, ⟨πp, hsz⟩, hlb⟩ := poolRes_exp_separates_regularRes c d
  obtain ⟨πr, hle⟩ := hsim πp
  have hlow := hlb πr
  have hmon : (πp.size + cnfSize (ajpuGtCNF k) + ajpuN k * ajpuN k + 2) ^ d ≤
      (7000000000 * k ^ 6 + cnfSize (ajpuGtCNF k) + ajpuN k * ajpuN k + 2) ^ d :=
    Nat.pow_le_pow_left (by omega) d
  have hup : c * (πp.size + cnfSize (ajpuGtCNF k) + ajpuN k * ajpuN k + 2) ^ d ≤
      c * (7000000000 * k ^ 6 + cnfSize (ajpuGtCNF k) + ajpuN k * ajpuN k + 2) ^ d :=
    Nat.mul_le_mul_left c hmon
  dsimp only [regularResSystem, poolResSystem] at hle
  omega

end PNP.PoolResBeatsRegularRes
