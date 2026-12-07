/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.PigeonholeTreeResolution
import PNP.DAGResolutionWidthSize
import PNP.BussFregePHPPolyProof
import PNP.BoundedDepthFregeAndInterpolation
import PNP.TC0FregeParitySim
import PNP.RegularResAndROBP
import PNP.OrderingPrincipleSeparation
import PNP.RegularVsDAGResolution
import PNP.ResKCoreAndHierarchy
import PNP.ResKSwitchingAndSeparations
import PNP.PoolResolutionCore
import PNP.PoolResBeatsRegularRes
import PNP.CDCLAssertingLearningCore

/-!
# `DAGRes ≤_p CDCL+Restarts`, Exact Equivalence `CDCL+Restarts ≡_p DAGRes`, & 6-Tier Lattice

This module establishes the Pipatsrisawat–Darwiche (*JAIR* 2011) / Atserias–Fichte–Thurley
(*JAIR* 2011) polynomial simulation of general DAG Resolution by `CDCL+Restarts`, proving
exact polynomial equivalence `CDCL+Restarts ≡_p DAGRes`, and synthesizes the complete
6-tier SAT-solver and resolution proof-complexity lattice:

`TreeRes (= DPLL) ⊊_p RegularRes (= SearchROBP) ⊊_p PoolRes ≤_p CDCL+Restarts ≡_p DAGRes ⊊_p Res(2)`
`(⊊_p ... ⊊_p Res(k) ⊊_p AC⁰-Frege).`

Complementing executable CDCL LRUP-certificate lower bounds in the Lean ecosystem, this file
formalizes the constructive proof-complexity simulation theory:

* `IsUPQuiescentAssign` and `UPAbsorbed`: unit-propagation quiescence and non-`1`-empowering
  absorption under database `db`.
* `upCloseAssign`, `countAssigned`, `sumUpScore`: confluent unit-propagation closure and the
  monotone bounded potential function (`≤ (n + 1) ^ 2`).
* `runUP`, `walkOthers`, `absorbOnce`, `absorbClauseLit`: deterministic UP + decision + `1UIP`
  learning + restart loop absorbing every resolvent in `O(n ^ 4)` CDCL steps per DAG step.
* `dagRes_to_cdclRefutation`, `cdcl_p_simulates_dagRes`, `cdcl_equiv_dagRes`: polynomial
  compilation of any `DAGResProof cnf` into a genuine `CDCLRefutation cnf` (`CDCL+Restarts ≡_p DAGRes`).
* `sat_solver_resolution_lattice_synthesis`: unified 6-tier proof-complexity synthesis theorem.
-/

namespace PNP.CDCLRestartsEquivDAGRes

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BussFregePHP (cnfSize PSimulates treeResSystem pkFregeSystem cnfSize_le cnfSize_append)
open PNP.BoundedDepthFregeAndInterpolation (CNFProofSystem dagResSystem)
open PNP.ParisWilkieAC0FregeIndependence (ac0PKFregeSystem)
open PNP.TC0Frege (tc0PKFregeSystem)
open PNP.CDCLAssertingLearningCore

/-! ## Section 1: UP Quiescence, Absorption, & Confluent UP-Closure Potential -/

/-- A partial assignment `ρ` is unit-propagation quiescent under database `db` if no clause
in `db` is falsified by `ρ` and no clause in `db` is unit with an unassigned literal. -/
def IsUPQuiescentAssign {n : Nat} (db : List (Clause n)) (ρ : PartialAssign n) : Prop :=
  (∀ c ∈ db, c.falsifiedBy ρ = false) ∧
  (∀ c ∈ db, ∀ lt ∈ c, ρ lt.var = none →
    ∃ p ∈ c, p ≠ lt ∧ p.falsifiedBy ρ = false)

/-- Monotonicity of `IsUPQuiescentAssign`: quiescence under a larger database implies
quiescence under any subset database. -/
theorem isUPQuiescentAssign_mono {n : Nat} {db db' : List (Clause n)}
    (hsub : ∀ c ∈ db, c ∈ db') {ρ : PartialAssign n}
    (hq : IsUPQuiescentAssign db' ρ) : IsUPQuiescentAssign db ρ :=
  ⟨fun c hc => hq.1 c (hsub c hc), fun c hc lt hlt hnone => hq.2 c (hsub c hc) lt hlt hnone⟩

/-- Partial assignment extension relation (`ρ₁ ⊆ ρ₂` on assigned variables). -/
def AssignSub {n : Nat} (ρ₁ ρ₂ : PartialAssign n) : Prop :=
  ∀ (v : Fin n) (b : Bool), ρ₁ v = some b → ρ₂ v = some b

/-- `AssignSub` is reflexive. -/
theorem assignSub_refl {n : Nat} (ρ : PartialAssign n) : AssignSub ρ ρ :=
  fun _ _ h => h

/-- `AssignSub` is transitive. -/
theorem assignSub_trans {n : Nat} {ρ₁ ρ₂ ρ₃ : PartialAssign n}
    (h12 : AssignSub ρ₁ ρ₂) (h23 : AssignSub ρ₂ ρ₃) : AssignSub ρ₁ ρ₃ :=
  fun v b h => h23 v b (h12 v b h)

private theorem lit_falsifiedBy_of_sub {n : Nat} {ρ₁ ρ₂ : PartialAssign n} {p : Lit n}
    (hsub : AssignSub ρ₁ ρ₂) (hf : p.falsifiedBy ρ₁ = true) : p.falsifiedBy ρ₂ = true := by
  dsimp only [Lit.falsifiedBy] at hf ⊢
  exact beq_iff_eq.mpr (hsub p.var (!p.sign) (beq_iff_eq.mp hf))

private theorem all_eq_false_exists {α : Type} (p : α → Bool) :
    ∀ {xs : List α}, xs.all p = false → ∃ x ∈ xs, p x = false
  | [], h => by cases h
  | x :: xs, h => by
      simp only [List.all_cons, Bool.and_eq_false_iff] at h
      rcases h with h1 | h2
      · exact ⟨x, List.mem_cons_self, h1⟩
      · obtain ⟨y, hy, hyf⟩ := all_eq_false_exists p h2
        exact ⟨y, List.mem_cons_of_mem _ hy, hyf⟩

private theorem cdclStepsValid_append {n : Nat} :
    ∀ (s₁ s₂ : List (CDCLStep n)) (st : CDCLState n),
      cdclStepsValid st (s₁ ++ s₂) = (cdclStepsValid st s₁ && cdclStepsValid (cdclExec st s₁) s₂)
  | [], _, _ => by simp [cdclStepsValid, cdclExec]
  | s :: ss, s₂, st => by
      simp only [List.cons_append, cdclStepsValid, cdclExec, cdclStepsValid_append ss s₂ (s.apply st),
        Bool.and_assoc]

private theorem cdclExec_append {n : Nat} :
    ∀ (s₁ s₂ : List (CDCLStep n)) (st : CDCLState n),
      cdclExec st (s₁ ++ s₂) = cdclExec (cdclExec st s₁) s₂
  | [], _, _ => rfl
  | s :: ss, s₂, st => cdclExec_append ss s₂ (s.apply st)

private theorem cdclState_eq {n : Nat} {st : CDCLState n} {db : List (Clause n)}
    {tr : List (TrailEntry n)} (hdb : st.db = db) (htr : st.tr = tr) :
    st = { db := db, tr := tr } := by
  cases st
  simp only at hdb htr
  subst hdb htr
  rfl

private theorem cdclStepsValid_append_of_exec {n : Nat} {st st₁ : CDCLState n}
    {s₁ s₂ : List (CDCLStep n)}
    (hv1 : cdclStepsValid st s₁ = true)
    (hdb : (cdclExec st s₁).db = st₁.db) (htr : (cdclExec st s₁).tr = st₁.tr)
    (hv2 : cdclStepsValid st₁ s₂ = true) :
    cdclStepsValid st (s₁ ++ s₂) = true := by
  rw [cdclStepsValid_append, hv1, Bool.true_and, cdclState_eq hdb htr]
  exact hv2

private theorem cdclExec_append_of_exec {n : Nat} {st st₁ : CDCLState n}
    {s₁ s₂ : List (CDCLStep n)}
    (hdb : (cdclExec st s₁).db = st₁.db) (htr : (cdclExec st s₁).tr = st₁.tr) :
    cdclExec st (s₁ ++ s₂) = cdclExec st₁ s₂ := by
  rw [cdclExec_append, cdclState_eq hdb htr]

private theorem cdclStepsValid_chain3 {n : Nat} {st st₁ st₂ : CDCLState n}
    {s₁ : List (CDCLStep n)} {d : CDCLStep n} {s₂ : List (CDCLStep n)}
    (hv1 : cdclStepsValid st s₁ = true) (hdb1 : (cdclExec st s₁).db = st₁.db)
    (htr1 : (cdclExec st s₁).tr = st₁.tr) (hdv : d.isValid st₁ = true)
    (hda : d.apply st₁ = st₂) (hv2 : cdclStepsValid st₂ s₂ = true) :
    cdclStepsValid st (s₁ ++ [d] ++ s₂) = true := by
  have h12 : cdclStepsValid st (s₁ ++ [d]) = true :=
    cdclStepsValid_append_of_exec hv1 hdb1 htr1 (by simp [cdclStepsValid, hdv])
  have he12 : cdclExec st (s₁ ++ [d]) = st₂ := by
    rw [cdclExec_append_of_exec hdb1 htr1]
    exact hda
  exact cdclStepsValid_append_of_exec h12 (by rw [he12]) (by rw [he12]) hv2

private theorem cdclExec_chain3 {n : Nat} {st st₁ st₂ : CDCLState n}
    {s₁ : List (CDCLStep n)} {d : CDCLStep n} {s₂ : List (CDCLStep n)}
    (hdb1 : (cdclExec st s₁).db = st₁.db) (htr1 : (cdclExec st s₁).tr = st₁.tr)
    (hda : d.apply st₁ = st₂) :
    cdclExec st (s₁ ++ [d] ++ s₂) = cdclExec st₂ s₂ := by
  have he12 : cdclExec st (s₁ ++ [d]) = st₂ := by
    rw [cdclExec_append_of_exec hdb1 htr1]
    exact hda
  rw [cdclExec_append, he12]

/-- Single-literal absorption (`UPAbsorbedFor db C lt`): every UP-quiescent `ρ` falsifying
all literals of `C` distinct from `lt` must assign `lt` to `true`. -/
def UPAbsorbedFor {n : Nat} (db : List (Clause n)) (C : Clause n) (lt : Lit n) : Prop :=
  ∀ ρ : PartialAssign n, IsUPQuiescentAssign db ρ →
    (∀ p ∈ C, p ≠ lt → p.falsifiedBy ρ = true) →
    ρ lt.var = some lt.sign

/-- Full clause absorption (`UPAbsorbed db C`): every UP-quiescent `ρ` for `db` neither
falsifies `C` nor leaves `C` with a `1`-empowering unassigned literal. -/
def UPAbsorbed {n : Nat} (db : List (Clause n)) (C : Clause n) : Prop :=
  (∀ ρ : PartialAssign n, IsUPQuiescentAssign db ρ → C.falsifiedBy ρ = false) ∧
  (∀ lt ∈ C, UPAbsorbedFor db C lt)

/-- `UPAbsorbedFor` is preserved when extending `db` to `db' ⊇ db`. -/
theorem upAbsorbedFor_mono {n : Nat} {db db' : List (Clause n)}
    (hsub : ∀ c ∈ db, c ∈ db') {C : Clause n} {lt : Lit n}
    (ha : UPAbsorbedFor db C lt) : UPAbsorbedFor db' C lt :=
  fun ρ hq => ha ρ (isUPQuiescentAssign_mono hsub hq)

/-- `UPAbsorbed` is preserved when extending `db` to `db' ⊇ db`. -/
theorem upAbsorbed_mono {n : Nat} {db db' : List (Clause n)}
    (hsub : ∀ c ∈ db, c ∈ db') {C : Clause n}
    (ha : UPAbsorbed db C) : UPAbsorbed db' C :=
  ⟨fun ρ hq => ha.1 ρ (isUPQuiescentAssign_mono hsub hq),
   fun lt hlt => upAbsorbedFor_mono hsub (ha.2 lt hlt)⟩

/-- Any clause containing a complementary pair `l, litNeg l` is vacuously `UPAbsorbed` in any `db`. -/
theorem upAbsorbed_of_tautology {n : Nat} {db : List (Clause n)} {C : Clause n}
    {l₁ l₂ : Lit n} (h1 : l₁ ∈ C) (h2 : l₂ ∈ C) (hvar : l₂.var = l₁.var) (hne : l₂ ≠ l₁) :
    UPAbsorbed db C := by
  have hneg : l₂ = litNeg l₁ := by
    rcases l₁ with ⟨v1, s1⟩
    rcases l₂ with ⟨v2, s2⟩
    dsimp only at hvar
    subst hvar
    cases s1 <;> cases s2
    · exact absurd rfl hne
    · rfl
    · rfl
    · exact absurd rfl hne
  subst hneg
  refine ⟨fun ρ _ => ?_, fun lt _ ρ _ hall => ?_⟩
  · cases hf : C.falsifiedBy ρ with
    | false => rfl
    | true =>
        have hf1 := (Clause.falsifiedBy_iff ρ C).mp hf l₁ h1
        have hf2 := (Clause.falsifiedBy_iff ρ C).mp hf (litNeg l₁) h2
        dsimp only [litNeg] at hf2
        rw [hf1] at hf2
        cases hs : l₁.sign <;> simp [hs] at hf2
  · by_cases he1 : lt = l₁
    · subst he1
      have hf2 := hall (litNeg lt) h2 (fun h => by
        rcases lt with ⟨v, s⟩; cases s <;> cases h)
      dsimp only [Lit.falsifiedBy, litNeg] at hf2
      have hrb := beq_iff_eq.mp hf2
      cases hs : lt.sign <;> simp [hs] at hrb <;> exact hrb
    · have hf1 := hall l₁ h1 (fun h => he1 h.symm)
      by_cases he2 : lt = litNeg l₁
      · subst he2
        dsimp only [Lit.falsifiedBy] at hf1
        have hrb := beq_iff_eq.mp hf1
        dsimp only [litNeg]
        exact hrb
      · have hf2 := hall (litNeg l₁) h2 (fun h => he2 h.symm)
        dsimp only [Lit.falsifiedBy, litNeg] at hf1 hf2
        have hb1 := beq_iff_eq.mp hf1
        have hb2 := beq_iff_eq.mp hf2
        rw [hb1] at hb2
        cases hs : l₁.sign <;> simp [hs] at hb2

/-- If `[] ∈ db`, then no partial assignment is UP-quiescent, so every clause is `UPAbsorbed`. -/
theorem upAbsorbed_of_empty_mem {n : Nat} {db : List (Clause n)} (hnil : ([] : Clause n) ∈ db)
    (C : Clause n) : UPAbsorbed db C := by
  have hno : ∀ ρ : PartialAssign n, ¬ IsUPQuiescentAssign db ρ := fun ρ hq => by
    have hf := hq.1 [] hnil
    simp [Clause.falsifiedBy] at hf
  exact ⟨fun ρ hq => absurd hq (hno ρ), fun _ _ ρ hq _ => absurd hq (hno ρ)⟩

/-- Any axiom clause `c ∈ db` is immediately `UPAbsorbed` by `db`. -/
theorem upAbsorbed_of_mem {n : Nat} {db : List (Clause n)} {c : Clause n} (hc : c ∈ db) :
    UPAbsorbed db c := by
  refine ⟨fun ρ hq => hq.1 c hc, fun lt hlt ρ hq hall => ?_⟩
  cases hrv : ρ lt.var with
  | none =>
      obtain ⟨p, hp, hne, hnf⟩ := hq.2 c hc lt hlt hrv
      rw [hall p hp hne] at hnf
      cases hnf
  | some b =>
      cases hsign : b == lt.sign with
      | true => rw [beq_iff_eq.mp hsign]
      | false =>
          exfalso
          have hf_lt : lt.falsifiedBy ρ = true := by
            dsimp only [Lit.falsifiedBy]
            rw [hrv]
            cases b <;> cases hs : lt.sign <;> simp [hs] at hsign ⊢
          have hcf : c.falsifiedBy ρ = true := (Clause.falsifiedBy_iff ρ c).mpr fun p hp => by
            by_cases hpeq : p = lt
            · rw [hpeq]; exact beq_iff_eq.mp hf_lt
            · exact beq_iff_eq.mp (hall p hp hpeq)
          rw [hq.1 c hc] at hcf
          cases hcf

/-- Weakening preserves `UPAbsorbed` with zero CDCL steps. -/
theorem upAbsorbed_of_subset {n : Nat} {db : List (Clause n)} {c₀ C : Clause n}
    (ha : UPAbsorbed db c₀) (hsub : ∀ l ∈ c₀, l ∈ C) : UPAbsorbed db C := by
  refine ⟨fun ρ hq => ?_, fun lt _ ρ hq hall => ?_⟩
  · cases hcf : C.falsifiedBy ρ with
    | false => rfl
    | true =>
        have hc0f : c₀.falsifiedBy ρ = true := (Clause.falsifiedBy_iff ρ c₀).mpr fun p hp =>
          (Clause.falsifiedBy_iff ρ C).mp hcf p (hsub p hp)
        rw [ha.1 ρ hq] at hc0f
        cases hc0f
  · by_cases hin : lt ∈ c₀
    · exact ha.2 lt hin ρ hq fun p hp hne => hall p (hsub p hp) hne
    · exfalso
      have hc0f : c₀.falsifiedBy ρ = true := (Clause.falsifiedBy_iff ρ c₀).mpr fun p hp =>
        beq_iff_eq.mp (hall p (hsub p hp) fun heq => hin (heq ▸ hp))
      rw [ha.1 ρ hq] at hc0f
      cases hc0f

/-- Single-step resolution preserves the non-falsification part of `UPAbsorbed` (`∀ ρ, ¬ C.falsifiedBy ρ`). -/
theorem resolve_not_falsified {n : Nat} {db : List (Clause n)} {v : Fin n}
    {c₁ c₂ C : Clause n} (ha1 : UPAbsorbed db c₁) (ha2 : UPAbsorbed db c₂)
    (hm1 : (⟨v, true⟩ : Lit n) ∈ c₁) (_hm2 : (⟨v, false⟩ : Lit n) ∈ c₂)
    (hs1 : ∀ l ∈ c₁, l = ⟨v, true⟩ ∨ l ∈ C) (hs2 : ∀ l ∈ c₂, l = ⟨v, false⟩ ∨ l ∈ C) :
    ∀ ρ : PartialAssign n, IsUPQuiescentAssign db ρ → C.falsifiedBy ρ = false := by
  intro ρ hq
  cases hcf : C.falsifiedBy ρ with
  | false => rfl
  | true =>
      exfalso
      have hallC := (Clause.falsifiedBy_iff ρ C).mp hcf
      have h1other : ∀ p ∈ c₁, p ≠ ⟨v, true⟩ → p.falsifiedBy ρ = true := fun p hp hne => by
        rcases hs1 p hp with rfl | hin
        · exact absurd rfl hne
        · exact beq_iff_eq.mpr (hallC p hin)
      have hv_true : ρ v = some true := ha1.2 ⟨v, true⟩ hm1 ρ hq h1other
      have h2f : c₂.falsifiedBy ρ = true := (Clause.falsifiedBy_iff ρ c₂).mpr fun p hp => by
        rcases hs2 p hp with rfl | hin
        · exact hv_true
        · exact hallC p hin
      rw [ha2.1 ρ hq] at h2f
      cases h2f

/-- Number of variables assigned by a `PartialAssign n`. -/
def countAssigned {n : Nat} (ρ : PartialAssign n) : Nat :=
  (List.finRange n).countP (fun v => (ρ v).isSome)

private theorem countP_le_of_imp {α : Type} (p₁ p₂ : α → Bool)
    (himp : ∀ x, p₁ x = true → p₂ x = true) :
    ∀ xs : List α, xs.countP p₁ ≤ xs.countP p₂
  | [] => Nat.le_refl 0
  | x :: xs => by
      have ih := countP_le_of_imp p₁ p₂ himp xs
      simp only [List.countP_cons]
      cases hp1 : p₁ x with
      | false => simp; omega
      | true =>
          have hp2 := himp x hp1
          simp [hp2]
          omega

private theorem countP_lt_of_imp_witness {α : Type} (p₁ p₂ : α → Bool)
    (himp : ∀ x, p₁ x = true → p₂ x = true) {w : α} (hw1 : p₁ w = false) (hw2 : p₂ w = true) :
    ∀ {xs : List α}, w ∈ xs → xs.countP p₁ + 1 ≤ xs.countP p₂
  | [], hw => by cases hw
  | x :: xs, hw => by
      simp only [List.countP_cons]
      rcases List.mem_cons.mp hw with rfl | hmem
      · simp [hw1, hw2]
        exact countP_le_of_imp p₁ p₂ himp xs
      · have ih := countP_lt_of_imp_witness p₁ p₂ himp hw1 hw2 hmem
        cases hp1 : p₁ x with
        | false =>
            cases hp2 : p₂ x <;> simp <;> omega
        | true =>
            have hp2 := himp x hp1
            simp [hp2]
            omega

/-- `countAssigned ρ` never exceeds `n`. -/
theorem countAssigned_le {n : Nat} (ρ : PartialAssign n) : countAssigned ρ ≤ n := by
  dsimp only [countAssigned]
  simpa only [List.length_finRange] using List.countP_le_length (p := fun v => (ρ v).isSome)
    (l := List.finRange n)

/-- `AssignSub ρ₁ ρ₂` implies `countAssigned ρ₁ ≤ countAssigned ρ₂`. -/
theorem countAssigned_mono {n : Nat} {ρ₁ ρ₂ : PartialAssign n}
    (hsub : AssignSub ρ₁ ρ₂) : countAssigned ρ₁ ≤ countAssigned ρ₂ := by
  refine countP_le_of_imp _ _ (fun v hv => ?_) (List.finRange n)
  cases h : ρ₁ v with
  | none => rw [h] at hv; cases hv
  | some b => rw [hsub v b h]; rfl

/-- If `AssignSub ρ₁ ρ₂` and some variable `w` is unassigned in `ρ₁` yet assigned in `ρ₂`,
then `countAssigned ρ₁ + 1 ≤ countAssigned ρ₂`. -/
theorem countAssigned_lt_of_witness {n : Nat} {ρ₁ ρ₂ : PartialAssign n}
    (hsub : AssignSub ρ₁ ρ₂) {w : Fin n} (hnone : ρ₁ w = none) {b : Bool} (hsome : ρ₂ w = some b) :
    countAssigned ρ₁ + 1 ≤ countAssigned ρ₂ := by
  refine countP_lt_of_imp_witness (fun v => (ρ₁ v).isSome) (fun v => (ρ₂ v).isSome)
    (fun v hv => ?_) (by simp [hnone]) (by simp [hsome]) (List.mem_finRange w)
  cases h : ρ₁ v with
  | none => rw [h] at hv; cases hv
  | some b' => rw [hsub v b' h]; rfl

/-- Search clause `c` for a unit literal under partial assignment `ρ`. -/
def findUnitLitInAssign? {n : Nat} (ρ : PartialAssign n) (c : Clause n) :
    List (Lit n) → Option (Lit n)
  | [] => none
  | lt :: rest =>
      if (ρ lt.var).isNone && c.all (fun p => decide (p = lt) || p.falsifiedBy ρ)
      then some lt
      else findUnitLitInAssign? ρ c rest

private theorem findUnitLitInAssign_some {n : Nat} {ρ : PartialAssign n} {c : Clause n} :
    ∀ {xs : List (Lit n)} {lt : Lit n},
      findUnitLitInAssign? ρ c xs = some lt →
      lt ∈ xs ∧ ρ lt.var = none ∧ ∀ p ∈ c, p ≠ lt → p.falsifiedBy ρ = true
  | [], _, h => by cases h
  | x :: xs, lt, h => by
      dsimp only [findUnitLitInAssign?] at h
      split_ifs at h with hok
      · cases h
        simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, List.all_eq_true,
          Bool.or_eq_true, decide_eq_true_eq] at hok
        refine ⟨List.mem_cons_self, hok.1, fun p hp hne => ?_⟩
        rcases hok.2 p hp with rfl | hf
        · exact absurd rfl hne
        · exact hf
      · obtain ⟨hm, hn, ha⟩ := findUnitLitInAssign_some h
        exact ⟨List.mem_cons_of_mem _ hm, hn, ha⟩

private theorem findUnitLitInAssign_none {n : Nat} {ρ : PartialAssign n} {c : Clause n} :
    ∀ {xs : List (Lit n)},
      findUnitLitInAssign? ρ c xs = none →
      ∀ lt ∈ xs, ρ lt.var = none → ∃ p ∈ c, p ≠ lt ∧ p.falsifiedBy ρ = false
  | [], _, _, h, _ => by cases h
  | x :: xs, h, lt, hlt, hnone => by
      dsimp only [findUnitLitInAssign?] at h
      by_cases hok :
          ((ρ x.var).isNone && c.all (fun p => decide (p = x) || p.falsifiedBy ρ)) = true
      · simp only [hok, ↓reduceIte] at h; cases h
      · have hokf :
            ((ρ x.var).isNone && c.all (fun p => decide (p = x) || p.falsifiedBy ρ)) = false :=
          Bool.eq_false_iff.mpr hok
        simp only [hokf, Bool.false_eq_true, ↓reduceIte] at h
        rcases List.mem_cons.mp hlt with rfl | hmem
        · have hall : c.all (fun p => decide (p = lt) || p.falsifiedBy ρ) = false := by
            cases ha : c.all (fun p => decide (p = lt) || p.falsifiedBy ρ)
            · rfl
            · exfalso
              have htrue : ((ρ lt.var).isNone &&
                  c.all (fun p => decide (p = lt) || p.falsifiedBy ρ)) = true := by
                simp [hnone, ha]
              rw [htrue] at hokf; cases hokf
          obtain ⟨p, hp, hneg⟩ := all_eq_false_exists _ hall
          simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hneg
          exact ⟨p, hp, hneg.1, hneg.2⟩
        · exact findUnitLitInAssign_none h lt hmem hnone

/-- Search database `db` for a unit literal under partial assignment `ρ`. -/
def findUnitAssign? {n : Nat} (db : List (Clause n)) (ρ : PartialAssign n) : Option (Lit n) :=
  match db with
  | [] => none
  | c :: cs =>
      match findUnitLitInAssign? ρ c c with
      | some lt => some lt
      | none => findUnitAssign? cs ρ

private theorem findUnitAssign_some {n : Nat} :
    ∀ {db : List (Clause n)} {ρ : PartialAssign n} {lt : Lit n},
      findUnitAssign? db ρ = some lt →
      ∃ c ∈ db, lt ∈ c ∧ ρ lt.var = none ∧ ∀ p ∈ c, p ≠ lt → p.falsifiedBy ρ = true
  | [], _, _, h => by cases h
  | c :: cs, ρ, lt, h => by
      dsimp only [findUnitAssign?] at h
      cases hf : findUnitLitInAssign? ρ c c with
      | some x =>
          rw [hf] at h; cases h
          obtain ⟨hm, hn, ha⟩ := findUnitLitInAssign_some hf
          exact ⟨c, List.mem_cons_self, hm, hn, ha⟩
      | none =>
          rw [hf] at h
          obtain ⟨c', hc', hm, hn, ha⟩ := findUnitAssign_some h
          exact ⟨c', List.mem_cons_of_mem _ hc', hm, hn, ha⟩

private theorem findUnitAssign_none {n : Nat} :
    ∀ {db : List (Clause n)} {ρ : PartialAssign n},
      findUnitAssign? db ρ = none →
      ∀ c ∈ db, ∀ lt ∈ c, ρ lt.var = none → ∃ p ∈ c, p ≠ lt ∧ p.falsifiedBy ρ = false
  | [], _, _, _, h, _, _, _ => by cases h
  | c :: cs, ρ, h, d, hd, lt, hlt, hnone => by
      dsimp only [findUnitAssign?] at h
      cases hf : findUnitLitInAssign? ρ c c with
      | some x => rw [hf] at h; cases h
      | none =>
          rw [hf] at h
          rcases List.mem_cons.mp hd with rfl | hmem
          · exact findUnitLitInAssign_none hf lt hlt hnone
          · exact findUnitAssign_none h d hmem lt hlt hnone

/-- Fuel-bounded unit-propagation closure on partial assignments. Returns `none` if UP
reaches a conflict clause in `db`, or `some ρ'` at UP-quiescence. -/
def upCloseAssign {n : Nat} (db : List (Clause n)) :
    Nat → PartialAssign n → Option (PartialAssign n)
  | 0, ρ => if db.any (fun c => c.falsifiedBy ρ) then none else some ρ
  | fuel + 1, ρ =>
      if db.any (fun c => c.falsifiedBy ρ) then none
      else match findUnitAssign? db ρ with
           | none => some ρ
           | some lt => upCloseAssign db fuel (assignSet ρ lt.var lt.sign)

private theorem assignSub_assignSet_of_none {n : Nat} {ρ : PartialAssign n}
    {v : Fin n} {b : Bool} (hnone : ρ v = none) : AssignSub ρ (assignSet ρ v b) := by
  intro w bw hw
  by_cases hvw : w = v
  · subst hvw; rw [hnone] at hw; cases hw
  · rw [assignSet_ne _ hvw]; exact hw

private theorem upCloseAssign_sound_least {n : Nat} {db : List (Clause n)} :
    ∀ (fuel : Nat) {ρ₀ ρTarget : PartialAssign n},
      AssignSub ρ₀ ρTarget →
      IsUPQuiescentAssign db ρTarget →
      n < countAssigned ρ₀ + fuel →
      ∃ ρ', upCloseAssign db fuel ρ₀ = some ρ' ∧
        AssignSub ρ₀ ρ' ∧ AssignSub ρ' ρTarget ∧ IsUPQuiescentAssign db ρ'
  | 0, ρ₀, _, _, _, hcnt => by
      have hle := countAssigned_le ρ₀
      omega
  | fuel + 1, ρ₀, ρTarget, hsub, hq, hcnt => by
      have hno_conf : db.any (fun c => c.falsifiedBy ρ₀) = false := by
        cases h : db.any (fun c => c.falsifiedBy ρ₀) with
        | false => rfl
        | true =>
            exfalso
            obtain ⟨c, hc, hcf⟩ := List.any_eq_true.mp h
            have hc' := Clause.falsifiedBy_of_sub hsub hcf
            rw [hq.1 c hc] at hc'
            cases hc'
      dsimp only [upCloseAssign]
      rw [hno_conf]
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hfu : findUnitAssign? db ρ₀ with
      | none =>
          refine ⟨ρ₀, rfl, assignSub_refl ρ₀, hsub, fun c hc => ?_, findUnitAssign_none hfu⟩
          cases hf : c.falsifiedBy ρ₀ with
          | false => rfl
          | true =>
              exfalso
              have hany : db.any (fun d => d.falsifiedBy ρ₀) = true := List.any_eq_true.mpr ⟨c, hc, hf⟩
              rw [hany] at hno_conf
              cases hno_conf
      | some lt =>
          obtain ⟨c, hc, hlt, hnone, hall⟩ := findUnitAssign_some hfu
          have hallT : ∀ p ∈ c, p ≠ lt → p.falsifiedBy ρTarget = true := fun p hp hne =>
            lit_falsifiedBy_of_sub hsub (hall p hp hne)
          have hrhoT : ρTarget lt.var = some lt.sign := by
            cases hrv : ρTarget lt.var with
            | none =>
                obtain ⟨p, hp, hne, hnf⟩ := hq.2 c hc lt hlt hrv
                rw [hallT p hp hne] at hnf
                cases hnf
            | some b =>
                cases hsb : b == lt.sign with
                | true => rw [beq_iff_eq.mp hsb]
                | false =>
                    exfalso
                    have hfl : lt.falsifiedBy ρTarget = true := by
                      dsimp only [Lit.falsifiedBy]
                      rw [hrv]
                      cases b <;> cases hs : lt.sign <;> simp [hs] at hsb ⊢
                    have hcf : c.falsifiedBy ρTarget = true :=
                      (Clause.falsifiedBy_iff ρTarget c).mpr fun p hp => by
                        by_cases hpe : p = lt
                        · rw [hpe]; exact beq_iff_eq.mp hfl
                        · exact beq_iff_eq.mp (hallT p hp hpe)
                    rw [hq.1 c hc] at hcf
                    cases hcf
          have hsub_step : AssignSub ρ₀ (assignSet ρ₀ lt.var lt.sign) :=
            assignSub_assignSet_of_none hnone
          have hsub_tgt : AssignSub (assignSet ρ₀ lt.var lt.sign) ρTarget := by
            intro w bw hw
            by_cases hwv : w = lt.var
            · subst hwv; rw [assignSet_self] at hw; cases hw; exact hrhoT
            · rw [assignSet_ne _ hwv] at hw; exact hsub w bw hw
          have hcnt_up : countAssigned ρ₀ + 1 ≤ countAssigned (assignSet ρ₀ lt.var lt.sign) :=
            countAssigned_lt_of_witness hsub_step hnone (assignSet_self ρ₀ lt.var lt.sign)
          obtain ⟨ρ', hup', h1', h2', hq'⟩ :=
            upCloseAssign_sound_least fuel hsub_tgt hq (by omega)
          exact ⟨ρ', hup', assignSub_trans hsub_step h1', h2', hq'⟩

private theorem upCloseAssign_exact_of_least {n : Nat} {db : List (Clause n)}
    {ρ₀ ρTarget : PartialAssign n}
    (hsub : AssignSub ρ₀ ρTarget) (hq : IsUPQuiescentAssign db ρTarget)
    (hleast : ∀ ρ, AssignSub ρ₀ ρ → IsUPQuiescentAssign db ρ → AssignSub ρTarget ρ) :
    ∃ ρ', upCloseAssign db (n + 1) ρ₀ = some ρ' ∧ ∀ v : Fin n, ρ' v = ρTarget v := by
  obtain ⟨ρ', hup', h0', hsub', hq'⟩ := upCloseAssign_sound_least (n + 1) hsub hq (by omega)
  have hrev := hleast ρ' h0' hq'
  refine ⟨ρ', hup', fun v => ?_⟩
  cases hv : ρ' v with
  | some b => exact (hsub' v b hv).symm
  | none =>
      cases ht : ρTarget v with
      | none => rfl
      | some b => rw [hrev v b ht] at hv; cases hv

/-- Seed partial assignment falsifying every literal in `ls`. -/
def seedAssign {n : Nat} : List (Lit n) → PartialAssign n
  | [] => emptyAssign n
  | l :: ls => assignSet (seedAssign ls) l.var (!l.sign)

private theorem seedAssign_sub {n : Nat} {ρ : PartialAssign n} :
    ∀ {ls : List (Lit n)}, (∀ l ∈ ls, l.falsifiedBy ρ = true) → AssignSub (seedAssign ls) ρ
  | [], _, _, _, h => by simp [seedAssign, emptyAssign] at h
  | l :: ls, hf, v, b, hv => by
      dsimp only [seedAssign] at hv
      by_cases hvw : v = l.var
      · subst hvw
        rw [assignSet_self] at hv
        cases hv
        exact beq_iff_eq.mp (hf l List.mem_cons_self)
      · rw [assignSet_ne _ hvw] at hv
        exact seedAssign_sub (fun x hx => hf x (List.mem_cons_of_mem _ hx)) v b hv

/-- Bounded score (`≤ n + 1`) of `seedAssign pref` under unit propagation in `db`:
`n + 1` on conflict (`none`), or `countAssigned ρ` at UP-quiescence (`some ρ`). -/
def upScore {n : Nat} (db : List (Clause n)) (pref : List (Lit n)) : Nat :=
  match upCloseAssign db (n + 1) (seedAssign pref) with
  | none => n + 1
  | some ρ => countAssigned ρ

/-- Every `upScore db pref` is bounded by `n + 1`. -/
theorem upScore_le {n : Nat} (db : List (Clause n)) (pref : List (Lit n)) :
    upScore db pref ≤ n + 1 := by
  dsimp only [upScore]
  cases upCloseAssign db (n + 1) (seedAssign pref) with
  | none => exact Nat.le_refl _
  | some ρ => exact Nat.le_succ_of_le (countAssigned_le ρ)

private theorem upCloseAssign_some_spec {n : Nat} {db : List (Clause n)} :
    ∀ (fuel : Nat) {ρ₀ ρ' : PartialAssign n},
      upCloseAssign db fuel ρ₀ = some ρ' →
      n < countAssigned ρ₀ + fuel →
      AssignSub ρ₀ ρ' ∧ IsUPQuiescentAssign db ρ'
  | 0, ρ₀, _, _, hcnt => by
      have hle := countAssigned_le ρ₀
      omega
  | fuel + 1, ρ₀, ρ', h, hcnt => by
      dsimp only [upCloseAssign] at h
      by_cases hconf : db.any (fun c => c.falsifiedBy ρ₀) = true
      · simp only [hconf, ↓reduceIte] at h; cases h
      · have hconff : db.any (fun c => c.falsifiedBy ρ₀) = false := Bool.eq_false_iff.mpr hconf
        simp only [hconff, Bool.false_eq_true, ↓reduceIte] at h
        cases hfu : findUnitAssign? db ρ₀ with
        | none =>
            rw [hfu] at h
            cases h
            refine ⟨assignSub_refl ρ₀, fun c hc => ?_, findUnitAssign_none hfu⟩
            cases hf : c.falsifiedBy ρ₀ with
            | false => rfl
            | true =>
                exfalso
                have hany : db.any (fun d => d.falsifiedBy ρ₀) = true :=
                  List.any_eq_true.mpr ⟨c, hc, hf⟩
                rw [hany] at hconff; cases hconff
        | some lt =>
            rw [hfu] at h
            obtain ⟨_, _, _, hnone, _⟩ := findUnitAssign_some hfu
            have hstep := assignSub_assignSet_of_none (b := lt.sign) hnone
            have hinc := countAssigned_lt_of_witness hstep hnone (assignSet_self ρ₀ lt.var lt.sign)
            obtain ⟨hsub, hq⟩ := upCloseAssign_some_spec fuel h (by omega)
            exact ⟨assignSub_trans hstep hsub, hq⟩

/-- Monotonicity of `upScore` under database growth (`db ⊆ db'`). -/
theorem upScore_mono {n : Nat} {db db' : List (Clause n)}
    (hsub : ∀ c ∈ db, c ∈ db') (pref : List (Lit n)) :
    upScore db pref ≤ upScore db' pref := by
  dsimp only [upScore]
  cases h2 : upCloseAssign db' (n + 1) (seedAssign pref) with
  | none =>
      cases h1 : upCloseAssign db (n + 1) (seedAssign pref) with
      | none => exact Nat.le_refl _
      | some ρ₁ => exact Nat.le_succ_of_le (countAssigned_le ρ₁)
  | some ρ₂ =>
      obtain ⟨hsub2, hq2⟩ := upCloseAssign_some_spec (n + 1) h2 (by omega)
      have hq1 := isUPQuiescentAssign_mono hsub hq2
      obtain ⟨ρ₁, hup1, _, h12, _⟩ := upCloseAssign_sound_least (n + 1) hsub2 hq1 (by omega)
      rw [hup1]
      exact countAssigned_mono h12

/-- Total UP-closure potential across prefixes `ls.take k` for `k = 0, ..., m`. -/
def sumUpScore {n : Nat} (db : List (Clause n)) (ls : List (Lit n)) : Nat → Nat
  | 0 => upScore db []
  | k + 1 => sumUpScore db ls k + upScore db (ls.take (k + 1))

/-- Upper bound `sumUpScore db ls m ≤ (m + 1) * (n + 1)`. -/
theorem sumUpScore_le {n : Nat} (db : List (Clause n)) (ls : List (Lit n)) :
    ∀ m : Nat, sumUpScore db ls m ≤ (m + 1) * (n + 1)
  | 0 => by simp [sumUpScore, upScore_le]
  | m + 1 => by
      have ih := sumUpScore_le db ls m
      have hu := upScore_le db (ls.take (m + 1))
      dsimp only [sumUpScore]
      rw [Nat.succ_mul]
      omega

/-- Monotonicity of `sumUpScore` under database growth (`db ⊆ db'`). -/
theorem sumUpScore_mono {n : Nat} {db db' : List (Clause n)}
    (hsub : ∀ c ∈ db, c ∈ db') (ls : List (Lit n)) :
    ∀ m : Nat, sumUpScore db ls m ≤ sumUpScore db' ls m
  | 0 => upScore_mono hsub []
  | m + 1 => Nat.add_le_add (sumUpScore_mono hsub ls m) (upScore_mono hsub (ls.take (m + 1)))

/-- Strict potential increase `sumUpScore db ls m + 1 ≤ sumUpScore db' ls m` when index
`k ≤ m` achieves a strict `upScore` increase. -/
theorem sumUpScore_lt_of_witness {n : Nat} {db db' : List (Clause n)}
    (hsub : ∀ c ∈ db, c ∈ db') (ls : List (Lit n)) {k : Nat}
    (hk_inc : upScore db (ls.take k) + 1 ≤ upScore db' (ls.take k)) :
    ∀ {m : Nat}, k ≤ m → sumUpScore db ls m + 1 ≤ sumUpScore db' ls m
  | 0, hle => by
      have hk0 : k = 0 := by omega
      subst hk0
      simpa [sumUpScore] using hk_inc
  | m + 1, hle => by
      dsimp only [sumUpScore]
      by_cases hke : k = m + 1
      · subst hke
        have h1 := sumUpScore_mono hsub ls m
        omega
      · have hle' : k ≤ m := by omega
        have ih := sumUpScore_lt_of_witness hsub ls hk_inc hle'
        have hm1 := upScore_mono hsub (ls.take (m + 1))
        omega

/-! ## Section 2: Deterministic `runUP` on Trails & Soundness of Decision Trails -/

/-- Find the index of a clause in `db` already falsified by `trailAssign tr`. -/
def findConflictClauseAux? {n : Nat} (tr : List (TrailEntry n)) (idx : Nat) :
    List (Clause n) → Option Nat
  | [] => none
  | c :: cs =>
      if c.falsifiedBy (trailAssign tr) then some idx
      else findConflictClauseAux? tr (idx + 1) cs

/-- Find the first index `idx` in `db` whose clause is falsified by `trailAssign tr`. -/
def findConflictClause? {n : Nat} (db : List (Clause n)) (tr : List (TrailEntry n)) : Option Nat :=
  findConflictClauseAux? tr 0 db

private theorem findConflictClauseAux_some {n : Nat} {tr : List (TrailEntry n)} :
    ∀ {idx : Nat} {xs : List (Clause n)} {cIdx : Nat},
      findConflictClauseAux? tr idx xs = some cIdx →
      idx ≤ cIdx ∧
      (∃ c, xs[cIdx - idx]? = some c ∧ c.falsifiedBy (trailAssign tr) = true)
  | _, [], _, h => by cases h
  | idx, c :: cs, cIdx, h => by
      dsimp only [findConflictClauseAux?] at h
      split_ifs at h with hcf
      · cases h
        exact ⟨Nat.le_refl _, c, by simp [hcf]⟩
      · obtain ⟨hle, d, hd, hdf⟩ := findConflictClauseAux_some h
        refine ⟨Nat.le_trans (Nat.le_succ _) hle, d, ?_, hdf⟩
        cases hsub : cIdx - idx with
        | zero => omega
        | succ d' =>
            have hdeq : d' = cIdx - (idx + 1) := by omega
            simpa [hsub, ← hdeq] using hd

private theorem findConflictClause_some {n : Nat} {db : List (Clause n)} {tr : List (TrailEntry n)}
    {cIdx : Nat} (h : findConflictClause? db tr = some cIdx) :
    ∃ c, db[cIdx]? = some c ∧ c.falsifiedBy (trailAssign tr) = true := by
  obtain ⟨_, c, hc, hcf⟩ := findConflictClauseAux_some h
  simpa [Nat.sub_zero] using ⟨c, hc, hcf⟩

private theorem findConflictClauseAux_none {n : Nat} {tr : List (TrailEntry n)} :
    ∀ {idx : Nat} {xs : List (Clause n)},
      findConflictClauseAux? tr idx xs = none →
      ∀ c ∈ xs, c.falsifiedBy (trailAssign tr) = false
  | _, [], _, _, hc => by cases hc
  | idx, c :: cs, h, d, hd => by
      dsimp only [findConflictClauseAux?] at h
      by_cases hcf : c.falsifiedBy (trailAssign tr) = true
      · simp only [hcf, ↓reduceIte] at h; cases h
      · have hcff : c.falsifiedBy (trailAssign tr) = false := Bool.eq_false_iff.mpr hcf
        simp only [hcff, Bool.false_eq_true, ↓reduceIte] at h
        rcases List.mem_cons.mp hd with rfl | hmem
        · exact hcff
        · exact findConflictClauseAux_none h d hmem

private theorem findConflictClause_none {n : Nat} {db : List (Clause n)} {tr : List (TrailEntry n)}
    (h : findConflictClause? db tr = none) :
    ∀ c ∈ db, c.falsifiedBy (trailAssign tr) = false :=
  findConflictClauseAux_none h

/-- Search clause `rC` for a unit literal relative to `tr`. -/
def findUnitLitInClause? {n : Nat} (tr : List (TrailEntry n)) (rC : Clause n) :
    List (Lit n) → Option (Lit n)
  | [] => none
  | lt :: rest =>
      if !(trailHasVar tr lt.var) &&
         rC.all (fun p => decide (p = lt) || p.falsifiedBy (trailAssign tr))
      then some lt
      else findUnitLitInClause? tr rC rest

private theorem findUnitLitInClause_some {n : Nat} {tr : List (TrailEntry n)} {rC : Clause n} :
    ∀ {xs : List (Lit n)} {lt : Lit n},
      findUnitLitInClause? tr rC xs = some lt →
      lt ∈ xs ∧ trailHasVar tr lt.var = false ∧
      rC.all (fun p => decide (p = lt) || p.falsifiedBy (trailAssign tr)) = true
  | [], _, h => by cases h
  | x :: xs, lt, h => by
      dsimp only [findUnitLitInClause?] at h
      by_cases hok :
          (!(trailHasVar tr x.var) &&
            rC.all (fun p => decide (p = x) || p.falsifiedBy (trailAssign tr))) = true
      · simp only [hok, ↓reduceIte] at h
        cases h
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hok
        exact ⟨List.mem_cons_self, hok.1, hok.2⟩
      · have hokf :
            (!(trailHasVar tr x.var) &&
              rC.all (fun p => decide (p = x) || p.falsifiedBy (trailAssign tr))) = false :=
          Bool.eq_false_iff.mpr hok
        simp only [hokf, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨hm, hn, ha⟩ := findUnitLitInClause_some h
        exact ⟨List.mem_cons_of_mem _ hm, hn, ha⟩

private theorem trailHasVar_false_iff_assign_none {n : Nat} :
    ∀ {tr : List (TrailEntry n)} {v : Fin n},
      trailHasVar tr v = false ↔ trailAssign tr v = none
  | [], _ => ⟨fun _ => rfl, fun _ => rfl⟩
  | e :: rest, v => by
      simp only [trailHasVar, List.any_cons, Bool.or_eq_false_iff, decide_eq_false_iff_not, trailAssign]
      constructor
      · intro ⟨hne, hrest⟩
        rw [assignSet_ne _ (Ne.symm hne)]
        exact (trailHasVar_false_iff_assign_none).mp hrest
      · intro h
        by_cases heqv : e.entryLit.var = v
        · rw [heqv, assignSet_self] at h; cases h
        · rw [assignSet_ne _ (Ne.symm heqv)] at h
          exact ⟨heqv, (trailHasVar_false_iff_assign_none).mpr h⟩

private theorem findUnitLitInClause_none {n : Nat} {tr : List (TrailEntry n)} {rC : Clause n} :
    ∀ {xs : List (Lit n)},
      findUnitLitInClause? tr rC xs = none →
      ∀ lt ∈ xs, trailAssign tr lt.var = none →
        ∃ p ∈ rC, p ≠ lt ∧ p.falsifiedBy (trailAssign tr) = false
  | [], _, _, h, _ => by cases h
  | x :: xs, h, lt, hlt, hnone => by
      dsimp only [findUnitLitInClause?] at h
      have hnv : trailHasVar tr lt.var = false :=
        (trailHasVar_false_iff_assign_none).mpr hnone
      by_cases hok :
          (!(trailHasVar tr x.var) &&
            rC.all (fun p => decide (p = x) || p.falsifiedBy (trailAssign tr))) = true
      · simp only [hok, ↓reduceIte] at h; cases h
      · have hokf :
            (!(trailHasVar tr x.var) &&
              rC.all (fun p => decide (p = x) || p.falsifiedBy (trailAssign tr))) = false :=
          Bool.eq_false_iff.mpr hok
        simp only [hokf, Bool.false_eq_true, ↓reduceIte] at h
        rcases List.mem_cons.mp hlt with rfl | hmem
        · have hall : rC.all (fun p => decide (p = lt) || p.falsifiedBy (trailAssign tr)) = false := by
            cases ha : rC.all (fun p => decide (p = lt) || p.falsifiedBy (trailAssign tr))
            · rfl
            · exfalso
              have htrue : (!(trailHasVar tr lt.var) &&
                  rC.all (fun p => decide (p = lt) || p.falsifiedBy (trailAssign tr))) = true := by
                simp [hnv, ha]
              rw [htrue] at hokf; cases hokf
          obtain ⟨p, hp, hneg⟩ := all_eq_false_exists _ hall
          simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hneg
          exact ⟨p, hp, hneg.1, hneg.2⟩
        · exact findUnitLitInClause_none h lt hmem hnone

/-- Search database `db` starting from `idx` for the first valid unit reason `(rIdx, lt)`. -/
def findUnitStepAux? {n : Nat} (tr : List (TrailEntry n)) (idx : Nat) :
    List (Clause n) → Option (Nat × Lit n)
  | [] => none
  | c :: cs =>
      match findUnitLitInClause? tr c c with
      | some lt => some (idx, lt)
      | none => findUnitStepAux? tr (idx + 1) cs

/-- Find the first valid unit propagation `(rIdx, lt)` in `db` relative to `tr`. -/
def findUnitStep? {n : Nat} (db : List (Clause n)) (tr : List (TrailEntry n)) :
    Option (Nat × Lit n) :=
  findUnitStepAux? tr 0 db

private theorem findUnitStepAux_some {n : Nat} {tr : List (TrailEntry n)} :
    ∀ {idx : Nat} {xs : List (Clause n)} {rIdx : Nat} {lt : Lit n},
      findUnitStepAux? tr idx xs = some (rIdx, lt) →
      idx ≤ rIdx ∧
      ∃ rC, xs[rIdx - idx]? = some rC ∧
        lt ∈ rC ∧ trailHasVar tr lt.var = false ∧
        rC.all (fun p => decide (p = lt) || p.falsifiedBy (trailAssign tr)) = true
  | _, [], _, _, h => by cases h
  | idx, c :: cs, rIdx, lt, h => by
      dsimp only [findUnitStepAux?] at h
      cases hfu : findUnitLitInClause? tr c c with
      | some x =>
          rw [hfu] at h; cases h
          obtain ⟨hm, hn, ha⟩ := findUnitLitInClause_some hfu
          exact ⟨Nat.le_refl _, c, by simp, hm, hn, ha⟩
      | none =>
          rw [hfu] at h
          obtain ⟨hle, rC, hget, hm, hn, ha⟩ := findUnitStepAux_some h
          refine ⟨Nat.le_trans (Nat.le_succ _) hle, rC, ?_, hm, hn, ha⟩
          cases hsub : rIdx - idx with
          | zero => omega
          | succ d' =>
              have hdeq : d' = rIdx - (idx + 1) := by omega
              simpa [hsub, ← hdeq] using hget

private theorem findUnitStep_some {n : Nat} {db : List (Clause n)} {tr : List (TrailEntry n)}
    {rIdx : Nat} {lt : Lit n} (h : findUnitStep? db tr = some (rIdx, lt)) :
    isUnitReason db tr lt rIdx = true := by
  obtain ⟨_, rC, hget, hm, hn, ha⟩ := findUnitStepAux_some h
  rw [Nat.sub_zero] at hget
  dsimp only [isUnitReason]
  rw [hget]
  simp only [Bool.and_eq_true, Bool.not_eq_true', memBool, List.any_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨lt, hm, rfl⟩, hn⟩, ha⟩

private theorem findUnitStepAux_none {n : Nat} {tr : List (TrailEntry n)} :
    ∀ {idx : Nat} {xs : List (Clause n)},
      findUnitStepAux? tr idx xs = none →
      ∀ c ∈ xs, ∀ lt ∈ c, trailAssign tr lt.var = none →
        ∃ p ∈ c, p ≠ lt ∧ p.falsifiedBy (trailAssign tr) = false
  | _, [], _, _, hc, _, _, _ => by cases hc
  | idx, c :: cs, h, d, hd, lt, hlt, hnone => by
      dsimp only [findUnitStepAux?] at h
      cases hfu : findUnitLitInClause? tr c c with
      | some _ => rw [hfu] at h; cases h
      | none =>
          rw [hfu] at h
          rcases List.mem_cons.mp hd with rfl | hmem
          · exact findUnitLitInClause_none hfu lt hlt hnone
          · exact findUnitStepAux_none h d hmem lt hlt hnone

private theorem findUnitStep_none {n : Nat} {db : List (Clause n)} {tr : List (TrailEntry n)}
    (h : findUnitStep? db tr = none) :
    ∀ c ∈ db, ∀ lt ∈ c, trailAssign tr lt.var = none →
      ∃ p ∈ c, p ≠ lt ∧ p.falsifiedBy (trailAssign tr) = false :=
  findUnitStepAux_none h

/-- Predicate asserting that every decision entry (`reason? = none`) on `tr` has its literal
of the form `litNeg p` for some `p ∈ decs`. -/
def TrailDecisionsFrom {n : Nat} (decs : List (Lit n)) (tr : List (TrailEntry n)) : Prop :=
  ∀ e ∈ tr, e.reason? = none → ∃ p ∈ decs, e.entryLit = litNeg p

/-- `TrailDecisionsFrom` weakens monotonically when extending `decs`. -/
theorem trailDecisionsFrom_mono {n : Nat} {d₁ d₂ : List (Lit n)}
    (hsub : ∀ p ∈ d₁, p ∈ d₂) {tr : List (TrailEntry n)}
    (ht : TrailDecisionsFrom d₁ tr) : TrailDecisionsFrom d₂ tr := by
  intro e he hr
  obtain ⟨p, hp, heq⟩ := ht e he hr
  exact ⟨p, hsub p hp, heq⟩

/-- Any UP-quiescent assignment falsifying `decs` agrees with every entry on any well-formed
trail whose decisions all belong to `decs`. -/
theorem trailAssign_sub_of_decisions {n : Nat} {db : List (Clause n)} {decs : List (Lit n)}
    {ρ : PartialAssign n} (hq : IsUPQuiescentAssign db ρ)
    (hdecs : ∀ p ∈ decs, p.falsifiedBy ρ = true) :
    ∀ {tr : List (TrailEntry n)}, trailWF db tr = true → TrailDecisionsFrom decs tr →
      AssignSub (trailAssign tr) ρ
  | [], _, _, v, b, h => by simp [trailAssign, emptyAssign] at h
  | e :: rest, hwf, hdec, v, b, h => by
      have ih : AssignSub (trailAssign rest) ρ :=
        trailAssign_sub_of_decisions hq hdecs (trailWF_tail hwf)
          (fun e' he' hr' => hdec e' (List.mem_cons_of_mem _ he') hr')
      have he_rho : ρ e.entryLit.var = some e.entryLit.sign := by
        cases hr : e.reason? with
        | none =>
            obtain ⟨p, hp, hpe⟩ := hdec e List.mem_cons_self hr
            have hf := beq_iff_eq.mp (hdecs p hp)
            rw [hpe]; dsimp only [litNeg]; exact hf
        | some rIdx =>
            have hunit : isUnitReason db rest e.entryLit rIdx = true := by
              simp only [trailWF, hr, Bool.and_eq_true] at hwf
              exact hwf.1.2.2
            dsimp only [isUnitReason] at hunit
            cases hg : db[rIdx]? with
            | none => rw [hg] at hunit; cases hunit
            | some rC =>
                rw [hg] at hunit
                simp only [Bool.and_eq_true, memBool, List.any_eq_true, decide_eq_true_eq,
                  List.all_eq_true, Bool.or_eq_true] at hunit
                obtain ⟨⟨⟨x, hx, hxeq⟩, _⟩, hall⟩ := hunit
                have hm : e.entryLit ∈ rC := hxeq ▸ hx
                have hallR : ∀ p ∈ rC, p ≠ e.entryLit → p.falsifiedBy ρ = true := fun p hp hne => by
                  rcases hall p hp with rfl | hfp
                  · exact absurd rfl hne
                  · exact lit_falsifiedBy_of_sub ih hfp
                have hrCm := List.mem_of_getElem? hg
                cases hrv : ρ e.entryLit.var with
                | none =>
                    obtain ⟨p, hp, hne, hnf⟩ := hq.2 rC hrCm e.entryLit hm hrv
                    rw [hallR p hp hne] at hnf
                    cases hnf
                | some b' =>
                    cases hsb : b' == e.entryLit.sign with
                    | true => rw [beq_iff_eq.mp hsb]
                    | false =>
                        exfalso
                        have hfl : e.entryLit.falsifiedBy ρ = true := by
                          dsimp only [Lit.falsifiedBy]; rw [hrv]
                          cases b' <;> cases hs : e.entryLit.sign <;> simp [hs] at hsb ⊢
                        have hcf : rC.falsifiedBy ρ = true :=
                          (Clause.falsifiedBy_iff ρ rC).mpr fun p hp => by
                            by_cases hpe : p = e.entryLit
                            · rw [hpe]; exact beq_iff_eq.mp hfl
                            · exact beq_iff_eq.mp (hallR p hp hpe)
                        rw [hq.1 rC hrCm] at hcf
                        cases hcf
      dsimp only [trailAssign] at h
      by_cases hv : v = e.entryLit.var
      · subst hv; rw [assignSet_self] at h; cases h; exact he_rho
      · rw [assignSet_ne _ hv] at h; exact ih v b h

/-- Deterministic unit-propagation runner returning `(steps, tr', conflictIdx?)`. -/
def runUP {n : Nat} (db : List (Clause n)) :
    Nat → List (TrailEntry n) → List (CDCLStep n) × List (TrailEntry n) × Option Nat
  | 0, tr => ([], tr, findConflictClause? db tr)
  | fuel + 1, tr =>
      match findConflictClause? db tr with
      | some cIdx => ([], tr, some cIdx)
      | none =>
          match findUnitStep? db tr with
          | none => ([], tr, none)
          | some (rIdx, lt) =>
              let stp := CDCLStep.unitProp rIdx lt
              let tr' := ⟨lt, currentLevel tr, some rIdx⟩ :: tr
              let res := runUP db fuel tr'
              (stp :: res.1, res.2.1, res.2.2)

private theorem runUP_spec {n : Nat} {db : List (Clause n)} :
    ∀ (fuel : Nat) {tr : List (TrailEntry n)} {decs : List (Lit n)} {L : Nat},
      trailWF db tr = true →
      TrailDecisionsFrom decs tr →
      (∀ e ∈ tr, e.level ≤ L) →
      currentLevel tr = L →
      n < tr.length + fuel →
      let res := runUP db fuel tr
      cdclStepsValid { db := db, tr := tr } res.1 = true ∧
      (cdclExec { db := db, tr := tr } res.1).db = db ∧
      (cdclExec { db := db, tr := tr } res.1).tr = res.2.1 ∧
      trailWF db res.2.1 = true ∧
      TrailDecisionsFrom decs res.2.1 ∧
      (∀ e ∈ res.2.1, e.level ≤ L) ∧
      currentLevel res.2.1 = L ∧
      res.1.length + tr.length = res.2.1.length ∧
      (∃ suff, res.2.1 = suff ++ tr ∧ ∀ e ∈ suff, e.level = L) ∧
      (∀ v b, trailAssign tr v = some b → trailAssign res.2.1 v = some b) ∧
      (match res.2.2 with
       | some cIdx => ∃ c, db[cIdx]? = some c ∧ c.falsifiedBy (trailAssign res.2.1) = true
       | none => IsUPQuiescentAssign db (trailAssign res.2.1))
  | 0, tr, _, _, hwf, _, _, _, hlen => by
      have hle := trail_length_le_of_nodup (trailWF_nodup hwf)
      omega
  | fuel + 1, tr, decs, L, hwf, hdec, hle, hcur, hlen => by
      dsimp only [runUP]
      cases hcf : findConflictClause? db tr with
      | some cIdx =>
          refine ⟨rfl, rfl, rfl, hwf, hdec, hle, hcur, Nat.zero_add _, ⟨[], rfl, fun _ h => by cases h⟩,
            fun _ _ h => h, findConflictClause_some hcf⟩
      | none =>
          cases hfu : findUnitStep? db tr with
          | none =>
              refine ⟨rfl, rfl, rfl, hwf, hdec, hle, hcur, Nat.zero_add _, ⟨[], rfl, fun _ h => by cases h⟩,
                fun _ _ h => h, ⟨findConflictClause_none hcf, findUnitStep_none hfu⟩⟩
          | some p =>
              rcases p with ⟨rIdx, lt⟩
              have hunit : isUnitReason db tr lt rIdx = true := findUnitStep_some hfu
              have hvalid : (CDCLStep.unitProp rIdx lt).isValid { db := db, tr := tr } = true := hunit
              let tr1 : List (TrailEntry n) := ⟨lt, currentLevel tr, some rIdx⟩ :: tr
              have hwf1 : trailWF db tr1 = true :=
                trailWF_step (s := .unitProp rIdx lt) (st := { db := db, tr := tr }) hwf hvalid
              have hdec1 : TrailDecisionsFrom decs tr1 := fun e he hr => by
                rcases List.mem_cons.mp he with rfl | hmem
                · cases hr
                · exact hdec e hmem hr
              have hle1 : ∀ e ∈ tr1, e.level ≤ L := fun e he => by
                rcases List.mem_cons.mp he with rfl | hmem
                · dsimp only; omega
                · exact hle e hmem
              have hcur1 : currentLevel tr1 = L := by
                dsimp only [currentLevel, tr1]; exact hcur
              have hsub1 : ∀ v b, trailAssign tr v = some b → trailAssign tr1 v = some b := by
                intro v b hvb
                have hnin : trailHasVar tr lt.var = false := by
                  dsimp only [isUnitReason] at hunit
                  cases hg : db[rIdx]? with
                  | none => rw [hg] at hunit; cases hunit
                  | some rC =>
                      rw [hg] at hunit
                      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hunit
                      exact hunit.1.2
                have hne : v ≠ lt.var := fun hveq => by
                  subst hveq
                  obtain ⟨e, he, hl⟩ := mem_of_trailAssign_some hvb
                  have hh := trailHasVar_eq_true.mpr ⟨e, he, by rw [hl]⟩
                  rw [hh] at hnin
                  cases hnin
                dsimp only [trailAssign, tr1]
                rw [assignSet_ne _ hne]; exact hvb
              have hih := runUP_spec fuel (tr := tr1) hwf1 hdec1 hle1 hcur1 (by
                dsimp only [tr1, List.length_cons]; omega)
              obtain ⟨hv', hdb', htr', hwf', hdec', hle', hcur', hlen', ⟨suff, hsuff, hsuffL⟩,
                hsub', hout'⟩ := hih
              dsimp only [cdclStepsValid, cdclExec, CDCLStep.apply]
              refine ⟨?_, hdb', htr', hwf', hdec', hle', hcur', ?_, ?_, ?_, hout'⟩
              · simp only [Bool.and_eq_true]
                exact ⟨hvalid, hv'⟩
              · dsimp only [tr1, List.length_cons] at hlen' ⊢
                omega
              · refine ⟨suff ++ [⟨lt, currentLevel tr, some rIdx⟩], ?_, fun e he => ?_⟩
                · rw [hsuff]; simp [tr1]
                · rcases List.mem_append.mp he with h1 | h2
                  · exact hsuffL e h1
                  · obtain rfl := List.mem_singleton.mp h2; exact hcur
              · exact fun v b hvb => hsub' v b (hsub1 v b hvb)

/-! ## Section 3: Pipatsrisawat–Darwiche Bounded-Restart Absorption (`absorbClauseLit`) -/

/-- Prefix-snapshot invariant used across `walkOthers`: for every level `b ≤ currentLevel tr`,
there exists a prefix `others.take k` (`k ≤ pref.length`) whose UP-quiescent closure is `tr.dropWhile`. -/
def SnapshotInvariant {n : Nat} (db : List (Clause n)) (others pref : List (Lit n))
    (tr : List (TrailEntry n)) : Prop :=
  ∀ b : Nat, b ≤ currentLevel tr →
    ∃ k : Nat, k ≤ pref.length ∧
      let trb := tr.dropWhile (fun e => decide (b < e.level))
      trailWF db trb = true ∧
      IsUPQuiescentAssign db (trailAssign trb) ∧
      TrailDecisionsFrom (others.take k) trb ∧
      ∀ q ∈ others.take k, q.falsifiedBy (trailAssign trb) = true

private theorem dropWhile_id_of_le {n : Nat} (L : Nat) :
    ∀ {tr : List (TrailEntry n)}, (∀ e ∈ tr, e.level ≤ L) →
      tr.dropWhile (fun e => decide (L < e.level)) = tr
  | [], _ => rfl
  | e :: _, hle => by
      have h1 : e.level ≤ L := hle e List.mem_cons_self
      have hf : decide (L < e.level) = false := decide_eq_false (by omega)
      simp only [List.dropWhile, hf]

private theorem dropWhile_append_of_gt {n : Nat} {b : Nat} :
    ∀ {suff tr : List (TrailEntry n)},
      (∀ e ∈ suff, b < e.level) →
      (suff ++ tr).dropWhile (fun e => decide (b < e.level)) =
        tr.dropWhile (fun e => decide (b < e.level))
  | [], _, _ => rfl
  | e :: suff, tr, hgt => by
      have h1 : decide (b < e.level) = true := decide_eq_true (hgt e List.mem_cons_self)
      simp only [List.cons_append, List.dropWhile, h1]
      exact dropWhile_append_of_gt (fun x hx => hgt x (List.mem_cons_of_mem _ hx))

/-- Construct either a level-`0` `closeAtLevel0` step (when all conflict literals sit at level `0`)
or a `1UIP` `learn1UIP` step at `L₀ = maxLitLevel tr (dedupLits c₀) > 0`, followed by `restart`. -/
def mkConflictLearnSteps {n : Nat} (db : List (Clause n)) (tr : List (TrailEntry n))
    (cIdx : Nat) : List (CDCLStep n) × Clause n × Nat × Nat :=
  let c₀ := db.getD cIdx []
  let cDed := dedupLits c₀
  let L₀ := maxLitLevel tr cDed
  if L₀ = 0 then
    let res := extractEmptyLevel0Actions db tr cDed
    ([.closeAtLevel0 cIdx res.1, .restart], [], 0, 0)
  else
    let res := extract1UIPActions db L₀ tr cDed
    let learned := res.2
    let bjLevel := maxBelowLevel tr L₀ learned
    ([.learn1UIP cIdx res.1 learned L₀ bjLevel, .restart], learned, L₀, bjLevel)

private theorem mkConflictLearnSteps_spec {n : Nat} {db : List (Clause n)}
    {tr : List (TrailEntry n)} {cIdx : Nat} {c₀ : Clause n}
    (hwf : trailWF db tr = true)
    (hget : db[cIdx]? = some c₀) (hcf : c₀.falsifiedBy (trailAssign tr) = true) :
    let out := mkConflictLearnSteps db tr cIdx
    cdclStepsValid { db := db, tr := tr } out.1 = true ∧
    (cdclExec { db := db, tr := tr } out.1).db = db ++ [out.2.1] ∧
    (cdclExec { db := db, tr := tr } out.1).tr = [] ∧
    out.1.length = 2 ∧
    (out.2.1 = [] ∨
      (0 < out.2.2.1 ∧ out.2.2.1 ≤ currentLevel tr ∧ out.2.2.2 < out.2.2.1 ∧
       isAssertingClause tr out.2.2.1 out.2.2.2 out.2.1 = true)) := by
  dsimp only [mkConflictLearnSteps]
  have hc0_eq : db.getD cIdx [] = c₀ := by simp [hget]
  rw [hc0_eq]
  have hded_f : Clause.falsifiedBy (trailAssign tr) (dedupLits c₀) = true :=
    (Clause.falsifiedBy_iff (trailAssign tr) (dedupLits c₀)).mpr fun lt hlt =>
      (Clause.falsifiedBy_iff (trailAssign tr) c₀).mp hcf lt (mem_dedupLits.mp hlt)
  by_cases hL0 : maxLitLevel tr (dedupLits c₀) = 0
  · simp only [hL0, ↓reduceIte]
    have hzero : ∀ lt ∈ dedupLits c₀, trailVarLevel tr lt.var = 0 := fun lt hlt => by
      have hle := trailVarLevel_le_maxLitLevel (tr := tr) hlt
      omega
    have h0 := extractEmptyLevel0Actions_valid hwf (pref := []) rfl hded_f hzero
    refine ⟨?_, rfl, rfl, rfl, Or.inl (by simp)⟩
    dsimp only [cdclStepsValid, CDCLStep.isValid, CDCLStep.apply]
    rw [hget]
    simp only [Bool.and_eq_true, Bool.true_and, beq_iff_eq]
    exact ⟨⟨hcf, h0.1⟩, trivial⟩
  · simp only [hL0, ↓reduceIte]
    have hpos : 0 < maxLitLevel tr (dedupLits c₀) := Nat.pos_of_ne_zero hL0
    obtain ⟨w, hw_mem, hw_lvl⟩ := exists_lit_at_maxLitLevel hpos
    have hL_le : maxLitLevel tr (dedupLits c₀) ≤ currentLevel tr := by
      rw [← hw_lvl]; exact trailVarLevel_le_currentLevel hwf w.var
    have hle_all : ∀ lt ∈ dedupLits c₀, trailVarLevel tr lt.var ≤ maxLitLevel tr (dedupLits c₀) :=
      fun lt hlt => trailVarLevel_le_maxLitLevel hlt
    have hcnt : 1 ≤ ((dedupLits c₀).filter
        (fun lt => decide (trailVarLevel tr lt.var = maxLitLevel tr (dedupLits c₀)))).length :=
      List.length_pos_of_mem (List.mem_filter.mpr ⟨hw_mem, decide_eq_true hw_lvl⟩)
    have h1 := extract1UIPActions_valid hwf hpos (pref := []) rfl
      (nodup_dedupLits c₀) hded_f hle_all hcnt
    have hbj_lt : maxBelowLevel tr (maxLitLevel tr (dedupLits c₀))
        (extract1UIPActions db (maxLitLevel tr (dedupLits c₀)) tr (dedupLits c₀)).2 <
        maxLitLevel tr (dedupLits c₀) := by
      have hass := h1.2
      simp only [isAssertingClause, Bool.and_eq_true, decide_eq_true_eq] at hass
      exact hass.1.1.1.2
    refine ⟨?_, rfl, rfl, rfl, Or.inr ⟨hpos, hL_le, hbj_lt, h1.2⟩⟩
    dsimp only [cdclStepsValid, CDCLStep.isValid, CDCLStep.apply]
    rw [hget]
    simp only [Bool.and_eq_true, Bool.true_and, beq_iff_eq]
    exact ⟨⟨⟨hcf, h1.1⟩, h1.2⟩, trivial⟩

/-- Walk remaining literals `rem` from a quiescent trail `tr`. Returns `Sum.inl ()` when
`UPAbsorbedFor db C lt` holds on `db` with zero new learned clauses, or `Sum.inr` with a conflict run
and new clause `(steps, trEnd, newC, assertLvl, bjLevel)`. -/
def walkOthers {n : Nat} (db : List (Clause n)) (lt : Lit n) :
    List (Lit n) → List (CDCLStep n) → List (TrailEntry n) →
    Sum Unit (List (CDCLStep n) × List (TrailEntry n) × Clause n × Nat × Nat)
  | [], steps, tr =>
      if trailHasVar tr lt.var then Sum.inl ()
      else
        let decStp := CDCLStep.decide (litNeg lt)
        let tr1 := ⟨litNeg lt, currentLevel tr + 1, none⟩ :: tr
        let up := runUP db (n + 1) tr1
        match up.2.2 with
        | none => Sum.inl ()
        | some cIdx =>
            let m := mkConflictLearnSteps db up.2.1 cIdx
            Sum.inr (steps ++ [decStp] ++ up.1 ++ m.1, up.2.1, m.2.1, m.2.2.1, m.2.2.2)
  | p :: restRem, steps, tr =>
      if trailHasVar tr p.var then
        if p.falsifiedBy (trailAssign tr) then
          walkOthers db lt restRem steps tr
        else
          Sum.inl ()
      else
        let decStp := CDCLStep.decide (litNeg p)
        let tr1 := ⟨litNeg p, currentLevel tr + 1, none⟩ :: tr
        let up := runUP db (n + 1) tr1
        match up.2.2 with
        | none => walkOthers db lt restRem (steps ++ [decStp] ++ up.1) up.2.1
        | some cIdx =>
            let m := mkConflictLearnSteps db up.2.1 cIdx
            Sum.inr (steps ++ [decStp] ++ up.1 ++ m.1, up.2.1, m.2.1, m.2.2.1, m.2.2.2)

private theorem clause_falsified_of_sub_trail {n : Nat} {c : Clause n}
    {tr₁ tr₂ : List (TrailEntry n)}
    (hsub : ∀ v b, trailAssign tr₁ v = some b → trailAssign tr₂ v = some b)
    (hf : c.falsifiedBy (trailAssign tr₁) = true) :
    c.falsifiedBy (trailAssign tr₂) = true :=
  Clause.falsifiedBy_of_sub hsub hf

private theorem walkOthers_spec {n : Nat} {db : List (Clause n)} {C : Clause n} {lt : Lit n}
    {others : List (Lit n)}
    (hnotf : ∀ ρ : PartialAssign n, IsUPQuiescentAssign db ρ → C.falsifiedBy ρ = false)
    (hothers : ∀ p, p ∈ others ↔ p ∈ C ∧ p ≠ lt)
    (hlt_mem : lt ∈ C) :
    ∀ (rem pref : List (Lit n)) (steps : List (CDCLStep n)) (tr : List (TrailEntry n)),
      others = pref ++ rem →
      cdclStepsValid { db := db, tr := [] } steps = true →
      (cdclExec { db := db, tr := [] } steps).db = db →
      (cdclExec { db := db, tr := [] } steps).tr = tr →
      trailWF db tr = true →
      IsUPQuiescentAssign db (trailAssign tr) →
      TrailDecisionsFrom pref tr →
      (∀ q ∈ pref, q.falsifiedBy (trailAssign tr) = true) →
      (∀ e ∈ tr, e.level ≤ currentLevel tr) →
      steps.length = tr.length →
      SnapshotInvariant db others pref tr →
      match walkOthers db lt rem steps tr with
      | Sum.inl () => UPAbsorbedFor db C lt
      | Sum.inr (allSteps, trEnd, newC, L₀, bjLevel) =>
          cdclStepsValid { db := db, tr := [] } allSteps = true ∧
          (cdclExec { db := db, tr := [] } allSteps).db = db ++ [newC] ∧
          (cdclExec { db := db, tr := [] } allSteps).tr = [] ∧
          trailWF db trEnd = true ∧
          allSteps.length ≤ n + 2 ∧
          (newC = [] ∨
            (0 < L₀ ∧ L₀ ≤ currentLevel trEnd ∧ bjLevel < L₀ ∧
             isAssertingClause trEnd L₀ bjLevel newC = true ∧
             ∃ k : Nat, k ≤ others.length ∧
               let trBj := trEnd.dropWhile (fun e => decide (bjLevel < e.level))
               trailWF db trBj = true ∧
               IsUPQuiescentAssign db (trailAssign trBj) ∧
               TrailDecisionsFrom (others.take k) trBj ∧
               ∀ q ∈ others.take k, q.falsifiedBy (trailAssign trBj) = true))
  | [], pref, steps, tr, heq, hval, hdb, htr, hwf, hq, hdec, hpf, hle, hslen, hsnap => by
      dsimp only [walkOthers]
      have hpref_eq : pref = others := by simpa using heq.symm
      by_cases hhas : trailHasVar tr lt.var = true
      · simp only [hhas, ↓reduceIte]
        have hlt_nf : lt.falsifiedBy (trailAssign tr) = false := by
          cases hf : lt.falsifiedBy (trailAssign tr) with
          | false => rfl
          | true =>
              exfalso
              have hcf : C.falsifiedBy (trailAssign tr) = true :=
                (Clause.falsifiedBy_iff (trailAssign tr) C).mpr fun p hp => by
                  by_cases hpe : p = lt
                  · rw [hpe]; exact beq_iff_eq.mp hf
                  · exact beq_iff_eq.mp (hpf p (by rw [hpref_eq]; exact (hothers p).mpr ⟨hp, hpe⟩))
              rw [hnotf (trailAssign tr) hq] at hcf
              cases hcf
        have hlt_true : trailAssign tr lt.var = some lt.sign := by
          obtain ⟨e, he, hv⟩ := trailHasVar_eq_true.mp hhas
          have hnot_none : trailAssign tr lt.var ≠ none := fun hn => by
            have hh := (trailHasVar_false_iff_assign_none).mpr hn
            rw [hhas] at hh; cases hh
          cases hrv : trailAssign tr lt.var with
          | none => exact absurd hrv hnot_none
          | some b =>
              cases hsb : b == lt.sign with
              | true => rw [beq_iff_eq.mp hsb]
              | false =>
                  exfalso
                  have hft : lt.falsifiedBy (trailAssign tr) = true := by
                    dsimp only [Lit.falsifiedBy]; rw [hrv]
                    cases b <;> cases hs : lt.sign <;> simp [hs] at hsb ⊢
                  rw [hlt_nf] at hft; cases hft
        intro ρ hqρ hallρ
        have hsub := trailAssign_sub_of_decisions (decs := pref) hqρ (fun q hqmem => by
          rw [hpref_eq] at hqmem
          have hm := (hothers q).mp hqmem
          exact hallρ q hm.1 hm.2) hwf hdec
        exact hsub lt.var lt.sign hlt_true
      · have hhas_f : trailHasVar tr lt.var = false := Bool.eq_false_iff.mpr hhas
        simp only [hhas_f, Bool.false_eq_true, ↓reduceIte]
        let decStp := CDCLStep.decide (litNeg lt)
        let tr1 : List (TrailEntry n) := ⟨litNeg lt, currentLevel tr + 1, none⟩ :: tr
        have hdec_v : decStp.isValid { db := db, tr := tr } = true := by
          dsimp only [decStp, CDCLStep.isValid, litNeg]; rw [hhas_f]; rfl
        have hwf1 : trailWF db tr1 = true :=
          trailWF_step (s := decStp) (st := { db := db, tr := tr }) hwf hdec_v
        have hdec1 : TrailDecisionsFrom (lt :: pref) tr1 := fun e he hr => by
          rcases List.mem_cons.mp he with rfl | hmem
          · exact ⟨lt, List.mem_cons_self, rfl⟩
          · obtain ⟨p, hp, hpe⟩ := hdec e hmem hr
            exact ⟨p, List.mem_cons_of_mem _ hp, hpe⟩
        have hle1 : ∀ e ∈ tr1, e.level ≤ currentLevel tr + 1 := fun e he => by
          rcases List.mem_cons.mp he with rfl | hmem
          · dsimp only; exact Nat.le_refl _
          · exact Nat.le_succ_of_le (hle e hmem)
        have hcur1 : currentLevel tr1 = currentLevel tr + 1 := rfl
        have hup := runUP_spec (n + 1) (tr := tr1) (decs := lt :: pref) hwf1 hdec1 hle1 hcur1 (by omega)
        obtain ⟨huv, hudb, hutr, huwf, hudec, hule, hucur, hulen, ⟨suff, hsuff, hsuffL⟩,
          husub, huout⟩ := hup
        cases hu2 : (runUP db (n + 1) tr1).2.2 with
        | none =>
            exfalso
            rw [hu2] at huout
            have hlt_f1 : lt.falsifiedBy (trailAssign tr1) = true := by
              dsimp only [Lit.falsifiedBy, trailAssign, tr1, litNeg]
              rw [assignSet_self]; cases lt.sign <;> rfl
            have hlt_f2 : lt.falsifiedBy (trailAssign (runUP db (n + 1) tr1).2.1) = true :=
              lit_falsifiedBy_of_sub husub hlt_f1
            have hpf1 : ∀ q ∈ pref, q.falsifiedBy (trailAssign tr1) = true := fun q hqmem => by
              have hne : q.var ≠ lt.var := fun hv => by
                have hh := trailHasVar_of_falsifiedBy (hpf q hqmem)
                rw [hv, hhas_f] at hh; cases hh
              dsimp only [Lit.falsifiedBy, trailAssign, tr1, litNeg]
              rw [assignSet_ne _ hne]
              exact hpf q hqmem
            have hcf : C.falsifiedBy (trailAssign (runUP db (n + 1) tr1).2.1) = true :=
              (Clause.falsifiedBy_iff _ C).mpr fun p hp => by
                by_cases hpe : p = lt
                · rw [hpe]; exact beq_iff_eq.mp hlt_f2
                · exact beq_iff_eq.mp (lit_falsifiedBy_of_sub husub
                    (hpf1 p (by rw [hpref_eq]; exact (hothers p).mpr ⟨hp, hpe⟩)))
            rw [hnotf _ huout] at hcf
            cases hcf
        | some cIdx =>
            rw [hu2] at huout
            obtain ⟨c₀, hget, hcf⟩ := huout
            have hm := mkConflictLearnSteps_spec huwf hget hcf
            obtain ⟨hmv, hmdb, hmtr, hmlen, hml⟩ := hm
            have h3v : cdclStepsValid { db := db, tr := [] }
                (steps ++ [decStp] ++ (runUP db (n + 1) tr1).1) = true :=
              cdclStepsValid_chain3 (st₁ := { db := db, tr := tr }) (st₂ := { db := db, tr := tr1 })
                hval hdb htr hdec_v rfl huv
            have h3e : cdclExec { db := db, tr := [] }
                (steps ++ [decStp] ++ (runUP db (n + 1) tr1).1) =
                cdclExec { db := db, tr := tr1 } (runUP db (n + 1) tr1).1 :=
              cdclExec_chain3 (st₁ := { db := db, tr := tr }) (st₂ := { db := db, tr := tr1 })
                hdb htr rfl
            have h3db : (cdclExec { db := db, tr := [] }
                (steps ++ [decStp] ++ (runUP db (n + 1) tr1).1)).db = db := by rw [h3e]; exact hudb
            have h3tr : (cdclExec { db := db, tr := [] }
                (steps ++ [decStp] ++ (runUP db (n + 1) tr1).1)).tr =
                (runUP db (n + 1) tr1).2.1 := by rw [h3e]; exact hutr
            have htot_v : cdclStepsValid { db := db, tr := [] }
                (steps ++ [decStp] ++ (runUP db (n + 1) tr1).1 ++
                  (mkConflictLearnSteps db (runUP db (n + 1) tr1).2.1 cIdx).1) = true :=
              cdclStepsValid_append_of_exec (st₁ := { db := db, tr := (runUP db (n + 1) tr1).2.1 })
                h3v h3db h3tr hmv
            have htot_db : (cdclExec { db := db, tr := [] }
                (steps ++ [decStp] ++ (runUP db (n + 1) tr1).1 ++
                  (mkConflictLearnSteps db (runUP db (n + 1) tr1).2.1 cIdx).1)).db =
                db ++ [(mkConflictLearnSteps db (runUP db (n + 1) tr1).2.1 cIdx).2.1] := by
              rw [cdclExec_append_of_exec (st₁ := { db := db, tr := (runUP db (n + 1) tr1).2.1 })
                h3db h3tr]
              exact hmdb
            have htot_tr : (cdclExec { db := db, tr := [] }
                (steps ++ [decStp] ++ (runUP db (n + 1) tr1).1 ++
                  (mkConflictLearnSteps db (runUP db (n + 1) tr1).2.1 cIdx).1)).tr = [] := by
              rw [cdclExec_append_of_exec (st₁ := { db := db, tr := (runUP db (n + 1) tr1).2.1 })
                h3db h3tr]
              exact hmtr
            have htot_len : (steps ++ [decStp] ++ (runUP db (n + 1) tr1).1 ++
                (mkConflictLearnSteps db (runUP db (n + 1) tr1).2.1 cIdx).1).length ≤ n + 2 := by
              have hle_n := trail_length_le_of_nodup (trailWF_nodup huwf)
              have htr1_len : tr1.length = tr.length + 1 := rfl
              simp only [List.length_append, List.length_singleton]
              omega
            refine ⟨htot_v, htot_db, htot_tr, huwf, htot_len, ?_⟩
            rcases hml with hnil | ⟨hLpos, hLle, hbjlt, hass⟩
            · exact Or.inl hnil
            · refine Or.inr ⟨hLpos, hLle, hbjlt, hass, ?_⟩
              have hbj_le : (mkConflictLearnSteps db (runUP db (n + 1) tr1).2.1 cIdx).2.2.2 ≤
                  currentLevel tr := by
                rw [hucur] at hLle; omega
              obtain ⟨k, hk_le, htrb⟩ := hsnap _ hbj_le
              rw [hpref_eq] at hk_le
              refine ⟨k, hk_le, ?_⟩
              let bj := (mkConflictLearnSteps db (runUP db (n + 1) tr1).2.1 cIdx).2.2.2
              have hbj_le' : bj ≤ currentLevel tr := hbj_le
              have hdrop : (runUP db (n + 1) tr1).2.1.dropWhile (fun e => decide (bj < e.level)) =
                  tr.dropWhile (fun e => decide (bj < e.level)) := by
                rw [hsuff]
                dsimp only [tr1]
                have happ : suff ++ ⟨litNeg lt, currentLevel tr + 1, none⟩ :: tr =
                    (suff ++ [⟨litNeg lt, currentLevel tr + 1, none⟩]) ++ tr := by simp
                rw [happ]
                refine dropWhile_append_of_gt fun e he => ?_
                rcases List.mem_append.mp he with he1 | he2
                · have h1 := hsuffL e he1; omega
                · obtain rfl := List.mem_singleton.mp he2; dsimp only; omega
              change (runUP db (n + 1) tr1).2.1.dropWhile (fun e => decide (bj < e.level)) =
                tr.dropWhile (fun e => decide (bj < e.level)) at hdrop
              rw [hdrop]
              exact htrb
  | p :: restRem, pref, steps, tr, heq, hval, hdb, htr, hwf, hq, hdec, hpf, hle, hslen, hsnap => by
      dsimp only [walkOthers]
      by_cases hhas : trailHasVar tr p.var = true
      · simp only [hhas, ↓reduceIte]
        by_cases hpf_p : p.falsifiedBy (trailAssign tr) = true
        · simp only [hpf_p, ↓reduceIte]
          have hpf' : ∀ q ∈ pref ++ [p], q.falsifiedBy (trailAssign tr) = true := fun q hqmem => by
            rcases List.mem_append.mp hqmem with hq1 | hq2
            · exact hpf q hq1
            · obtain rfl := List.mem_singleton.mp hq2; exact hpf_p
          have hdec' : TrailDecisionsFrom (pref ++ [p]) tr :=
            trailDecisionsFrom_mono (fun q hqmem => List.mem_append_left _ hqmem) hdec
          have hsnap' : SnapshotInvariant db others (pref ++ [p]) tr := fun b hb => by
            obtain ⟨k, hk, hkSpec⟩ := hsnap b hb
            exact ⟨k, Nat.le_trans hk (by simp), hkSpec⟩
          exact walkOthers_spec hnotf hothers hlt_mem restRem (pref ++ [p]) steps tr
            (by rw [heq, List.append_assoc, List.singleton_append])
            hval hdb htr hwf hq hdec' hpf' hle hslen hsnap'
        · have hpf_f : p.falsifiedBy (trailAssign tr) = false := Bool.eq_false_iff.mpr hpf_p
          simp only [hpf_f, Bool.false_eq_true, ↓reduceIte]
          have hp_true : trailAssign tr p.var = some p.sign := by
            cases hrv : trailAssign tr p.var with
            | none =>
                have hh := (trailHasVar_false_iff_assign_none).mpr hrv
                rw [hhas] at hh; cases hh
            | some b =>
                cases hsb : b == p.sign with
                | true => rw [beq_iff_eq.mp hsb]
                | false =>
                    exfalso
                    have hft : p.falsifiedBy (trailAssign tr) = true := by
                      dsimp only [Lit.falsifiedBy]; rw [hrv]
                      cases b <;> cases hs : p.sign <;> simp [hs] at hsb ⊢
                    rw [hpf_f] at hft; cases hft
          intro ρ hqρ hallρ
          exfalso
          have hsub := trailAssign_sub_of_decisions (decs := pref) hqρ (fun q hqmem => by
            have hqO : q ∈ others := by rw [heq]; exact List.mem_append_left _ hqmem
            have hm := (hothers q).mp hqO
            exact hallρ q hm.1 hm.2) hwf hdec
          have hpO : p ∈ others := by
            rw [heq]; exact List.mem_append_right _ List.mem_cons_self
          have hpρ := hallρ p ((hothers p).mp hpO).1 ((hothers p).mp hpO).2
          have hpr := hsub p.var p.sign hp_true
          dsimp only [Lit.falsifiedBy] at hpρ
          rw [hpr] at hpρ
          cases hs : p.sign <;> simp [hs] at hpρ
      · have hhas_f : trailHasVar tr p.var = false := Bool.eq_false_iff.mpr hhas
        simp only [hhas_f, Bool.false_eq_true, ↓reduceIte]
        let decStp := CDCLStep.decide (litNeg p)
        let tr1 : List (TrailEntry n) := ⟨litNeg p, currentLevel tr + 1, none⟩ :: tr
        have hdec_v : decStp.isValid { db := db, tr := tr } = true := by
          dsimp only [decStp, CDCLStep.isValid, litNeg]; rw [hhas_f]; rfl
        have hwf1 : trailWF db tr1 = true :=
          trailWF_step (s := decStp) (st := { db := db, tr := tr }) hwf hdec_v
        have hdec1 : TrailDecisionsFrom (pref ++ [p]) tr1 := fun e he hr => by
          rcases List.mem_cons.mp he with rfl | hmem
          · exact ⟨p, List.mem_append_right _ List.mem_cons_self, rfl⟩
          · obtain ⟨q, hqmem, hqe⟩ := hdec e hmem hr
            exact ⟨q, List.mem_append_left _ hqmem, hqe⟩
        have hle1 : ∀ e ∈ tr1, e.level ≤ currentLevel tr + 1 := fun e he => by
          rcases List.mem_cons.mp he with rfl | hmem
          · dsimp only; exact Nat.le_refl _
          · exact Nat.le_succ_of_le (hle e hmem)
        have hcur1 : currentLevel tr1 = currentLevel tr + 1 := rfl
        have hup := runUP_spec (n + 1) (tr := tr1) (decs := pref ++ [p]) hwf1 hdec1 hle1 hcur1 (by omega)
        obtain ⟨huv, hudb, hutr, huwf, hudec, hule, hucur, hulen, ⟨suff, hsuff, hsuffL⟩,
          husub, huout⟩ := hup
        cases hu2 : (runUP db (n + 1) tr1).2.2 with
        | none =>
            rw [hu2] at huout
            have h3e : cdclExec { db := db, tr := [] }
                (steps ++ [decStp] ++ (runUP db (n + 1) tr1).1) =
                cdclExec { db := db, tr := tr1 } (runUP db (n + 1) tr1).1 :=
              cdclExec_chain3 (st₁ := { db := db, tr := tr }) (st₂ := { db := db, tr := tr1 })
                hdb htr rfl
            have hval' : cdclStepsValid { db := db, tr := [] }
                (steps ++ [decStp] ++ (runUP db (n + 1) tr1).1) = true :=
              cdclStepsValid_chain3 (st₁ := { db := db, tr := tr }) (st₂ := { db := db, tr := tr1 })
                hval hdb htr hdec_v rfl huv
            have hdb' : (cdclExec { db := db, tr := [] }
                (steps ++ [decStp] ++ (runUP db (n + 1) tr1).1)).db = db := by
              rw [h3e]; exact hudb
            have htr' : (cdclExec { db := db, tr := [] }
                (steps ++ [decStp] ++ (runUP db (n + 1) tr1).1)).tr = (runUP db (n + 1) tr1).2.1 := by
              rw [h3e]; exact hutr
            have hpf' : ∀ q ∈ pref ++ [p], q.falsifiedBy (trailAssign (runUP db (n + 1) tr1).2.1) = true := by
              intro q hqmem
              rcases List.mem_append.mp hqmem with hq1 | hq2
              · have hne : q.var ≠ p.var := fun hv => by
                  have hh := trailHasVar_of_falsifiedBy (hpf q hq1)
                  rw [hv, hhas_f] at hh; cases hh
                have hfq1 : q.falsifiedBy (trailAssign tr1) = true := by
                  dsimp only [Lit.falsifiedBy, trailAssign, tr1, litNeg]
                  rw [assignSet_ne _ hne]; exact hpf q hq1
                exact lit_falsifiedBy_of_sub husub hfq1
              · obtain rfl := List.mem_singleton.mp hq2
                have hfp1 : q.falsifiedBy (trailAssign tr1) = true := by
                  dsimp only [Lit.falsifiedBy, trailAssign, tr1, litNeg]
                  rw [assignSet_self]; cases q.sign <;> rfl
                exact lit_falsifiedBy_of_sub husub hfp1
            have hslen' : (steps ++ [decStp] ++ (runUP db (n + 1) tr1).1).length =
                (runUP db (n + 1) tr1).2.1.length := by
              have htr1_len : tr1.length = tr.length + 1 := rfl
              simp only [List.length_append, List.length_singleton]
              omega
            have hsnap' : SnapshotInvariant db others (pref ++ [p]) (runUP db (n + 1) tr1).2.1 := by
              intro b hb
              by_cases hbeq : b = currentLevel tr + 1
              · subst hbeq
                have hdrop : (runUP db (n + 1) tr1).2.1.dropWhile
                    (fun e => decide (currentLevel tr + 1 < e.level)) =
                    (runUP db (n + 1) tr1).2.1 :=
                  dropWhile_id_of_le (currentLevel tr + 1) hule
                have htake : others.take (pref ++ [p]).length = pref ++ [p] := by
                  have happ : others = (pref ++ [p]) ++ restRem := by rw [heq]; simp
                  rw [happ, List.take_append]
                  simp
                refine ⟨(pref ++ [p]).length, Nat.le_refl _, ?_⟩
                rw [hdrop, htake]
                exact ⟨huwf, huout, hudec, hpf'⟩
              · have hble : b ≤ currentLevel tr := by rw [hucur] at hb; omega
                obtain ⟨k, hk, htrb⟩ := hsnap b hble
                refine ⟨k, Nat.le_trans hk (by simp), ?_⟩
                have hdrop : (runUP db (n + 1) tr1).2.1.dropWhile (fun e => decide (b < e.level)) =
                    tr.dropWhile (fun e => decide (b < e.level)) := by
                  rw [hsuff]
                  dsimp only [tr1]
                  have happ : suff ++ ⟨litNeg p, currentLevel tr + 1, none⟩ :: tr =
                      (suff ++ [⟨litNeg p, currentLevel tr + 1, none⟩]) ++ tr := by simp
                  rw [happ]
                  refine dropWhile_append_of_gt fun e he => ?_
                  rcases List.mem_append.mp he with he1 | he2
                  · have h1 := hsuffL e he1; omega
                  · obtain rfl := List.mem_singleton.mp he2; dsimp only; omega
                rw [hdrop]
                exact htrb
            exact walkOthers_spec hnotf hothers hlt_mem restRem (pref ++ [p])
              (steps ++ [decStp] ++ (runUP db (n + 1) tr1).1) (runUP db (n + 1) tr1).2.1
              (by rw [heq, List.append_assoc, List.singleton_append])
              hval' hdb' htr' huwf huout hudec hpf'
              (fun e he => by rw [hucur]; exact hule e he) hslen' hsnap'
        | some cIdx =>
            rw [hu2] at huout
            obtain ⟨c₀, hget, hcf⟩ := huout
            have hm := mkConflictLearnSteps_spec huwf hget hcf
            obtain ⟨hmv, hmdb, hmtr, hmlen, hml⟩ := hm
            have h3v : cdclStepsValid { db := db, tr := [] }
                (steps ++ [decStp] ++ (runUP db (n + 1) tr1).1) = true :=
              cdclStepsValid_chain3 (st₁ := { db := db, tr := tr }) (st₂ := { db := db, tr := tr1 })
                hval hdb htr hdec_v rfl huv
            have h3e : cdclExec { db := db, tr := [] }
                (steps ++ [decStp] ++ (runUP db (n + 1) tr1).1) =
                cdclExec { db := db, tr := tr1 } (runUP db (n + 1) tr1).1 :=
              cdclExec_chain3 (st₁ := { db := db, tr := tr }) (st₂ := { db := db, tr := tr1 })
                hdb htr rfl
            have h3db : (cdclExec { db := db, tr := [] }
                (steps ++ [decStp] ++ (runUP db (n + 1) tr1).1)).db = db := by rw [h3e]; exact hudb
            have h3tr : (cdclExec { db := db, tr := [] }
                (steps ++ [decStp] ++ (runUP db (n + 1) tr1).1)).tr =
                (runUP db (n + 1) tr1).2.1 := by rw [h3e]; exact hutr
            have htot_v : cdclStepsValid { db := db, tr := [] }
                (steps ++ [decStp] ++ (runUP db (n + 1) tr1).1 ++
                  (mkConflictLearnSteps db (runUP db (n + 1) tr1).2.1 cIdx).1) = true :=
              cdclStepsValid_append_of_exec (st₁ := { db := db, tr := (runUP db (n + 1) tr1).2.1 })
                h3v h3db h3tr hmv
            have htot_db : (cdclExec { db := db, tr := [] }
                (steps ++ [decStp] ++ (runUP db (n + 1) tr1).1 ++
                  (mkConflictLearnSteps db (runUP db (n + 1) tr1).2.1 cIdx).1)).db =
                db ++ [(mkConflictLearnSteps db (runUP db (n + 1) tr1).2.1 cIdx).2.1] := by
              rw [cdclExec_append_of_exec (st₁ := { db := db, tr := (runUP db (n + 1) tr1).2.1 })
                h3db h3tr]
              exact hmdb
            have htot_tr : (cdclExec { db := db, tr := [] }
                (steps ++ [decStp] ++ (runUP db (n + 1) tr1).1 ++
                  (mkConflictLearnSteps db (runUP db (n + 1) tr1).2.1 cIdx).1)).tr = [] := by
              rw [cdclExec_append_of_exec (st₁ := { db := db, tr := (runUP db (n + 1) tr1).2.1 })
                h3db h3tr]
              exact hmtr
            have htot_len : (steps ++ [decStp] ++ (runUP db (n + 1) tr1).1 ++
                (mkConflictLearnSteps db (runUP db (n + 1) tr1).2.1 cIdx).1).length ≤ n + 2 := by
              have hle_n := trail_length_le_of_nodup (trailWF_nodup huwf)
              have htr1_len : tr1.length = tr.length + 1 := rfl
              simp only [List.length_append, List.length_singleton]
              omega
            refine ⟨htot_v, htot_db, htot_tr, huwf, htot_len, ?_⟩
            rcases hml with hnil | ⟨hLpos, hLle, hbjlt, hass⟩
            · exact Or.inl hnil
            · refine Or.inr ⟨hLpos, hLle, hbjlt, hass, ?_⟩
              have hbj_le : (mkConflictLearnSteps db (runUP db (n + 1) tr1).2.1 cIdx).2.2.2 ≤
                  currentLevel tr := by
                rw [hucur] at hLle; omega
              obtain ⟨k, hk_le, htrb⟩ := hsnap _ hbj_le
              have hk_others : k ≤ others.length := by
                rw [heq, List.length_append]; omega
              refine ⟨k, hk_others, ?_⟩
              let bj := (mkConflictLearnSteps db (runUP db (n + 1) tr1).2.1 cIdx).2.2.2
              have hbj_le' : bj ≤ currentLevel tr := hbj_le
              have hdrop : (runUP db (n + 1) tr1).2.1.dropWhile (fun e => decide (bj < e.level)) =
                  tr.dropWhile (fun e => decide (bj < e.level)) := by
                rw [hsuff]
                dsimp only [tr1]
                have happ : suff ++ ⟨litNeg p, currentLevel tr + 1, none⟩ :: tr =
                    (suff ++ [⟨litNeg p, currentLevel tr + 1, none⟩]) ++ tr := by simp
                rw [happ]
                refine dropWhile_append_of_gt fun e he => ?_
                rcases List.mem_append.mp he with he1 | he2
                · have h1 := hsuffL e he1; omega
                · obtain rfl := List.mem_singleton.mp he2; dsimp only; omega
              change (runUP db (n + 1) tr1).2.1.dropWhile (fun e => decide (bj < e.level)) =
                tr.dropWhile (fun e => decide (bj < e.level)) at hdrop
              rw [hdrop]
              exact htrb

/-- Execute one complete restart round starting from `tr = []` attempting to certify `UPAbsorbedFor db C lt`:
returns `Sum.inl ()` if already absorbed on `db` (`0` steps needed), or `Sum.inr (steps, newC)` producing
a valid clause addition (`learned` or `[]`) in `≤ n + 2` CDCL steps. -/
def absorbOnce {n : Nat} (db : List (Clause n)) (lt : Lit n) (others : List (Lit n)) :
    Sum Unit (List (CDCLStep n) × Clause n) :=
  if db.any List.isEmpty then Sum.inl ()
  else
    let up0 := runUP db (n + 1) []
    match up0.2.2 with
    | some cIdx =>
        let c₀ := db.getD cIdx []
        let res := extractEmptyLevel0Actions db up0.2.1 (dedupLits c₀)
        Sum.inr (up0.1 ++ [.closeAtLevel0 cIdx res.1, .restart], [])
    | none =>
        match walkOthers db lt others up0.1 up0.2.1 with
        | Sum.inl () => Sum.inl ()
        | Sum.inr (stps, _, newC, _, _) => Sum.inr (stps, newC)

private theorem seedAssign_falsifies_of_nodup {n : Nat} :
    ∀ {ls : List (Lit n)}, (ls.map Lit.var).Nodup →
      ∀ l ∈ ls, l.falsifiedBy (seedAssign ls) = true
  | [], _, _, h => by cases h
  | x :: xs, hnd, l, hl => by
      simp only [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.mp hl with rfl | hmem
      · dsimp only [Lit.falsifiedBy, seedAssign]
        rw [assignSet_self]; cases l.sign <;> rfl
      · have ih := seedAssign_falsifies_of_nodup hnd.2 l hmem
        have hne : l.var ≠ x.var := fun heq => by
          apply hnd.1
          rw [← heq]
          exact List.mem_map.mpr ⟨l, hmem, rfl⟩
        dsimp only [Lit.falsifiedBy, seedAssign]
        rw [assignSet_ne _ hne]
        exact ih

private theorem countAssigned_congr {n : Nat} {ρ₁ ρ₂ : PartialAssign n}
    (heq : ∀ v : Fin n, ρ₁ v = ρ₂ v) : countAssigned ρ₁ = countAssigned ρ₂ := by
  dsimp only [countAssigned]
  suffices h : ∀ xs : List (Fin n),
      xs.countP (fun v => (ρ₁ v).isSome) = xs.countP (fun v => (ρ₂ v).isSome) from h _
  intro xs
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.countP_cons, heq x, ih]

private theorem absorbOnce_spec {n : Nat} {db : List (Clause n)} {C : Clause n} {lt : Lit n}
    {others : List (Lit n)}
    (hnotf : ∀ ρ : PartialAssign n, IsUPQuiescentAssign db ρ → C.falsifiedBy ρ = false)
    (hothers : ∀ p, p ∈ others ↔ p ∈ C ∧ p ≠ lt)
    (hnd_vars : (others.map Lit.var).Nodup)
    (hlt_mem : lt ∈ C) :
    match absorbOnce db lt others with
    | Sum.inl () => UPAbsorbedFor db C lt
    | Sum.inr (steps, newC) =>
        cdclStepsValid { db := db, tr := [] } steps = true ∧
        (cdclExec { db := db, tr := [] } steps).db = db ++ [newC] ∧
        (cdclExec { db := db, tr := [] } steps).tr = [] ∧
        steps.length ≤ n + 2 ∧
        (newC = [] ∨
          sumUpScore db others others.length + 1 ≤ sumUpScore (db ++ [newC]) others others.length) := by
  dsimp only [absorbOnce]
  by_cases he : db.any List.isEmpty = true
  · simp only [he, ↓reduceIte]
    obtain ⟨c, hc, hce⟩ := List.any_eq_true.mp he
    have hnil : c = [] := by cases c <;> simp at hce ⊢
    subst hnil
    exact (upAbsorbed_of_empty_mem hc C).2 lt hlt_mem
  · have hef : db.any List.isEmpty = false := Bool.eq_false_iff.mpr he
    simp only [hef, Bool.false_eq_true, ↓reduceIte]
    have hup0 := runUP_spec (n + 1) (db := db) (tr := []) (decs := []) (L := 0)
      rfl (fun _ h => by cases h) (fun _ h => by cases h) rfl (by omega)
    obtain ⟨huv0, hudb0, hutr0, huwf0, hudec0, hule0, hucur0, hulen0, _, _, huout0⟩ := hup0
    cases hu2 : (runUP db (n + 1) []).2.2 with
    | some cIdx =>
        rw [hu2] at huout0
        obtain ⟨c₀, hget, hcf⟩ := huout0
        have hc0_eq : db.getD cIdx [] = c₀ := by simp [hget]
        have hded_f : Clause.falsifiedBy (trailAssign (runUP db (n + 1) []).2.1) (dedupLits c₀) = true :=
          (Clause.falsifiedBy_iff _ (dedupLits c₀)).mpr fun p hp =>
            (Clause.falsifiedBy_iff _ c₀).mp hcf p (mem_dedupLits.mp hp)
        have hzero : ∀ p ∈ dedupLits c₀, trailVarLevel (runUP db (n + 1) []).2.1 p.var = 0 := by
          intro p _
          have hle := trailVarLevel_le_currentLevel huwf0 p.var
          rw [hucur0] at hle
          omega
        have h0 := extractEmptyLevel0Actions_valid huwf0 (pref := []) rfl hded_f hzero
        have hval : cdclStepsValid { db := db, tr := [] }
            ((runUP db (n + 1) []).1 ++
              [CDCLStep.closeAtLevel0 cIdx (extractEmptyLevel0Actions db (runUP db (n + 1) []).2.1
                (dedupLits (db.getD cIdx []))).1, CDCLStep.restart]) = true := by
          refine cdclStepsValid_append_of_exec (st₁ := { db := db, tr := (runUP db (n + 1) []).2.1 })
            huv0 hudb0 hutr0 ?_
          rw [hc0_eq]
          dsimp only [cdclStepsValid, CDCLStep.isValid, CDCLStep.apply]
          rw [hget]
          simp only [Bool.and_eq_true, Bool.true_and, beq_iff_eq]
          exact ⟨⟨hcf, h0.1⟩, trivial⟩
        have hdb' : (cdclExec { db := db, tr := [] }
            ((runUP db (n + 1) []).1 ++
              [CDCLStep.closeAtLevel0 cIdx (extractEmptyLevel0Actions db (runUP db (n + 1) []).2.1
                (dedupLits (db.getD cIdx []))).1, CDCLStep.restart])).db = db ++ [[]] := by
          rw [cdclExec_append_of_exec (st₁ := { db := db, tr := (runUP db (n + 1) []).2.1 })
            hudb0 hutr0]
          rfl
        have htr' : (cdclExec { db := db, tr := [] }
            ((runUP db (n + 1) []).1 ++
              [CDCLStep.closeAtLevel0 cIdx (extractEmptyLevel0Actions db (runUP db (n + 1) []).2.1
                (dedupLits (db.getD cIdx []))).1, CDCLStep.restart])).tr = [] := by
          rw [cdclExec_append_of_exec (st₁ := { db := db, tr := (runUP db (n + 1) []).2.1 })
            hudb0 hutr0]
          rfl
        have hlen' : ((runUP db (n + 1) []).1 ++
            [CDCLStep.closeAtLevel0 cIdx (extractEmptyLevel0Actions db (runUP db (n + 1) []).2.1
              (dedupLits (db.getD cIdx []))).1, CDCLStep.restart]).length ≤ n + 2 := by
          have hle_n := trail_length_le_of_nodup (trailWF_nodup huwf0)
          simp only [List.length_append, List.length_cons, List.length_nil] at hulen0 ⊢
          omega
        exact ⟨hval, hdb', htr', hlen', Or.inl rfl⟩
    | none =>
        rw [hu2] at huout0
        have hsnap0 : SnapshotInvariant db others [] (runUP db (n + 1) []).2.1 := fun b hb => by
          rw [hucur0] at hb
          have hb0 : b = 0 := by omega
          subst hb0
          have hdrop : (runUP db (n + 1) []).2.1.dropWhile (fun e => decide (0 < e.level)) =
              (runUP db (n + 1) []).2.1 :=
            dropWhile_id_of_le 0 hule0
          refine ⟨0, Nat.le_refl 0, ?_⟩
          rw [hdrop, List.take_zero]
          exact ⟨huwf0, huout0, hudec0, fun _ h => by cases h⟩
        have hw := walkOthers_spec hnotf hothers hlt_mem others [] (runUP db (n + 1) []).1
          (runUP db (n + 1) []).2.1 rfl huv0 hudb0 hutr0 huwf0 huout0 hudec0
          (fun _ h => by cases h) (fun e he => by rw [hucur0]; exact hule0 e he)
          (by simpa using hulen0) hsnap0
        cases hres : walkOthers db lt others (runUP db (n + 1) []).1 (runUP db (n + 1) []).2.1 with
        | inl u => rw [hres] at hw; cases u; exact hw
        | inr p =>
            rw [hres] at hw
            rcases p with ⟨stps, trEnd, newC, L₀, bjLevel⟩
            obtain ⟨hv, hdb', htr', hwfEnd, hlen', hml⟩ := hw
            refine ⟨hv, hdb', htr', hlen', ?_⟩
            rcases hml with hnil | ⟨hLpos, hLle, hbjlt, hass, k, hk_le, hwfBj, hqBj, hdecBj, hpfBj⟩
            · exact Or.inl hnil
            · right
              refine sumUpScore_lt_of_witness (fun c hc => List.mem_append_left _ hc) others ?_ hk_le
              let trBj := trEnd.dropWhile (fun e => decide (bjLevel < e.level))
              have hsub_seed : AssignSub (seedAssign (others.take k)) (trailAssign trBj) :=
                seedAssign_sub hpfBj
              have hnd_take : ((others.take k).map Lit.var).Nodup := by
                have hpref : others.take k <+: others := List.take_prefix k others
                exact hnd_vars.sublist (hpref.sublist.map Lit.var)
              have hleast : ∀ ρ : PartialAssign n, AssignSub (seedAssign (others.take k)) ρ →
                  IsUPQuiescentAssign db ρ → AssignSub (trailAssign trBj) ρ := by
                intro ρ hsubρ hqρ
                have hdecsρ : ∀ q ∈ others.take k, q.falsifiedBy ρ = true := fun q hqmem =>
                  lit_falsifiedBy_of_sub hsubρ (seedAssign_falsifies_of_nodup hnd_take q hqmem)
                exact trailAssign_sub_of_decisions hqρ hdecsρ hwfBj hdecBj
              obtain ⟨ρk, hupk, hρk_eq⟩ := upCloseAssign_exact_of_least hsub_seed hqBj hleast
              have hscore_k : upScore db (others.take k) = countAssigned (trailAssign trBj) := by
                dsimp only [upScore]
                rw [hupk]
                exact countAssigned_congr hρk_eq
              obtain ⟨uipLit, huip_mem, huip_unass, huip_other⟩ :=
                unit_of_isAssertingClause hwfEnd hass
              change !(trailHasVar trBj uipLit.var) = true at huip_unass
              change ∀ lt ∈ newC, lt ≠ uipLit → lt.falsifiedBy (trailAssign trBj) = true at huip_other
              have huip_none : trailAssign trBj uipLit.var = none := by
                have hfalse : trailHasVar trBj uipLit.var = false := by
                  simpa using huip_unass
                exact (trailHasVar_false_iff_assign_none).mp hfalse
              dsimp only [upScore] at hscore_k ⊢
              rw [hscore_k]
              cases hup' : upCloseAssign (db ++ [newC]) (n + 1) (seedAssign (others.take k)) with
              | none =>
                  have hinc := countAssigned_lt_of_witness
                    (assignSub_assignSet_of_none (b := uipLit.sign) huip_none)
                    huip_none (assignSet_self (trailAssign trBj) uipLit.var uipLit.sign)
                  have hle := countAssigned_le (assignSet (trailAssign trBj) uipLit.var uipLit.sign)
                  exact Nat.le_trans hinc (Nat.le_trans hle (Nat.le_succ n))
              | some ρ' =>
                  obtain ⟨hsub', hq'⟩ := upCloseAssign_some_spec (n + 1) hup' (by omega)
                  have hq_db : IsUPQuiescentAssign db ρ' :=
                    isUPQuiescentAssign_mono (fun c hc => List.mem_append_left _ hc) hq'
                  have hsub_tr : AssignSub (trailAssign trBj) ρ' := hleast ρ' hsub' hq_db
                  have hnewC_mem : newC ∈ db ++ [newC] := List.mem_append_right _ List.mem_cons_self
                  have hall_other : ∀ x ∈ newC, x ≠ uipLit → x.falsifiedBy ρ' = true :=
                    fun x hx hne => lit_falsifiedBy_of_sub hsub_tr (huip_other x hx hne)
                  have hrho_uip : ρ' uipLit.var = some uipLit.sign := by
                    cases hrv : ρ' uipLit.var with
                    | none =>
                        obtain ⟨q, hqm, hqne, hqnf⟩ := hq'.2 newC hnewC_mem uipLit huip_mem hrv
                        rw [hall_other q hqm hqne] at hqnf
                        cases hqnf
                    | some b =>
                        cases hsb : b == uipLit.sign with
                        | true => rw [beq_iff_eq.mp hsb]
                        | false =>
                            exfalso
                            have hfu : uipLit.falsifiedBy ρ' = true := by
                              dsimp only [Lit.falsifiedBy]; rw [hrv]
                              cases b <;> cases hs : uipLit.sign <;> simp [hs] at hsb ⊢
                            have hcf : newC.falsifiedBy ρ' = true :=
                              (Clause.falsifiedBy_iff ρ' newC).mpr fun x hx => by
                                by_cases hxe : x = uipLit
                                · rw [hxe]; exact beq_iff_eq.mp hfu
                                · exact beq_iff_eq.mp (hall_other x hx hxe)
                            rw [hq'.1 newC hnewC_mem] at hcf
                            cases hcf
                  exact countAssigned_lt_of_witness hsub_tr huip_none hrho_uip

/-- Fuel-bounded restart loop absorbing literal `lt` of clause `C` into `db`. -/
def absorbClauseLitAux {n : Nat} (C : Clause n) (lt : Lit n) (others : List (Lit n)) :
    Nat → List (Clause n) → List (CDCLStep n) × List (Clause n)
  | 0, db => ([], db)
  | fuel + 1, db =>
      match absorbOnce db lt others with
      | Sum.inl () => ([], db)
      | Sum.inr (stps, newC) =>
          let db' := db ++ [newC]
          if newC.isEmpty then (stps, db')
          else
            let rest := absorbClauseLitAux C lt others fuel db'
            (stps ++ rest.1, rest.2)

private theorem absorbClauseLitAux_spec {n : Nat} {C : Clause n} {lt : Lit n}
    {others : List (Lit n)}
    (hothers : ∀ p, p ∈ others ↔ p ∈ C ∧ p ≠ lt)
    (hnd_vars : (others.map Lit.var).Nodup)
    (hlt_mem : lt ∈ C) :
    ∀ (fuel : Nat) (db : List (Clause n)),
      (∀ ρ : PartialAssign n, IsUPQuiescentAssign db ρ → C.falsifiedBy ρ = false) →
      (others.length + 1) * (n + 1) < sumUpScore db others others.length + fuel →
      let out := absorbClauseLitAux C lt others fuel db
      cdclStepsValid { db := db, tr := [] } out.1 = true ∧
      (cdclExec { db := db, tr := [] } out.1).db = out.2 ∧
      (cdclExec { db := db, tr := [] } out.1).tr = [] ∧
      (∀ c ∈ db, c ∈ out.2) ∧
      out.1.length ≤ fuel * (n + 2) ∧
      UPAbsorbedFor out.2 C lt
  | 0, db, _, hlt => by
      have hle := sumUpScore_le db others others.length
      omega
  | fuel + 1, db, hnotf, hlt => by
      dsimp only [absorbClauseLitAux]
      have ha := absorbOnce_spec hnotf hothers hnd_vars hlt_mem
      cases hres : absorbOnce db lt others with
      | inl u =>
          rw [hres] at ha
          cases u
          exact ⟨rfl, rfl, rfl, fun _ h => h, Nat.zero_le _, ha⟩
      | inr p =>
          rw [hres] at ha
          rcases p with ⟨stps, newC⟩
          obtain ⟨hv, hdb', htr', hlen', hinc⟩ := ha
          by_cases hnil : newC.isEmpty = true
          · simp only [hnil, ↓reduceIte]
            have hnew_nil : newC = [] := by cases newC <;> simp at hnil ⊢
            subst hnew_nil
            have hmem_nil : ([] : Clause n) ∈ db ++ [[]] := List.mem_append_right _ List.mem_cons_self
            refine ⟨hv, hdb', htr', fun c hc => List.mem_append_left _ hc, ?_,
              (upAbsorbed_of_empty_mem hmem_nil C).2 lt hlt_mem⟩
            rw [Nat.succ_mul]
            exact Nat.le_trans hlen' (Nat.le_add_left _ _)
          · have hnil_f : newC.isEmpty = false := Bool.eq_false_iff.mpr hnil
            simp only [hnil_f, Bool.false_eq_true, ↓reduceIte]
            have hne_nil : newC ≠ [] := fun h => by subst h; cases hnil_f
            have hscore : sumUpScore db others others.length + 1 ≤
                sumUpScore (db ++ [newC]) others others.length := by
              rcases hinc with h1 | h2
              · exact absurd h1 hne_nil
              · exact h2
            have hnotf' : ∀ ρ : PartialAssign n,
                IsUPQuiescentAssign (db ++ [newC]) ρ → C.falsifiedBy ρ = false := fun ρ hq =>
              hnotf ρ (isUPQuiescentAssign_mono (fun c hc => List.mem_append_left _ hc) hq)
            have hih := absorbClauseLitAux_spec hothers hnd_vars hlt_mem fuel (db ++ [newC])
              hnotf' (by omega)
            obtain ⟨ihv, ihdb, ihtr, ihsub, ihlen, iha⟩ := hih
            refine ⟨?_, ?_, ?_, ?_, ?_, iha⟩
            · exact cdclStepsValid_append_of_exec (st₁ := { db := db ++ [newC], tr := [] })
                hv hdb' htr' ihv
            · rw [cdclExec_append_of_exec (st₁ := { db := db ++ [newC], tr := [] }) hdb' htr']; exact ihdb
            · rw [cdclExec_append_of_exec (st₁ := { db := db ++ [newC], tr := [] }) hdb' htr']; exact ihtr
            · exact fun c hc => ihsub c (List.mem_append_left _ hc)
            · rw [List.length_append, Nat.succ_mul]
              omega

private theorem find?_eq_some_prop {α : Type} (p : α → Bool) :
    ∀ {xs : List α} {a : α}, xs.find? p = some a → p a = true
  | [], _, h => by cases h
  | x :: xs, a, h => by
      dsimp only [List.find?] at h
      cases hp : p x with
      | true => rw [hp] at h; cases h; exact hp
      | false => rw [hp] at h; exact find?_eq_some_prop p h

/-- Constructively check whether `ls : List (Lit n)` contains two distinct literals on the same variable. -/
def findDupVarPair? {n : Nat} : List (Lit n) → Option (Lit n × Lit n)
  | [] => none
  | l :: ls =>
      match ls.find? (fun p => decide (p.var = l.var)) with
      | some p => some (l, p)
      | none => findDupVarPair? ls

private theorem findDupVarPair_some {n : Nat} :
    ∀ {ls : List (Lit n)}, ls.Nodup → ∀ {l₁ l₂ : Lit n},
      findDupVarPair? ls = some (l₁, l₂) →
      l₁ ∈ ls ∧ l₂ ∈ ls ∧ l₂.var = l₁.var ∧ l₂ ≠ l₁
  | [], _, _, _, h => by cases h
  | x :: xs, hnd, l₁, l₂, h => by
      simp only [List.nodup_cons] at hnd
      dsimp only [findDupVarPair?] at h
      cases hf : xs.find? (fun p => decide (p.var = x.var)) with
      | some p =>
          rw [hf] at h; cases h
          have hmem := List.mem_of_find?_eq_some hf
          have heqv := of_decide_eq_true (find?_eq_some_prop (fun q : Lit n => decide (q.var = x.var)) hf)
          exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ hmem, heqv, fun hpeq => hnd.1 (hpeq ▸ hmem)⟩
      | none =>
          rw [hf] at h
          obtain ⟨h1, h2, hv, hne⟩ := findDupVarPair_some hnd.2 h
          exact ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2, hv, hne⟩

private theorem findDupVarPair_none {n : Nat} :
    ∀ {ls : List (Lit n)}, findDupVarPair? ls = none → (ls.map Lit.var).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
      dsimp only [findDupVarPair?] at h
      cases hf : xs.find? (fun p => decide (p.var = x.var)) with
      | some _ => rw [hf] at h; cases h
      | none =>
          rw [hf] at h
          have hnin : x.var ∉ xs.map Lit.var := by
            intro hm
            obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp hm
            have hfalse := List.find?_eq_none.mp hf p hp
            simp [hpeq] at hfalse
          exact List.nodup_cons.mpr ⟨hnin, findDupVarPair_none h⟩

/-- Polynomial step-budget per literal during `absorbClauseLit`. -/
def litStepBudget (n : Nat) : Nat :=
  ((n + 1) * (n + 1) + 1) * (n + 2)

/-- Polynomial step-budget per DAG resolution step (`≤ n * litStepBudget n`). -/
def dagStepBudget (n : Nat) : Nat :=
  n * litStepBudget n

/-- Absorb literal `lt` of clause `C` into database `db` in at most `litStepBudget n` steps. -/
def absorbClauseLit {n : Nat} (C : Clause n) (lt : Lit n) (db : List (Clause n)) :
    List (CDCLStep n) × List (Clause n) :=
  let others := (dedupLits C).filter (fun p => decide (p ≠ lt))
  absorbClauseLitAux C lt others ((others.length + 1) * (n + 1) + 1) db

private theorem nodup_vars_length_le {n : Nat} {ls : List (Lit n)}
    (hnd : (ls.map Lit.var).Nodup) : ls.length ≤ n := by
  have hsub : ∀ v ∈ ls.map Lit.var, v ∈ List.finRange n := fun v _ => List.mem_finRange v
  have hle := nodup_length_le_of_subset _ (List.finRange n) hnd hsub
  simpa only [List.length_map, List.length_finRange] using hle

private theorem absorbClauseLit_spec {n : Nat} {C : Clause n} {lt : Lit n} {db : List (Clause n)}
    (hnd_vars : ((dedupLits C).map Lit.var).Nodup)
    (hlt_mem : lt ∈ C)
    (hnotf : ∀ ρ : PartialAssign n, IsUPQuiescentAssign db ρ → C.falsifiedBy ρ = false) :
    let out := absorbClauseLit C lt db
    cdclStepsValid { db := db, tr := [] } out.1 = true ∧
    (cdclExec { db := db, tr := [] } out.1).db = out.2 ∧
    (cdclExec { db := db, tr := [] } out.1).tr = [] ∧
    (∀ c ∈ db, c ∈ out.2) ∧
    out.1.length ≤ litStepBudget n ∧
    UPAbsorbedFor out.2 C lt := by
  dsimp only [absorbClauseLit]
  let others := (dedupLits C).filter (fun p => decide (p ≠ lt))
  have hothers : ∀ p, p ∈ others ↔ p ∈ C ∧ p ≠ lt := fun p => by
    simp only [others, List.mem_filter, mem_dedupLits, decide_eq_true_eq]
  have hsub_o : others.Sublist (dedupLits C) := List.filter_sublist
  have hnd_o : (others.map Lit.var).Nodup := hnd_vars.sublist (hsub_o.map Lit.var)
  have hlen_o : others.length ≤ n := nodup_vars_length_le hnd_o
  have hspec := absorbClauseLitAux_spec hothers hnd_o hlt_mem
    ((others.length + 1) * (n + 1) + 1) db hnotf (by omega)
  obtain ⟨hv, hdb, htr, hsub, hlen, ha⟩ := hspec
  refine ⟨hv, hdb, htr, hsub, ?_, ha⟩
  dsimp only [litStepBudget]
  have hmul1 : (others.length + 1) * (n + 1) + 1 ≤ (n + 1) * (n + 1) + 1 :=
    Nat.succ_le_succ (Nat.mul_le_mul_right _ (Nat.succ_le_succ hlen_o))
  exact Nat.le_trans hlen (Nat.mul_le_mul_right _ hmul1)

/-- Loop over literals `rem` of `dedupLits C` to achieve `UPAbsorbedFor` for every literal. -/
def absorbClauseAux {n : Nat} (C : Clause n) :
    List (Lit n) → List (Clause n) → List (CDCLStep n) × List (Clause n)
  | [], db => ([], db)
  | lt :: rest, db =>
      let r1 := absorbClauseLit C lt db
      let r2 := absorbClauseAux C rest r1.2
      (r1.1 ++ r2.1, r2.2)

private theorem absorbClauseAux_spec {n : Nat} {C : Clause n}
    (hnd_vars : ((dedupLits C).map Lit.var).Nodup) :
    ∀ (rem : List (Lit n)) (db : List (Clause n)),
      (∀ lt ∈ rem, lt ∈ C) →
      (∀ ρ : PartialAssign n, IsUPQuiescentAssign db ρ → C.falsifiedBy ρ = false) →
      let out := absorbClauseAux C rem db
      cdclStepsValid { db := db, tr := [] } out.1 = true ∧
      (cdclExec { db := db, tr := [] } out.1).db = out.2 ∧
      (cdclExec { db := db, tr := [] } out.1).tr = [] ∧
      (∀ c ∈ db, c ∈ out.2) ∧
      out.1.length ≤ rem.length * litStepBudget n ∧
      (∀ lt ∈ rem, UPAbsorbedFor out.2 C lt)
  | [], db, _, _ => ⟨rfl, rfl, rfl, fun _ h => h, Nat.zero_le _, fun _ h => by cases h⟩
  | lt :: rest, db, hmem, hnotf => by
      dsimp only [absorbClauseAux]
      have h1 := absorbClauseLit_spec hnd_vars (hmem lt List.mem_cons_self) hnotf
      obtain ⟨hv1, hdb1, htr1, hsub1, hlen1, ha1⟩ := h1
      have hnotf1 : ∀ ρ : PartialAssign n,
          IsUPQuiescentAssign (absorbClauseLit C lt db).2 ρ → C.falsifiedBy ρ = false :=
        fun ρ hq => hnotf ρ (isUPQuiescentAssign_mono hsub1 hq)
      have h2 := absorbClauseAux_spec hnd_vars rest (absorbClauseLit C lt db).2
        (fun x hx => hmem x (List.mem_cons_of_mem _ hx)) hnotf1
      obtain ⟨hv2, hdb2, htr2, hsub2, hlen2, ha2⟩ := h2
      refine ⟨?_, ?_, ?_, fun c hc => hsub2 c (hsub1 c hc), ?_, fun x hx => ?_⟩
      · exact cdclStepsValid_append_of_exec (st₁ := { db := (absorbClauseLit C lt db).2, tr := [] })
          hv1 hdb1 htr1 hv2
      · rw [cdclExec_append_of_exec (st₁ := { db := (absorbClauseLit C lt db).2, tr := [] })
          hdb1 htr1]
        exact hdb2
      · rw [cdclExec_append_of_exec (st₁ := { db := (absorbClauseLit C lt db).2, tr := [] })
          hdb1 htr1]
        exact htr2
      · simp only [List.length_append, List.length_cons, Nat.succ_mul]
        omega
      · rcases List.mem_cons.mp hx with rfl | hxm
        · exact upAbsorbedFor_mono hsub2 ha1
        · exact ha2 x hxm

/-- Absorb clause `C` (already known non-falsifiable under UP-quiescent `db` assignments)
into an extended database `db'` in at most `dagStepBudget n` CDCL steps. -/
def absorbClause {n : Nat} (C : Clause n) (db : List (Clause n)) :
    List (CDCLStep n) × List (Clause n) :=
  match findDupVarPair? (dedupLits C) with
  | some _ => ([], db)
  | none => absorbClauseAux C (dedupLits C) db

private theorem absorbClause_spec {n : Nat} {C : Clause n} {db : List (Clause n)}
    (hnotf : ∀ ρ : PartialAssign n, IsUPQuiescentAssign db ρ → C.falsifiedBy ρ = false) :
    let out := absorbClause C db
    cdclStepsValid { db := db, tr := [] } out.1 = true ∧
    (cdclExec { db := db, tr := [] } out.1).db = out.2 ∧
    (cdclExec { db := db, tr := [] } out.1).tr = [] ∧
    (∀ c ∈ db, c ∈ out.2) ∧
    out.1.length ≤ dagStepBudget n ∧
    UPAbsorbed out.2 C := by
  dsimp only [absorbClause]
  cases hdup : findDupVarPair? (dedupLits C) with
  | some p =>
      rcases p with ⟨l₁, l₂⟩
      obtain ⟨hm1, hm2, hv, hne⟩ := findDupVarPair_some (nodup_dedupLits C) hdup
      exact ⟨rfl, rfl, rfl, fun _ h => h, Nat.zero_le _,
        upAbsorbed_of_tautology (mem_dedupLits.mp hm1) (mem_dedupLits.mp hm2) hv hne⟩
  | none =>
      have hnd_vars : ((dedupLits C).map Lit.var).Nodup := findDupVarPair_none hdup
      have hlen_c : (dedupLits C).length ≤ n := nodup_vars_length_le hnd_vars
      have hspec := absorbClauseAux_spec hnd_vars (dedupLits C) db
        (fun x hx => mem_dedupLits.mp hx) hnotf
      obtain ⟨hv, hdb, htr, hsub, hlen, ha⟩ := hspec
      refine ⟨hv, hdb, htr, hsub, ?_, ?_⟩
      · exact Nat.le_trans hlen (Nat.mul_le_mul_right _ hlen_c)
      · refine ⟨fun ρ hq => hnotf ρ (isUPQuiescentAssign_mono hsub hq), ?_⟩
        exact fun lt hlt => ha lt (mem_dedupLits.mpr hlt)

/-! ## Section 4: Polynomial Compilation `DAGRes ≤_p CDCL+Restarts` & `CDCL+Restarts ≡_p DAGRes` -/

/-- Absorb a sequence of `DAGResStep` derivations starting from `prev` into CDCL steps. -/
def absorbDAGSteps {n : Nat} :
    List (Clause n) → List (DAGResStep n) → List (Clause n) →
    List (CDCLStep n) × List (Clause n) × List (Clause n)
  | prev, [], db => ([], prev, db)
  | prev, s :: ss, db =>
      let res :=
        match s with
        | .axiomClause _ => ([], db)
        | .weaken _ _ => ([], db)
        | .resolve _ _ _ C => absorbClause C db
      let rest := absorbDAGSteps (prev ++ [s.clause]) ss res.2
      (res.1 ++ rest.1, rest.2.1, rest.2.2)

private theorem absorbDAGSteps_spec {n : Nat} {cnf : CNF n} :
    ∀ (prev : List (Clause n)) (steps : List (DAGResStep n)) (db : List (Clause n)),
      dagStepsValid cnf prev steps = true →
      (∀ c ∈ cnf, c ∈ db) →
      (∀ c ∈ prev, UPAbsorbed db c) →
      let out := absorbDAGSteps prev steps db
      cdclStepsValid { db := db, tr := [] } out.1 = true ∧
      (cdclExec { db := db, tr := [] } out.1).db = out.2.2 ∧
      (cdclExec { db := db, tr := [] } out.1).tr = [] ∧
      out.2.1 = prev ++ steps.map DAGResStep.clause ∧
      out.1.length ≤ steps.length * dagStepBudget n ∧
      (∀ c ∈ out.2.1, UPAbsorbed out.2.2 c)
  | prev, [], db, _, _, hprev =>
      ⟨rfl, rfl, rfl, by dsimp only [absorbDAGSteps]; simp, Nat.zero_le _, hprev⟩
  | prev, s :: ss, db, hv, hcnf, hprev => by
      simp only [dagStepsValid, Bool.and_eq_true] at hv
      obtain ⟨hs_val, hss_val⟩ := hv
      have hstep :
          let r :=
            match s with
            | .axiomClause _ => ([], db)
            | .weaken _ _ => ([], db)
            | .resolve _ _ _ C => absorbClause C db
          cdclStepsValid { db := db, tr := [] } r.1 = true ∧
          (cdclExec { db := db, tr := [] } r.1).db = r.2 ∧
          (cdclExec { db := db, tr := [] } r.1).tr = [] ∧
          (∀ c ∈ db, c ∈ r.2) ∧
          r.1.length ≤ dagStepBudget n ∧
          UPAbsorbed r.2 s.clause := by
        cases s with
        | axiomClause C =>
            dsimp only [DAGResStep.isValid] at hs_val
            have hmem : C ∈ cnf := by simpa using hs_val
            exact ⟨rfl, rfl, rfl, fun _ h => h, Nat.zero_le _, upAbsorbed_of_mem (hcnf C hmem)⟩
        | weaken idx C =>
            dsimp only [DAGResStep.isValid, DAGResStep.clause] at hs_val ⊢
            cases hg : prev[idx]? with
            | none => rw [hg] at hs_val; cases hs_val
            | some c₀ =>
                rw [hg] at hs_val
                have hall : ∀ l ∈ c₀, l ∈ C := fun l hl => by
                  simpa using List.all_eq_true.mp hs_val l hl
                exact ⟨rfl, rfl, rfl, fun _ h => h, Nat.zero_le _,
                  upAbsorbed_of_subset (hprev c₀ (List.mem_of_getElem? hg)) hall⟩
        | resolve v iL iR C =>
            dsimp only [DAGResStep.isValid, DAGResStep.clause] at hs_val ⊢
            cases hgL : prev[iL]? with
            | none => rw [hgL] at hs_val; cases hs_val
            | some cL =>
                rw [hgL] at hs_val
                cases hgR : prev[iR]? with
                | none => rw [hgR] at hs_val; cases hs_val
                | some cR =>
                    rw [hgR] at hs_val
                    simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
                      decide_eq_true_eq] at hs_val
                    obtain ⟨⟨⟨hmL, hmR⟩, hsL⟩, hsR⟩ := hs_val
                    have hmL' : (⟨v, true⟩ : Lit n) ∈ cL := by simpa using hmL
                    have hmR' : (⟨v, false⟩ : Lit n) ∈ cR := by simpa using hmR
                    have hsL' : ∀ l ∈ cL, l = ⟨v, true⟩ ∨ l ∈ C := fun l hl => by
                      simpa using hsL l hl
                    have hsR' : ∀ l ∈ cR, l = ⟨v, false⟩ ∨ l ∈ C := fun l hl => by
                      simpa using hsR l hl
                    have hnotf := resolve_not_falsified
                      (hprev cL (List.mem_of_getElem? hgL))
                      (hprev cR (List.mem_of_getElem? hgR)) hmL' hmR' hsL' hsR'
                    exact absorbClause_spec hnotf
      dsimp only [absorbDAGSteps]
      obtain ⟨h1v, h1db, h1tr, h1sub, h1len, h1abs⟩ := hstep
      let db1 := (match s with
        | .axiomClause _ => ([], db)
        | .weaken _ _ => ([], db)
        | .resolve _ _ _ C => absorbClause C db).2
      have hcnf1 : ∀ c ∈ cnf, c ∈ db1 := fun c hc => h1sub c (hcnf c hc)
      have hprev1 : ∀ c ∈ prev ++ [s.clause], UPAbsorbed db1 c := fun c hc => by
        rcases List.mem_append.mp hc with h1 | h2
        · exact upAbsorbed_mono h1sub (hprev c h1)
        · obtain rfl := List.mem_singleton.mp h2; exact h1abs
      have hih := absorbDAGSteps_spec (prev ++ [s.clause]) ss db1 hss_val hcnf1 hprev1
      obtain ⟨h2v, h2db, h2tr, h2prev, h2len, h2abs⟩ := hih
      refine ⟨?_, ?_, ?_, ?_, ?_, h2abs⟩
      · exact cdclStepsValid_append_of_exec (st₁ := { db := db1, tr := [] }) h1v h1db h1tr h2v
      · rw [cdclExec_append_of_exec (st₁ := { db := db1, tr := [] }) h1db h1tr]; exact h2db
      · rw [cdclExec_append_of_exec (st₁ := { db := db1, tr := [] }) h1db h1tr]; exact h2tr
      · rw [h2prev]; simp
      · dsimp only [db1] at h2len
        simp only [List.length_append, List.length_cons, Nat.succ_mul]
        omega

/-- Close out a database `db` satisfying `UPAbsorbed db []` by emitting a single level-`0`
`runUP` conflict + `closeAtLevel0` (or `[]` if `[] ∈ db` already) in `≤ n + 1` steps. -/
def closeFromAbsorbedEmpty {n : Nat} (db : List (Clause n)) : List (CDCLStep n) :=
  if db.any List.isEmpty then []
  else
    let up := runUP db (n + 1) []
    match up.2.2 with
    | none => []
    | some cIdx =>
        let c₀ := db.getD cIdx []
        let res := extractEmptyLevel0Actions db up.2.1 (dedupLits c₀)
        up.1 ++ [.closeAtLevel0 cIdx res.1]

private theorem closeFromAbsorbedEmpty_spec {n : Nat} {db : List (Clause n)}
    (ha : UPAbsorbed db []) :
    cdclStepsValid { db := db, tr := [] } (closeFromAbsorbedEmpty db) = true ∧
    [] ∈ (cdclExec { db := db, tr := [] } (closeFromAbsorbedEmpty db)).db ∧
    (closeFromAbsorbedEmpty db).length ≤ n + 1 := by
  dsimp only [closeFromAbsorbedEmpty]
  by_cases he : db.any List.isEmpty = true
  · simp only [he, ↓reduceIte]
    obtain ⟨c, hc, hce⟩ := List.any_eq_true.mp he
    have hnil : c = [] := by cases c <;> simp at hce ⊢
    subst hnil
    exact ⟨rfl, hc, Nat.zero_le _⟩
  · have hef : db.any List.isEmpty = false := Bool.eq_false_iff.mpr he
    simp only [hef, Bool.false_eq_true, ↓reduceIte]
    have hup := runUP_spec (n + 1) (db := db) (tr := []) (decs := []) (L := 0)
      rfl (fun _ h => by cases h) (fun _ h => by cases h) rfl (by omega)
    obtain ⟨huv, hudb, hutr, huwf, _, _, hucur, hulen, _, _, huout⟩ := hup
    cases hu2 : (runUP db (n + 1) []).2.2 with
    | none =>
        exfalso
        rw [hu2] at huout
        have hf := ha.1 (trailAssign (runUP db (n + 1) []).2.1) huout
        simp [Clause.falsifiedBy] at hf
    | some cIdx =>
        rw [hu2] at huout
        obtain ⟨c₀, hget, hcf⟩ := huout
        have hc0_eq : db.getD cIdx [] = c₀ := by simp [hget]
        have hded_f : Clause.falsifiedBy (trailAssign (runUP db (n + 1) []).2.1) (dedupLits c₀) = true :=
          (Clause.falsifiedBy_iff _ (dedupLits c₀)).mpr fun p hp =>
            (Clause.falsifiedBy_iff _ c₀).mp hcf p (mem_dedupLits.mp hp)
        have hzero : ∀ p ∈ dedupLits c₀, trailVarLevel (runUP db (n + 1) []).2.1 p.var = 0 := by
          intro p _
          have hle := trailVarLevel_le_currentLevel huwf p.var
          rw [hucur] at hle
          omega
        have h0 := extractEmptyLevel0Actions_valid huwf (pref := []) rfl hded_f hzero
        have hval : cdclStepsValid { db := db, tr := [] }
            ((runUP db (n + 1) []).1 ++
              [CDCLStep.closeAtLevel0 cIdx (extractEmptyLevel0Actions db (runUP db (n + 1) []).2.1
                (dedupLits (db.getD cIdx []))).1]) = true := by
          refine cdclStepsValid_append_of_exec (st₁ := { db := db, tr := (runUP db (n + 1) []).2.1 })
            huv hudb hutr ?_
          rw [hc0_eq]
          dsimp only [cdclStepsValid, CDCLStep.isValid]
          rw [hget]
          simp only [Bool.and_eq_true, beq_iff_eq]
          exact ⟨⟨hcf, h0.1⟩, trivial⟩
        have hdb' : [] ∈ (cdclExec { db := db, tr := [] }
            ((runUP db (n + 1) []).1 ++
              [CDCLStep.closeAtLevel0 cIdx (extractEmptyLevel0Actions db (runUP db (n + 1) []).2.1
                (dedupLits (db.getD cIdx []))).1])).db := by
          rw [cdclExec_append_of_exec (st₁ := { db := db, tr := (runUP db (n + 1) []).2.1 }) hudb hutr]
          dsimp only [cdclExec, CDCLStep.apply]
          exact List.mem_append_right _ List.mem_cons_self
        have hlen' : ((runUP db (n + 1) []).1 ++
            [CDCLStep.closeAtLevel0 cIdx (extractEmptyLevel0Actions db (runUP db (n + 1) []).2.1
              (dedupLits (db.getD cIdx []))).1]).length ≤ n + 1 := by
          have hle_n := trail_length_le_of_nodup (trailWF_nodup huwf)
          simp only [List.length_append, List.length_singleton] at hulen ⊢
          omega
        exact ⟨hval, hdb', hlen'⟩

/-- Constructive polynomial-size translation from any `DAGResProof cnf` to a genuine
`CDCLRefutation cnf` (Pipatsrisawat–Darwiche 2011 / Atserias–Fichte–Thurley 2011), with
step count bounded by `δ.size * dagStepBudget n + (n + 1)`. -/
def dagResToCDCLRefutation {n : Nat} {cnf : CNF n} (δ : DAGResProof cnf) :
    CDCLRefutation cnf :=
  let main := absorbDAGSteps [] δ.steps cnf
  let close := closeFromAbsorbedEmpty main.2.2
  have hmain := absorbDAGSteps_spec (cnf := cnf) [] δ.steps cnf δ.valid
    (fun _ hc => hc) (fun _ h => by cases h)
  have hnil_prev : [] ∈ main.2.1 := by
    rw [hmain.2.2.2.1]
    simp only [List.nil_append]
    rw [← δ.last_nil]
    exact List.mem_map.mpr ⟨δ.steps.getLast δ.nonempty, List.getLast_mem δ.nonempty, rfl⟩
  have hclose := closeFromAbsorbedEmpty_spec (hmain.2.2.2.2.2 [] hnil_prev)
  { steps := main.1 ++ close
    valid := cdclStepsValid_append_of_exec (st₁ := { db := main.2.2, tr := [] })
      hmain.1 hmain.2.1 hmain.2.2.1 hclose.1
    refuted := by
      rw [cdclExec_append_of_exec (st₁ := { db := main.2.2, tr := [] }) hmain.2.1 hmain.2.2.1]
      exact hclose.2.1 }

/-- Existential step-bound witness for `dagResToCDCLRefutation`. -/
theorem dagRes_to_cdclRefutation {n : Nat} {cnf : CNF n} (δ : DAGResProof cnf) :
    ∃ π : CDCLRefutation cnf, π.size ≤ δ.size * dagStepBudget n + (n + 1) := by
  let π := dagResToCDCLRefutation δ
  refine ⟨π, ?_⟩
  have hmain := absorbDAGSteps_spec (cnf := cnf) [] δ.steps cnf δ.valid
    (fun _ hc => hc) (fun _ h => by cases h)
  have hnil_prev : [] ∈ (absorbDAGSteps [] δ.steps cnf).2.1 := by
    rw [hmain.2.2.2.1]
    simp only [List.nil_append]
    rw [← δ.last_nil]
    exact List.mem_map.mpr ⟨δ.steps.getLast δ.nonempty, List.getLast_mem δ.nonempty, rfl⟩
  have hclose := closeFromAbsorbedEmpty_spec (hmain.2.2.2.2.2 [] hnil_prev)
  dsimp only [π, dagResToCDCLRefutation, CDCLRefutation.size, DAGResProof.size]
  rw [List.length_append]
  exact Nat.add_le_add hmain.2.2.2.2.1 hclose.2.2

/-- **`DAGRes ≤_p CDCL+Restarts`:** `CDCL` with unit propagation, asserting `1UIP` clause
learning, non-chronological backjumping, and restarts polynomially simulates general DAG Resolution. -/
theorem cdcl_p_simulates_dagRes : PSimulates cdclSystem dagResSystem := by
  refine ⟨2, 5, fun {n cnf} δ => ?_⟩
  obtain ⟨π, hsz⟩ := dagRes_to_cdclRefutation δ
  refine ⟨π, Nat.le_trans hsz ?_⟩
  dsimp only [dagResSystem, cdclSystem, dagStepBudget, litStepBudget]
  let Z := δ.size + cnfSize cnf + n + 2
  have hS : δ.size ≤ Z := by dsimp only [Z]; omega
  have hn : n ≤ Z := by dsimp only [Z]; omega
  have hn1 : n + 1 ≤ Z := by dsimp only [Z]; omega
  have hn2 : n + 2 ≤ Z := by dsimp only [Z]; omega
  have hquad : (n + 1) * (n + 1) + 1 ≤ Z * Z := by
    have hmul : (n + 1) * (n + 1) ≤ (Z - 1) * Z := by
      have hn_sub : n + 1 ≤ Z - 1 := by dsimp only [Z]; omega
      exact Nat.mul_le_mul hn_sub hn1
    have hpos : Z ≤ Z * Z := by
      have h1 : 1 ≤ Z := by dsimp only [Z]; omega
      calc Z = Z * 1 := (Nat.mul_one Z).symm
        _ ≤ Z * Z := Nat.mul_le_mul_left Z h1
    have hsub : (Z - 1) * Z + Z = Z * Z := by
      have hz1 : 1 ≤ Z := by dsimp only [Z]; omega
      calc (Z - 1) * Z + Z = (Z - 1) * Z + 1 * Z := by rw [Nat.one_mul]
        _ = (Z - 1 + 1) * Z := (Nat.add_mul _ _ _).symm
        _ = Z * Z := by rw [Nat.sub_add_cancel hz1]
    omega
  have hstep : n * (((n + 1) * (n + 1) + 1) * (n + 2)) ≤ Z * (Z * Z * Z) := by
    refine Nat.mul_le_mul hn ?_
    exact Nat.mul_le_mul hquad hn2
  have hmain : δ.size * (n * (((n + 1) * (n + 1) + 1) * (n + 2))) ≤ Z * (Z * (Z * Z * Z)) :=
    Nat.mul_le_mul hS hstep
  have hpow5 : Z ^ 5 = Z * (Z * (Z * Z * Z)) := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    ac_rfl
  calc δ.size * (n * (((n + 1) * (n + 1) + 1) * (n + 2))) + (n + 1)
      ≤ Z ^ 5 + Z := by rw [hpow5]; exact Nat.add_le_add hmain hn1
    _ ≤ Z ^ 5 + Z ^ 5 := by
        refine Nat.add_le_add_left ?_ _
        have hpos : 1 ≤ Z ^ 4 := Nat.one_le_pow 4 Z (by dsimp only [Z]; omega)
        calc Z = Z * 1 := (Nat.mul_one Z).symm
          _ ≤ Z * Z ^ 4 := Nat.mul_le_mul_left Z hpos
          _ = Z ^ 4 * Z := Nat.mul_comm _ _
          _ = Z ^ 5 := (Nat.pow_succ Z 4).symm
    _ = 2 * Z ^ 5 := by omega

/-- **Exact Polynomial Equivalence `CDCL+Restarts ≡_p DAGRes` (Pipatsrisawat–Darwiche 2011;
Atserias–Fichte–Thurley 2011):** `cdclSystem` and `dagResSystem` mutually `p`-simulate each other. -/
theorem cdcl_equiv_dagRes :
    PSimulates cdclSystem dagResSystem ∧ PSimulates dagResSystem cdclSystem :=
  ⟨cdcl_p_simulates_dagRes, dagRes_p_simulates_cdcl⟩

/-! ## Section 5: Complete 6-Tier SAT-Solver & Resolution Proof-Complexity Lattice -/

private theorem length_filter_le {α : Type} (p : α → Bool) :
    ∀ xs : List α, (xs.filter p).length ≤ xs.length
  | [] => Nat.le_refl 0
  | x :: xs => by
      have ih := length_filter_le p xs
      dsimp only [List.filter]
      cases p x <;> simp <;> omega

private theorem length_flatMap_le {α β : Type} (f : α → List β) (B : Nat)
    (hb : ∀ a, (f a).length ≤ B) :
    ∀ xs : List α, (xs.flatMap f).length ≤ xs.length * B
  | [] => Nat.zero_le _
  | x :: xs => by
      have ih := length_flatMap_le f B hb xs
      have hx := hb x
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
      omega

private theorem gtCNF_cnfSize_le {n : Nat} (hn : 2 ≤ n) :
    cnfSize (PNP.OrderingPrincipleSeparation.gtCNF n) ≤ 7 * n ^ 3 := by
  dsimp only [PNP.OrderingPrincipleSeparation.gtCNF]
  rw [cnfSize_append, cnfSize_append]
  have ha : cnfSize (PNP.OrderingPrincipleSeparation.gtAsymClauses n) ≤ 3 * n ^ 2 := by
    have hlen : (PNP.OrderingPrincipleSeparation.gtAsymClauses n).length ≤ n * n := by
      dsimp only [PNP.OrderingPrincipleSeparation.gtAsymClauses]
      have hb : ∀ i : Fin n, (((List.finRange n).filter (fun j => decide (j ≠ i))).map
          fun j => PNP.OrderingPrincipleSeparation.gtAsymClause n i j).length ≤ n := fun i => by
        rw [List.length_map]
        exact Nat.le_trans (length_filter_le _ _) (by simp)
      simpa [List.length_finRange] using length_flatMap_le _ n hb (List.finRange n)
    have hc : ∀ c ∈ PNP.OrderingPrincipleSeparation.gtAsymClauses n, c.length + 1 ≤ 3 := by
      intro c hc
      dsimp only [PNP.OrderingPrincipleSeparation.gtAsymClauses] at hc
      obtain ⟨i, _, hm⟩ := List.mem_flatMap.mp hc
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hm
      rfl
    have hs := cnfSize_le 3 _ hc
    have hsq : n ^ 2 = n * n := Nat.pow_two n
    calc cnfSize (PNP.OrderingPrincipleSeparation.gtAsymClauses n)
        ≤ (PNP.OrderingPrincipleSeparation.gtAsymClauses n).length * 3 := hs
      _ ≤ (n * n) * 3 := Nat.mul_le_mul_right 3 hlen
      _ = 3 * n ^ 2 := by rw [hsq, Nat.mul_comm]
  have ht : cnfSize (PNP.OrderingPrincipleSeparation.gtTransClauses n) ≤ 4 * n ^ 3 := by
    have hlen : (PNP.OrderingPrincipleSeparation.gtTransClauses n).length ≤ n * (n * n) := by
      dsimp only [PNP.OrderingPrincipleSeparation.gtTransClauses]
      have hb1 : ∀ i : Fin n,
          (((List.finRange n).filter (fun j => decide (j ≠ i))).flatMap fun j =>
            ((List.finRange n).filter (fun k => decide (k ≠ i) && decide (k ≠ j))).map fun k =>
              PNP.OrderingPrincipleSeparation.gtTransClause n i j k).length ≤ n * n := by
        intro i
        have hb2 : ∀ j : Fin n,
            (((List.finRange n).filter (fun k => decide (k ≠ i) && decide (k ≠ j))).map fun k =>
              PNP.OrderingPrincipleSeparation.gtTransClause n i j k).length ≤ n := fun j => by
          rw [List.length_map]
          exact Nat.le_trans (length_filter_le _ _) (by simp)
        have hfm := length_flatMap_le _ n hb2 ((List.finRange n).filter (fun j => decide (j ≠ i)))
        have hf : ((List.finRange n).filter (fun j => decide (j ≠ i))).length ≤ n :=
          Nat.le_trans (length_filter_le _ _) (by simp)
        exact Nat.le_trans hfm (Nat.mul_le_mul_right n hf)
      simpa [List.length_finRange] using length_flatMap_le _ (n * n) hb1 (List.finRange n)
    have hc : ∀ c ∈ PNP.OrderingPrincipleSeparation.gtTransClauses n, c.length + 1 ≤ 4 := by
      intro c hc
      dsimp only [PNP.OrderingPrincipleSeparation.gtTransClauses] at hc
      obtain ⟨i, _, hm1⟩ := List.mem_flatMap.mp hc
      obtain ⟨j, _, hm2⟩ := List.mem_flatMap.mp hm1
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hm2
      rfl
    have hs := cnfSize_le 4 _ hc
    have hcb : n ^ 3 = n * (n * n) := by rw [Nat.pow_succ, Nat.pow_two]; ac_rfl
    calc cnfSize (PNP.OrderingPrincipleSeparation.gtTransClauses n)
        ≤ (PNP.OrderingPrincipleSeparation.gtTransClauses n).length * 4 := hs
      _ ≤ (n * (n * n)) * 4 := Nat.mul_le_mul_right 4 hlen
      _ = 4 * n ^ 3 := by rw [hcb, Nat.mul_comm]
  have hm : cnfSize (PNP.OrderingPrincipleSeparation.gtNoMaxClauses n) ≤ n * (n + 1) := by
    have hlen : (PNP.OrderingPrincipleSeparation.gtNoMaxClauses n).length = n := by
      simp [PNP.OrderingPrincipleSeparation.gtNoMaxClauses]
    have hc : ∀ c ∈ PNP.OrderingPrincipleSeparation.gtNoMaxClauses n, c.length + 1 ≤ n + 1 := by
      intro c hc
      dsimp only [PNP.OrderingPrincipleSeparation.gtNoMaxClauses] at hc
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
      dsimp only [PNP.OrderingPrincipleSeparation.gtNoMaxClause]
      rw [List.length_map]
      exact Nat.succ_le_succ (Nat.le_trans (length_filter_le _ _) (by simp))
    have hs := cnfSize_le (n + 1) _ hc
    rwa [hlen] at hs
  have hsq : n ^ 2 = n * n := Nat.pow_two n
  have hcb : n ^ 3 = n * n ^ 2 := by rw [Nat.pow_succ]; exact Nat.mul_comm _ _
  have h3sq : 3 * n ^ 2 ≤ 2 * n ^ 3 := by
    rw [hcb]
    have h3 : 3 ≤ 2 * n := by omega
    calc 3 * n ^ 2 ≤ (2 * n) * n ^ 2 := Nat.mul_le_mul_right _ h3
      _ = 2 * (n * n ^ 2) := Nat.mul_assoc _ _ _
  have hnn : n * (n + 1) ≤ n ^ 3 := by
    have h1 : n + 1 ≤ 2 * n := by omega
    have h2 : n * (n + 1) ≤ n * (2 * n) := Nat.mul_le_mul_left n h1
    have h3 : n * (2 * n) = 2 * n ^ 2 := by rw [hsq]; ac_rfl
    have h4 : 2 * n ^ 2 ≤ n ^ 3 := by
      rw [hcb]
      exact Nat.mul_le_mul_right _ hn
    omega
  omega

/-- **Tier 1 ⊊_p Tier 2 (`TreeRes ⊊_p RegularRes` as `PSimulates`):**
`RegularRes` polynomially simulates `TreeRes`, while `TreeRes` cannot polynomially simulate
`RegularRes` (proven via `OrderingPrincipleSeparation.treeRes_strictly_p_dominated_by_regularRes`). -/
theorem regularRes_strictly_p_dominates_treeRes :
    PSimulates PNP.RegularResAndROBP.regularResSystem treeResSystem ∧
    ¬ PSimulates treeResSystem PNP.RegularResAndROBP.regularResSystem := by
  refine ⟨⟨2, 1, fun {n cnf} t => ?_⟩, fun ⟨c, k, hsim⟩ => ?_⟩
  · obtain ⟨π, hsz⟩ := PNP.OrderingPrincipleSeparation.treeRes_strictly_p_dominated_by_regularRes.1 t
    refine ⟨π, Nat.le_trans hsz ?_⟩
    show 2 * t.tree.size ≤ 2 * (t.tree.size + cnfSize cnf + n + 2) ^ 1
    rw [Nat.pow_one]
    exact Nat.mul_le_mul_left 2 (by omega)
  · obtain ⟨n, hn2, _, _, ⟨π, hπ⟩, hlb⟩ :=
      PNP.OrderingPrincipleSeparation.treeRes_strictly_p_dominated_by_regularRes.2 (c * 4 ^ k) k
    obtain ⟨t, ht⟩ := hsim π
    have hc : cnfSize (PNP.OrderingPrincipleSeparation.gtCNF n) ≤ 7 * n ^ 3 :=
      gtCNF_cnfSize_le (n := n) hn2
    have hnn : n * n ≤ n ^ 3 := by
      have : n ^ 3 = n * (n * n) := by rw [Nat.pow_succ, Nat.pow_two]; ac_rfl
      rw [this]
      exact Nat.le_mul_of_pos_left _ (by omega)
    have h2le : 2 ≤ n ^ 3 := by
      have h8 : 8 ≤ n ^ 3 := by
        calc 8 = 2 ^ 3 := rfl
          _ ≤ n ^ 3 := Nat.pow_le_pow_left hn2 3
      omega
    have hpoly : π.size + cnfSize (PNP.OrderingPrincipleSeparation.gtCNF n) + n * n + 2 ≤
        4 * (3 * n ^ 3 + n + 1) := by
      dsimp only [PNP.RegularResAndROBP.regularResSystem, treeResSystem] at ht
      omega
    have hpow : (π.size + cnfSize (PNP.OrderingPrincipleSeparation.gtCNF n) + n * n + 2) ^ k ≤
        (4 * (3 * n ^ 3 + n + 1)) ^ k := Nat.pow_le_pow_left hpoly k
    rw [Nat.mul_pow] at hpow
    have hbig : c * (π.size + cnfSize (PNP.OrderingPrincipleSeparation.gtCNF n) + n * n + 2) ^ k ≤
        c * 4 ^ k * (3 * n ^ 3 + n + 1) ^ k := by
      calc c * (π.size + cnfSize (PNP.OrderingPrincipleSeparation.gtCNF n) + n * n + 2) ^ k
          ≤ c * (4 ^ k * (3 * n ^ 3 + n + 1) ^ k) := Nat.mul_le_mul_left c hpow
        _ = c * 4 ^ k * (3 * n ^ 3 + n + 1) ^ k := (Nat.mul_assoc _ _ _).symm
    have hstrict := hlb t
    dsimp only [PNP.RegularResAndROBP.regularResSystem, treeResSystem] at ht
    exact absurd (Nat.le_trans ht hbig) (Nat.not_le_of_gt hstrict)

/-- **`PoolRes ≤_p CDCL+Restarts`:** `CDCL+Restarts` polynomially simulates Van Gelder Pool Resolution
by factoring through `CDCL+Restarts ≡_p DAGRes` and `PoolRes ≤_p DAGRes`. -/
theorem cdcl_p_simulates_poolRes :
    PSimulates cdclSystem PNP.PoolResolution.poolResSystem :=
  PNP.TC0Frege.PSimulates.trans cdcl_p_simulates_dagRes PNP.PoolResolution.dagRes_p_simulates_poolRes

/-- **`RegularRes ⊊_p CDCL+Restarts`:** `CDCL+Restarts` strictly dominates Regular Resolution. -/
theorem cdcl_strictly_p_dominates_regularRes :
    PSimulates cdclSystem PNP.RegularResAndROBP.regularResSystem ∧
    ¬ PSimulates PNP.RegularResAndROBP.regularResSystem cdclSystem := by
  refine ⟨PNP.TC0Frege.PSimulates.trans cdcl_p_simulates_poolRes
    PNP.PoolResolution.poolRes_p_simulates_regularRes, fun hrev => ?_⟩
  exact PNP.PoolResBeatsRegularRes.regularRes_strictly_p_dominated_by_poolRes.2
    (PNP.TC0Frege.PSimulates.trans hrev cdcl_p_simulates_poolRes)

/-- **`CDCL+Restarts ⊊_p Res(2)`:** `2`-DNF Resolution strictly dominates `CDCL+Restarts`
(`CDCL+Restarts ≡_p DAGRes ≡_p Res(1) ⊊_p Res(2)`). -/
theorem cdcl_strictly_p_dominated_by_res2 :
    PSimulates (PNP.ResKCoreAndHierarchy.resKSystem 2) cdclSystem ∧
    ¬ PSimulates cdclSystem (PNP.ResKCoreAndHierarchy.resKSystem 2) := by
  have hsim : PSimulates (PNP.ResKCoreAndHierarchy.resKSystem 2) cdclSystem :=
    PNP.TC0Frege.PSimulates.trans (PNP.ResKCoreAndHierarchy.resK_p_simulates_in_succ 1)
      (PNP.TC0Frege.PSimulates.trans PNP.ResKCoreAndHierarchy.res1_p_equiv_dagRes.1
        dagRes_p_simulates_cdcl)
  refine ⟨hsim, fun hrev => ?_⟩
  have h12 : PSimulates (PNP.ResKCoreAndHierarchy.resKSystem 1)
      (PNP.ResKCoreAndHierarchy.resKSystem 2) :=
    PNP.TC0Frege.PSimulates.trans PNP.ResKCoreAndHierarchy.res1_p_equiv_dagRes.1
      (PNP.TC0Frege.PSimulates.trans dagRes_p_simulates_cdcl hrev)
  exact PNP.ResKSwitchingAndSeparations.resK_not_p_simulates_succ 1 h12

/-- **`CDCL+Restarts ⊊_p AC⁰`-Frege:** every fixed-depth `AC⁰`-Frege (`d ≥ 1`) strictly dominates
`CDCL+Restarts`. -/
theorem cdcl_strictly_p_dominated_by_ac0Frege (d : Nat) (hd : 1 ≤ d) :
    PSimulates (ac0PKFregeSystem d) cdclSystem ∧
    ¬ PSimulates cdclSystem (ac0PKFregeSystem d) := by
  have hsim : PSimulates (ac0PKFregeSystem d) cdclSystem :=
    PNP.TC0Frege.PSimulates.trans
      (PNP.ResKCoreAndHierarchy.resK_p_simulates_in_ac0Frege 1 d hd)
      (PNP.TC0Frege.PSimulates.trans PNP.ResKCoreAndHierarchy.res1_p_equiv_dagRes.1
        dagRes_p_simulates_cdcl)
  refine ⟨hsim, fun hrev => ?_⟩
  have h1ac : PSimulates (PNP.ResKCoreAndHierarchy.resKSystem 1) (ac0PKFregeSystem d) :=
    PNP.TC0Frege.PSimulates.trans PNP.ResKCoreAndHierarchy.res1_p_equiv_dagRes.1
      (PNP.TC0Frege.PSimulates.trans dagRes_p_simulates_cdcl hrev)
  exact (PNP.ResKSwitchingAndSeparations.resK_strictly_p_dominated_by_ac0Frege 1 d (Nat.le_refl 1) hd).2 h1ac

/-- **Unified 6-Tier SAT-Solver & Resolution Proof-Complexity Lattice Synthesis:**
Connects all 6 classical tiers end-to-end inside Lean 4:
`TreeRes (= DPLL) ⊊_p RegularRes (= SearchROBP) ⊊_p PoolRes ≤_p CDCL+Restarts ≡_p DAGRes ≡_p Res(1)`
`⊊_p Res(2) ⊊_p ... ⊊_p Res(k) ⊊_p AC⁰-Frege` (plus embeddings into `TC⁰`-Frege and unrestricted Frege). -/
theorem sat_solver_resolution_lattice_synthesis :
    -- Tier 1: Exact leaf-preserving equivalence TreeRes = DPLL
    (∀ (n : Nat) (cnf : CNF n),
      (∀ p : TreeResProof cnf, ∃ d : DPLLRefutation cnf,
        d.tree.leaves ≤ p.tree.leaves ∧ d.tree.leaves ≤ p.tree.size) ∧
      (∀ d : DPLLRefutation cnf, ∃ p : TreeResProof cnf,
        p.tree.leaves ≤ d.tree.leaves)) ∧
    -- Tier 1 -> Tier 2: Strict separation TreeRes ⊊_p RegularRes via GT_n
    (PSimulates PNP.RegularResAndROBP.regularResSystem treeResSystem ∧
      ¬ PSimulates treeResSystem PNP.RegularResAndROBP.regularResSystem) ∧
    -- Tier 2: Exact size-preserving duality RegularRes = SearchROBP
    (∀ (n : Nat) (cnf : CNF n),
      (∀ π : PNP.RegularResAndROBP.RegularResProof cnf,
        ∃ B : PNP.RegularResAndROBP.SearchROBP cnf, B.size ≤ π.size) ∧
      (∀ B : PNP.RegularResAndROBP.SearchROBP cnf,
        ∃ π : PNP.RegularResAndROBP.RegularResProof cnf, π.size = B.size)) ∧
    -- Tier 2 -> Tier 3: Strict separation RegularRes ⊊_p PoolRes via AJPU GT'_n
    (PSimulates PNP.PoolResolution.poolResSystem PNP.RegularResAndROBP.regularResSystem ∧
      ¬ PSimulates PNP.RegularResAndROBP.regularResSystem PNP.PoolResolution.poolResSystem) ∧
    -- Tier 3 -> Tier 4: PoolRes ≤_p CDCL+Restarts ≡_p DAGRes ≡_p Res(1)
    (PSimulates cdclSystem PNP.PoolResolution.poolResSystem ∧
      (PSimulates cdclSystem dagResSystem ∧ PSimulates dagResSystem cdclSystem) ∧
      (PSimulates (PNP.ResKCoreAndHierarchy.resKSystem 1) dagResSystem ∧
        PSimulates dagResSystem (PNP.ResKCoreAndHierarchy.resKSystem 1))) ∧
    -- Tier 4 -> Tier 5: Strict hierarchy CDCL+Restarts ⊊_p Res(2) and Res(k) ⊊_p Res(k + 1)
    ((PSimulates (PNP.ResKCoreAndHierarchy.resKSystem 2) cdclSystem ∧
        ¬ PSimulates cdclSystem (PNP.ResKCoreAndHierarchy.resKSystem 2)) ∧
      ∀ k : Nat, 1 ≤ k →
        PSimulates (PNP.ResKCoreAndHierarchy.resKSystem (k + 1))
          (PNP.ResKCoreAndHierarchy.resKSystem k) ∧
        ¬ PSimulates (PNP.ResKCoreAndHierarchy.resKSystem k)
          (PNP.ResKCoreAndHierarchy.resKSystem (k + 1))) ∧
    -- Tier 5 -> Tier 6: Strict separation Res(k) ⊊_p AC⁰-Frege ≤_p TC⁰-Frege ≤_p Frege
    ((∀ k d : Nat, 1 ≤ k → 1 ≤ d →
        PSimulates (ac0PKFregeSystem d) (PNP.ResKCoreAndHierarchy.resKSystem k) ∧
        ¬ PSimulates (PNP.ResKCoreAndHierarchy.resKSystem k) (ac0PKFregeSystem d)) ∧
      (∀ d : Nat, PSimulates (tc0PKFregeSystem d) (ac0PKFregeSystem d)) ∧
      (∀ d : Nat, PSimulates pkFregeSystem (ac0PKFregeSystem d))) :=
  ⟨fun _ cnf => treeRes_dpll_equivalence cnf,
   regularRes_strictly_p_dominates_treeRes,
   fun _ cnf => PNP.RegularResAndROBP.regularRes_searchROBP_equiv cnf,
   PNP.PoolResBeatsRegularRes.regularRes_strictly_p_dominated_by_poolRes,
   ⟨cdcl_p_simulates_poolRes, cdcl_equiv_dagRes, PNP.ResKCoreAndHierarchy.res1_p_equiv_dagRes⟩,
   ⟨cdcl_strictly_p_dominated_by_res2,
    fun k hk => PNP.ResKSwitchingAndSeparations.resK_strictly_p_dominated_by_succ k hk⟩,
   ⟨fun k d hk hd => PNP.ResKSwitchingAndSeparations.resK_strictly_p_dominated_by_ac0Frege k d hk hd,
    fun d => PNP.TC0Frege.tc0_frege_p_simulates_ac0_frege d,
    fun d => PNP.BussFregePHP.frege_p_simulates_ac0_frege d⟩⟩

end PNP.CDCLRestartsEquivDAGRes


