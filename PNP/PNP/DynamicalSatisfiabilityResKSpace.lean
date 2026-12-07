/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.TreeResKAndSpaceCore
import PNP.OrderingPrincipleSeparation

/-!
# Dynamical Satisfiability & `Res(k)` Clause-Space Lower Bounds

This module formalizes the *dynamical satisfiability* method of Juan Luis Esteban, Nicola Galesi,
and Jochen Messner, *On the complexity of resolution with bounded conjunctions*, *Theoretical
Computer Science* 321(2–3):347–370 (2004), `doi:10.1016/j.tcs.2004.04.004`, for proving clause-space
lower bounds on blackboard (DAG-like) `k`-DNF Resolution, and applies it to the linear ordering
principle `GT_n` (`gtCNF n`).

## Main Components

1. **Section 1 (Partial Satisfaction & Inference):** a partial assignment *satisfies* a `k`-DNF
   if it sets all literals of one of its terms true. Every non-axiom `Res(k)` inference preserves
   partial satisfaction of the configuration (`ResKStep.partial_sound`).
2. **Section 2 (Dynamical Satisfiability):** `DynSatFamily cnf k s` is a nonempty family `H` of
   partial assignments such that whenever some `ρ ∈ H` satisfies a configuration `𝕄` of fewer than
   `s` `k`-DNF lines, some `ρ' ∈ H` satisfies `𝕄` together with any chosen axiom.
   `dynSat_implies_dagResK_space_lb`: then every blackboard `Res(k)` refutation of `cnf` has clause
   space greater than `s`. `DynSatFamily.ofRestrictExtend` derives a family from the usual
   restriction (to the `≤ k (s - 1)` witness variables) and extension properties.
3. **Section 3 (`GT_n`):** partial rankings give a dynamical-satisfiability family for `gtCNF n`
   whenever `2 k (s - 1) + 2 ≤ n` (`gtCNF_dynSat`), so blackboard `Res(k)` needs clause space
   greater than `s` (`gtCNF_resK_space_lb`), and by the Strahler scheduling of
   `TreeResKAndSpaceCore`, every `Tree-Res(k)` refutation of `gtCNF (2 k m + 2)` has at least
   `2 ^ m` leaves (`gtCNF_treeResK_leaves_lb`). At `k = 1` this is a clause-space lower bound for
   blackboard Resolution with `1`-DNF lines (`gtCNF_res1_space_lb`).
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.DynamicalSatisfiabilityResKSpace

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.BussFregePHP
open PNP.ResKCoreAndHierarchy
open PNP.EstebanToranStrahlerTreeSpace
open PNP.TreeResKAndSpaceCore
open PNP.OrderingPrincipleSeparation

/-! ## Section 1: Partial Satisfaction of `k`-DNF Lines -/

/-- A partial assignment satisfies a DNF if it satisfies one of its terms. -/
def DNFSat {n : Nat} (ρ : PartialAssign n) (F : ResKDNF n) : Prop :=
  ∃ t ∈ F, TermSatisfied ρ t

/-- A partial assignment satisfies a configuration if it satisfies each of its lines. -/
def CfgSat {n : Nat} (ρ : PartialAssign n) (M : List (ResKDNF n)) : Prop :=
  ∀ F ∈ M, DNFSat ρ F

/-- Term satisfaction is preserved by extension. -/
theorem TermSatisfied.mono {n : Nat} {ρ ρ' : PartialAssign n} {t : ResKTerm n}
    (hle : PALe ρ ρ') (h : TermSatisfied ρ t) : TermSatisfied ρ' t :=
  fun l hl => hle _ _ (h l hl)

/-- DNF satisfaction is preserved by extension. -/
theorem DNFSat.mono {n : Nat} {ρ ρ' : PartialAssign n} {F : ResKDNF n}
    (hle : PALe ρ ρ') (h : DNFSat ρ F) : DNFSat ρ' F := by
  obtain ⟨t, ht, hs⟩ := h
  exact ⟨t, ht, TermSatisfied.mono hle hs⟩

/-- Configuration satisfaction is preserved by extension. -/
theorem CfgSat.mono {n : Nat} {ρ ρ' : PartialAssign n} {M : List (ResKDNF n)}
    (hle : PALe ρ ρ') (h : CfgSat ρ M) : CfgSat ρ' M :=
  fun F hF => (h F hF).mono hle

/-- No partial assignment satisfies the empty DNF. -/
theorem not_DNFSat_nil {n : Nat} (ρ : PartialAssign n) : ¬ DNFSat ρ [] := by
  rintro ⟨t, ht, _⟩
  cases ht

/-- A partial assignment satisfies `clauseToDNF c` iff it sets some literal of `c` true. -/
theorem dnfSat_clauseToDNF_iff {n : Nat} (ρ : PartialAssign n) (c : Clause n) :
    DNFSat ρ (clauseToDNF c) ↔ ∃ l ∈ c, ρ l.var = some l.sign := by
  constructor
  · rintro ⟨t, ht, hs⟩
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp ht
    exact ⟨l, hl, hs l (List.mem_singleton_self _)⟩
  · rintro ⟨l, hl, hρ⟩
    refine ⟨[l], List.mem_map.mpr ⟨l, hl, rfl⟩, ?_⟩
    intro x hx
    rw [List.mem_singleton] at hx
    subst hx
    exact hρ

/-- **Partial soundness of non-axiom `Res(k)` inferences:** if `ρ` satisfies all previously derived
lines, it satisfies the conclusion of any valid weakening, `∧`-introduction, or cut. -/
theorem ResKStep.partial_sound {n k : Nat} {cnf : CNF n} {prev : List (ResKDNF n)}
    {ρ : PartialAssign n} (hprev : CfgSat ρ prev) :
    ∀ {s : ResKStep n}, (∀ c, s ≠ .axiomClause c) → s.isValid k cnf prev = true → DNFSat ρ s.dnf
  | .axiomClause c, hax, _ => absurd rfl (hax c)
  | .weaken idx F, _, hv => by
      simp only [ResKStep.isValid] at hv
      cases hget : prev[idx]? with
      | none => rw [hget] at hv; cases hv
      | some G =>
          rw [hget] at hv
          simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at hv
          obtain ⟨t, ht, hst⟩ := hprev G (List.mem_of_getElem? hget)
          obtain ⟨s, hs, hsub⟩ := hv.2 t ht
          exact ⟨s, hs, fun l hl => hst l (termSubBool_eq_true_iff.mp hsub l hl)⟩
  | .andIntro i₁ i₂ t₁ t₂ t F, _, hv => by
      simp only [ResKStep.isValid] at hv
      cases h1 : prev[i₁]? with
      | none => rw [h1] at hv; cases hv
      | some G₁ =>
          cases h2 : prev[i₂]? with
          | none => rw [h1, h2] at hv; cases hv
          | some G₂ =>
              rw [h1, h2] at hv
              simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                Bool.or_eq_true] at hv
              obtain ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, htF⟩, hcover⟩, hG1⟩, hG2⟩ := hv
              obtain ⟨s₁, hs₁, hsat₁⟩ := hprev G₁ (List.mem_of_getElem? h1)
              obtain ⟨s₂, hs₂, hsat₂⟩ := hprev G₂ (List.mem_of_getElem? h2)
              rcases hG1 s₁ hs₁ with rfl | hin₁
              · rcases hG2 s₂ hs₂ with rfl | hin₂
                · refine ⟨t, htF, fun l hl => ?_⟩
                  rcases hcover l hl with hl1 | hl2
                  · exact hsat₁ l hl1
                  · exact hsat₂ l hl2
                · exact ⟨s₂, hin₂, hsat₂⟩
              · exact ⟨s₁, hin₁, hsat₁⟩
  | .cut i₁ i₂ t F, _, hv => by
      simp only [ResKStep.isValid] at hv
      cases h1 : prev[i₁]? with
      | none => rw [h1] at hv; cases hv
      | some G₁ =>
          cases h2 : prev[i₂]? with
          | none => rw [h1, h2] at hv; cases hv
          | some G₂ =>
              rw [h1, h2] at hv
              simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                Bool.or_eq_true, List.any_eq_true] at hv
              obtain ⟨⟨⟨_, _⟩, hG1⟩, hG2⟩ := hv
              obtain ⟨s₁, hs₁, hsat₁⟩ := hprev G₁ (List.mem_of_getElem? h1)
              obtain ⟨s₂, hs₂, hsat₂⟩ := hprev G₂ (List.mem_of_getElem? h2)
              rcases hG1 s₁ hs₁ with rfl | hin₁
              · rcases hG2 s₂ hs₂ with ⟨x, hx, rfl⟩ | hin₂
                · exfalso
                  have a1 := hsat₁ x hx
                  have a2 := hsat₂ (negLit x) (List.mem_singleton_self _)
                  simp only [negLit] at a2
                  rw [a1] at a2
                  cases hsx : x.sign <;> simp [hsx] at a2
                · exact ⟨s₂, hin₂, hsat₂⟩
              · exact ⟨s₁, hin₁, hsat₁⟩

/-! ## Section 2: Dynamical Satisfiability & the Generic Space Lower Bound -/

/-- **Dynamical satisfiability family** (Esteban–Galesi–Messner): a nonempty family `H` of partial
assignments such that whenever some `ρ ∈ H` satisfies a configuration of fewer than `s` `k`-DNF
lines, some `ρ' ∈ H` satisfies that configuration together with any chosen axiom of `cnf`. -/
structure DynSatFamily {n : Nat} (cnf : CNF n) (k s : Nat) where
  H : PartialAssign n → Prop
  nonempty : ∃ ρ, H ρ
  extend : ∀ M : List (ResKDNF n), M.length + 1 ≤ s → (∀ F ∈ M, isKDNF k F = true) →
    ∀ ρ, H ρ → CfgSat ρ M → ∀ c ∈ cnf, ∃ ρ', H ρ' ∧ CfgSat ρ' (M ++ [clauseToDNF c])

/-- The current configuration is the first entry of every trace. -/
theorem mem_resKSpaceTrace_self {n : Nat} (cfg : List (ResKDNF n)) :
    ∀ ss : List (ResKSpaceStep n), cfg ∈ resKSpaceTrace cfg ss
  | [] => List.mem_singleton_self _
  | _ :: _ => List.mem_cons_self

/-- Invariant along a valid run whose configurations never exceed `s` lines: some `ρ ∈ H`
satisfies the current configuration, and all lines are `k`-DNFs. -/
theorem dynSat_run_invariant {n k s : Nat} {cnf : CNF n} (D : DynSatFamily cnf k s) :
    ∀ (ss : List (ResKSpaceStep n)) (cfg : List (ResKDNF n)),
      (∀ m ∈ resKSpaceTrace cfg ss, m.length ≤ s) → resKSpaceValid k cnf cfg ss = true →
      (∀ F ∈ cfg, isKDNF k F = true) → (∃ ρ, D.H ρ ∧ CfgSat ρ cfg) →
      ∃ ρ, D.H ρ ∧ CfgSat ρ (resKSpaceRun cfg ss)
  | [], _, _, _, _, h => h
  | st :: ss, cfg, hbound, hv, hk, ⟨ρ, hH, hsat⟩ => by
      simp only [resKSpaceValid, Bool.and_eq_true] at hv
      have hbound' : ∀ m ∈ resKSpaceTrace (st.next cfg) ss, m.length ≤ s :=
        fun m hm => hbound m (List.mem_cons_of_mem _ hm)
      have hnext := hbound' _ (mem_resKSpaceTrace_self _ ss)
      refine dynSat_run_invariant D ss (st.next cfg) hbound' hv.2 ?_ ?_
      · cases st with
        | infer s₀ =>
            intro F hF
            simp only [ResKSpaceStep.next, List.mem_append, List.mem_singleton] at hF
            rcases hF with hF | rfl
            · exact hk F hF
            · exact ResKStep.isKDNF_of_valid hv.1
        | erase i => exact fun F hF => hk F (mem_of_mem_listRemoveIdx _ _ hF)
      · cases st with
        | infer s₀ =>
            cases s₀ with
            | axiomClause c =>
                simp only [ResKSpaceStep.isValid, ResKStep.isValid, Bool.and_eq_true,
                  decide_eq_true_eq] at hv
                simp only [ResKSpaceStep.next, List.length_append, List.length_singleton] at hnext
                obtain ⟨ρ', hH', hsat'⟩ := D.extend cfg hnext hk ρ hH hsat c hv.1.2
                exact ⟨ρ', hH', hsat'⟩
            | weaken idx F =>
                have hps := ResKStep.partial_sound (k := k) (cnf := cnf) (s := ResKStep.weaken idx F) hsat
                  (fun c h => by cases h) hv.1
                refine ⟨ρ, hH, fun G hG => ?_⟩
                simp only [ResKSpaceStep.next, List.mem_append, List.mem_singleton] at hG
                rcases hG with hG | rfl
                · exact hsat G hG
                · exact hps
            | andIntro i₁ i₂ t₁ t₂ t F =>
                have hps := ResKStep.partial_sound (k := k) (cnf := cnf) (s := ResKStep.andIntro i₁ i₂ t₁ t₂ t F) hsat
                  (fun c h => by cases h) hv.1
                refine ⟨ρ, hH, fun G hG => ?_⟩
                simp only [ResKSpaceStep.next, List.mem_append, List.mem_singleton] at hG
                rcases hG with hG | rfl
                · exact hsat G hG
                · exact hps
            | cut i₁ i₂ t F =>
                have hps := ResKStep.partial_sound (k := k) (cnf := cnf) (s := ResKStep.cut i₁ i₂ t F) hsat
                  (fun c h => by cases h) hv.1
                refine ⟨ρ, hH, fun G hG => ?_⟩
                simp only [ResKSpaceStep.next, List.mem_append, List.mem_singleton] at hG
                rcases hG with hG | rfl
                · exact hsat G hG
                · exact hps
        | erase i => exact ⟨ρ, hH, fun F hF => hsat F (mem_of_mem_listRemoveIdx _ _ hF)⟩

/-- **Dynamical satisfiability space lower bound** (Esteban–Galesi–Messner): if `cnf` admits a
`DynSatFamily cnf k s`, every blackboard `Res(k)` refutation of `cnf` has clause space `> s`. -/
theorem dynSat_implies_dagResK_space_lb {n k s : Nat} {cnf : CNF n} (D : DynSatFamily cnf k s)
    (π : DAGResKSpaceProof k cnf) : s < π.clauseSpace := by
  rcases Nat.lt_or_ge s π.clauseSpace with h | h
  · exact h
  · exfalso
    obtain ⟨ρ0, hρ0⟩ := D.nonempty
    obtain ⟨ρ, _, hsat⟩ := dynSat_run_invariant D π.steps []
      (fun m hm => Nat.le_trans (π.length_le_clauseSpace hm) h) π.valid
      (fun _ h => by cases h) ⟨ρ0, hρ0, fun _ h => by cases h⟩
    exact not_DNFSat_nil ρ (hsat [] π.derives)

/-- Boolean test for term satisfaction by a partial assignment. -/
def termSatB {n : Nat} (ρ : PartialAssign n) (t : ResKTerm n) : Bool :=
  t.all fun l => decide (ρ l.var = some l.sign)

/-- `termSatB` decides `TermSatisfied`. -/
theorem termSatB_eq_true_iff {n : Nat} {ρ : PartialAssign n} {t : ResKTerm n} :
    termSatB ρ t = true ↔ TermSatisfied ρ t := by
  simp only [termSatB, List.all_eq_true, decide_eq_true_eq, TermSatisfied]

/-- A satisfied witness term of a DNF (computably selected; `[]` when there is none). -/
def satWitness {n : Nat} (ρ : PartialAssign n) (F : ResKDNF n) : ResKTerm n :=
  (F.find? (termSatB ρ)).getD []

/-- The selected witness lies in `F` and is satisfied, whenever `F` is satisfied. -/
theorem satWitness_spec {n : Nat} {ρ : PartialAssign n} {F : ResKDNF n} (h : DNFSat ρ F) :
    satWitness ρ F ∈ F ∧ TermSatisfied ρ (satWitness ρ F) := by
  cases hf : F.find? (termSatB ρ) with
  | none =>
      exfalso
      obtain ⟨t, ht, hs⟩ := h
      have := List.find?_eq_none.mp hf t ht
      exact this (termSatB_eq_true_iff.mpr hs)
  | some t =>
      simp only [satWitness, hf, Option.getD_some]
      exact ⟨List.mem_of_find?_eq_some hf, termSatB_eq_true_iff.mp (List.find?_some hf)⟩

/-- **Restriction/extension criterion for dynamical satisfiability.** Suppose `H` is nonempty;
every `ρ ∈ H` can be *restricted* to a "small" `ρ' ∈ H` agreeing with `ρ` on any `≤ k (s - 1)`
chosen variables; and every small `ρ ∈ H` can be *extended* inside `H` to satisfy any axiom. Then
`H` is a `DynSatFamily cnf k s`. -/
def DynSatFamily.ofRestrictExtend {n : Nat} {cnf : CNF n} {k s : Nat}
    (H small : PartialAssign n → Prop) (hne : ∃ ρ, H ρ)
    (hR : ∀ ρ, H ρ → ∀ V : List (Fin n), V.length ≤ k * (s - 1) →
      ∃ ρ', H ρ' ∧ small ρ' ∧ ∀ v ∈ V, ρ' v = ρ v)
    (hE : ∀ ρ, H ρ → small ρ → ∀ c ∈ cnf, ∃ ρ', H ρ' ∧ PALe ρ ρ' ∧ DNFSat ρ' (clauseToDNF c)) :
    DynSatFamily cnf k s where
  H := H
  nonempty := hne
  extend := by
    intro M hlen hk ρ hH hsat c hc
    let V : List (Fin n) := M.flatMap fun F => (satWitness ρ F).map Lit.var
    have hVlen : V.length ≤ k * (s - 1) := by
      have hb : ∀ F ∈ M, (satWitness ρ F).length ≤ k := fun F hF =>
        isKDNF_eq_true_iff.mp (hk F hF) _ (satWitness_spec (hsat F hF)).1
      have hsum := List.sum_le_length_nsmul (M.map fun F => (satWitness ρ F).length) k
        (by
          intro x hx
          obtain ⟨F, hF, rfl⟩ := List.mem_map.mp hx
          exact hb F hF)
      simp only [List.length_map, smul_eq_mul] at hsum
      have hV : V.length = (M.map fun F => (satWitness ρ F).length).sum := by
        simp only [V, List.length_flatMap, List.length_map]
      have hmul : M.length * k ≤ k * (s - 1) := by
        rw [Nat.mul_comm]
        exact Nat.mul_le_mul_left k (by omega)
      omega
    obtain ⟨ρ', hH', hsmall, hagree⟩ := hR ρ hH V hVlen
    have hsat' : CfgSat ρ' M := by
      intro F hF
      obtain ⟨hmem, hts⟩ := satWitness_spec (hsat F hF)
      refine ⟨satWitness ρ F, hmem, fun l hl => ?_⟩
      have hv : l.var ∈ V := List.mem_flatMap.mpr ⟨F, hF, List.mem_map.mpr ⟨l, hl, rfl⟩⟩
      rw [hagree l.var hv]
      exact hts l hl
    obtain ⟨ρ'', hH'', hle, hc''⟩ := hE ρ' hH' hsmall c hc
    refine ⟨ρ'', hH'', fun F hF => ?_⟩
    rcases List.mem_append.mp hF with hF | hF
    · exact (hsat' F hF).mono hle
    · rw [List.mem_singleton] at hF
      subst hF
      exact hc''

/-! ## Section 3: Dynamical Satisfiability for the Linear Ordering Principle `GT_n` -/

/-- Comparison of two elements under a partial ranking `r` (`none` unless both are ranked). -/
def rankLt {n : Nat} (r : Fin n → Option Nat) (i j : Fin n) : Option Bool :=
  match r i, r j with
  | some a, some b => some (decide (a < b))
  | _, _ => none

/-- The partial assignment to the `GT_n` variables induced by a partial ranking: `x_{i,j}` is set
to `rank i < rank j` when both `i` and `j` are ranked. -/
def gtRankAssign (n : Nat) (r : Fin n → Option Nat) : PartialAssign (n * n) :=
  fun v => rankLt r (decodeGtVar n v).1 (decodeGtVar n v).2

/-- Value of `gtRankAssign` on `x_{i,j}`. -/
theorem gtRankAssign_gtVar (n : Nat) (r : Fin n → Option Nat) (i j : Fin n) :
    gtRankAssign n r (gtVar n i j) = rankLt r i j := by
  simp only [gtRankAssign, decodeGtVar_gtVar]

/-- Value of `rankLt` on two ranked elements. -/
theorem rankLt_some {n : Nat} {r : Fin n → Option Nat} {i j : Fin n} {a b : Nat}
    (hi : r i = some a) (hj : r j = some b) : rankLt r i j = some (decide (a < b)) := by
  simp only [rankLt, hi, hj]

/-- A partial ranking is injective on its domain. -/
def RankInj {n : Nat} (r : Fin n → Option Nat) : Prop :=
  ∀ i j a, r i = some a → r j = some a → i = j

/-- Extension order on partial rankings. -/
def RankLe {n : Nat} (r r' : Fin n → Option Nat) : Prop :=
  ∀ i a, r i = some a → r' i = some a

/-- Extending a ranking extends the induced partial assignment. -/
theorem gtRankAssign_mono {n : Nat} {r r' : Fin n → Option Nat} (h : RankLe r r') :
    PALe (gtRankAssign n r) (gtRankAssign n r') := by
  intro v b hv
  simp only [gtRankAssign, rankLt] at hv ⊢
  cases h1 : r (decodeGtVar n v).1 with
  | none => simp [h1] at hv
  | some a =>
      cases h2 : r (decodeGtVar n v).2 with
      | none => simp [h1, h2] at hv
      | some c =>
          simp only [h1, h2] at hv
          simp only [h _ a h1, h _ c h2]
          exact hv

/-- Every entry of a list is at most its `foldr max 0`. -/
theorem le_foldr_max : ∀ {l : List Nat} {x : Nat}, x ∈ l → x ≤ l.foldr max 0
  | [], _, h => by cases h
  | y :: ys, x, h => by
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp h with rfl | h'
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (le_foldr_max h') (Nat.le_max_right _ _)

/-- A rank strictly above every rank used by `r`. -/
def rankTop {n : Nat} (r : Fin n → Option Nat) : Nat :=
  ((List.finRange n).map fun i => (r i).getD 0).foldr max 0 + 1

/-- Every rank used by `r` is below `rankTop r`. -/
theorem lt_rankTop {n : Nat} {r : Fin n → Option Nat} {i : Fin n} {a : Nat} (h : r i = some a) :
    a < rankTop r := by
  have hmem : a ∈ (List.finRange n).map fun i => (r i).getD 0 :=
    List.mem_map.mpr ⟨i, List.mem_finRange i, by simp [h]⟩
  have := le_foldr_max hmem
  simp only [rankTop]
  omega

/-- Rank `e` (at the top) if it is not yet ranked. -/
def ensureRank {n : Nat} (r : Fin n → Option Nat) (e : Fin n) : Fin n → Option Nat :=
  match r e with
  | some _ => r
  | none => fun x => if x = e then some (rankTop r) else r x

/-- `ensureRank` extends the ranking. -/
theorem ensureRank_le {n : Nat} (r : Fin n → Option Nat) (e : Fin n) : RankLe r (ensureRank r e) := by
  intro i a h
  unfold ensureRank
  cases he : r e with
  | some _ => exact h
  | none =>
      by_cases hie : i = e
      · subst hie
        rw [he] at h
        cases h
      · simp only [hie, ↓reduceIte]
        exact h

/-- After `ensureRank r e`, the element `e` is ranked. -/
theorem ensureRank_self {n : Nat} (r : Fin n → Option Nat) (e : Fin n) :
    ∃ a, ensureRank r e e = some a := by
  unfold ensureRank
  cases he : r e with
  | some a => exact ⟨a, he⟩
  | none => exact ⟨rankTop r, by simp⟩

/-- `ensureRank` of an unranked element assigns it the top rank. -/
theorem ensureRank_of_none {n : Nat} {r : Fin n → Option Nat} {e : Fin n} (he : r e = none) :
    ensureRank r e e = some (rankTop r) := by
  unfold ensureRank
  rw [he]
  simp

/-- `ensureRank` preserves injectivity. -/
theorem ensureRank_inj {n : Nat} {r : Fin n → Option Nat} (hr : RankInj r) (e : Fin n) :
    RankInj (ensureRank r e) := by
  unfold ensureRank
  cases he : r e with
  | some _ => exact hr
  | none =>
      intro i j a hi hj
      by_cases hie : i = e
      · by_cases hje : j = e
        · rw [hie, hje]
        · simp only [hie, ↓reduceIte] at hi
          simp only [hje, ↓reduceIte] at hj
          cases hi
          exact absurd (lt_rankTop hj) (Nat.lt_irrefl _)
      · by_cases hje : j = e
        · simp only [hje, ↓reduceIte] at hj
          simp only [hie, ↓reduceIte] at hi
          cases hj
          exact absurd (lt_rankTop hi) (Nat.lt_irrefl _)
        · simp only [hie, hje, ↓reduceIte] at hi hj
          exact hr i j a hi hj

/-- The domain of `ensureRank r e` is contained in `e :: E` whenever that of `r` is in `E`. -/
theorem ensureRank_dom {n : Nat} {r : Fin n → Option Nat} {E : List (Fin n)}
    (hE : ∀ i, (r i).isSome = true → i ∈ E) (e : Fin n) :
    ∀ i, (ensureRank r e i).isSome = true → i ∈ e :: E := by
  intro i hi
  unfold ensureRank at hi
  cases he : r e with
  | some _ =>
      rw [he] at hi
      exact List.mem_cons_of_mem _ (hE i hi)
  | none =>
      rw [he] at hi
      by_cases hie : i = e
      · rw [hie]
        exact List.mem_cons_self
      · simp only [hie, ↓reduceIte] at hi
        exact List.mem_cons_of_mem _ (hE i hi)

/-- Every clause of `gtCNF n` is an asymmetry, transitivity, or no-maximum clause. -/
theorem gtCNF_mem_cases {n : Nat} {c : Clause (n * n)} (hc : c ∈ gtCNF n) :
    (∃ i j : Fin n, c = gtAsymClause n i j) ∨ (∃ i j m : Fin n, c = gtTransClause n i j m) ∨
      (∃ i : Fin n, c = gtNoMaxClause n i) := by
  simp only [gtCNF, gtAsymClauses, gtTransClauses, gtNoMaxClauses, List.mem_append,
    List.mem_flatMap, List.mem_map, List.mem_filter] at hc
  rcases hc with (⟨i, _, j, _, rfl⟩ | ⟨i, _, j, _, m, _, rfl⟩) | ⟨i, _, rfl⟩
  · exact Or.inl ⟨i, j, rfl⟩
  · exact Or.inr (Or.inl ⟨i, j, m, rfl⟩)
  · exact Or.inr (Or.inr ⟨i, rfl⟩)

/-- The `GT_n` dynamical family: partial assignments induced by injective partial rankings. -/
def GTRankFamily (n : Nat) (ρ : PartialAssign (n * n)) : Prop :=
  ∃ r : Fin n → Option Nat, RankInj r ∧ ρ = gtRankAssign n r

/-- Small members of the `GT_n` family: at most `B` elements ranked. -/
def GTRankSmall (n B : Nat) (ρ : PartialAssign (n * n)) : Prop :=
  ∃ (r : Fin n → Option Nat) (E : List (Fin n)), RankInj r ∧ ρ = gtRankAssign n r ∧
    E.length ≤ B ∧ ∀ i, (r i).isSome = true → i ∈ E

/-- Elements mentioned by a list of `GT_n` variables. -/
def gtElems {n : Nat} (V : List (Fin (n * n))) : List (Fin n) :=
  V.flatMap fun v => [(decodeGtVar n v).1, (decodeGtVar n v).2]

/-- `gtElems V` has exactly `2 * V.length` entries. -/
theorem gtElems_length {n : Nat} : ∀ V : List (Fin (n * n)), (gtElems V).length = 2 * V.length
  | [] => rfl
  | v :: vs => by
      have ih := gtElems_length vs
      simp only [gtElems, List.flatMap_cons, List.length_append, List.length_cons,
        List.length_nil] at ih ⊢
      omega

/-- Restriction property of the `GT_n` family. -/
theorem gtRank_restrict {n B : Nat} (ρ : PartialAssign (n * n)) (hρ : GTRankFamily n ρ)
    (V : List (Fin (n * n))) (hV : 2 * V.length ≤ B) :
    ∃ ρ', GTRankFamily n ρ' ∧ GTRankSmall n B ρ' ∧ ∀ v ∈ V, ρ' v = ρ v := by
  obtain ⟨r, hinj, rfl⟩ := hρ
  let E := gtElems V
  let r' : Fin n → Option Nat := fun i => if i ∈ E then r i else none
  have hinj' : RankInj r' := by
    intro i j a hi hj
    simp only [r'] at hi hj
    split at hi
    · split at hj
      · exact hinj i j a hi hj
      · cases hj
    · cases hi
  refine ⟨gtRankAssign n r', ⟨r', hinj', rfl⟩, ⟨r', E, hinj', rfl, ?_, ?_⟩, ?_⟩
  · simp only [E, gtElems_length]
    exact hV
  · intro i hi
    simp only [r'] at hi
    split at hi
    · assumption
    · cases hi
  · intro v hv
    have h1 : (decodeGtVar n v).1 ∈ E :=
      List.mem_flatMap.mpr ⟨v, hv, List.mem_cons_self⟩
    have h2 : (decodeGtVar n v).2 ∈ E :=
      List.mem_flatMap.mpr ⟨v, hv, List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩
    simp only [gtRankAssign, rankLt, r', h1, h2, ↓reduceIte]

/-- Extension property of the `GT_n` family (needs a fresh element for no-maximum clauses). -/
theorem gtRank_extend {n B : Nat} (hn : B + 2 ≤ n) (ρ : PartialAssign (n * n))
    (hsmall : GTRankSmall n B ρ) (c : Clause (n * n)) (hc : c ∈ gtCNF n) :
    ∃ ρ', GTRankFamily n ρ' ∧ PALe ρ ρ' ∧ DNFSat ρ' (clauseToDNF c) := by
  obtain ⟨r, E, hinj, rfl, hElen, hdom⟩ := hsmall
  rcases gtCNF_mem_cases hc with ⟨i, j, rfl⟩ | ⟨i, j, m, rfl⟩ | ⟨i, rfl⟩
  · let r2 := ensureRank (ensureRank r i) j
    have hle : RankLe r r2 := fun x a h =>
      ensureRank_le _ j x a (ensureRank_le r i x a h)
    obtain ⟨a, ha1⟩ := ensureRank_self r i
    have ha : r2 i = some a := ensureRank_le _ j i a ha1
    obtain ⟨b, hb⟩ := ensureRank_self (ensureRank r i) j
    refine ⟨gtRankAssign n r2, ⟨r2, ensureRank_inj (ensureRank_inj hinj i) j, rfl⟩,
      gtRankAssign_mono hle, (dnfSat_clauseToDNF_iff _ _).mpr ?_⟩
    by_cases hab : a < b
    · refine ⟨⟨gtVar n j i, false⟩, by simp [gtAsymClause], ?_⟩
      rw [gtRankAssign_gtVar, rankLt_some hb ha]
      exact congrArg some (decide_eq_false (by omega))
    · refine ⟨⟨gtVar n i j, false⟩, by simp [gtAsymClause], ?_⟩
      rw [gtRankAssign_gtVar, rankLt_some ha hb]
      exact congrArg some (decide_eq_false (by omega))
  · let r3 := ensureRank (ensureRank (ensureRank r i) j) m
    have hle : RankLe r r3 := fun x a h =>
      ensureRank_le _ m x a (ensureRank_le _ j x a (ensureRank_le r i x a h))
    obtain ⟨a, ha1⟩ := ensureRank_self r i
    have ha : r3 i = some a := ensureRank_le _ m i a (ensureRank_le _ j i a ha1)
    obtain ⟨b, hb1⟩ := ensureRank_self (ensureRank r i) j
    have hb : r3 j = some b := ensureRank_le _ m j b hb1
    obtain ⟨c, hc3⟩ := ensureRank_self (ensureRank (ensureRank r i) j) m
    refine ⟨gtRankAssign n r3,
      ⟨r3, ensureRank_inj (ensureRank_inj (ensureRank_inj hinj i) j) m, rfl⟩,
      gtRankAssign_mono hle, (dnfSat_clauseToDNF_iff _ _).mpr ?_⟩
    by_cases hab : a < b
    · by_cases hbc : b < c
      · refine ⟨⟨gtVar n i m, true⟩, by simp [gtTransClause], ?_⟩
        rw [gtRankAssign_gtVar, rankLt_some ha hc3]
        exact congrArg some (decide_eq_true (by omega))
      · refine ⟨⟨gtVar n j m, false⟩, by simp [gtTransClause], ?_⟩
        rw [gtRankAssign_gtVar, rankLt_some hb hc3]
        exact congrArg some (decide_eq_false (by omega))
    · refine ⟨⟨gtVar n i j, false⟩, by simp [gtTransClause], ?_⟩
      rw [gtRankAssign_gtVar, rankLt_some ha hb]
      exact congrArg some (decide_eq_false (by omega))
  · let r1 := ensureRank r i
    have hdom1 := ensureRank_dom hdom i
    have hfresh : ∃ j : Fin n, j ∉ i :: E := by
      by_cases hall : ∀ j : Fin n, j ∈ i :: E
      · exfalso
        have hsub : List.finRange n ⊆ i :: E := fun j _ => hall j
        have hlen := ((List.nodup_finRange n).subperm hsub).length_le
        simp only [List.length_finRange, List.length_cons] at hlen
        omega
      · simp only [not_forall] at hall
        exact hall
    obtain ⟨j, hj⟩ := hfresh
    have hj1 : r1 j = none := by
      cases h : r1 j with
      | none => rfl
      | some _ => exact absurd (hdom1 j (by change (r1 j).isSome = true; rw [h]; rfl)) hj
    have hji : j ≠ i := fun h => hj (h ▸ List.mem_cons_self)
    let r2 := ensureRank r1 j
    have hle : RankLe r r2 := fun x a h => ensureRank_le _ j x a (ensureRank_le r i x a h)
    obtain ⟨a, ha1⟩ := ensureRank_self r i
    have ha : r2 i = some a := ensureRank_le _ j i a ha1
    have hb : r2 j = some (rankTop r1) := ensureRank_of_none hj1
    have hlt : a < rankTop r1 := lt_rankTop ha1
    refine ⟨gtRankAssign n r2, ⟨r2, ensureRank_inj (ensureRank_inj hinj i) j, rfl⟩,
      gtRankAssign_mono hle, (dnfSat_clauseToDNF_iff _ _).mpr ?_⟩
    refine ⟨⟨gtVar n i j, true⟩, ?_, ?_⟩
    · simp only [gtNoMaxClause, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
        decide_eq_true_eq]
      exact ⟨j, hji, rfl⟩
    · rw [gtRankAssign_gtVar, rankLt_some ha hb]
      exact congrArg some (decide_eq_true hlt)

/-- **Dynamical satisfiability family for `GT_n`:** whenever `2 k (s - 1) + 2 ≤ n`, the partial
rankings form a `DynSatFamily (gtCNF n) k s`. -/
def gtCNF_dynSat (n k s : Nat) (hn : 2 * k * (s - 1) + 2 ≤ n) : DynSatFamily (gtCNF n) k s :=
  DynSatFamily.ofRestrictExtend (GTRankFamily n) (GTRankSmall n (2 * k * (s - 1)))
    ⟨gtRankAssign n (fun _ => none), fun _ => none, ⟨fun _ _ _ h => by simp at h, rfl⟩⟩
    (fun ρ hρ V hV => gtRank_restrict ρ hρ V (by rw [Nat.mul_assoc]; omega))
    (fun ρ _ hsmall c hc => gtRank_extend hn ρ hsmall c hc)

/-- **`Res(k)` clause-space lower bound for `GT_n`:** if `2 k (s - 1) + 2 ≤ n`, every blackboard
`Res(k)` refutation of `gtCNF n` keeps more than `s` lines on the board at some point. -/
theorem gtCNF_resK_space_lb (n k s : Nat) (hn : 2 * k * (s - 1) + 2 ≤ n)
    (σ : DAGResKSpaceProof k (gtCNF n)) : s < σ.clauseSpace :=
  dynSat_implies_dagResK_space_lb (gtCNF_dynSat n k s hn) σ

/-- **Specialization at `k = 1`:** blackboard Resolution with `1`-DNF lines (clauses) needs clause
space greater than `s` on `gtCNF n` whenever `2 (s - 1) + 2 ≤ n`. -/
theorem gtCNF_res1_space_lb (n s : Nat) (hn : 2 * (s - 1) + 2 ≤ n)
    (σ : DAGResKSpaceProof 1 (gtCNF n)) : s < σ.clauseSpace :=
  gtCNF_resK_space_lb n 1 s (by simpa using hn) σ

/-- **`Tree-Res(k)` size lower bound for `GT_n` via space:** every `Tree-Res(k)` refutation of
`gtCNF (2 k m + 2)` has at least `2 ^ m` leaves (and hence size at least `2 ^ m`). -/
theorem gtCNF_treeResK_leaves_lb (k m : Nat) (π : TreeResKProof k (gtCNF (2 * k * m + 2))) :
    2 ^ m ≤ π.leaves := by
  have h := two_pow_le_leaves_of_space_lb (s := m + 1)
    (fun σ => gtCNF_resK_space_lb (2 * k * m + 2) k (m + 1) (by simp) σ) π
  simpa using h

/-- `Tree-Res(k)` size version of `gtCNF_treeResK_leaves_lb`. -/
theorem gtCNF_treeResK_size_lb (k m : Nat) (π : TreeResKProof k (gtCNF (2 * k * m + 2))) :
    2 ^ m ≤ π.size :=
  Nat.le_trans (gtCNF_treeResK_leaves_lb k m π) π.leaves_le_size

end PNP.DynamicalSatisfiabilityResKSpace
