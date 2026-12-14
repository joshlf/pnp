/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Factorial.Basic
import PNP.CS63DyckAndCFGCore
import PNP.Ogden68ParseTreeBranchCore
import PNP.Ogden68OgdensLemmaCore
import PNP.RS59FiniteAutomataCore
import PNP.GJLZ24HDPDAAndExpressivenessCore

/-!
# DPDA Complementation, Ambiguity Orthogonality, and Closure Taxonomy (GJLZ24)

This module formalizes `ε`-loop-safe DPDA complementation (`3(|Q| + 2)` states), the strict
expressiveness theorem `Theorem 4.1`, the ambiguity-orthogonality results (Section 4.2:
`Lemma 4.6`, `Lemma 4.7`, `Theorem 4.5`), and the complete closure taxonomy (Section 7:
`Theorem 7.1`, `Theorem 7.2`) of Shibashis Guha, Ismaël Jecker, Karoliina Lehtinen, and
Martin Zimmermann, *"A Bit of Nondeterminism Makes Pushdown Automata Expressive and Succinct"*
(*Logical Methods in Computer Science*, Vol. 20, Issue 1, Art. 3, pp. 3:1–3:39, 2024,
`https://doi.org/10.46298/lmcs-20(1:3)2024`; preliminary version in *MFCS 2021*, LIPIcs Vol. 202,
Art. 53, `https://doi.org/10.4230/LIPIcs.MFCS.2021.53`; `https://arxiv.org/abs/2105.02611`).
-/

set_option autoImplicit false

namespace PNP.GJLZ24

open PNP.Ogden68
open PNP.CS63DyckAndCFGCore
open PNP.RS59FiniteAutomataCore

/-! ## Section 1: Self-Contained `ε`-Loop-Safe DPDA Complementation (`3(|Q| + 2)` States) -/

/-- Canonical minimal stack for mode-level divergence classification: `[]` for `⊥` (`none`) and
`[X]` for `some X`. -/
def baseStack {Γ : Type} : Option Γ → List Γ
  | none => []
  | some X => [X]

/-- Single deterministic `ε`-step of a PDA `P` (via `Classical.choice` when enabled). -/
noncomputable def epsStep {Q α Γ : Type} (P : PDA Q α Γ) (c : Config Q Γ) :
    Option (PDATransition Q α Γ × Config Q Γ) := by
  classical
  if h : ∃ τ, P.trans τ ∧ τ.src = c.1 ∧ τ.top = c.2.head? ∧ τ.lbl = none then
    let τ := Classical.choose h; exact some (τ, (τ.dst, τ.op.toPush ++ c.2.tail))
  else
    exact none

/-- `epsStep` returns `some (τ, c')` iff `τ` is an enabled `ε`-step from `c` to `c'` (for DPDAs,
the unique one). -/
theorem epsStep_eq_some_iff {Q α Γ : Type} {P : PDA Q α Γ} (hdet : P.IsDeterministic)
    {c c' : Config Q Γ} {τ : PDATransition Q α Γ} :
    epsStep P c = some (τ, c') ↔ P.step c τ c' ∧ τ.lbl = none := by
  classical
  constructor
  · intro h; unfold epsStep at h; split_ifs at h with hex
    simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; have hspec := Classical.choose_spec hex
    exact ⟨⟨hspec.1, hspec.2.1, hspec.2.2.1, rfl⟩, hspec.2.2.2⟩
  · rintro ⟨hstep, hlbl⟩
    have hex : ∃ τ₁, P.trans τ₁ ∧ τ₁.src = c.1 ∧ τ₁.top = c.2.head? ∧ τ₁.lbl = none :=
      ⟨τ, hstep.1, hstep.2.1, hstep.2.2.1, hlbl⟩
    unfold epsStep; simp only [hex, ↓reduceDIte]; have hspec := Classical.choose_spec hex
    have hEq : Classical.choose hex = τ :=
      hdet.1 _ _ hspec.1 hstep.1 (hspec.2.1.trans hstep.2.1.symm)
        (hspec.2.2.1.trans hstep.2.2.1.symm) (hspec.2.2.2.trans hlbl.symm)
    simp [hEq, hstep.2.2.2]

/-- `epsStep P c = none` iff `c.mode` is a reading mode of `P`. -/
theorem epsStep_eq_none_iff {Q α Γ : Type} (P : PDA Q α Γ) (c : Config Q Γ) :
    epsStep P c = none ↔ P.IsReadingMode c.1 c.2.head? := by
  classical
  unfold epsStep PDA.IsReadingMode; split_ifs with hex
  · constructor
    · intro h; cases h
    · intro hrm; rcases hex with ⟨τ, ht, hs, htop, hl⟩; exact absurd hl (hrm τ ht hs htop)
  · constructor
    · intro _ τ ht hs htop hl; exact hex ⟨τ, ht, hs, htop, hl⟩
    · intro _; rfl

/-- Iterated `k`-step deterministic `ε`-trajectory starting from `c`, returning `none` if the
trajectory halts at a reading mode before step `k`. -/
noncomputable def epsIter {Q α Γ : Type} (P : PDA Q α Γ) (c : Config Q Γ) :
    ℕ → Option (Config Q Γ)
  | 0 => some c
  | k + 1 =>
      match epsIter P c k with
      | none => none
      | some c_k => (epsStep P c_k).map Prod.snd

/-- One-step unfolding characterization of `epsIter P c (k + 1) = some c'`. -/
theorem epsIter_succ_eq_some_iff {Q α Γ : Type} (P : PDA Q α Γ) (c c' : Config Q Γ) (k : ℕ) :
    epsIter P c (k + 1) = some c' ↔
      ∃ c_p τ, epsIter P c k = some c_p ∧ epsStep P c_p = some (τ, c') := by
  constructor
  · intro h; simp only [epsIter] at h; cases hp : epsIter P c k with
    | none => rw [hp] at h; cases h
    | some c_p =>
        rw [hp] at h; dsimp only at h; cases hs : epsStep P c_p with
        | none => rw [hs] at h; cases h
        | some p =>
            rcases p with ⟨τ, c''⟩; rw [hs] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
            exact ⟨c_p, τ, rfl, hs⟩
  · rintro ⟨c_p, τ, hp, hs⟩; simp [epsIter, hp, hs]

/-- Once `epsIter` reaches a reading mode `c_r` at step `k`, every step `j > k` yields `none`. -/
theorem epsIter_none_after_reading {Q α Γ : Type} (P : PDA Q α Γ) {c c_r : Config Q Γ} {k : ℕ}
    (hk : epsIter P c k = some c_r) (hrm : P.IsReadingMode c_r.1 c_r.2.head?) :
    ∀ j, k < j → epsIter P c j = none := by
  intro j hj; induction j with
  | zero => omega
  | succ j ih =>
      rcases Nat.lt_or_eq_of_le (Nat.le_of_succ_le_succ hj) with hlt | rfl
      · simp [epsIter, ih hlt]
      · simp [epsIter, hk, (epsStep_eq_none_iff P c_r).mpr hrm]

/-- An `ε`-trajectory from `c` is infinite (diverges) if `epsIter P c k` is `some` for all `k`. -/
def EpsDiverges {Q α Γ : Type} (P : PDA Q α Γ) (c : Config Q Γ) : Prop :=
  ∀ k : ℕ, (epsIter P c k).isSome = true

/-- Mode-level divergence predicate: starting from `(q, baseStack top)`, `P`'s deterministic
`ε`-trajectory runs forever without ever popping `top`. -/
def ModeDiverges {Q α Γ : Type} (P : PDA Q α Γ) (q : Q) (top : Option Γ) : Prop :=
  ∀ k : ℕ, ∃ c_k, epsIter P (q, baseStack top) k = some c_k ∧
    (baseStack top).length ≤ c_k.2.length

/-- Mode-level accepting divergence: `ModeDiverges P q top` AND the trajectory visits `P.final`. -/
def ModeDivergesAcc {Q α Γ : Type} (P : PDA Q α Γ) (q : Q) (top : Option Γ) : Prop :=
  ModeDiverges P q top ∧ ∃ k c_k, epsIter P (q, baseStack top) k = some c_k ∧ P.final c_k.1

/-- Every `epsIter P c k = some c_k` corresponds to a valid `k`-step purely `ε`-run of `P`. -/
theorem isRunFrom_of_epsIter {Q α Γ : Type} {P : PDA Q α Γ} (hdet : P.IsDeterministic)
    {c c_k : Config Q Γ} {k : ℕ} (h : epsIter P c k = some c_k) :
    ∃ ρ, ρ.length = k ∧ P.IsRunFrom c ρ c_k ∧ runLabel ρ = [] := by
  induction k generalizing c_k with
  | zero => simp only [epsIter, Option.some.injEq] at h; exact ⟨[], rfl, h, rfl⟩
  | succ k ih =>
      rcases (epsIter_succ_eq_some_iff P c c_k k).mp h with ⟨c_p, τ, hp, hs⟩
      rcases (epsStep_eq_some_iff hdet).mp hs with ⟨hstep, hlbl⟩; rcases ih hp with ⟨ρ, hlen, hrun, hl⟩
      refine ⟨ρ ++ [τ], by simp [hlen], ?_, by simp [hl, hlbl]⟩
      rw [PDA.isRunFrom_append]; exact ⟨c_p, hrun, (PDA.isRunFrom_singleton _ _ _ _).mpr hstep⟩

/-- Conversely, every `k`-step purely `ε`-run of a DPDA `P` matches `epsIter P c k`. -/
theorem epsIter_of_isRunFrom {Q α Γ : Type} {P : PDA Q α Γ} (hdet : P.IsDeterministic)
    {c c_k : Config Q Γ} {ρ : List (PDATransition Q α Γ)}
    (hrun : P.IsRunFrom c ρ c_k) (hlbl : runLabel ρ = []) :
    epsIter P c ρ.length = some c_k := by
  have haux : ∀ k, ∀ ρ c_k, ρ.length = k → P.IsRunFrom c ρ c_k → runLabel ρ = [] → epsIter P c k = some c_k := by
    intro k; induction k with
    | zero =>
        intro ρ c_k hlen hrun _; have hnil := List.eq_nil_of_length_eq_zero hlen; subst hnil; exact congrArg some hrun
    | succ k ih =>
        intro ρ c_k hlen hrun hlbl; have hne : ρ ≠ [] := by intro h; rw [h] at hlen; simp at hlen
        let ρ_init := ρ.dropLast; let τ := ρ.getLast hne
        have hsp : ρ_init ++ [τ] = ρ := List.dropLast_append_getLast hne; rw [← hsp] at hlen hrun hlbl
        have hlen_i : ρ_init.length = k := by simp at hlen; exact hlen
        rw [PDA.isRunFrom_append] at hrun; rcases hrun with ⟨c_prev, hrun_i, hrun_last⟩
        have hstep := (PDA.isRunFrom_singleton _ _ _ _).mp hrun_last; rw [runLabel_append] at hlbl
        have hlbl_i : runLabel ρ_init = [] := (List.append_eq_nil_iff.mp hlbl).1
        have hlbl_t : runLabel [τ] = [] := (List.append_eq_nil_iff.mp hlbl).2
        have hτ : τ.lbl = none := by
          cases h : τ.lbl with
          | none => rfl
          | some a => simp [runLabel_cons_some _ _ a h] at hlbl_t
        have hprev := ih ρ_init c_prev hlen_i hrun_i hlbl_i; have hst := (epsStep_eq_some_iff hdet).mpr ⟨hstep, hτ⟩
        exact (epsIter_succ_eq_some_iff P c c_k k).mpr ⟨c_prev, τ, hprev, hst⟩
  exact haux ρ.length ρ c_k rfl hrun hlbl

/-- Semigroup property of `epsIter`: shifting by `k₁` then `k₂` equals `k₁ + k₂`. -/
theorem epsIter_add {Q α Γ : Type} (P : PDA Q α Γ) (c : Config Q Γ) (k₁ k₂ : ℕ)
    {c₁ : Config Q Γ} (h₁ : epsIter P c k₁ = some c₁) :
    epsIter P c (k₁ + k₂) = epsIter P c₁ k₂ := by
  induction k₂ with
  | zero => simpa [epsIter] using h₁
  | succ k₂ ih => rw [← Nat.add_assoc]; simp only [epsIter, ih]

/-- Unique-reading-mode splitting helper: in a DPDA `P`, if `epsIter P c k = some c_r` reaches
reading mode `c_r`, then ANY run from `c` processing `a :: rest` must first pass through `c_r`
and immediately take an `a`-transition from `c_r`. -/
theorem dpda_split_first_at_reading {Q α Γ : Type} {P : PDA Q α Γ} (hdet : P.IsDeterministic)
    {c c_r c_end : Config Q Γ} {k : ℕ} {ρ : List (PDATransition Q α Γ)} {a : α} {rest : List α}
    (hkr : epsIter P c k = some c_r) (hrm : P.IsReadingMode c_r.1 c_r.2.head?)
    (hrun : P.IsRunFrom c ρ c_end) (hlbl : runLabel ρ = a :: rest) :
    ∃ τ_a c_d ρ_rest, P.step c_r τ_a c_d ∧ τ_a.lbl = some a ∧
      P.IsRunFrom c_d ρ_rest c_end ∧ runLabel ρ_rest = rest := by
  rcases pda_split_first_letter hrun hlbl with ⟨ρ_e, τ_a, ρ_rest, c_r', c_d, _, hre, hle, hsa, hla, hrr, hlr⟩
  have hit_r := epsIter_of_isRunFrom hdet hre hle
  have hrm' : P.IsReadingMode c_r'.1 c_r'.2.head? := by
    intro τ_e hte hse htope hle_e
    have hnone := hdet.2 τ_e τ_a hte hsa.1 (hse.trans hsa.2.1.symm)
      (htope.trans hsa.2.2.1.symm) hle_e
    rw [hla] at hnone; cases hnone
  have hkeq : ρ_e.length = k := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · rw [epsIter_none_after_reading P hit_r hrm' k hlt] at hkr; cases hkr
    · rw [epsIter_none_after_reading P hkr hrm ρ_e.length hgt] at hit_r; cases hit_r
  have hceq : c_r' = c_r := Option.some.inj ((hkeq ▸ hit_r).symm.trans hkr); subst hceq
  exact ⟨τ_a, c_d, ρ_rest, hsa, hla, hrr, hlr⟩

/-- **Stack-Lifting for `ModeDiverges`:** If `ModeDiverges P q s.head?`, then from `(q, s)`, `P`'s
deterministic `ε`-trajectory diverges and visits the exact same control states as from
`(q, baseStack s.head?)`. -/
theorem epsIter_of_modeDiverges {Q α Γ : Type} {P : PDA Q α Γ} (hdet : P.IsDeterministic)
    {q : Q} {s : List Γ} (hdiv : ModeDiverges P q s.head?) :
    ∀ k, ∃ c_k, epsIter P (q, s) k = some c_k ∧
      ∀ d_k, epsIter P (q, baseStack s.head?) k = some d_k → c_k.1 = d_k.1 := by
  cases hs : s with
  | nil =>
      intro k; rcases hdiv k with ⟨c_k, hck, _⟩
      exact ⟨c_k, by simpa [hs, baseStack] using hck, fun d_k hd => by
        have : c_k = d_k := Option.some.inj (hck.symm.trans (by simpa [hs] using hd))
        rw [this]⟩
  | cons X rest =>
      intro k; rcases hdiv k with ⟨d_k, hdk, _⟩
      have hdk' : epsIter P (q, [X]) k = some d_k := by simpa [hs, baseStack] using hdk
      rcases isRunFrom_of_epsIter hdet hdk' with ⟨ρ, hlen, hrun, hlbl⟩
      have hne : ∀ j, j ≤ ρ.length → ∀ e_j, P.IsRunFrom (q, [X]) (ρ.take j) e_j → e_j.2 ≠ [] := by
        intro j hj e_j hej
        have htake_lbl : runLabel (ρ.take j) = [] := by
          have hsp := List.take_append_drop j ρ; have := congrArg runLabel hsp; rw [runLabel_append, hlbl] at this
          exact (List.append_eq_nil_iff.mp this).1
        have heit := epsIter_of_isRunFrom hdet hej htake_lbl; rw [List.length_take_of_le hj] at heit
        rcases hdiv j with ⟨d_j, hdj, hdj_len⟩
        have hdj' : epsIter P (q, [X]) j = some d_j := by simpa [hs, baseStack] using hdj
        have heq : e_j = d_j := Option.some.inj (heit.symm.trans hdj'); rw [heq]
        intro hnil; rw [hnil] at hdj_len; simp [hs, baseStack] at hdj_len
      have hrun_lift := P.isRunFrom_stack_lift hrun hne rest; have heit_lift := epsIter_of_isRunFrom hdet hrun_lift hlbl
      rw [hlen] at heit_lift; refine ⟨(d_k.1, d_k.2 ++ rest), by simpa using heit_lift, ?_⟩
      intro d' hd'; have heq : d_k = d' := Option.some.inj (hdk.symm.trans (by simpa [hs] using hd')); rw [heq]

/-- **Minimum-Stack-Height Divergence Localization Lemma (`[GJLZ24-P2-3]`):**
If `P`'s deterministic `ε`-trajectory from `c` diverges, then some configuration `c₀` reached along
the trajectory satisfies `ModeDiverges P c₀.1 c₀.2.head?`. -/
theorem exists_modeDiverges_of_epsDiverges {Q α Γ : Type} {P : PDA Q α Γ}
    (hdet : P.IsDeterministic) {c : Config Q Γ} (hdiv : EpsDiverges P c) :
    ∃ k₀ c₀, epsIter P c k₀ = some c₀ ∧ ModeDiverges P c₀.1 c₀.2.head? := by
  classical
  have hex_h : ∃ h : ℕ, ∃ k c_k, epsIter P c k = some c_k ∧ c_k.2.length = h := by
    rcases Option.isSome_iff_exists.mp (hdiv 0) with ⟨c₀, hc₀⟩; exact ⟨c₀.2.length, 0, c₀, hc₀, rfl⟩
  let m := Nat.find hex_h; rcases Nat.find_spec hex_h with ⟨k₀, c₀, hc₀, hlen₀⟩
  have hm_min : ∀ k c_k, epsIter P c k = some c_k → m ≤ c_k.2.length :=
    fun k c_k hck => Nat.find_min' hex_h ⟨k, c_k, hck, rfl⟩
  refine ⟨k₀, c₀, hc₀, ?_⟩
  cases hs0 : c₀.2 with
  | nil =>
      intro j; rcases Option.isSome_iff_exists.mp (hdiv (k₀ + j)) with ⟨c_j, hcj⟩; rw [epsIter_add P c k₀ j hc₀] at hcj
      have hc0_eq : c₀ = (c₀.1, []) := Prod.ext rfl hs0
      exact ⟨c_j, by simpa [baseStack, ← hc0_eq] using hcj, by simp [baseStack]⟩
  | cons X rest =>
      have hm_eq : m = rest.length + 1 := by dsimp only [m]; rw [← hlen₀, hs0]; simp
      intro j; rcases Option.isSome_iff_exists.mp (hdiv (k₀ + j)) with ⟨c_j, hcj⟩; rw [epsIter_add P c k₀ j hc₀] at hcj
      have hc0_eq : c₀ = (c₀.1, [X] ++ rest) := Prod.ext rfl (by simpa using hs0); rw [hc0_eq] at hcj
      rcases isRunFrom_of_epsIter hdet hcj with ⟨ρ, hlen_ρ, hrun_ρ, hlbl_ρ⟩
      have hmin_ρ : ∀ t, t ≤ ρ.length → ∀ e_t,
          P.IsRunFrom (c₀.1, [X] ++ rest) (ρ.take t) e_t → rest.length + 1 ≤ e_t.2.length := by
        intro t ht e_t het
        have htlbl : runLabel (ρ.take t) = [] := by
          have hsp := List.take_append_drop t ρ; have := congrArg runLabel hsp; rw [runLabel_append, hlbl_ρ] at this
          exact (List.append_eq_nil_iff.mp this).1
        have heit := epsIter_of_isRunFrom hdet het htlbl
        rw [List.length_take_of_le ht, ← hc0_eq, ← epsIter_add P c k₀ t hc₀] at heit; have := hm_min (k₀ + t) e_t heit
        omega
      rcases P.isRunFrom_stack_strip hrun_ρ hmin_ρ with ⟨u', _, hrun_u, hne_u⟩
      have heit_u := epsIter_of_isRunFrom hdet hrun_u hlbl_ρ; rw [hlen_ρ] at heit_u
      have hu'_ne : u' ≠ [] := hne_u ρ.length (le_refl _) (c_j.1, u') (by simpa using hrun_u)
      exact ⟨(c_j.1, u'), by simpa [hs0, baseStack] using heit_u,
        by simpa [hs0, baseStack] using Nat.succ_le_of_lt (List.length_pos_of_ne_nil hu'_ne)⟩

/-- State space `Q ⊕ Bool` (`|Q| + 2` states) for `ε`-loop elimination: `Sum.inr true` is the
accepting loop sink `q_loop_acc`, `Sum.inr false` is the rejecting loop/dead sink `q_loop_rej`. -/
abbrev LoopFreeState (Q : Type) := Q ⊕ Bool

/-- Transition predicate for `dpdaElimEpsLoops P`: redirects diverging modes to `inr true` /
`inr false` in one `ε`-step, keeps non-diverging transitions of `P`, and completes missing reading
transitions to `inr false`. -/
def dpdaElimEpsLoopsTrans {Q α Γ : Type} (P : PDA Q α Γ)
    (τ : PDATransition (LoopFreeState Q) α Γ) : Prop :=
  (∃ (b : Bool) (top : Option Γ) (a : α),
      τ = ⟨Sum.inr b, top, some a, Sum.inr false, StackOp.stay top⟩) ∨
  (∃ (q : Q) (top : Option Γ), ModeDivergesAcc P q top ∧
      τ = ⟨Sum.inl q, top, none, Sum.inr true, StackOp.stay top⟩) ∨
  (∃ (q : Q) (top : Option Γ), ModeDiverges P q top ∧ ¬ ModeDivergesAcc P q top ∧
      τ = ⟨Sum.inl q, top, none, Sum.inr false, StackOp.stay top⟩) ∨
  (∃ τ₀ : PDATransition Q α Γ, ¬ ModeDiverges P τ₀.src τ₀.top ∧ P.trans τ₀ ∧
      τ = ⟨Sum.inl τ₀.src, τ₀.top, τ₀.lbl, Sum.inl τ₀.dst, τ₀.op⟩) ∨
  (∃ (q : Q) (top : Option Γ) (a : α), ¬ ModeDiverges P q top ∧ P.IsReadingMode q top ∧
      (∀ τ₀, P.trans τ₀ → τ₀.src = q → τ₀.top = top → τ₀.lbl ≠ some a) ∧
      τ = ⟨Sum.inl q, top, some a, Sum.inr false, StackOp.stay top⟩)

/-- `ε`-loop-eliminated, reading-complete DPDA with `|Q| + 2` states and unchanged stack alphabet
`Γ` (Step 1 of `[GJLZ24-P2-3]`). -/
def dpdaElimEpsLoops {Q α Γ : Type} (P : PDA Q α Γ) :
    PDA (LoopFreeState Q) α Γ where
  qI := Sum.inl P.qI
  trans := dpdaElimEpsLoopsTrans P
  wf := by
    intro τ hτ
    rcases hτ with ⟨_, top, _, rfl⟩ | ⟨_, top, _, rfl⟩ | ⟨_, top, _, _, rfl⟩ |
      ⟨τ₀, _, ht₀, rfl⟩ | ⟨_, top, _, _, _, _, rfl⟩
    · exact StackOp.compat_stay top
    · exact StackOp.compat_stay top
    · exact StackOp.compat_stay top
    · exact P.wf τ₀ ht₀
    · exact StackOp.compat_stay top
  final
    | Sum.inl q => P.final q
    | Sum.inr b => b = true

/-- `dpdaElimEpsLoops P` is deterministic whenever `P` is deterministic. -/
theorem dpdaElimEpsLoops_isDeterministic {Q α Γ : Type} {P : PDA Q α Γ}
    (hdet : P.IsDeterministic) : (dpdaElimEpsLoops P).IsDeterministic := by
  constructor
  · intro τ₁ τ₂ h₁ h₂ hs ht hl
    rcases h₁ with ⟨b₁, top₁, a₁, rfl⟩ | ⟨q₁, top₁, ha₁, rfl⟩ | ⟨q₁, top₁, hd₁, hna₁, rfl⟩ |
      ⟨τ₁', hnd₁, ht₁, rfl⟩ | ⟨q₁, top₁, a₁, hnd₁, hrm₁, hmiss₁, rfl⟩
    · rcases h₂ with ⟨b₂, top₂, a₂, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ |
        ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩ <;> simp at hs ht hl
      subst hs ht hl; rfl
    · rcases h₂ with ⟨_, _, _, rfl⟩ | ⟨q₂, top₂, ha₂, rfl⟩ | ⟨q₂, top₂, hd₂, hna₂, rfl⟩ |
        ⟨τ₂', hnd₂, ht₂, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩ <;> simp at hs ht hl
      · subst hs ht; rfl
      · subst hs ht; exact absurd ha₁ hna₂
      · rw [← hs, ← ht] at hnd₂; exact absurd ha₁.1 hnd₂
    · rcases h₂ with ⟨_, _, _, rfl⟩ | ⟨q₂, top₂, ha₂, rfl⟩ | ⟨q₂, top₂, hd₂, hna₂, rfl⟩ |
        ⟨τ₂', hnd₂, ht₂, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩ <;> simp at hs ht hl
      · subst hs ht; exact absurd ha₂ hna₁
      · subst hs ht; rfl
      · rw [← hs, ← ht] at hnd₂; exact absurd hd₁ hnd₂
    · rcases h₂ with ⟨_, _, _, rfl⟩ | ⟨q₂, top₂, ha₂, rfl⟩ | ⟨q₂, top₂, hd₂, hna₂, rfl⟩ |
        ⟨τ₂', hnd₂, ht₂, rfl⟩ | ⟨q₂, top₂, a₂, hnd₂, hrm₂, hmiss₂, rfl⟩ <;> simp at hs ht hl
      · rw [hs, ht] at hnd₁; exact absurd ha₂.1 hnd₁
      · rw [hs, ht] at hnd₁; exact absurd hd₂ hnd₁
      · have := hdet.1 τ₁' τ₂' ht₁ ht₂ hs ht hl; subst this; rfl
      · exact absurd hl (hmiss₂ τ₁' ht₁ hs ht)
    · rcases h₂ with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ |
        ⟨τ₂', hnd₂, ht₂, rfl⟩ | ⟨q₂, top₂, a₂, hnd₂, hrm₂, hmiss₂, rfl⟩ <;> simp at hs ht hl
      · exact absurd hl.symm (hmiss₁ τ₂' ht₂ hs.symm ht.symm)
      · subst hs ht hl; rfl
  · intro τ₁ τ₂ h₁ h₂ hs ht hl
    rcases h₁ with ⟨_, _, _, rfl⟩ | ⟨q₁, top₁, ha₁, rfl⟩ | ⟨q₁, top₁, hd₁, _, rfl⟩ |
      ⟨τ₁', hnd₁, ht₁, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩
    · cases hl
    · rcases h₂ with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ |
        ⟨τ₂', hnd₂, _, rfl⟩ | ⟨q₂, top₂, _, hnd₂, _, _, rfl⟩ <;> simp at hs ht
      · rfl
      · rfl
      · rw [← hs, ← ht] at hnd₂; exact absurd ha₁.1 hnd₂
      · subst hs ht; exact absurd ha₁.1 hnd₂
    · rcases h₂ with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ |
        ⟨τ₂', hnd₂, _, rfl⟩ | ⟨q₂, top₂, _, hnd₂, _, _, rfl⟩ <;> simp at hs ht
      · rfl
      · rfl
      · rw [← hs, ← ht] at hnd₂; exact absurd hd₁ hnd₂
      · subst hs ht; exact absurd hd₁ hnd₂
    · rcases h₂ with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ |
        ⟨τ₂', _, ht₂, rfl⟩ | ⟨q₂, top₂, _, _, hrm₂, _, rfl⟩ <;> simp at hs ht
      · rfl
      · rfl
      · exact hdet.2 τ₁' τ₂' ht₁ ht₂ hs ht hl
      · exact absurd hl (hrm₂ τ₁' ht₁ hs ht)
    · cases hl

/-- Every reading mode of `dpdaElimEpsLoops P` enables an `a`-transition for every `a : α`. -/
theorem dpdaElimEpsLoops_reading_complete {Q α Γ : Type} (P : PDA Q α Γ)
    (st : LoopFreeState Q) (top : Option Γ)
    (hrm : (dpdaElimEpsLoops P).IsReadingMode st top) (a : α) :
    ∃ τ, (dpdaElimEpsLoops P).trans τ ∧ τ.src = st ∧ τ.top = top ∧ τ.lbl = some a := by
  classical
  cases st with
  | inr b => exact ⟨⟨Sum.inr b, top, some a, Sum.inr false, StackOp.stay top⟩, Or.inl ⟨b, top, a, rfl⟩, rfl, rfl, rfl⟩
  | inl q =>
      have hnd : ¬ ModeDiverges P q top := by
        intro hdiv; by_cases hacc : ModeDivergesAcc P q top
        · exact hrm ⟨Sum.inl q, top, none, Sum.inr true, StackOp.stay top⟩
            (Or.inr (Or.inl ⟨q, top, hacc, rfl⟩)) rfl rfl rfl
        · exact hrm ⟨Sum.inl q, top, none, Sum.inr false, StackOp.stay top⟩
            (Or.inr (Or.inr (Or.inl ⟨q, top, hdiv, hacc, rfl⟩))) rfl rfl rfl
      have hrmP : P.IsReadingMode q top := by
        intro τ₀ ht₀ hs₀ htop₀ hl₀
        exact hrm ⟨Sum.inl τ₀.src, τ₀.top, τ₀.lbl, Sum.inl τ₀.dst, τ₀.op⟩
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨τ₀, by rwa [hs₀, htop₀], ht₀, rfl⟩))))
          (by simp [hs₀]) htop₀ hl₀
      by_cases hex : ∃ τ₀, P.trans τ₀ ∧ τ₀.src = q ∧ τ₀.top = top ∧ τ₀.lbl = some a
      · rcases hex with ⟨τ₀, ht₀, hs₀, htop₀, hl₀⟩
        exact ⟨⟨Sum.inl τ₀.src, τ₀.top, τ₀.lbl, Sum.inl τ₀.dst, τ₀.op⟩,
          Or.inr (Or.inr (Or.inr (Or.inl ⟨τ₀, by rwa [hs₀, htop₀], ht₀, rfl⟩))),
          by simp [hs₀], htop₀, hl₀⟩
      · exact ⟨⟨Sum.inl q, top, some a, Sum.inr false, StackOp.stay top⟩,
          Or.inr (Or.inr (Or.inr (Or.inr ⟨q, top, a, hnd, hrmP,
            fun τ₀ ht₀ hs₀ htop₀ hl₀ => hex ⟨τ₀, ht₀, hs₀, htop₀, hl₀⟩, rfl⟩))),
          rfl, rfl, rfl⟩

/-- Every `Sum.inr b` state in `dpdaElimEpsLoops P` is automatically a reading mode. -/
private theorem dpdaElimEpsLoops_inr_reading {Q α Γ : Type} (P : PDA Q α Γ)
    (b : Bool) (top : Option Γ) :
    (dpdaElimEpsLoops P).IsReadingMode (Sum.inr b) top := by
  intro τ ht hs _ hl
  rcases ht with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ |
    ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩ <;> simp at hs hl

/-- Every deterministic `ε`-trajectory of `dpdaElimEpsLoops P` terminates at a reading mode
(zero `ε`-loops!). -/
theorem dpdaElimEpsLoops_no_eps_loops {Q α Γ : Type} {P : PDA Q α Γ}
    (hdet : P.IsDeterministic) (c : Config (LoopFreeState Q) Γ) :
    ∃ k c_end, epsIter (dpdaElimEpsLoops P) c k = some c_end ∧
      (dpdaElimEpsLoops P).IsReadingMode c_end.1 c_end.2.head? := by
  classical
  have hdet1 := dpdaElimEpsLoops_isDeterministic hdet; by_contra hno
  push Not at hno
  have hdiv : EpsDiverges (dpdaElimEpsLoops P) c := by
    intro k; induction k with
    | zero => simp [epsIter]
    | succ k ih =>
        rcases Option.isSome_iff_exists.mp ih with ⟨c_k, hck⟩
        have hne : epsStep (dpdaElimEpsLoops P) c_k ≠ none :=
          fun hnone => hno k c_k hck ((epsStep_eq_none_iff _ _).mp hnone)
        rcases Option.ne_none_iff_exists'.mp hne with ⟨p, hp⟩; simp [epsIter, hck, hp]
  have hall_inl : ∀ k c_k, epsIter (dpdaElimEpsLoops P) c k = some c_k →
      ∃ q_k, c_k.1 = Sum.inl q_k ∧ ¬ ModeDiverges P q_k c_k.2.head? ∧
        (∀ τ c_next, epsStep (dpdaElimEpsLoops P) c_k = some (τ, c_next) →
          ∃ τ₀ q_next, P.step (q_k, c_k.2) τ₀ (q_next, c_next.2) ∧ τ₀.lbl = none ∧
            c_next.1 = Sum.inl q_next) := by
    intro k c_k hck
    have hne : epsStep (dpdaElimEpsLoops P) c_k ≠ none :=
      fun hnone => hno k c_k hck ((epsStep_eq_none_iff _ _).mp hnone)
    rcases Option.ne_none_iff_exists'.mp hne with ⟨⟨τ, c_next⟩, hst⟩; have hstep := (epsStep_eq_some_iff hdet1).mp hst
    rcases hstep.1.1 with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ |
      ⟨τ₀, hnd, ht₀, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩
    · cases hstep.2
    · have hnext := (epsIter_succ_eq_some_iff _ c c_next k).mpr ⟨c_k, _, hck, hst⟩
      have hrm : (dpdaElimEpsLoops P).IsReadingMode c_next.1 c_next.2.head? := by
        rw [hstep.1.2.2.2]; exact dpdaElimEpsLoops_inr_reading P true _
      exact absurd hrm (hno (k + 1) c_next hnext)
    · have hnext := (epsIter_succ_eq_some_iff _ c c_next k).mpr ⟨c_k, _, hck, hst⟩
      have hrm : (dpdaElimEpsLoops P).IsReadingMode c_next.1 c_next.2.head? := by
        rw [hstep.1.2.2.2]; exact dpdaElimEpsLoops_inr_reading P false _
      exact absurd hrm (hno (k + 1) c_next hnext)
    · refine ⟨τ₀.src, hstep.1.2.1.symm, by rwa [← hstep.1.2.2.1], ?_⟩
      intro τ₁ c₁ hst₁; have hEq := Option.some.inj (hst₁.symm.trans hst); injection hEq with hτEq hcEq; subst hτEq hcEq
      exact ⟨τ₀, τ₀.dst, ⟨ht₀, rfl, hstep.1.2.2.1, by simp [hstep.1.2.2.2]⟩, hstep.2, by simp [hstep.1.2.2.2]⟩
    · cases hstep.2
  rcases hall_inl 0 c rfl with ⟨q₀, hq₀, _, _⟩
  have hproj : ∀ k c_k, epsIter (dpdaElimEpsLoops P) c k = some c_k →
      ∃ q_k, c_k.1 = Sum.inl q_k ∧ epsIter P (q₀, c.2) k = some (q_k, c_k.2) := by
    intro k; induction k with
    | zero => intro c_k hck; simp only [epsIter, Option.some.injEq] at hck; subst hck; exact ⟨q₀, hq₀, rfl⟩
    | succ k ih =>
        intro c_k hck; rcases (epsIter_succ_eq_some_iff _ c c_k k).mp hck with ⟨c_p, τ, hprev, hst⟩
        rcases ih c_p hprev with ⟨q_p, hqp, hpit⟩; rcases hall_inl k c_p hprev with ⟨q_p', hqp', _, hstep_p⟩
        have hqeq : q_p' = q_p := Sum.inl.inj (hqp'.symm.trans hqp); subst q_p'
        rcases hstep_p τ c_k hst with ⟨τ₀, q_n, hst₀, hl₀, hqn⟩
        exact ⟨q_n, hqn, (epsIter_succ_eq_some_iff P _ _ k).mpr
          ⟨(q_p, c_p.2), τ₀, hpit, (epsStep_eq_some_iff hdet).mpr ⟨hst₀, hl₀⟩⟩⟩
  have hdivP : EpsDiverges P (q₀, c.2) := by
    intro k; rcases Option.isSome_iff_exists.mp (hdiv k) with ⟨c_k, hck⟩; rcases hproj k c_k hck with ⟨q_k, _, hpit⟩
    simp [hpit]
  rcases exists_modeDiverges_of_epsDiverges hdet hdivP with ⟨k₀, d₀, hd₀, hmd₀⟩
  rcases Option.isSome_iff_exists.mp (hdiv k₀) with ⟨c_k, hck⟩; rcases hproj k₀ c_k hck with ⟨q_k, hqk, hpit⟩
  rcases hall_inl k₀ c_k hck with ⟨q_k', hqk', hnd, _⟩; have hqeq : q_k' = q_k := Sum.inl.inj (hqk'.symm.trans hqk)
  subst q_k'; have hd_eq : d₀ = (q_k, c_k.2) := Option.some.inj (hd₀.symm.trans hpit); rw [hd_eq] at hmd₀
  exact hnd hmd₀

/-- Helper: lockstep `ε`-closure equivalence between `P` and `dpdaElimEpsLoops P`. -/
private theorem dpdaElimEpsLoops_eps_equiv {Q α Γ : Type} {P : PDA Q α Γ}
    (hdet : P.IsDeterministic) (q : Q) (s : List Γ) :
    ((∃ k c_k, epsIter (dpdaElimEpsLoops P) (Sum.inl q, s) k = some c_k ∧
        (dpdaElimEpsLoops P).final c_k.1) ↔
      (∃ k c_k, epsIter P (q, s) k = some c_k ∧ P.final c_k.1)) ∧
    (∀ (k_end : ℕ) (c_end : Config (LoopFreeState Q) Γ),
      epsIter (dpdaElimEpsLoops P) (Sum.inl q, s) k_end = some c_end →
      (dpdaElimEpsLoops P).IsReadingMode c_end.1 c_end.2.head? →
      (∀ q_end, c_end.1 = Sum.inl q_end →
        epsIter P (q, s) k_end = some (q_end, c_end.2) ∧
        P.IsReadingMode q_end c_end.2.head?) ∧
      (∀ b, c_end.1 = Sum.inr b → EpsDiverges P (q, s))) := by
  classical
  have hdet1 := dpdaElimEpsLoops_isDeterministic hdet
  have hinl_sync : ∀ k c_k,
      epsIter (dpdaElimEpsLoops P) (Sum.inl q, s) k = some c_k →
      ∀ q_k, c_k.1 = Sum.inl q_k →
      epsIter P (q, s) k = some (q_k, c_k.2) ∧
      ∀ j, j ≤ k → ∃ c_j q_j, epsIter (dpdaElimEpsLoops P) (Sum.inl q, s) j = some c_j ∧
        c_j.1 = Sum.inl q_j ∧ epsIter P (q, s) j = some (q_j, c_j.2) := by
    intro k; induction k with
    | zero =>
        intro c_k hck q_k hqk; simp only [epsIter, Option.some.injEq] at hck; subst hck
        have hqeq : q_k = q := Sum.inl.inj hqk.symm; subst q_k; refine ⟨rfl, fun j hj => ?_⟩
        have hj0 := Nat.eq_zero_of_le_zero hj; subst hj0; exact ⟨(Sum.inl q, s), q, rfl, rfl, rfl⟩
    | succ k ih =>
        intro c_k hck q_k hqk; rcases (epsIter_succ_eq_some_iff _ _ c_k k).mp hck with ⟨c_p, τ, hprev, hst⟩
        have hstep := (epsStep_eq_some_iff hdet1).mp hst
        rcases hstep.1.1 with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ |
          ⟨τ₀, _, ht₀, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩
        · cases hstep.2
        · rw [hstep.1.2.2.2] at hqk; cases hqk
        · rw [hstep.1.2.2.2] at hqk; cases hqk
        · rcases ih c_p hprev τ₀.src hstep.1.2.1.symm with ⟨hpit, hjprev⟩
          have hqk_eq : q_k = τ₀.dst := by rw [hstep.1.2.2.2] at hqk; exact Sum.inl.inj hqk.symm
          subst q_k
          have hst₀ : P.step (τ₀.src, c_p.2) τ₀ (τ₀.dst, c_k.2) := ⟨ht₀, rfl, hstep.1.2.2.1, by simp [hstep.1.2.2.2]⟩
          have hit_succ := (epsIter_succ_eq_some_iff P _ _ k).mpr
            ⟨(τ₀.src, c_p.2), τ₀, hpit, (epsStep_eq_some_iff hdet).mpr ⟨hst₀, hstep.2⟩⟩
          refine ⟨hit_succ, fun j hj => ?_⟩
          rcases Nat.lt_or_eq_of_le hj with hlt | rfl
          · exact hjprev j (Nat.le_of_lt_succ hlt)
          · exact ⟨c_k, τ₀.dst, hck, hqk, hit_succ⟩
        · cases hstep.2
  rcases dpdaElimEpsLoops_no_eps_loops hdet (Sum.inl q, s) with ⟨k_t, c_t, hct, hrm_t⟩
  have hpart2 : ∀ (k_end : ℕ) (c_end : Config (LoopFreeState Q) Γ),
      epsIter (dpdaElimEpsLoops P) (Sum.inl q, s) k_end = some c_end →
      (dpdaElimEpsLoops P).IsReadingMode c_end.1 c_end.2.head? →
      (∀ q_end, c_end.1 = Sum.inl q_end →
        epsIter P (q, s) k_end = some (q_end, c_end.2) ∧
        P.IsReadingMode q_end c_end.2.head?) ∧
      (∀ b, c_end.1 = Sum.inr b → EpsDiverges P (q, s)) := by
    intro k_end c_end hce hrm_end; constructor
    · intro q_end hqe; rcases hinl_sync k_end c_end hce q_end hqe with ⟨hpit, _⟩; refine ⟨hpit, ?_⟩
      have hnd : ¬ ModeDiverges P q_end c_end.2.head? := by
        intro hdiv; by_cases hacc : ModeDivergesAcc P q_end c_end.2.head?
        · exact hrm_end ⟨Sum.inl q_end, c_end.2.head?, none, Sum.inr true,
            StackOp.stay c_end.2.head?⟩ (Or.inr (Or.inl ⟨q_end, c_end.2.head?, hacc, rfl⟩))
            hqe.symm rfl rfl
        · exact hrm_end ⟨Sum.inl q_end, c_end.2.head?, none, Sum.inr false,
            StackOp.stay c_end.2.head?⟩
            (Or.inr (Or.inr (Or.inl ⟨q_end, c_end.2.head?, hdiv, hacc, rfl⟩)))
            hqe.symm rfl rfl
      intro τ₀ ht₀ hs₀ htop₀ hl₀
      exact hrm_end ⟨Sum.inl τ₀.src, τ₀.top, τ₀.lbl, Sum.inl τ₀.dst, τ₀.op⟩
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨τ₀, by rwa [hs₀, htop₀], ht₀, rfl⟩))))
        (by rw [hqe, hs₀]) htop₀ hl₀
    · intro b hbe; cases k_end with
      | zero => simp only [epsIter, Option.some.injEq] at hce; rw [← hce] at hbe; cases hbe
      | succ k' =>
          rcases (epsIter_succ_eq_some_iff _ _ c_end k').mp hce with ⟨c_p, τ, hprev, hst⟩
          have hstep := (epsStep_eq_some_iff hdet1).mp hst
          have hdiv_step : ∃ q_p, c_p.1 = Sum.inl q_p ∧ ModeDiverges P q_p c_p.2.head? := by
            rcases hstep.1.1 with ⟨_, _, _, rfl⟩ | ⟨q_p, _, hacc, rfl⟩ |
              ⟨q_p, _, hdiv, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩
            · cases hstep.2
            · exact ⟨q_p, hstep.1.2.1.symm, by rw [← hstep.1.2.2.1]; exact hacc.1⟩
            · exact ⟨q_p, hstep.1.2.1.symm, by rw [← hstep.1.2.2.1]; exact hdiv⟩
            · rw [hstep.1.2.2.2] at hbe; cases hbe
            · cases hstep.2
          rcases hdiv_step with ⟨q_p, hqp, hdiv_p⟩; rcases hinl_sync k' c_p hprev q_p hqp with ⟨hpit, hjprev⟩; intro j
          by_cases hjk : j ≤ k'
          · rcases hjprev j hjk with ⟨_, q_j, _, _, hjit⟩; simp [hjit]
          · rcases epsIter_of_modeDiverges hdet hdiv_p (j - k') with ⟨d_j, hdj, _⟩
            have hadd := epsIter_add P (q, s) k' (j - k') hpit; rw [Nat.add_sub_cancel' (by omega)] at hadd
            rw [hadd, hdj]; rfl
  refine ⟨?_, hpart2⟩
  cases hct1 : c_t.1 with
  | inl q_t =>
      rcases hinl_sync k_t c_t hct q_t hct1 with ⟨hpit_t, hsync⟩
      have hrmP_t : P.IsReadingMode (q_t, c_t.2).1 (q_t, c_t.2).2.head? := ((hpart2 k_t c_t hct hrm_t).1 q_t hct1).2
      constructor
      · rintro ⟨k, c_k, hck, hfk⟩
        have hkle : k ≤ k_t := by
          by_contra hgt
          rw [epsIter_none_after_reading _ hct hrm_t k (by omega)] at hck; cases hck
        rcases hsync k hkle with ⟨c_k', q_k, hck', hqk', hpit_k⟩; have heq := Option.some.inj (hck.symm.trans hck')
        rw [heq, hqk'] at hfk; exact ⟨k, (q_k, c_k'.2), hpit_k, hfk⟩
      · rintro ⟨k, d_k, hdk, hfk⟩
        have hkle : k ≤ k_t := by
          by_contra hgt
          rw [epsIter_none_after_reading P hpit_t hrmP_t k (by omega)] at hdk; cases hdk
        rcases hsync k hkle with ⟨c_k, q_k, hck, hqk, hpit_k⟩; have heq := Option.some.inj (hdk.symm.trans hpit_k)
        rw [heq] at hfk; exact ⟨k, c_k, hck, by rw [hqk]; exact hfk⟩
  | inr b_t =>
      cases hk_t : k_t with
      | zero => rw [hk_t] at hct; simp only [epsIter, Option.some.injEq] at hct; rw [← hct] at hct1; cases hct1
      | succ k' =>
          rw [hk_t] at hct; rcases (epsIter_succ_eq_some_iff _ _ c_t k').mp hct with ⟨c_p, τ, hprev, hst⟩
          have hstep := (epsStep_eq_some_iff hdet1).mp hst
          have hqp_mode : ∃ q_p, c_p.1 = Sum.inl q_p ∧ ModeDiverges P q_p c_p.2.head? ∧
              (b_t = true ↔ ModeDivergesAcc P q_p c_p.2.head?) := by
            rcases hstep.1.1 with ⟨_, _, _, rfl⟩ | ⟨q_p, _, hacc, rfl⟩ |
              ⟨q_p, top_p, hdiv, hna, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩
            · cases hstep.2
            · rw [hstep.1.2.2.2] at hct1
              exact ⟨q_p, hstep.1.2.1.symm, by rw [← hstep.1.2.2.1]; exact hacc.1,
                ⟨fun _ => by rw [← hstep.1.2.2.1]; exact hacc, fun _ => (Sum.inr.inj hct1).symm⟩⟩
            · rw [hstep.1.2.2.2] at hct1; have hb : b_t = false := (Sum.inr.inj hct1).symm
              have htop_eq : c_p.2.head? = top_p := hstep.1.2.2.1.symm
              exact ⟨q_p, hstep.1.2.1.symm, by rw [htop_eq]; exact hdiv,
                ⟨fun h => (by rw [hb] at h; cases h),
                 fun h => absurd (htop_eq ▸ h) hna⟩⟩
            · rw [hstep.1.2.2.2] at hct1; cases hct1
            · cases hstep.2
          rcases hqp_mode with ⟨q_p, hqp, hdiv_p, hb_iff⟩; rcases hinl_sync k' c_p hprev q_p hqp with ⟨hpit_p, hsync⟩
          constructor
          · rintro ⟨k, c_k, hck, hfk⟩
            have hkle : k ≤ k' + 1 := by
              by_contra hgt
              rw [epsIter_none_after_reading _ hct hrm_t k (by omega)] at hck; cases hck
            rcases Nat.lt_or_eq_of_le hkle with hlt | rfl
            · rcases hsync k (Nat.le_of_lt_succ hlt) with ⟨c_k', q_k, hck', hqk', hpit_k⟩
              have heq := Option.some.inj (hck.symm.trans hck'); rw [heq, hqk'] at hfk
              exact ⟨k, (q_k, c_k'.2), hpit_k, hfk⟩
            · have heq := Option.some.inj (hck.symm.trans hct); rw [heq, hct1] at hfk
              rcases (hb_iff.mp hfk).2 with ⟨j, d_j, hdj, hfdj⟩
              rcases epsIter_of_modeDiverges hdet hdiv_p j with ⟨e_j, hej, heq_st⟩
              refine ⟨k' + j, e_j, (epsIter_add P (q, s) k' j hpit_p).trans hej, ?_⟩
              rw [heq_st d_j hdj]; exact hfdj
          · rintro ⟨k, d_k, hdk, hfk⟩; by_cases hkle : k ≤ k'
            · rcases hsync k hkle with ⟨c_k, q_k, hck, hqk, hpit_k⟩; have heq := Option.some.inj (hdk.symm.trans hpit_k)
              rw [heq] at hfk; exact ⟨k, c_k, hck, by rw [hqk]; exact hfk⟩
            · let j := k - k'; have hadd := epsIter_add P (q, s) k' j hpit_p
              rw [Nat.add_sub_cancel' (by omega)] at hadd; rw [hadd] at hdk
              rcases epsIter_of_modeDiverges hdet hdiv_p j with ⟨e_j, hej, heq_st⟩
              have heq := Option.some.inj (hdk.symm.trans hej); rcases hdiv_p j with ⟨b_j, hbj, _⟩
              have hacc : ModeDivergesAcc P q_p c_p.2.head? :=
                ⟨hdiv_p, j, b_j, hbj, by rw [← heq_st b_j hbj, ← heq]; exact hfk⟩
              exact ⟨k' + 1, c_t, hct, by rw [hct1]; exact hb_iff.mpr hacc⟩

/-- Language equivalence `L(dpdaElimEpsLoops P) = L(P)` for every DPDA `P`. -/
theorem dpdaElimEpsLoops_accepts {Q α Γ : Type} {P : PDA Q α Γ}
    (hdet : P.IsDeterministic) (w : List α) :
    (dpdaElimEpsLoops P).Accepts w ↔ P.Accepts w := by
  classical
  have hdet1 := dpdaElimEpsLoops_isDeterministic hdet
  have hdead : ∀ (s : List Γ) (ρ : List (PDATransition (LoopFreeState Q) α Γ))
      (c_end : Config (LoopFreeState Q) Γ),
      (dpdaElimEpsLoops P).IsRunFrom (Sum.inr false, s) ρ c_end →
      ¬ (dpdaElimEpsLoops P).final c_end.1 := by
    intro s ρ; induction ρ generalizing s with
    | nil => intro c_end hrun; simp only [PDA.isRunFrom_nil] at hrun; subst hrun; simp [dpdaElimEpsLoops]
    | cons τ ρ ih =>
        intro c_end ⟨c₁, hstep, hrest⟩
        rcases hstep.1 with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ |
          ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩
        · have hpair : c₁ = (Sum.inr false, c₁.2) := Prod.ext (by simp [hstep.2.2.2]) rfl
          exact ih c₁.2 c_end (hpair ▸ hrest)
        · cases hstep.2.1
        · cases hstep.2.1
        · cases hstep.2.1
        · cases hstep.2.1
  have hsync : ∀ (u : List α) (q : Q) (s : List Γ),
      (∃ ρ c_end, (dpdaElimEpsLoops P).IsRunFrom (Sum.inl q, s) ρ c_end ∧
        runLabel ρ = u ∧ (dpdaElimEpsLoops P).final c_end.1) ↔
      (∃ ρ c_end, P.IsRunFrom (q, s) ρ c_end ∧ runLabel ρ = u ∧ P.final c_end.1) := by
    intro u; induction u with
    | nil =>
        intro q s
        rw [show (∃ ρ c_end, (dpdaElimEpsLoops P).IsRunFrom (Sum.inl q, s) ρ c_end ∧
            runLabel ρ = [] ∧ (dpdaElimEpsLoops P).final c_end.1) ↔
            (∃ k c_k, epsIter (dpdaElimEpsLoops P) (Sum.inl q, s) k = some c_k ∧
              (dpdaElimEpsLoops P).final c_k.1) from
          ⟨fun ⟨ρ, c_e, hr, hl, hf⟩ => ⟨ρ.length, c_e, epsIter_of_isRunFrom hdet1 hr hl, hf⟩,
           fun ⟨_, c_k, hk, hf⟩ => let ⟨ρ, _, hr, hl⟩ := isRunFrom_of_epsIter hdet1 hk
             ⟨ρ, c_k, hr, hl, hf⟩⟩]
        rw [show (∃ ρ c_end, P.IsRunFrom (q, s) ρ c_end ∧ runLabel ρ = [] ∧ P.final c_end.1) ↔
            (∃ k c_k, epsIter P (q, s) k = some c_k ∧ P.final c_k.1) from
          ⟨fun ⟨ρ, c_e, hr, hl, hf⟩ => ⟨ρ.length, c_e, epsIter_of_isRunFrom hdet hr hl, hf⟩,
           fun ⟨_, c_k, hk, hf⟩ => let ⟨ρ, _, hr, hl⟩ := isRunFrom_of_epsIter hdet hk
             ⟨ρ, c_k, hr, hl, hf⟩⟩]
        exact (dpdaElimEpsLoops_eps_equiv hdet q s).1
    | cons a rest ih =>
        intro q s; rcases dpdaElimEpsLoops_no_eps_loops hdet (Sum.inl q, s) with ⟨k_t, c_t, hct, hrm_t⟩
        have hequiv := (dpdaElimEpsLoops_eps_equiv hdet q s).2 k_t c_t hct hrm_t; cases hct1 : c_t.1 with
        | inr b =>
            have hdivP := hequiv.2 b hct1; constructor
            · rintro ⟨ρ, c_end, hrun, hlbl, hfin⟩
              rcases dpda_split_first_at_reading hdet1 hct hrm_t hrun hlbl with ⟨τ_a, c_d, ρ_rest, hsa, hla, hrr, _⟩
              rcases hsa.1 with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ |
                ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩
              · have hcd : c_d = (Sum.inr false, c_d.2) := Prod.ext (by simp [hsa.2.2.2]) rfl
                exact absurd hfin (hdead c_d.2 ρ_rest c_end (hcd ▸ hrr))
              · cases hla
              · cases hla
              · have hst := hsa.2.1; rw [hct1] at hst; cases hst
              · have hst := hsa.2.1; rw [hct1] at hst; cases hst
            · rintro ⟨ρ, c_end, hrun, hlbl, _⟩
              rcases pda_split_first_letter hrun hlbl with ⟨ρ_e, τ_a, _, c_r, _, _, hre, hle, hsa, hla, _, _⟩
              have hit_r := epsIter_of_isRunFrom hdet hre hle
              have hrm_r : P.IsReadingMode c_r.1 c_r.2.head? := by
                intro τ_e hte hse htope hle_e
                have hnone := hdet.2 τ_e τ_a hte hsa.1 (hse.trans hsa.2.1.symm)
                  (htope.trans hsa.2.2.1.symm) hle_e
                rw [hla] at hnone; cases hnone
              have hnone := epsIter_none_after_reading P hit_r hrm_r (ρ_e.length + 1) (Nat.lt_succ_self _)
              have hsome := hdivP (ρ_e.length + 1); rw [hnone] at hsome; cases hsome
        | inl q_t =>
            rcases hequiv.1 q_t hct1 with ⟨hpit_t, hrmP_t⟩
            have hnd_t : ¬ ModeDiverges P q_t c_t.2.head? := by
              intro hdiv; by_cases hacc : ModeDivergesAcc P q_t c_t.2.head?
              · exact hrm_t ⟨Sum.inl q_t, c_t.2.head?, none, Sum.inr true, StackOp.stay c_t.2.head?⟩
                  (Or.inr (Or.inl ⟨q_t, c_t.2.head?, hacc, rfl⟩)) hct1.symm rfl rfl
              · exact hrm_t ⟨Sum.inl q_t, c_t.2.head?, none, Sum.inr false, StackOp.stay c_t.2.head?⟩
                  (Or.inr (Or.inr (Or.inl ⟨q_t, c_t.2.head?, hdiv, hacc, rfl⟩))) hct1.symm rfl rfl
            constructor
            · rintro ⟨ρ, c_end, hrun, hlbl, hfin⟩
              rcases dpda_split_first_at_reading hdet1 hct hrm_t hrun hlbl with ⟨τ_a, c_d, ρ_rest, hsa, hla, hrr, hlr⟩
              rcases hsa.1 with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ |
                ⟨τ₀, _, ht₀, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩
              · have hst := hsa.2.1; rw [hct1] at hst; cases hst
              · cases hla
              · cases hla
              · have hsrc0 : τ₀.src = q_t := Sum.inl.inj (hsa.2.1.trans hct1)
                have hcd_eq : c_d = (Sum.inl τ₀.dst, c_d.2) := Prod.ext (by simp [hsa.2.2.2]) rfl
                rcases (ih τ₀.dst c_d.2).mp ⟨ρ_rest, c_end, hcd_eq ▸ hrr, hlr, hfin⟩ with ⟨ρ_p, c_end_p, hrp, hlp, hfp⟩
                rcases isRunFrom_of_epsIter hdet hpit_t with ⟨ρ_et, _, hret, hlet⟩
                have hst₀ : P.step (q_t, c_t.2) τ₀ (τ₀.dst, c_d.2) := ⟨ht₀, hsrc0, hsa.2.2.1, by simp [hsa.2.2.2]⟩
                dsimp only at hla
                refine ⟨ρ_et ++ τ₀ :: ρ_p, c_end_p, ?_, by
                  rw [runLabel_append, hlet, runLabel_cons_some τ₀ ρ_p a hla, hlp]; rfl, hfp⟩
                rw [PDA.isRunFrom_append]; exact ⟨(q_t, c_t.2), hret, ⟨(τ₀.dst, c_d.2), hst₀, hrp⟩⟩
              · have hcd_eq : c_d = (Sum.inr false, c_d.2) := Prod.ext (by simp [hsa.2.2.2]) rfl
                exact absurd hfin (hdead c_d.2 ρ_rest c_end (hcd_eq ▸ hrr))
            · rintro ⟨ρ, c_end, hrun, hlbl, hfin⟩
              rcases dpda_split_first_at_reading hdet hpit_t hrmP_t hrun hlbl with ⟨τ₀, c_d, ρ_rest, hsa, hla, hrr, hlr⟩
              rcases (ih c_d.1 c_d.2).mpr ⟨ρ_rest, c_end, hrr, hlr, hfin⟩ with ⟨ρ_p, c_end_p, hrp, hlp, hfp⟩
              rcases isRunFrom_of_epsIter hdet1 hct with ⟨ρ_et, _, hret, hlet⟩
              let τ' : PDATransition (LoopFreeState Q) α Γ := ⟨Sum.inl τ₀.src, τ₀.top, τ₀.lbl, Sum.inl τ₀.dst, τ₀.op⟩
              have hst' : (dpdaElimEpsLoops P).step c_t τ' (Sum.inl c_d.1, c_d.2) := by
                refine ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨τ₀,
                  by rw [hsa.2.1, hsa.2.2.1]; exact hnd_t, hsa.1, rfl⟩))),
                  by dsimp [τ']; rw [hct1, hsa.2.1], hsa.2.2.1, by simp [τ', hsa.2.2.2]⟩
              refine ⟨ρ_et ++ τ' :: ρ_p, c_end_p, ?_, by
                rw [runLabel_append, hlet, runLabel_cons_some _ _ a (by simpa [τ'] using hla), hlp]; rfl, hfp⟩
              rw [PDA.isRunFrom_append]; exact ⟨c_t, hret, ⟨(Sum.inl c_d.1, c_d.2), hst', hrp⟩⟩
  exact hsync w P.qI []

/-- State space `Q₁ × Fin 3` for 3-flag complementation of a complete, `ε`-loop-free DPDA:
flag `0` = not yet visited `F₁` since the last letter, flag `1` = already visited `F₁`,
flag `2` = reached the reading mode without visiting `F₁` (accepting). -/
abbrev ThreeFlagState (Q₁ : Type) := Q₁ × Fin 3

/-- Initial flag (`0` or `1`) for a state `q` of `P₁`. -/
noncomputable def initFlag {Q₁ α Γ : Type} (P₁ : PDA Q₁ α Γ) (q : Q₁) : Fin 3 := by
  classical exact if P₁.final q then 1 else 0

/-- Transition predicate for 3-flag complementation of a complete, `ε`-loop-free DPDA `P₁`. -/
def dpdaThreeFlagTrans {Q₁ α Γ : Type} (P₁ : PDA Q₁ α Γ)
    (τ : PDATransition (ThreeFlagState Q₁) α Γ) : Prop :=
  (∃ τ₀ : PDATransition Q₁ α Γ, P₁.trans τ₀ ∧ τ₀.lbl = none ∧
      τ = ⟨(τ₀.src, 0), τ₀.top, none, (τ₀.dst, initFlag P₁ τ₀.dst), τ₀.op⟩) ∨
  (∃ (q : Q₁) (top : Option Γ), P₁.IsReadingMode q top ∧
      τ = ⟨(q, 0), top, none, (q, 2), StackOp.stay top⟩) ∨
  (∃ τ₀ : PDATransition Q₁ α Γ, P₁.trans τ₀ ∧ τ₀.lbl = none ∧
      τ = ⟨(τ₀.src, 1), τ₀.top, none, (τ₀.dst, 1), τ₀.op⟩) ∨
  (∃ (τ₀ : PDATransition Q₁ α Γ) (a : α), P₁.trans τ₀ ∧ τ₀.lbl = some a ∧
      τ = ⟨(τ₀.src, 1), τ₀.top, some a, (τ₀.dst, initFlag P₁ τ₀.dst), τ₀.op⟩) ∨
  (∃ (τ₀ : PDATransition Q₁ α Γ) (a : α), P₁.trans τ₀ ∧ τ₀.lbl = some a ∧
      τ = ⟨(τ₀.src, 2), τ₀.top, some a, (τ₀.dst, initFlag P₁ τ₀.dst), τ₀.op⟩)

/-- 3-flag complement DPDA of a complete, `ε`-loop-free DPDA `P₁` (`3 * |Q₁|` states). -/
noncomputable def dpdaThreeFlagComplement {Q₁ α Γ : Type} (P₁ : PDA Q₁ α Γ) :
    PDA (ThreeFlagState Q₁) α Γ where
  qI := (P₁.qI, initFlag P₁ P₁.qI)
  trans := dpdaThreeFlagTrans P₁
  wf := by
    intro τ hτ
    rcases hτ with ⟨τ₀, ht₀, _, rfl⟩ | ⟨_, top, _, rfl⟩ | ⟨τ₀, ht₀, _, rfl⟩ |
      ⟨τ₀, _, ht₀, _, rfl⟩ | ⟨τ₀, _, ht₀, _, rfl⟩
    · exact P₁.wf τ₀ ht₀
    · exact StackOp.compat_stay top
    · exact P₁.wf τ₀ ht₀
    · exact P₁.wf τ₀ ht₀
    · exact P₁.wf τ₀ ht₀
  final := fun p => p.2 = 2

/-- `dpdaThreeFlagComplement P₁` is deterministic whenever `P₁` is deterministic. -/
theorem dpdaThreeFlagComplement_isDeterministic {Q₁ α Γ : Type} {P₁ : PDA Q₁ α Γ}
    (hdet : P₁.IsDeterministic) : (dpdaThreeFlagComplement P₁).IsDeterministic := by
  constructor
  · intro τ₁ τ₂ h₁ h₂ hs ht hl
    rcases h₁ with ⟨τ₁', ht₁, hl₁, rfl⟩ | ⟨q₁, top₁, hrm₁, rfl⟩ | ⟨τ₁', ht₁, hl₁, rfl⟩ |
      ⟨τ₁', a₁, ht₁, hl₁, rfl⟩ | ⟨τ₁', a₁, ht₁, hl₁, rfl⟩
    · rcases h₂ with ⟨τ₂', ht₂, hl₂, rfl⟩ | ⟨q₂, top₂, hrm₂, rfl⟩ | ⟨_, _, _, rfl⟩ |
        ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> simp at hs ht hl
      · have := hdet.1 τ₁' τ₂' ht₁ ht₂ hs ht (hl₁.trans hl₂.symm); subst this; rfl
      · exact absurd hl₁ (hrm₂ τ₁' ht₁ hs ht)
    · rcases h₂ with ⟨τ₂', ht₂, hl₂, rfl⟩ | ⟨q₂, top₂, hrm₂, rfl⟩ | ⟨_, _, _, rfl⟩ |
        ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> simp at hs ht hl
      · exact absurd hl₂ (hrm₁ τ₂' ht₂ hs.symm ht.symm)
      · subst hs ht; rfl
    · rcases h₂ with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨τ₂', ht₂, hl₂, rfl⟩ |
        ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> simp at hs ht hl
      have := hdet.1 τ₁' τ₂' ht₁ ht₂ hs ht (hl₁.trans hl₂.symm); subst this; rfl
    · rcases h₂ with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ |
        ⟨τ₂', a₂, ht₂, hl₂, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> simp at hs ht hl
      subst hl; have := hdet.1 τ₁' τ₂' ht₁ ht₂ hs ht (hl₁.trans hl₂.symm); subst this; rfl
    · rcases h₂ with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ |
        ⟨_, _, _, _, rfl⟩ | ⟨τ₂', a₂, ht₂, hl₂, rfl⟩ <;> simp at hs ht hl
      subst hl; have := hdet.1 τ₁' τ₂' ht₁ ht₂ hs ht (hl₁.trans hl₂.symm); subst this; rfl
  · intro τ₁ τ₂ h₁ h₂ hs ht hl
    rcases h₁ with ⟨τ₁', ht₁, hl₁, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨τ₁', ht₁, hl₁, rfl⟩ |
      ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩
    · rcases h₂ with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ |
        ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> simp at hs ht
      · rfl
      · rfl
    · rcases h₂ with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ |
        ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> simp at hs ht
      · rfl
      · rfl
    · rcases h₂ with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ |
        ⟨τ₂', _, ht₂, hl₂, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> simp at hs ht
      · rfl
      · have hnone := hdet.2 τ₁' τ₂' ht₁ ht₂ hs ht hl₁; rw [hl₂] at hnone; cases hnone
    · cases hl
    · cases hl

/-- Helper: exact `ε`-closure simulation in `dpdaThreeFlagComplement P₁`. -/
private theorem dpdaThreeFlag_eps_sim {Q₁ α Γ : Type} {P₁ : PDA Q₁ α Γ}
    (hdet : P₁.IsDeterministic)
    {q : Q₁} {s : List Γ} {k : ℕ} {c_r : Config Q₁ Γ}
    (hkr : epsIter P₁ (q, s) k = some c_r) (hrm : P₁.IsReadingMode c_r.1 c_r.2.head?) :
    let seenF : Prop := ∃ j, j ≤ k ∧ ∃ c_j, epsIter P₁ (q, s) j = some c_j ∧ P₁.final c_j.1
    ∃ (k' : ℕ) (fl : Fin 3),
      (fl = 2 ↔ ¬ seenF) ∧ (fl = 1 ↔ seenF) ∧
      epsIter (dpdaThreeFlagComplement P₁) ((q, initFlag P₁ q), s) k' = some ((c_r.1, fl), c_r.2) ∧
      (dpdaThreeFlagComplement P₁).IsReadingMode (c_r.1, fl) c_r.2.head? ∧
      (∀ j, j ≤ k' → ∀ d_j,
        epsIter (dpdaThreeFlagComplement P₁) ((q, initFlag P₁ q), s) j = some d_j →
        d_j.1.2 = 2 → ¬ seenF) := by
  classical
  have hdetC := dpdaThreeFlagComplement_isDeterministic hdet
  have hwalk : ∀ m, m ≤ k →
      ∃ (c_m : Config Q₁ Γ) (fl_m : Fin 3),
        epsIter P₁ (q, s) m = some c_m ∧
        (fl_m = 0 ↔ ¬ (∃ j, j ≤ m ∧ ∃ c_j, epsIter P₁ (q, s) j = some c_j ∧ P₁.final c_j.1)) ∧
        (fl_m = 1 ↔ (∃ j, j ≤ m ∧ ∃ c_j, epsIter P₁ (q, s) j = some c_j ∧ P₁.final c_j.1)) ∧
        epsIter (dpdaThreeFlagComplement P₁) ((q, initFlag P₁ q), s) m =
          some ((c_m.1, fl_m), c_m.2) ∧
        (∀ j, j ≤ m → ∀ d_j,
          epsIter (dpdaThreeFlagComplement P₁) ((q, initFlag P₁ q), s) j = some d_j →
          d_j.1.2 ≠ 2) := by
    intro m; induction m with
    | zero =>
        intro _; refine ⟨(q, s), initFlag P₁ q, rfl, ?_, ?_, rfl, ?_⟩
        · unfold initFlag; constructor
          · intro h0 ⟨j, hj, c_j, hcj, hfj⟩; have hj0 := Nat.eq_zero_of_le_zero hj; subst hj0
            simp only [epsIter, Option.some.injEq] at hcj; subst hcj; simp [hfj] at h0
          · intro hno; have hnf : ¬ P₁.final q := fun hf => hno ⟨0, le_refl 0, (q, s), rfl, hf⟩
            simp [hnf]
        · unfold initFlag; constructor
          · intro h1; by_cases hf : P₁.final q
            · exact ⟨0, le_refl 0, (q, s), rfl, hf⟩
            · simp [hf] at h1
          · rintro ⟨j, hj, c_j, hcj, hfj⟩; have hj0 := Nat.eq_zero_of_le_zero hj; subst hj0
            simp only [epsIter, Option.some.injEq] at hcj; subst hcj; simp [hfj]
        · intro j hj d_j hdj; have hj0 := Nat.eq_zero_of_le_zero hj; subst hj0
          simp only [epsIter, Option.some.injEq] at hdj; subst hdj; unfold initFlag; split_ifs <;> simp
    | succ m ih =>
        intro hle; rcases ih (Nat.le_of_succ_le hle) with ⟨c_m, fl_m, hcm, h0, h1, hcmC, hno2⟩
        have hsome_succ : (epsIter P₁ (q, s) (m + 1)).isSome = true := by
          by_contra hnone
          have hn := Option.not_isSome_iff_eq_none.mp hnone
          have hall : ∀ t, m + 1 ≤ t → epsIter P₁ (q, s) t = none := by
            intro t ht; induction t with
            | zero => omega
            | succ t iht =>
                rcases Nat.lt_or_eq_of_le ht with hlt | heq
                · simp [epsIter, iht (Nat.le_of_lt_succ hlt)]
                · rw [← heq]; exact hn
          rw [hall k hle] at hkr; cases hkr
        rcases Option.isSome_iff_exists.mp hsome_succ with ⟨c_next, hcnext⟩
        rcases (epsIter_succ_eq_some_iff P₁ (q, s) c_next m).mp hcnext with ⟨c_m', τ, hcm', hst⟩
        have hcmeq : c_m' = c_m := Option.some.inj (hcm'.symm.trans hcm); subst c_m'
        rcases (epsStep_eq_some_iff hdet).mp hst with ⟨hstep₀, hlbl₀⟩
        by_cases hseen : ∃ j, j ≤ m ∧ ∃ c_j, epsIter P₁ (q, s) j = some c_j ∧ P₁.final c_j.1
        · have hfl1 : fl_m = 1 := h1.mpr hseen; subst hfl1
          let τ' : PDATransition (ThreeFlagState Q₁) α Γ := ⟨(τ.src, 1), τ.top, none, (τ.dst, 1), τ.op⟩
          have hstepC : (dpdaThreeFlagComplement P₁).step ((c_m.1, 1), c_m.2) τ'
              ((c_next.1, 1), c_next.2) :=
            ⟨Or.inr (Or.inr (Or.inl ⟨τ, hstep₀.1, hlbl₀, rfl⟩)),
              by simp [τ', hstep₀.2.1], hstep₀.2.2.1, by simp [τ', hstep₀.2.2.2]⟩
          have hitC := (epsIter_succ_eq_some_iff _ _ _ m).mpr
            ⟨_, τ', hcmC, (epsStep_eq_some_iff hdetC).mpr ⟨hstepC, rfl⟩⟩
          have hseen' : ∃ j, j ≤ m + 1 ∧ ∃ c_j, epsIter P₁ (q, s) j = some c_j ∧ P₁.final c_j.1 := by
            rcases hseen with ⟨j, hj, c_j, hcj, hfj⟩; exact ⟨j, Nat.le_succ_of_le hj, c_j, hcj, hfj⟩
          refine ⟨c_next, 1, hcnext, ⟨fun h => (by cases h), fun h => absurd hseen' h⟩,
            ⟨fun _ => hseen', fun _ => rfl⟩, hitC, ?_⟩
          intro j hj d_j hdj; rcases Nat.lt_or_eq_of_le hj with hlt | rfl
          · exact hno2 j (Nat.le_of_lt_succ hlt) d_j hdj
          · have heq := Option.some.inj (hdj.symm.trans hitC); rw [heq]; simp
        · have hfl0 : fl_m = 0 := h0.mpr hseen; subst hfl0
          let τ' : PDATransition (ThreeFlagState Q₁) α Γ := ⟨(τ.src, 0), τ.top, none, (τ.dst, initFlag P₁ τ.dst), τ.op⟩
          have hdst_eq : τ.dst = c_next.1 := by simp [hstep₀.2.2.2]
          have hstepC : (dpdaThreeFlagComplement P₁).step ((c_m.1, 0), c_m.2) τ'
              ((c_next.1, initFlag P₁ c_next.1), c_next.2) :=
            ⟨Or.inl ⟨τ, hstep₀.1, hlbl₀, rfl⟩,
              by simp [τ', hstep₀.2.1], hstep₀.2.2.1,
              Prod.ext (by simp [τ', hdst_eq]) (by simp [τ', hstep₀.2.2.2])⟩
          have hitC := (epsIter_succ_eq_some_iff _ _ _ m).mpr
            ⟨_, τ', hcmC, (epsStep_eq_some_iff hdetC).mpr ⟨hstepC, rfl⟩⟩
          have hseen_iff : (∃ j, j ≤ m + 1 ∧ ∃ c_j, epsIter P₁ (q, s) j = some c_j ∧
              P₁.final c_j.1) ↔ P₁.final c_next.1 := by
            constructor
            · rintro ⟨j, hj, c_j, hcj, hfj⟩; rcases Nat.lt_or_eq_of_le hj with hlt | rfl
              · exact absurd ⟨j, Nat.le_of_lt_succ hlt, c_j, hcj, hfj⟩ hseen
              · have heq := Option.some.inj (hcj.symm.trans hcnext); rwa [← heq]
            · intro hf; exact ⟨m + 1, le_refl _, c_next, hcnext, hf⟩
          refine ⟨c_next, initFlag P₁ c_next.1, hcnext, ?_, ?_, hitC, ?_⟩
          · rw [hseen_iff]; unfold initFlag; by_cases hf : P₁.final c_next.1 <;> simp [hf]
          · rw [hseen_iff]; unfold initFlag; by_cases hf : P₁.final c_next.1 <;> simp [hf]
          · intro j hj d_j hdj; rcases Nat.lt_or_eq_of_le hj with hlt | rfl
            · exact hno2 j (Nat.le_of_lt_succ hlt) d_j hdj
            · have heq := Option.some.inj (hdj.symm.trans hitC); rw [heq]; unfold initFlag; split_ifs <;> simp
  rcases hwalk k (le_refl k) with ⟨c_k, fl_k, hck, h0, h1, hckC, hno2⟩
  have hceq : c_k = c_r := Option.some.inj (hck.symm.trans hkr); subst hceq
  by_cases hseen : ∃ j, j ≤ k ∧ ∃ c_j, epsIter P₁ (q, s) j = some c_j ∧ P₁.final c_j.1
  · have hfl1 : fl_k = 1 := h1.mpr hseen; subst hfl1
    have hrmC : (dpdaThreeFlagComplement P₁).IsReadingMode (c_k.1, 1) c_k.2.head? := by
      intro τ ht hs htop hl
      rcases ht with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨τ₀, ht₀, hl₀, rfl⟩ |
        ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩
      · simp at hs
      · simp at hs
      · exact hrm τ₀ ht₀ (by simpa using hs) htop hl₀
      · cases hl
      · cases hl
    refine ⟨k, 1, ⟨fun h => (by cases h), fun h => absurd hseen h⟩,
      ⟨fun _ => hseen, fun _ => rfl⟩, hckC, hrmC,
      fun j hj d_j hdj h2 => absurd h2 (hno2 j hj d_j hdj)⟩
  · have hfl0 : fl_k = 0 := h0.mpr hseen; subst hfl0
    let τ₂ : PDATransition (ThreeFlagState Q₁) α Γ :=
      ⟨(c_k.1, 0), c_k.2.head?, none, (c_k.1, 2), StackOp.stay c_k.2.head?⟩
    have hstep₂ : (dpdaThreeFlagComplement P₁).step ((c_k.1, 0), c_k.2) τ₂
        ((c_k.1, 2), c_k.2) :=
      ⟨Or.inr (Or.inl ⟨c_k.1, c_k.2.head?, hrm, rfl⟩), rfl, rfl, by simp [τ₂]⟩
    have hit₂ := (epsIter_succ_eq_some_iff _ _ _ k).mpr
      ⟨_, τ₂, hckC, (epsStep_eq_some_iff hdetC).mpr ⟨hstep₂, rfl⟩⟩
    have hrmC : (dpdaThreeFlagComplement P₁).IsReadingMode (c_k.1, 2) c_k.2.head? := by
      intro τ ht hs _ hl
      rcases ht with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ |
        ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> simp at hs hl
    refine ⟨k + 1, 2, ⟨fun _ => hseen, fun _ => rfl⟩,
      ⟨fun h => (by cases h), fun h => absurd h hseen⟩, hit₂, hrmC,
      fun _ _ _ _ _ => hseen⟩

/-- Exact complementation correctness of `dpdaThreeFlagComplement P₁` for any complete,
`ε`-loop-free DPDA `P₁`. -/
theorem dpdaThreeFlagComplement_accepts {Q₁ α Γ : Type} {P₁ : PDA Q₁ α Γ}
    (hdet : P₁.IsDeterministic)
    (hloop : ∀ c, ∃ k c_end, epsIter P₁ c k = some c_end ∧ P₁.IsReadingMode c_end.1 c_end.2.head?)
    (hcomp : ∀ q top, P₁.IsReadingMode q top → ∀ a,
      ∃ τ, P₁.trans τ ∧ τ.src = q ∧ τ.top = top ∧ τ.lbl = some a)
    (w : List α) :
    (dpdaThreeFlagComplement P₁).Accepts w ↔ ¬ P₁.Accepts w := by
  have hdetC := dpdaThreeFlagComplement_isDeterministic hdet
  have haux : ∀ (u : List α) (q : Q₁) (s : List Γ),
      (∃ ρ c_end, (dpdaThreeFlagComplement P₁).IsRunFrom ((q, initFlag P₁ q), s) ρ c_end ∧
        runLabel ρ = u ∧ (dpdaThreeFlagComplement P₁).final c_end.1) ↔
      ¬ (∃ ρ c_end, P₁.IsRunFrom (q, s) ρ c_end ∧ runLabel ρ = u ∧ P₁.final c_end.1) := by
    intro u; induction u with
    | nil =>
        intro q s; rcases hloop (q, s) with ⟨k, c_r, hkr, hrm⟩
        rcases dpdaThreeFlag_eps_sim hdet hkr hrm with ⟨k', fl, hfl2, _, hk'C, hrmC, hno2⟩; constructor
        · rintro ⟨ρ, c_end, hr, hl, hf⟩ ⟨ρ₁, c₁, hr₁, hl₁, hf₁⟩; have hitC := epsIter_of_isRunFrom hdetC hr hl
          have hleC : ρ.length ≤ k' := by
            by_contra hgt
            rw [epsIter_none_after_reading _ hk'C hrmC _ (by omega)] at hitC; cases hitC
          have hnotseen := hno2 ρ.length hleC c_end hitC hf; have hitP := epsIter_of_isRunFrom hdet hr₁ hl₁
          have hleP : ρ₁.length ≤ k := by
            by_contra hgt
            rw [epsIter_none_after_reading P₁ hkr hrm _ (by omega)] at hitP; cases hitP
          exact hnotseen ⟨ρ₁.length, hleP, c₁, hitP, hf₁⟩
        · intro hnoP
          have hnotseen : ¬ (∃ j, j ≤ k ∧ ∃ c_j, epsIter P₁ (q, s) j = some c_j ∧ P₁.final c_j.1) := by
            rintro ⟨j, _, c_j, hcj, hfj⟩; rcases isRunFrom_of_epsIter hdet hcj with ⟨ρ₁, _, hr₁, hl₁⟩
            exact hnoP ⟨ρ₁, c_j, hr₁, hl₁, hfj⟩
          rcases isRunFrom_of_epsIter hdetC hk'C with ⟨ρ, _, hr, hl⟩
          exact ⟨ρ, ((c_r.1, fl), c_r.2), hr, hl, hfl2.mpr hnotseen⟩
    | cons a rest ih =>
        intro q s; rcases hloop (q, s) with ⟨k, c_r, hkr, hrm⟩
        rcases dpdaThreeFlag_eps_sim hdet hkr hrm with ⟨k', fl, hfl2, hfl1, hk'C, hrmC, _⟩
        rcases hcomp c_r.1 c_r.2.head? hrm a with ⟨τ_a, hta, hsrca, htopa, hlbla⟩
        let c_d : Config Q₁ Γ := (τ_a.dst, τ_a.op.toPush ++ c_r.2.tail)
        have hstep_a : P₁.step c_r τ_a c_d := ⟨hta, hsrca, htopa, rfl⟩
        have hfl_12 : fl = 1 ∨ fl = 2 := by
          by_cases hs : ∃ j, j ≤ k ∧ ∃ c_j, epsIter P₁ (q, s) j = some c_j ∧ P₁.final c_j.1
          · exact Or.inl (hfl1.mpr hs)
          · exact Or.inr (hfl2.mpr hs)
        let τ_aC : PDATransition (ThreeFlagState Q₁) α Γ :=
          ⟨(τ_a.src, fl), τ_a.top, some a, (τ_a.dst, initFlag P₁ τ_a.dst), τ_a.op⟩
        have hstep_aC : (dpdaThreeFlagComplement P₁).step ((c_r.1, fl), c_r.2) τ_aC
            ((c_d.1, initFlag P₁ c_d.1), c_d.2) := by
          have htrC : (dpdaThreeFlagComplement P₁).trans τ_aC := by
            rcases hfl_12 with rfl | rfl
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨τ_a, a, hta, hlbla, rfl⟩)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨τ_a, a, hta, hlbla, rfl⟩)))
          exact ⟨htrC, by simp [τ_aC, hsrca], htopa, by simp [τ_aC, c_d]⟩
        have hredP : (∃ ρ c_end, P₁.IsRunFrom (q, s) ρ c_end ∧ runLabel ρ = a :: rest ∧
            P₁.final c_end.1) ↔
            (∃ ρ c_end, P₁.IsRunFrom c_d ρ c_end ∧ runLabel ρ = rest ∧ P₁.final c_end.1) := by
          constructor
          · rintro ⟨ρ, c_end, hr, hl, hf⟩
            rcases dpda_split_first_at_reading hdet hkr hrm hr hl with ⟨τ', c_d', ρ_rest, hsa', hla', hrr, hlr⟩
            rcases hdet.step_eq_of_lbl hsa' hstep_a (hla'.trans hlbla.symm) with ⟨_, rfl⟩
            exact ⟨ρ_rest, c_end, hrr, hlr, hf⟩
          · rintro ⟨ρ_rest, c_end, hrr, hlr, hf⟩; rcases isRunFrom_of_epsIter hdet hkr with ⟨ρ_e, _, hre, hle⟩
            refine ⟨ρ_e ++ τ_a :: ρ_rest, c_end, ?_,
              by rw [runLabel_append, hle, runLabel_cons_some _ _ a hlbla, hlr]; rfl, hf⟩
            rw [PDA.isRunFrom_append]; exact ⟨c_r, hre, ⟨c_d, hstep_a, hrr⟩⟩
        have hredC : (∃ ρ c_end,
            (dpdaThreeFlagComplement P₁).IsRunFrom ((q, initFlag P₁ q), s) ρ c_end ∧
            runLabel ρ = a :: rest ∧ (dpdaThreeFlagComplement P₁).final c_end.1) ↔
            (∃ ρ c_end,
              (dpdaThreeFlagComplement P₁).IsRunFrom ((c_d.1, initFlag P₁ c_d.1), c_d.2) ρ c_end ∧
              runLabel ρ = rest ∧ (dpdaThreeFlagComplement P₁).final c_end.1) := by
          constructor
          · rintro ⟨ρ, c_end, hr, hl, hf⟩
            rcases dpda_split_first_at_reading hdetC hk'C hrmC hr hl with ⟨τ', c_d', ρ_rest, hsa', hla', hrr, hlr⟩
            rcases hdetC.step_eq_of_lbl hsa' hstep_aC hla' with ⟨_, rfl⟩; exact ⟨ρ_rest, c_end, hrr, hlr, hf⟩
          · rintro ⟨ρ_rest, c_end, hrr, hlr, hf⟩; rcases isRunFrom_of_epsIter hdetC hk'C with ⟨ρ_e, _, hre, hle⟩
            refine ⟨ρ_e ++ τ_aC :: ρ_rest, c_end, ?_, by simp [hle, τ_aC, hlr], hf⟩
            rw [PDA.isRunFrom_append]
            exact ⟨((c_r.1, fl), c_r.2), hre, ⟨((c_d.1, initFlag P₁ c_d.1), c_d.2), hstep_aC, hrr⟩⟩
        rw [hredC, hredP]; exact ih c_d.1 c_d.2
  exact haux w P₁.qI []

/-- Full `ε`-loop-safe DPDA complementation (`[GJLZ24-P2-3]`): produces a DPDA over
`(Q ⊕ Bool) × Fin 3` (`3 * (|Q| + 2)` states, unchanged stack alphabet `Γ`) recognizing the exact
complement `L(P)ᶜ`. -/
noncomputable def dpdaComplement {Q α Γ : Type} (P : PDA Q α Γ) :
    PDA (ThreeFlagState (LoopFreeState Q)) α Γ :=
  dpdaThreeFlagComplement (dpdaElimEpsLoops P)

/-- State cardinality of `dpdaComplement P` is exactly `3 * (|Q| + 2)`. -/
theorem dpdaComplement_card {Q : Type} [Fintype Q] :
    Fintype.card (ThreeFlagState (LoopFreeState Q)) = 3 * (Fintype.card Q + 2) := by
  simp [ThreeFlagState, LoopFreeState, Fintype.card_prod, Fintype.card_sum]
  omega

/-- Specification of `dpdaComplement P`: deterministic and accepts `w` iff `¬ P.Accepts w`. -/
theorem dpdaComplement_spec {Q α Γ : Type} {P : PDA Q α Γ} (hdet : P.IsDeterministic) :
    (dpdaComplement P).IsDeterministic ∧ ∀ w, (dpdaComplement P).Accepts w ↔ ¬ P.Accepts w := by
  have hdet1 := dpdaElimEpsLoops_isDeterministic hdet
  refine ⟨dpdaThreeFlagComplement_isDeterministic hdet1, fun w => ?_⟩
  rw [dpdaComplement, dpdaThreeFlagComplement_accepts hdet1
    (dpdaElimEpsLoops_no_eps_loops hdet) (dpdaElimEpsLoops_reading_complete P) w,
    dpdaElimEpsLoops_accepts hdet w]

/-- Closure of `DCFL` under complementation (self-contained, handling arbitrary `ε`-loops). -/
theorem isDCFL_compl {α : Type} {L : List α → Prop} (h : IsDCFL L) :
    IsDCFL (fun w => ¬ L w) := by
  rcases h with ⟨Q, Γ, hFQ, hDQ, hFG, hDG, P, hdet, hL⟩; obtain ⟨hdetC, hiff⟩ := dpdaComplement_spec hdet
  exact ⟨ThreeFlagState (LoopFreeState Q), Γ, inferInstance, inferInstance, hFG, hDG,
    dpdaComplement P, hdetC, fun w => (hiff w).trans (not_congr (hL w))⟩

/-! ## Section 2: `Lemma 4.4` and `Theorem 4.1` (`DCFL ⊊ HD-CFL ⊊ CFL`) -/

/-- Binary alphabet `{a, b}` for `{a^n b^n} ∪ {a^n b^{2n}}` (Lemma 4.4 & Theorem 4.5). -/
inductive AlphaAB where
  -- Letter `a`.
  | a : AlphaAB
  -- Letter `b`.
  | b : AlphaAB
deriving DecidableEq, Repr

/-- Equivalence `AlphaAB ≃ Bool`, supplying `Fintype AlphaAB`. -/
def AlphaAB.equivBool : AlphaAB ≃ Bool where
  toFun | .a => false | .b => true
  invFun | false => .a | true => .b
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

/-- Finite-type instance for `AlphaAB`. -/
instance AlphaAB.instFintype : Fintype AlphaAB := Fintype.ofEquiv _ AlphaAB.equivBool.symm

/-- Equivalence `Ogden68.Alpha3 ≃ Fin 3`, supplying `Fintype Ogden68.Alpha3`. -/
def alpha3EquivFin3 : Ogden68.Alpha3 ≃ Fin 3 where
  toFun | .a => 0 | .b => 1 | .c => 2
  invFun | ⟨0, _⟩ => .a | ⟨1, _⟩ => .b | ⟨2, _⟩ => .c
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨n, hn⟩; match n, hn with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl

/-- Finite-type instance for `Ogden68.Alpha3`. -/
instance alpha3InstFintype : Fintype Ogden68.Alpha3 := Fintype.ofEquiv _ alpha3EquivFin3.symm

/-- Language `L₁ = {a^n b^n | n ≥ 0}`. -/
def langAnBn (w : List AlphaAB) : Prop :=
  ∃ n : ℕ, w = List.replicate n .a ++ List.replicate n .b

/-- Language `L₂ = {a^n b^{2n} | n ≥ 0}`. -/
def langAnB2n (w : List AlphaAB) : Prop :=
  ∃ n : ℕ, w = List.replicate n .a ++ List.replicate (2 * n) .b

/-- Union language `L = {a^n b^n | n ≥ 0} ∪ {a^n b^{2n} | n ≥ 0}` (Lemma 4.4). -/
def langAnBnUnionAnB2n (w : List AlphaAB) : Prop :=
  langAnBn w ∨ langAnB2n w

/-- Embedding `{a, b} ↪ {a, b, c}` (`Ogden68.Alpha3`). -/
def alphaABToAlpha3 : AlphaAB → Ogden68.Alpha3
  | .a => .a
  | .b => .b

/-- Copy-on-final PDA `P̂` over `Ogden68.Alpha3` built from a PDA `P` over `AlphaAB` (Lemma 4.4):
`inl` simulates `P`, `ε`-switches on final states to `inr`, and `inr` replicates `b`-transitions as
`c`-transitions and `ε`-transitions verbatim. -/
def copyFinalPDA {Q Γ : Type} (P : PDA Q AlphaAB Γ) : PDA (Q ⊕ Q) Ogden68.Alpha3 Γ where
  qI := Sum.inl P.qI
  trans τ :=
    (∃ τ₀ : PDATransition Q AlphaAB Γ, P.trans τ₀ ∧
        τ = ⟨Sum.inl τ₀.src, τ₀.top, τ₀.lbl.map alphaABToAlpha3, Sum.inl τ₀.dst, τ₀.op⟩) ∨
    (∃ (q : Q) (top : Option Γ), P.final q ∧
        τ = ⟨Sum.inl q, top, none, Sum.inr q, StackOp.stay top⟩) ∨
    (∃ τ₀ : PDATransition Q AlphaAB Γ, P.trans τ₀ ∧ τ₀.lbl = some .b ∧
        τ = ⟨Sum.inr τ₀.src, τ₀.top, some .c, Sum.inr τ₀.dst, τ₀.op⟩) ∨
    (∃ τ₀ : PDATransition Q AlphaAB Γ, P.trans τ₀ ∧ τ₀.lbl = none ∧
        τ = ⟨Sum.inr τ₀.src, τ₀.top, none, Sum.inr τ₀.dst, τ₀.op⟩)
  wf := by
    intro τ hτ; rcases hτ with ⟨τ₀, ht, rfl⟩ | ⟨_, top, _, rfl⟩ | ⟨τ₀, ht, _, rfl⟩ | ⟨τ₀, ht, _, rfl⟩
    · exact P.wf τ₀ ht
    · exact StackOp.compat_stay top
    · exact P.wf τ₀ ht
    · exact P.wf τ₀ ht
  final := Sum.elim P.final P.final

/-- **`Lemma 4.4` (`{a^n b^n} ∪ {a^n b^{2n}} ∉ HD-CFL`, GJLZ24):** No history-deterministic
pushdown automaton recognizes `L = {a^n b^n | n ≥ 0} ∪ {a^n b^{2n} | n ≥ 0}`. -/
theorem gjlz24_lemma_4_4 : ¬ IsHDCFL langAnBnUnionAnB2n := by
  rintro ⟨Q, Γ, hFQ, hDQ, hFG, hDG, P, ⟨r, hr⟩, hLP⟩; let Phat := copyFinalPDA P
  have hinr_back : ∀ ρ q s c_end, Phat.IsRunFrom (Sum.inr q, s) ρ c_end →
      ∃ q' ρ_b, c_end.1 = Sum.inr q' ∧ P.IsRunFrom (q, s) ρ_b (q', c_end.2) ∧
        (∃ m, runLabel ρ = List.replicate m .c ∧ runLabel ρ_b = List.replicate m .b) := by
    intro ρ; induction ρ with
    | nil =>
        intro q s c_end hrun; simp only [PDA.isRunFrom_nil] at hrun; subst hrun; exact ⟨q, [], rfl, rfl, 0, rfl, rfl⟩
    | cons τ ρ ih =>
        intro q s c_end ⟨c₁, hst, hrest⟩
        rcases hst.1 with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨τ₀, ht₀, hl₀, rfl⟩ | ⟨τ₀, ht₀, hl₀, rfl⟩
        · cases hst.2.1
        · cases hst.2.1
        · have hsrc : τ₀.src = q := Sum.inr.inj hst.2.1
          have hc1 : c₁ = (Sum.inr τ₀.dst, c₁.2) := Prod.ext (by simp [hst.2.2.2]) rfl
          rcases ih τ₀.dst c₁.2 c_end (hc1 ▸ hrest) with ⟨q', ρ_b, hq', hrb, m, hmc, hmb⟩
          have hst₀ : P.step (q, s) τ₀ (τ₀.dst, c₁.2) := ⟨ht₀, hsrc, hst.2.2.1, Prod.ext rfl (by simp [hst.2.2.2])⟩
          exact ⟨q', τ₀ :: ρ_b, hq', ⟨(τ₀.dst, c₁.2), hst₀, hrb⟩, m + 1,
            by simp [List.replicate_succ, hmc],
            by rw [runLabel_cons_some _ _ .b hl₀, List.replicate_succ, hmb]⟩
        · have hsrc : τ₀.src = q := Sum.inr.inj hst.2.1
          have hc1 : c₁ = (Sum.inr τ₀.dst, c₁.2) := Prod.ext (by simp [hst.2.2.2]) rfl
          rcases ih τ₀.dst c₁.2 c_end (hc1 ▸ hrest) with ⟨q', ρ_b, hq', hrb, m, hmc, hmb⟩
          have hst₀ : P.step (q, s) τ₀ (τ₀.dst, c₁.2) := ⟨ht₀, hsrc, hst.2.2.1, Prod.ext rfl (by simp [hst.2.2.2])⟩
          exact ⟨q', τ₀ :: ρ_b, hq', ⟨(τ₀.dst, c₁.2), hst₀, hrb⟩, m,
            by simpa using hmc, by simpa [runLabel_cons_none _ _ hl₀] using hmb⟩
  have hinl_back : ∀ ρ q s c_end, Phat.IsRunFrom (Sum.inl q, s) ρ c_end → Phat.final c_end.1 →
      (∃ ρ₀ c₀, P.IsRunFrom (q, s) ρ₀ c₀ ∧ P.final c₀.1 ∧
          runLabel ρ = (runLabel ρ₀).map alphaABToAlpha3) ∨
      (∃ ρ₁ q_f s_f ρ₂ q' s' m,
          P.IsRunFrom (q, s) ρ₁ (q_f, s_f) ∧ P.final q_f ∧
          P.IsRunFrom (q_f, s_f) ρ₂ (q', s') ∧ P.final q' ∧
          runLabel ρ₂ = List.replicate m .b ∧
          runLabel ρ = (runLabel ρ₁).map alphaABToAlpha3 ++ List.replicate m .c) := by
    intro ρ; induction ρ with
    | nil =>
        intro q s c_end hrun hfin; simp only [PDA.isRunFrom_nil] at hrun; subst hrun
        exact Or.inl ⟨[], (q, s), rfl, hfin, rfl⟩
    | cons τ ρ ih =>
        intro q s c_end ⟨c₁, hst, hrest⟩ hfin
        rcases hst.1 with ⟨τ₀, ht₀, rfl⟩ | ⟨q_f, top, hf, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
        · have hsrc : τ₀.src = q := Sum.inl.inj hst.2.1
          have hc1 : c₁ = (Sum.inl τ₀.dst, c₁.2) := Prod.ext (by simp [hst.2.2.2]) rfl
          have hst₀ : P.step (q, s) τ₀ (τ₀.dst, c₁.2) := ⟨ht₀, hsrc, hst.2.2.1, Prod.ext rfl (by simp [hst.2.2.2])⟩
          have hstep_lbl : optToList (τ₀.lbl.map alphaABToAlpha3) =
              (optToList τ₀.lbl).map alphaABToAlpha3 := by cases τ₀.lbl <;> rfl
          rcases ih τ₀.dst c₁.2 c_end (hc1 ▸ hrest) hfin with
            ⟨ρ₀, c₀, hr₀, hf₀, hl₀⟩ | ⟨ρ₁, q_f, s_f, ρ₂, q', s', m, hr₁, hff, hr₂, hfq', hlb, hlc⟩
          · exact Or.inl ⟨τ₀ :: ρ₀, c₀, ⟨_, hst₀, hr₀⟩, hf₀,
              by rw [runLabel_cons_eq, runLabel_cons_eq]; simp [hstep_lbl, hl₀]⟩
          · exact Or.inr ⟨τ₀ :: ρ₁, q_f, s_f, ρ₂, q', s', m, ⟨_, hst₀, hr₁⟩, hff, hr₂, hfq', hlb,
              by rw [runLabel_cons_eq, runLabel_cons_eq]; simp [hstep_lbl, hlc, List.append_assoc]⟩
        · have hqeq : q_f = q := Sum.inl.inj hst.2.1; subst hqeq
          have hs1 : c₁ = (Sum.inr q_f, s) := by
            have htop : top = s.head? := hst.2.2.1; subst htop
            have h1 := hst.2.2.2; simp only [StackOp.toPush_stay_append_tail] at h1; exact h1
          rcases hinr_back ρ q_f s c_end (hs1 ▸ hrest) with ⟨q', ρ_b, hq', hrb, m, hmc, hmb⟩
          have hfq' : P.final q' := by rw [hq'] at hfin; exact hfin
          exact Or.inr ⟨[], q_f, s, ρ_b, q', c_end.2, m, rfl, hf, hrb, hfq', hmb, by simpa using hmc⟩
        · cases hst.2.1
        · cases hst.2.1
  have hsound : ∀ w, Phat.Accepts w →
      (∃ n, w = List.replicate n .a ++ List.replicate n .b) ∨
      (∃ n, w = List.replicate n .a ++ List.replicate (2 * n) .b) ∨
      (∃ n, w = List.replicate n .a ++ List.replicate n .b ++ List.replicate n .c) := by
    rintro w ⟨ρ, c_end, hrun, rfl, hfin⟩
    rcases hinl_back ρ P.qI [] c_end hrun hfin with
      ⟨ρ₀, c₀, hr₀, hf₀, hl₀⟩ | ⟨ρ₁, q_f, s_f, ρ₂, q', s', m, hr₁, hff, hr₂, hfq', hlb, hlc⟩
    · have hmem : langAnBnUnionAnB2n (runLabel ρ₀) := (hLP _).mp ⟨ρ₀, c₀, hr₀, rfl, hf₀⟩
      rcases hmem with ⟨n, hn⟩ | ⟨n, hn⟩
      · left; exact ⟨n, by rw [hl₀, hn]; simp [alphaABToAlpha3]⟩
      · right; left; exact ⟨n, by rw [hl₀, hn]; simp [alphaABToAlpha3]⟩
    · have hmem1 : langAnBnUnionAnB2n (runLabel ρ₁) := (hLP _).mp ⟨ρ₁, (q_f, s_f), hr₁, rfl, hff⟩
      have hmem12 : langAnBnUnionAnB2n (runLabel ρ₁ ++ List.replicate m .b) :=
        (hLP _).mp ⟨ρ₁ ++ ρ₂, (q', s'), (PDA.isRunFrom_append _ _ _ _ _).mpr ⟨_, hr₁, hr₂⟩,
          by simp [hlb], hfq'⟩
      rcases hmem1 with ⟨n, hn⟩ | ⟨n, hn⟩
      · rcases hmem12 with ⟨k, hk⟩ | ⟨k, hk⟩
        · have ha := congrArg (List.count .a) (hn ▸ hk); have hb := congrArg (List.count .b) (hn ▸ hk)
          simp [List.count_replicate] at ha hb; have hm0 : m = 0 := by omega
          left; exact ⟨n, by rw [hlc, hn, hm0]; simp [alphaABToAlpha3]⟩
        · have ha := congrArg (List.count .a) (hn ▸ hk); have hb := congrArg (List.count .b) (hn ▸ hk)
          simp [List.count_replicate] at ha hb; have hmn : m = n := by omega
          right; right; exact ⟨n, by rw [hlc, hn, hmn]; simp [alphaABToAlpha3]⟩
      · rcases hmem12 with ⟨k, hk⟩ | ⟨k, hk⟩
        · have ha := congrArg (List.count .a) (hn ▸ hk); have hb := congrArg (List.count .b) (hn ▸ hk)
          simp [List.count_replicate] at ha hb; have hm0 : m = 0 := by omega
          right; left; exact ⟨n, by rw [hlc, hn, hm0]; simp [alphaABToAlpha3]⟩
        · have ha := congrArg (List.count .a) (hn ▸ hk); have hb := congrArg (List.count .b) (hn ▸ hk)
          simp [List.count_replicate] at ha hb; have hm0 : m = 0 := by omega
          right; left; exact ⟨n, by rw [hlc, hn, hm0]; simp [alphaABToAlpha3]⟩
  have hlift_inl : ∀ ρ c c', P.IsRunFrom c ρ c' →
      ∃ ρ', Phat.IsRunFrom (Sum.inl c.1, c.2) ρ' (Sum.inl c'.1, c'.2) ∧
        runLabel ρ' = (runLabel ρ).map alphaABToAlpha3 := by
    intro ρ; induction ρ with
    | nil => intro c c' h; simp only [PDA.isRunFrom_nil] at h; subst h; exact ⟨[], rfl, rfl⟩
    | cons τ ρ ih =>
        intro c c' ⟨c₁, hst, hrest⟩; rcases ih c₁ c' hrest with ⟨ρ', hr', hl'⟩
        let τ' : PDATransition (Q ⊕ Q) Ogden68.Alpha3 Γ :=
          ⟨Sum.inl τ.src, τ.top, τ.lbl.map alphaABToAlpha3, Sum.inl τ.dst, τ.op⟩
        have hst' : Phat.step (Sum.inl c.1, c.2) τ' (Sum.inl c₁.1, c₁.2) :=
          ⟨Or.inl ⟨τ, hst.1, rfl⟩, by simp [τ', hst.2.1], hst.2.2.1, by simp [τ', hst.2.2.2]⟩
        have hstep_lbl : optToList (τ.lbl.map alphaABToAlpha3) =
            (optToList τ.lbl).map alphaABToAlpha3 := by cases τ.lbl <;> rfl
        exact ⟨τ' :: ρ', ⟨_, hst', hr'⟩, by rw [runLabel_cons_eq, runLabel_cons_eq]; simp [τ', hstep_lbl, hl']⟩
  have hlift_inr : ∀ ρ c c' m, P.IsRunFrom c ρ c' → runLabel ρ = List.replicate m .b →
      ∃ ρ', Phat.IsRunFrom (Sum.inr c.1, c.2) ρ' (Sum.inr c'.1, c'.2) ∧
        runLabel ρ' = List.replicate m .c := by
    intro ρ; induction ρ with
    | nil =>
        intro c c' m h hl; simp only [PDA.isRunFrom_nil] at h; subst h
        have hm0 : m = 0 := by have := congrArg List.length hl; simp at this; omega
        subst hm0; exact ⟨[], rfl, rfl⟩
    | cons τ ρ ih =>
        intro c c' m ⟨c₁, hst, hrest⟩ hl; cases hτ : τ.lbl with
        | none =>
            have hl' : runLabel ρ = List.replicate m .b := by simpa [runLabel_cons_none _ _ hτ] using hl
            rcases ih c₁ c' m hrest hl' with ⟨ρ', hr', hlc⟩
            let τ' : PDATransition (Q ⊕ Q) Ogden68.Alpha3 Γ := ⟨Sum.inr τ.src, τ.top, none, Sum.inr τ.dst, τ.op⟩
            have hst' : Phat.step (Sum.inr c.1, c.2) τ' (Sum.inr c₁.1, c₁.2) :=
              ⟨Or.inr (Or.inr (Or.inr ⟨τ, hst.1, hτ, rfl⟩)),
                by simp [τ', hst.2.1], hst.2.2.1, by simp [τ', hst.2.2.2]⟩
            exact ⟨τ' :: ρ', ⟨_, hst', hr'⟩, by simpa [τ'] using hlc⟩
        | some s =>
            cases s with
            | a => rw [runLabel_cons_some _ _ .a hτ] at hl; cases m <;> simp [List.replicate_succ] at hl
            | b =>
                rw [runLabel_cons_some _ _ .b hτ] at hl; cases m with
                | zero => simp at hl
                | succ m' =>
                    simp only [List.replicate_succ, List.cons.injEq, true_and] at hl
                    rcases ih c₁ c' m' hrest hl with ⟨ρ', hr', hlc⟩
                    let τ' : PDATransition (Q ⊕ Q) Ogden68.Alpha3 Γ :=
                      ⟨Sum.inr τ.src, τ.top, some .c, Sum.inr τ.dst, τ.op⟩
                    have hst' : Phat.step (Sum.inr c.1, c.2) τ' (Sum.inr c₁.1, c₁.2) :=
                      ⟨Or.inr (Or.inr (Or.inl ⟨τ, hst.1, hτ, rfl⟩)),
                        by simp [τ', hst.2.1], hst.2.2.1, by simp [τ', hst.2.2.2]⟩
                    exact ⟨τ' :: ρ', ⟨_, hst', hr'⟩, by simp [τ', List.replicate_succ, hlc]⟩
  have hacc_abc : ∀ n : ℕ, Phat.Accepts (List.replicate n .a ++ List.replicate n .b ++ List.replicate n .c) := by
    intro n; have h1 : P.Accepts (List.replicate n .a ++ List.replicate n .b) := (hLP _).mpr (Or.inl ⟨n, rfl⟩)
    have h2 : P.Accepts (List.replicate n .a ++ List.replicate (2 * n) .b) := (hLP _).mpr (Or.inr ⟨n, rfl⟩)
    rcases hr _ h1 with ⟨ρ₁, c₁, hr₁, hf₁, hfol₁⟩; rcases hr _ h2 with ⟨ρ₂, c₂, hr₂, hf₂, hfol₂⟩
    have hpref_w : List.replicate n AlphaAB.a ++ List.replicate (2 * n) AlphaAB.b =
        (List.replicate n AlphaAB.a ++ List.replicate n AlphaAB.b) ++ List.replicate n AlphaAB.b := by
      simp only [List.append_assoc, ← List.replicate_add, show n + n = 2 * n by omega]
    rcases followsResolver_prefix hfol₁ (hpref_w ▸ hfol₂) with ⟨ρ_suf, hρ₂⟩
    rw [← hρ₂, PDA.IsRun, PDA.isRunFrom_append] at hr₂; rcases hr₂ with ⟨c₁', hr₁', hr_suf⟩
    have hc1eq : c₁' = c₁ := P.isRunFrom_unique_end hr₁' hr₁; subst c₁'
    have hl_suf : runLabel ρ_suf = List.replicate n .b := by
      have hlab2 := hfol₂.2.1; rw [← hρ₂, runLabel_append, hfol₁.2.1, hpref_w] at hlab2
      exact List.append_cancel_left hlab2
    rcases hlift_inl ρ₁ P.initConfig c₁ hr₁ with ⟨ρ₁', hr₁L, hl₁L⟩
    rcases hlift_inr ρ_suf c₁ c₂ n hr_suf hl_suf with ⟨ρ₂', hr₂L, hl₂L⟩
    let τ_sw : PDATransition (Q ⊕ Q) Ogden68.Alpha3 Γ :=
      ⟨Sum.inl c₁.1, c₁.2.head?, none, Sum.inr c₁.1, StackOp.stay c₁.2.head?⟩
    have hsw : Phat.step (Sum.inl c₁.1, c₁.2) τ_sw (Sum.inr c₁.1, c₁.2) :=
      ⟨Or.inr (Or.inl ⟨c₁.1, c₁.2.head?, hf₁, rfl⟩), rfl, rfl, by simp [τ_sw]⟩
    refine ⟨ρ₁' ++ τ_sw :: ρ₂', (Sum.inr c₂.1, c₂.2), ?_, ?_, hf₂⟩
    · rw [PDA.IsRun, PDA.isRunFrom_append]; exact ⟨(Sum.inl c₁.1, c₁.2), hr₁L, ⟨(Sum.inr c₁.1, c₁.2), hsw, hr₂L⟩⟩
    · simp [hl₁L, hfol₁.2.1, τ_sw, hl₂L, alphaABToAlpha3]
  have hOg : Ogden68.IsCFL Phat.Accepts :=
    isPDA_CFL_imp_ogden_isCFL
      ⟨Q ⊕ Q, Γ, inferInstance, inferInstance, hFG, hDG, Phat, fun _ => Iff.rfl⟩
  rcases Ogden68.isCFL_satisfiesBarHillel hOg with ⟨p, hp1, hpump⟩
  let z : List Ogden68.Alpha3 := List.replicate p .a ++ List.replicate p .b ++ List.replicate p .c
  rcases hpump z (hacc_abc p) (by simp [z]) with ⟨u, v, w, x, y, hzEq, hvx, _, hvwx, hiter⟩
  have h2 := hsound _ (hiter 2)
  have hcnt2_c : (u ++ repeatList 2 v ++ w ++ repeatList 2 x ++ y).count .c ≥ p := by
    have hzc : z.count .c = p := by simp [z, List.count_replicate]
    rw [← hzEq] at hzc; simp [repeatList, List.count_append] at hzc ⊢; omega
  have hmust_abc : ∃ m, u ++ repeatList 2 v ++ w ++ repeatList 2 x ++ y =
      List.replicate m .a ++ List.replicate m .b ++ List.replicate m .c := by
    rcases h2 with ⟨m, hm⟩ | ⟨m, hm⟩ | ⟨m, hm⟩
    · have hc : (u ++ repeatList 2 v ++ w ++ repeatList 2 x ++ y).count .c = 0 := by
        rw [hm]; simp [List.count_replicate]
      omega
    · have hc : (u ++ repeatList 2 v ++ w ++ repeatList 2 x ++ y).count .c = 0 := by
        rw [hm]; simp [List.count_replicate]
      omega
    · exact ⟨m, hm⟩
  rcases hmust_abc with ⟨m, hm⟩
  have hmiss : v.count .a + x.count .a = 0 ∨ v.count .c + x.count .c = 0 := by
    by_cases hu : u.length < p
    · right
      have hsub : u ++ (v ++ w ++ x) = z.take (u.length + (v.length + w.length + x.length)) := by
        have hlen : (u ++ v ++ w ++ x).length = u.length + (v.length + w.length + x.length) := by simp; omega
        have h1 : (u ++ v ++ w ++ x ++ y).take (u ++ v ++ w ++ x).length =
            z.take (u.length + (v.length + w.length + x.length)) := by rw [hzEq, hlen]
        rw [show u ++ v ++ w ++ x ++ y = (u ++ v ++ w ++ x) ++ y from rfl, List.take_left] at h1
        simpa only [List.append_assoc] using h1
      have hnc : (u ++ (v ++ w ++ x)).count .c = 0 := by
        rw [hsub]
        have hle : u.length + (v.length + w.length + x.length) ≤
            (List.replicate p Ogden68.Alpha3.a ++ List.replicate p Ogden68.Alpha3.b).length := by
          simp; omega
        rw [show z = (List.replicate p .a ++ List.replicate p .b) ++ List.replicate p .c from rfl,
          List.take_append_of_le_length hle]
        exact List.count_eq_zero.mpr (fun hm => by have := List.mem_of_mem_take hm; simp at this)
      simp [List.count_append] at hnc; omega
    · left
      have hsuf : v ++ w ++ x ++ y = z.drop u.length := by
        have := congrArg (List.drop u.length) hzEq; simpa [List.append_assoc] using this
      have hna : (v ++ w ++ x ++ y).count .a = 0 := by
        have hdrop_a : (List.replicate p Ogden68.Alpha3.a).drop u.length = [] := List.drop_eq_nil_of_le (by simp; omega)
        rw [hsuf, show z = List.replicate p .a ++ (List.replicate p .b ++ List.replicate p .c) by
          simp [z, List.append_assoc], List.drop_append, hdrop_a, List.nil_append]
        exact List.count_eq_zero.mpr (fun hm => by have := List.mem_of_mem_drop hm; simp at this)
      simp [List.count_append] at hna; omega
  have ha := congrArg (List.count .a) hm; have hc := congrArg (List.count .c) hm; have hlen := congrArg List.length hm
  simp [repeatList, List.count_append, List.count_replicate, List.length_append] at ha hc hlen
  have hza : z.count .a = p := by simp [z, List.count_replicate]
  have hzc : z.count .c = p := by simp [z, List.count_replicate]
  have hzl : z.length = 3 * p := by simp [z]; omega
  rw [← hzEq] at hza hzc hzl; simp [List.count_append, List.length_append] at hza hzc hzl
  rcases hmiss with hma | hmc <;> omega

/-- Explicit 7-state PDA showing `langAnBnUnionAnB2n ∈ CFL` (needed for Theorem 4.1). -/
theorem langAnBnUnionAnB2n_isPDA_CFL : IsPDA_CFL langAnBnUnionAnB2n := by
  let P3 : PDA (Fin 7) AlphaAB Unit := {
    qI := 0
    trans := fun τ =>
      (τ = ⟨0, none, none, 1, .keepBot⟩) ∨
      (τ = ⟨0, none, none, 3, .keepBot⟩) ∨
      (∃ top, τ = ⟨1, top, some .a, 1, StackOp.pushOn top ()⟩) ∨
      (τ = ⟨1, some (), some .b, 2, .pop⟩) ∨
      (τ = ⟨2, some (), some .b, 2, .pop⟩) ∨
      (τ = ⟨2, none, none, 6, .keepBot⟩) ∨
      (∃ top, τ = ⟨3, top, some .a, 3, StackOp.pushOn top ()⟩) ∨
      (τ = ⟨3, some (), some .b, 4, .rep ()⟩) ∨
      (τ = ⟨4, some (), some .b, 5, .pop⟩) ∨
      (τ = ⟨5, some (), some .b, 4, .rep ()⟩) ∨
      (τ = ⟨5, none, none, 6, .keepBot⟩)
    wf := by
      intro τ h; rcases h with rfl | rfl | ⟨top, rfl⟩ | rfl | rfl | rfl | ⟨top, rfl⟩ | rfl | rfl | rfl | rfl
      all_goals first | exact trivial | exact StackOp.compat_pushOn top ()
    final := fun q => q = 0 ∨ q = 6
  }
  refine ⟨Fin 7, Unit, inferInstance, inferInstance, inferInstance, inferInstance, P3, ?_⟩
  have hs2 : ∀ ρ k c_end, P3.IsRunFrom (2, List.replicate k ()) ρ c_end →
      P3.final c_end.1 → runLabel ρ = List.replicate k .b := by
    intro ρ; induction ρ with
    | nil => intro k c_end h hf; simp only [PDA.isRunFrom_nil] at h; subst h; simp [P3] at hf
    | cons τ ρ ih =>
        intro k c_end ⟨c₁, hst, hrest⟩ hf
        rcases hst.1 with rfl | rfl | ⟨_, rfl⟩ | rfl | rfl | rfl | ⟨_, rfl⟩ | rfl | rfl | rfl | rfl
        all_goals try (have h := hst.2.1; simp at h)
        · cases k with
          | zero => have h := hst.2.2.1; simp at h
          | succ k' =>
              have hc1 : c₁ = (2, List.replicate k' ()) := by
                simpa [List.replicate_succ, StackOp.toPush] using hst.2.2.2
              simp [List.replicate_succ, ih k' c_end (hc1 ▸ hrest) hf]
        · cases k with
          | succ k' => have h := hst.2.2.1; simp [List.replicate_succ] at h
          | zero =>
              have hc1 : c₁ = (6, []) := by simpa [StackOp.toPush] using hst.2.2.2
              cases ρ with
              | nil => rfl
              | cons τ' _ =>
                  rcases hrest with ⟨_, hst', _⟩; have h6 : τ'.src = 6 := by rw [hst'.2.1, hc1]
                  rcases hst'.1 with rfl | rfl | ⟨_, rfl⟩ | rfl | rfl | rfl | ⟨_, rfl⟩ | rfl | rfl | rfl | rfl
                  all_goals simp at h6
  have hs1 : ∀ ρ k c_end, P3.IsRunFrom (1, List.replicate k ()) ρ c_end →
      P3.final c_end.1 → ∃ n, runLabel ρ = List.replicate n .a ++ List.replicate (k + n) .b := by
    intro ρ; induction ρ with
    | nil => intro k c_end h hf; simp only [PDA.isRunFrom_nil] at h; subst h; simp [P3] at hf
    | cons τ ρ ih =>
        intro k c_end ⟨c₁, hst, hrest⟩ hf
        rcases hst.1 with rfl | rfl | ⟨top, rfl⟩ | rfl | rfl | rfl | ⟨_, rfl⟩ | rfl | rfl | rfl | rfl
        all_goals try (have h := hst.2.1; simp at h)
        · have hc1 : c₁ = (1, List.replicate (k + 1) ()) := by
            have htop : top = (List.replicate k ()).head? := hst.2.2.1; subst htop
            have h1 := hst.2.2.2; simp only [StackOp.toPush_pushOn_append_tail] at h1
            simpa [List.replicate_succ] using h1
          rcases ih (k + 1) c_end (hc1 ▸ hrest) hf with ⟨n, hn⟩
          exact ⟨n + 1, by simp [List.replicate_succ, hn, show k + 1 + n = k + (n + 1) by omega]⟩
        · cases k with
          | zero => have h := hst.2.2.1; simp at h
          | succ k' =>
              have hc1 : c₁ = (2, List.replicate k' ()) := by
                simpa [List.replicate_succ, StackOp.toPush] using hst.2.2.2
              exact ⟨0, by simp [List.replicate_succ, hs2 ρ k' c_end (hc1 ▸ hrest) hf]⟩
  have hs45 : ∀ ρ,
      (∀ k c_end, P3.IsRunFrom (4, List.replicate (k + 1) ()) ρ c_end →
        P3.final c_end.1 → runLabel ρ = List.replicate (2 * k + 1) .b) ∧
      (∀ k c_end, P3.IsRunFrom (5, List.replicate k ()) ρ c_end →
        P3.final c_end.1 → runLabel ρ = List.replicate (2 * k) .b) := by
    intro ρ; induction ρ with
    | nil =>
        refine ⟨fun k c_end h hf => ?_, fun k c_end h hf => ?_⟩ <;>
        (simp only [PDA.isRunFrom_nil] at h; subst h; simp [P3] at hf)
    | cons τ ρ ih =>
        refine ⟨?_, ?_⟩
        · intro k c_end ⟨c₁, hst, hrest⟩ hf
          rcases hst.1 with rfl | rfl | ⟨_, rfl⟩ | rfl | rfl | rfl | ⟨_, rfl⟩ | rfl | rfl | rfl | rfl
          all_goals try (have h := hst.2.1; simp at h)
          have hc1 : c₁ = (5, List.replicate k ()) := by simpa [List.replicate_succ, StackOp.toPush] using hst.2.2.2
          simp [List.replicate_succ, ih.2 k c_end (hc1 ▸ hrest) hf]
        · intro k c_end ⟨c₁, hst, hrest⟩ hf
          rcases hst.1 with rfl | rfl | ⟨_, rfl⟩ | rfl | rfl | rfl | ⟨_, rfl⟩ | rfl | rfl | rfl | rfl
          all_goals try (have h := hst.2.1; simp at h)
          · cases k with
            | zero => have h := hst.2.2.1; simp at h
            | succ k' =>
                have hc1 : c₁ = (4, List.replicate (k' + 1) ()) := by
                  simpa [List.replicate_succ, StackOp.toPush] using hst.2.2.2
                have h2 := ih.1 k' c_end (hc1 ▸ hrest) hf
                simp [show 2 * (k' + 1) = (2 * k' + 1) + 1 by omega, List.replicate_succ, h2]
          · cases k with
            | succ k' => have h := hst.2.2.1; simp [List.replicate_succ] at h
            | zero =>
                have hc1 : c₁ = (6, []) := by simpa [StackOp.toPush] using hst.2.2.2
                cases ρ with
                | nil => rfl
                | cons τ' _ =>
                    rcases hrest with ⟨_, hst', _⟩; have h6 : τ'.src = 6 := by rw [hst'.2.1, hc1]
                    rcases hst'.1 with rfl | rfl | ⟨_, rfl⟩ | rfl | rfl | rfl | ⟨_, rfl⟩ | rfl | rfl | rfl | rfl
                    all_goals simp at h6
  have hs3 : ∀ ρ k c_end, P3.IsRunFrom (3, List.replicate k ()) ρ c_end →
      P3.final c_end.1 →
      ∃ n, runLabel ρ = List.replicate n .a ++ List.replicate (2 * (k + n)) .b := by
    intro ρ; induction ρ with
    | nil => intro k c_end h hf; simp only [PDA.isRunFrom_nil] at h; subst h; simp [P3] at hf
    | cons τ ρ ih =>
        intro k c_end ⟨c₁, hst, hrest⟩ hf
        rcases hst.1 with rfl | rfl | ⟨_, rfl⟩ | rfl | rfl | rfl | ⟨top, rfl⟩ | rfl | rfl | rfl | rfl
        all_goals try (have h := hst.2.1; simp at h)
        · have hc1 : c₁ = (3, List.replicate (k + 1) ()) := by
            have htop : top = (List.replicate k ()).head? := hst.2.2.1; subst htop
            have h1 := hst.2.2.2; simp only [StackOp.toPush_pushOn_append_tail] at h1
            simpa [List.replicate_succ] using h1
          rcases ih (k + 1) c_end (hc1 ▸ hrest) hf with ⟨n, hn⟩
          exact ⟨n + 1, by simp [List.replicate_succ, hn, show k + 1 + n = k + (n + 1) by omega]⟩
        · cases k with
          | zero => have h := hst.2.2.1; simp at h
          | succ k' =>
              have hc1 : c₁ = (4, List.replicate (k' + 1) ()) := by
                simpa [List.replicate_succ, StackOp.toPush] using hst.2.2.2
              have h4 := (hs45 ρ).1 k' c_end (hc1 ▸ hrest) hf
              exact ⟨0, by
                simp [show 2 * (k' + 1 + 0) = (2 * k' + 1) + 1 by omega,
                  List.replicate_succ, h4]⟩
  have hrun_push : ∀ (q : Fin 7) (hq : q = 1 ∨ q = 3) (n : ℕ) (s : List Unit),
      ∃ ρ, P3.IsRunFrom (q, s) ρ (q, List.replicate n () ++ s) ∧
        runLabel ρ = List.replicate n .a := by
    intro q hq n; induction n with
    | zero => intro s; exact ⟨[], rfl, rfl⟩
    | succ n ih =>
        intro s; let τ : PDATransition (Fin 7) AlphaAB Unit := ⟨q, s.head?, some .a, q, StackOp.pushOn s.head? ()⟩
        have htr : P3.trans τ := by
          rcases hq with rfl | rfl
          · exact Or.inr (Or.inr (Or.inl ⟨s.head?, rfl⟩))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨s.head?, rfl⟩))))))
        rcases ih (() :: s) with ⟨ρ, hr, hl⟩
        have hrep : List.replicate n () ++ () :: s = List.replicate (n + 1) () ++ s := by
          rw [List.replicate_succ']; simp [List.append_assoc]
        exact ⟨τ :: ρ, ⟨(q, () :: s), ⟨htr, rfl, rfl, by simp [τ]⟩, hrep ▸ hr⟩, by simp [τ, List.replicate_succ, hl]⟩
  have hrun_pop1 : ∀ k, ∃ ρ, P3.IsRunFrom (2, List.replicate k ()) ρ (6, []) ∧ runLabel ρ = List.replicate k .b := by
    intro k; induction k with
    | zero =>
        exact ⟨[⟨2, none, none, 6, .keepBot⟩],
          (PDA.isRunFrom_singleton _ _ _ _).mpr
            ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), rfl, rfl, rfl⟩, rfl⟩
    | succ k ih =>
        rcases ih with ⟨ρ, hr, hl⟩
        exact ⟨⟨2, some (), some .b, 2, .pop⟩ :: ρ,
          ⟨(2, List.replicate k ()), ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
            rfl, by simp [List.replicate_succ], by simp [List.replicate_succ, StackOp.toPush]⟩, hr⟩,
          by simp [List.replicate_succ, hl]⟩
  have hrun_pop2 : ∀ k, ∃ ρ, P3.IsRunFrom (5, List.replicate k ()) ρ (6, []) ∧
      runLabel ρ = List.replicate (2 * k) .b := by
    intro k; induction k with
    | zero =>
        exact ⟨[⟨5, none, none, 6, .keepBot⟩],
          (PDA.isRunFrom_singleton _ _ _ _).mpr
            ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inr rfl))))))))), rfl, rfl, rfl⟩, rfl⟩
    | succ k ih =>
        rcases ih with ⟨ρ, hr, hl⟩
        have hs1' : P3.step (5, List.replicate (k + 1) ()) ⟨5, some (), some .b, 4, .rep ()⟩
            (4, List.replicate (k + 1) ()) :=
          ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inl rfl))))))))), rfl, by simp [List.replicate_succ],
            by simp [List.replicate_succ, StackOp.toPush]⟩
        have hs2' : P3.step (4, List.replicate (k + 1) ()) ⟨4, some (), some .b, 5, .pop⟩
            (5, List.replicate k ()) :=
          ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))),
            rfl, by simp [List.replicate_succ], by simp [List.replicate_succ, StackOp.toPush]⟩
        exact ⟨⟨5, some (), some .b, 4, .rep ()⟩ :: ⟨4, some (), some .b, 5, .pop⟩ :: ρ,
          ⟨_, hs1', ⟨_, hs2', hr⟩⟩,
          by simp [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, List.replicate_succ, hl]⟩
  intro w; constructor
  · rintro ⟨ρ, c_end, hr, rfl, hf⟩; cases ρ with
    | nil => left; exact ⟨0, rfl⟩
    | cons τ ρ =>
        rcases hr with ⟨c₁, hst, hrest⟩
        rcases hst.1 with rfl | rfl | ⟨_, rfl⟩ | rfl | rfl | rfl | ⟨_, rfl⟩ | rfl | rfl | rfl | rfl
        all_goals try (have h := hst.2.1; simp [PDA.initConfig, P3] at h)
        · have hc1 : c₁ = (1, List.replicate 0 ()) := by
            simpa [PDA.initConfig, StackOp.toPush] using hst.2.2.2
          rcases hs1 ρ 0 c_end (hc1 ▸ hrest) hf with ⟨n, hn⟩; left; exact ⟨n, by simpa using hn⟩
        · have hc1 : c₁ = (3, List.replicate 0 ()) := by
            simpa [PDA.initConfig, StackOp.toPush] using hst.2.2.2
          rcases hs3 ρ 0 c_end (hc1 ▸ hrest) hf with ⟨n, hn⟩; right; exact ⟨n, by simpa using hn⟩
  · rintro (⟨n, rfl⟩ | ⟨n, rfl⟩)
    · cases n with
      | zero => exact ⟨[], (0, []), rfl, rfl, Or.inl rfl⟩
      | succ n' =>
          rcases hrun_push 1 (Or.inl rfl) (n' + 1) [] with ⟨ρa, hra, hla⟩; rcases hrun_pop1 n' with ⟨ρb, hrb, hlb⟩
          have h01 : P3.step (0, []) ⟨0, none, none, 1, .keepBot⟩ (1, []) := ⟨Or.inl rfl, rfl, rfl, rfl⟩
          have h12 : P3.step (1, List.replicate (n' + 1) ()) ⟨1, some (), some .b, 2, .pop⟩
              (2, List.replicate n' ()) :=
            ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), rfl, by simp [List.replicate_succ],
              by simp [List.replicate_succ, StackOp.toPush]⟩
          refine ⟨⟨0, none, none, 1, .keepBot⟩ :: (ρa ++ ⟨1, some (), some .b, 2, .pop⟩ :: ρb),
            (6, []), ⟨(1, []), h01, (PDA.isRunFrom_append _ _ _ _ _).mpr
              ⟨_, by simpa using hra, ⟨_, h12, hrb⟩⟩⟩, ?_, Or.inr rfl⟩
          simp [hla, hlb, List.replicate_succ]
    · cases n with
      | zero => exact ⟨[], (0, []), rfl, rfl, Or.inl rfl⟩
      | succ n' =>
          rcases hrun_push 3 (Or.inr rfl) (n' + 1) [] with ⟨ρa, hra, hla⟩; rcases hrun_pop2 n' with ⟨ρb, hrb, hlb⟩
          have h03 : P3.step (0, []) ⟨0, none, none, 3, .keepBot⟩ (3, []) := ⟨Or.inr (Or.inl rfl), rfl, rfl, rfl⟩
          have h34 : P3.step (3, List.replicate (n' + 1) ()) ⟨3, some (), some .b, 4, .rep ()⟩
              (4, List.replicate (n' + 1) ()) :=
            ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))),
              rfl, by simp [List.replicate_succ], by simp [List.replicate_succ, StackOp.toPush]⟩
          have h45 : P3.step (4, List.replicate (n' + 1) ()) ⟨4, some (), some .b, 5, .pop⟩
              (5, List.replicate n' ()) :=
            ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))),
              rfl, by simp [List.replicate_succ], by simp [List.replicate_succ, StackOp.toPush]⟩
          refine ⟨⟨0, none, none, 3, .keepBot⟩ ::
              (ρa ++ ⟨3, some (), some .b, 4, .rep ()⟩ :: ⟨4, some (), some .b, 5, .pop⟩ :: ρb),
            (6, []), ⟨(3, []), h03, (PDA.isRunFrom_append _ _ _ _ _).mpr
              ⟨_, by simpa using hra, ⟨_, h34, ⟨_, h45, hrb⟩⟩⟩⟩, ?_, Or.inr rfl⟩
          simp [hla, hlb, show 2 * (n' + 1) = 2 * n' + 1 + 1 by omega, List.replicate_succ]

/-- `B₂ ∉ DCFL`, immediate from closure of `DCFL` under complementation and `Lemma 4.3`. -/
theorem langB2_not_dcfl : ¬ IsDCFL langB2 := by
  intro hdcfl; have hc : IsDCFL (fun w => ¬ langB2 w) := isDCFL_compl hdcfl
  exact gjlz24_lemma_4_3 (gjlz24_lemma_3_1_hdcfl_subset_cfl (gjlz24_lemma_3_1_dcfl_subset_hdcfl hc))

/-- **`Theorem 4.1` (`DCFL ⊊ HD-CFL ⊊ CFL`, GJLZ24):** Strict expressiveness hierarchy:
every deterministic context-free language is history-deterministic (`Lemma 3.1`), every
history-deterministic context-free language is context-free, `B₂ ∈ HD-CFL \ DCFL`
(`Lemmas 4.2–4.3`), and `{a^n b^n} ∪ {a^n b^{2n}} ∈ CFL \ HD-CFL` (`Lemma 4.4`). -/
theorem gjlz24_theorem_4_1 :
    (∀ {α : Type} [Fintype α] [DecidableEq α] {L : List α → Prop}, IsDCFL L → IsHDCFL L) ∧
    (∀ {α : Type} {L : List α → Prop}, IsHDCFL L → IsPDA_CFL L) ∧
    (IsHDCFL langB2 ∧ ¬ IsDCFL langB2) ∧
    (IsPDA_CFL langAnBnUnionAnB2n ∧ ¬ IsHDCFL langAnBnUnionAnB2n) :=
  ⟨fun h => gjlz24_lemma_3_1_dcfl_subset_hdcfl h,
   fun h => gjlz24_lemma_3_1_hdcfl_subset_cfl h,
   ⟨gjlz24_lemma_4_2, langB2_not_dcfl⟩,
   ⟨langAnBnUnionAnB2n_isPDA_CFL, gjlz24_lemma_4_4⟩⟩

/-! ## Section 3: Unambiguous Almost-Looping CFGs (`Lemma 4.6`) and Inherent Ambiguity (`Lemma 4.7`, `Theorem 4.5`) -/

/-- Whether nonterminal `A` occurs at some internal node of raw parse tree `t`. -/
def rawTreeHasNT {N T : Type} (A : N) : Ogden68.RawTree N T → Prop
  | .leaf _ => False
  | .node B cs => B = A ∨ rawTreeHasNTList A cs
where
  -- Child-list helper for `rawTreeHasNT`.
  rawTreeHasNTList {N T : Type} (A : N) : List (Ogden68.RawTree N T) → Prop
    | [] => False
    | c :: cs => rawTreeHasNT A c ∨ rawTreeHasNTList A cs

/-- Unfolding lemma for `rawTreeHasNT.rawTreeHasNTList`. -/
theorem rawTreeHasNTList_iff {N T : Type} (A : N) (cs : List (Ogden68.RawTree N T)) :
    rawTreeHasNT.rawTreeHasNTList A cs ↔ ∃ c ∈ cs, rawTreeHasNT A c := by
  induction cs with
  | nil => simp [rawTreeHasNT.rawTreeHasNTList]
  | cons c cs ih => simp only [rawTreeHasNT.rawTreeHasNTList, ih, List.mem_cons, exists_eq_or_imp]

/-- Node unfolding lemma for `rawTreeHasNT`. -/
theorem rawTreeHasNT_node {N T : Type} (A B : N) (cs : List (Ogden68.RawTree N T)) :
    rawTreeHasNT A (.node B cs) ↔ B = A ∨ ∃ c ∈ cs, rawTreeHasNT A c := by
  simp only [rawTreeHasNT, rawTreeHasNTList_iff]

/-- Exact number of internal nodes labeled `A` in raw parse tree `t`. -/
def rawTreeCountNT {N T : Type} [DecidableEq N] (A : N) : Ogden68.RawTree N T → ℕ
  | .leaf _ => 0
  | .node B cs => (if B = A then 1 else 0) + (cs.map (rawTreeCountNT A)).sum

/-- Total number of internal nodes in a raw parse tree. -/
def rawTreeNodeCount {N T : Type} : Ogden68.RawTree N T → ℕ
  | .leaf _ => 0
  | .node _ cs => 1 + (cs.map rawTreeNodeCount).sum

/-- Whether nonterminal `A` occurs at some internal node of context `c` (outside the hole). -/
def rawCtxHasNT {N T : Type} (A : N) : Ogden68.RawCtx N T → Prop
  | .hole => False
  | .step B l sub r => B = A ∨ (∃ t ∈ l, rawTreeHasNT A t) ∨ rawCtxHasNT A sub ∨ (∃ t ∈ r, rawTreeHasNT A t)

/-- `rawTreeHasNT` across `RawCtx.plug`. -/
theorem rawTreeHasNT_plug {N T : Type} (A : N) (c : Ogden68.RawCtx N T) (t : Ogden68.RawTree N T) :
    rawTreeHasNT A (c.plug t) ↔ rawCtxHasNT A c ∨ rawTreeHasNT A t := by
  induction c with
  | hole => simp [Ogden68.RawCtx.plug, rawCtxHasNT]
  | step B l sub r ih =>
      simp only [Ogden68.RawCtx.plug, rawTreeHasNT_node, rawCtxHasNT, List.mem_append, List.mem_cons]; constructor
      · rintro (rfl | ⟨x, hx | rfl | hx, hnt⟩)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr (Or.inl ⟨x, hx, hnt⟩))
        · rcases ih.mp hnt with hc | ht
          · exact Or.inl (Or.inr (Or.inr (Or.inl hc)))
          · exact Or.inr ht
        · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨x, hx, hnt⟩)))
      · rintro ((rfl | ⟨x, hx, hnt⟩ | hc | ⟨x, hx, hnt⟩) | ht)
        · exact Or.inl rfl
        · exact Or.inr ⟨x, Or.inl hx, hnt⟩
        · exact Or.inr ⟨sub.plug t, Or.inr (Or.inl rfl), ih.mpr (Or.inl hc)⟩
        · exact Or.inr ⟨x, Or.inr (Or.inr hx), hnt⟩
        · exact Or.inr ⟨sub.plug t, Or.inr (Or.inl rfl), ih.mpr (Or.inr ht)⟩

/-- `rawCtxHasNT` across `RawCtx.comp`. -/
theorem rawCtxHasNT_comp {N T : Type} (A : N) (c₁ c₂ : Ogden68.RawCtx N T) :
    rawCtxHasNT A (c₁.comp c₂) ↔ rawCtxHasNT A c₁ ∨ rawCtxHasNT A c₂ := by
  induction c₁ with
  | hole => simp [Ogden68.RawCtx.comp, rawCtxHasNT]
  | step B l sub r ih =>
      simp only [Ogden68.RawCtx.comp, rawCtxHasNT, ih]; constructor
      · rintro (h | h | (h | h) | h)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr (Or.inl h))
        · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr h
        · exact Or.inl (Or.inr (Or.inr (Or.inr h)))
      · rintro ((h | h | h | h) | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr h))
        · exact Or.inr (Or.inr (Or.inl (Or.inr h)))

/-- `rawCtxHasNT` across `RawCtx.iter i`: for `i ≥ 1`, identical to `rawCtxHasNT A c`. -/
theorem rawCtxHasNT_iter {N T : Type} (A : N) (c : Ogden68.RawCtx N T) (i : ℕ) :
    rawCtxHasNT A (c.iter i) ↔ (1 ≤ i ∧ rawCtxHasNT A c) := by
  induction i with
  | zero => simp [Ogden68.RawCtx.iter, rawCtxHasNT]
  | succ k ih =>
      rw [Ogden68.RawCtx.iter, rawCtxHasNT_comp, ih]; constructor
      · rintro (hc | ⟨_, hc⟩) <;> exact ⟨Nat.succ_pos _, hc⟩
      · rintro ⟨_, hc⟩; exact Or.inl hc

/-- Strict node-count monotonicity for plugging into any non-hole context. -/
theorem rawTreeNodeCount_plug_ge {N T : Type} (c : Ogden68.RawCtx N T) (t : Ogden68.RawTree N T) :
    rawTreeNodeCount t ≤ rawTreeNodeCount (c.plug t) := by
  induction c with
  | hole => exact le_refl _
  | step B l sub r ih =>
      simp only [Ogden68.RawCtx.plug, rawTreeNodeCount, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
      omega

/-- Strict node-count increase when plugging into a non-hole context. -/
theorem rawTreeNodeCount_plug_gt {N T : Type} {c : Ogden68.RawCtx N T} (hne : c ≠ .hole)
    (t : Ogden68.RawTree N T) :
    rawTreeNodeCount t < rawTreeNodeCount (c.plug t) := by
  cases c with
  | hole => exact absurd rfl hne
  | step B l sub r =>
      have hge := rawTreeNodeCount_plug_ge sub t
      simp only [Ogden68.RawCtx.plug, rawTreeNodeCount, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
      omega

/-- Every occurrence of nonterminal `A` in `t` yields a one-hole context decomposition
`c.plug sub = t` with `sub.rootSym = .nt A`. -/
theorem rawTreeHasNT_exists_ctx {N T : Type} {t : Ogden68.RawTree N T} {A : N}
    (h : rawTreeHasNT A t) :
    ∃ (c : Ogden68.RawCtx N T) (sub : Ogden68.RawTree N T),
      c.plug sub = t ∧ sub.rootSym = .nt A := by
  refine Ogden68.RawTree.ind (P := fun t => rawTreeHasNT A t →
      ∃ (c : Ogden68.RawCtx N T) (sub : Ogden68.RawTree N T),
        c.plug sub = t ∧ sub.rootSym = .nt A) ?_ ?_ t h
  · intro a ha; cases ha
  · intro B cs ih hnt; rw [rawTreeHasNT_node] at hnt; rcases hnt with rfl | ⟨x, hx, hxa⟩
    · exact ⟨.hole, .node B cs, rfl, rfl⟩
    · rcases List.append_of_mem hx with ⟨l, r, rfl⟩; rcases ih x hx hxa with ⟨subc, sub, hplug, hroot⟩
      exact ⟨.step B l subc r, sub, by simp [Ogden68.RawCtx.plug, hplug], hroot⟩

/-- If `rawTreeCountNT A (.node A cs) > 1`, then `A` occurs in some proper child of the root. -/
theorem rawTreeCountNT_gt_one_imp_child_hasNT {N T : Type} [DecidableEq N] {A : N}
    {cs : List (Ogden68.RawTree N T)} (hgt : 1 < rawTreeCountNT A (.node A cs)) :
    ∃ c ∈ cs, rawTreeHasNT A c := by
  have hsum : 0 < (cs.map (rawTreeCountNT A)).sum := by simp only [rawTreeCountNT, ↓reduceIte] at hgt; omega
  have hpos : ∃ c ∈ cs, 0 < rawTreeCountNT A c := by
    clear hgt; induction cs with
    | nil => simp at hsum
    | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons] at hsum; by_cases hx : 0 < rawTreeCountNT A x
        · exact ⟨x, List.mem_cons_self, hx⟩
        · rcases ih (by omega) with ⟨y, hy, hpy⟩; exact ⟨y, List.mem_cons_of_mem _ hy, hpy⟩
  rcases hpos with ⟨c, hc, hpc⟩
  have hnt : ∀ t : Ogden68.RawTree N T, 0 < rawTreeCountNT A t → rawTreeHasNT A t := by
    intro t; refine Ogden68.RawTree.ind (P := fun t => 0 < rawTreeCountNT A t → rawTreeHasNT A t) ?_ ?_ t
    · intro a h; simp [rawTreeCountNT] at h
    · intro B bs ih h; simp only [rawTreeCountNT] at h; by_cases hBA : B = A
      · exact (rawTreeHasNT_node A B bs).mpr (Or.inl hBA)
      · simp only [hBA, ↓reduceIte, Nat.zero_add] at h
        have hex : ∃ b ∈ bs, 0 < rawTreeCountNT A b := by
          clear ih hBA; induction bs with
          | nil => simp at h
          | cons u us ihu =>
              simp only [List.map_cons, List.sum_cons] at h; by_cases hu : 0 < rawTreeCountNT A u
              · exact ⟨u, List.mem_cons_self, hu⟩
              · rcases ihu (by omega) with ⟨v, hv, hpv⟩; exact ⟨v, List.mem_cons_of_mem _ hv, hpv⟩
        rcases hex with ⟨b, hb, hpb⟩; exact (rawTreeHasNT_node A B bs).mpr (Or.inr ⟨b, hb, ih b hb hpb⟩)
  exact ⟨c, hc, hnt c hpc⟩

/-- A nonterminal `A` is useful in `G` if it occurs in some complete valid parse tree of `G`. -/
def UsefulNT {N T : Type} (G : Ogden68.OgdenCFG N T) (A : N) : Prop :=
  ∃ t : Ogden68.ParseTree G, rawTreeHasNT A t.tree

/-- Loop set `D(G) = {A ∈ N | A ⇒* xAy, xy ≠ ε}` (Section 4, before Lemma 4.6). -/
def InLoopSet {N T : Type} (G : Ogden68.OgdenCFG N T) (A : N) : Prop :=
  ∃ c : Ogden68.RawCtx N T, c.Valid G (.nt A) ∧ c.rootSym (.nt A) = .nt A ∧
    c.leftYield ++ c.rightYield ≠ []

/-- Almost-looping CFG (Section 4, before Lemma 4.6): (1) reduced (every variable is useful when
`L(G) ≠ ∅`, and `rules = []` when `L(G) = ∅`), (2) every `A ≠ S` lies in `D(G)`, and (3) either
`S ∈ D(G)` or `S` occurs at most once in every valid parse tree of `G`. -/
def IsAlmostLooping {N T : Type} [DecidableEq N] (G : Ogden68.OgdenCFG N T) : Prop :=
  ((∀ A : N, (∃ w, Ogden68.Lang G w) → UsefulNT G A) ∧ ((¬ ∃ w, Ogden68.Lang G w) → G.rules = [])) ∧
  (∀ A : N, A ≠ G.start → InLoopSet G A) ∧
  (InLoopSet G G.start ∨ ∀ t : Ogden68.ParseTree G, rawTreeCountNT G.start t.tree ≤ 1)

/-- Maps nonterminals in a grammar symbol via `f : N₁ → N₂`. -/
def mapSymNT {N₁ N₂ T : Type} (f : N₁ → N₂) : Ogden68.Sym N₁ T → Ogden68.Sym N₂ T
  | .nt A => .nt (f A)
  | .tm a => .tm a

/-- Maps nonterminals in a `RawTree` via `f : N₁ → N₂`. -/
def mapTreeNT {N₁ N₂ T : Type} (f : N₁ → N₂) : Ogden68.RawTree N₁ T → Ogden68.RawTree N₂ T
  | .leaf a => .leaf a
  | .node A cs => .node (f A) (cs.map (mapTreeNT f))

/-- `mapTreeNT` preserves `rootSym` up to `mapSymNT`. -/
theorem mapTreeNT_rootSym {N₁ N₂ T : Type} (f : N₁ → N₂) (t : Ogden68.RawTree N₁ T) :
    (mapTreeNT f t).rootSym = mapSymNT f t.rootSym := by
  cases t <;> simp [mapTreeNT, mapSymNT, Ogden68.RawTree.rootSym]

/-- `mapTreeNT` preserves terminal yield. -/
theorem mapTreeNT_yield {N₁ N₂ T : Type} (f : N₁ → N₂) (t : Ogden68.RawTree N₁ T) :
    (mapTreeNT f t).yield = t.yield := by
  refine Ogden68.RawTree.ind (P := fun t => (mapTreeNT f t).yield = t.yield) ?_ ?_ t
  · intro _; simp [mapTreeNT, Ogden68.RawTree.yield]
  · intro A cs ih; simp only [mapTreeNT, Ogden68.RawTree.yield, List.map_map]; congr 1
    have haux : ∀ xs : List (Ogden68.RawTree N₁ T), (∀ x ∈ xs, (mapTreeNT f x).yield = x.yield) →
        xs.map (Ogden68.RawTree.yield ∘ mapTreeNT f) = xs.map Ogden68.RawTree.yield := by
      intro xs hxs; induction xs with
      | nil => rfl
      | cons u us ihu =>
          simp [Function.comp_apply, hxs u List.mem_cons_self,
            ihu (fun v hv => hxs v (List.mem_cons_of_mem _ hv))]
    exact haux cs ih

/-- Helper: in any reduced unambiguous grammar, a non-looping nonterminal `B ∉ D(G)` admits no
non-hole valid self-context `c : B →* B`. -/
private theorem no_nonhole_self_ctx_of_not_inLoopSet {N T : Type} {G : Ogden68.OgdenCFG N T}
    (hunamb : Ogden68.IsUnambiguous G) {B : N} (huse : UsefulNT G B) (hnot : ¬ InLoopSet G B)
    (c : Ogden68.RawCtx N T) (hcv : c.Valid G (.nt B)) (hcr : c.rootSym (.nt B) = .nt B) :
    c = .hole := by
  by_contra hne
  have hxy : c.leftYield ++ c.rightYield = [] := by by_contra hne_xy; exact hnot ⟨c, hcv, hcr, hne_xy⟩
  have hl : c.leftYield = [] := (List.append_eq_nil_iff.mp hxy).1
  have hr : c.rightYield = [] := (List.append_eq_nil_iff.mp hxy).2; rcases huse with ⟨t₀, ht₀⟩
  rcases rawTreeHasNT_exists_ctx ht₀ with ⟨outer, inner, hplug, hroot⟩
  have hv_all := Ogden68.RawCtx.valid_of_plug_valid (hplug.symm ▸ t₀.valid)
  have houter_v : outer.Valid G (.nt B) := hroot ▸ hv_all.1
  have houter_r : outer.rootSym (.nt B) = .nt G.start := by
    have := congrArg Ogden68.RawTree.rootSym hplug
    rw [Ogden68.RawCtx.plug_rootSym, hroot, t₀.root_eq] at this; exact this
  let t1 : Ogden68.ParseTree G := Ogden68.pumpTree outer c inner houter_v houter_r hcv hcr hv_all.2 hroot 1
  have hy : t1.yield = t₀.yield := by
    have h1 := Ogden68.pumpTree_yield outer c inner houter_v houter_r hcv hcr hv_all.2 hroot 1
    have h0 := congrArg Ogden68.RawTree.yield hplug; rw [Ogden68.RawCtx.plug_yield] at h0
    change (Ogden68.pumpTree outer c inner houter_v houter_r hcv hcr hv_all.2 hroot 1).yield = t₀.yield; rw [h1]
    simp only [Ogden68.ParseTree.yield, ← h0, Ogden68.repeatList, hl, hr, List.append_nil]
  have heq : t1 = t₀ := hunamb t1 t₀ hy; have hnc := congrArg (fun p => rawTreeNodeCount p.tree) heq
  have hlt : rawTreeNodeCount inner < rawTreeNodeCount (c.plug inner) := rawTreeNodeCount_plug_gt hne inner
  have hmono : ∀ (o : Ogden68.RawCtx N T) (a b : Ogden68.RawTree N T),
      rawTreeNodeCount a < rawTreeNodeCount b →
      rawTreeNodeCount (o.plug a) < rawTreeNodeCount (o.plug b) := by
    intro o; induction o with
    | hole => intro a b h; exact h
    | step X l sub r ih =>
        intro a b h; have := ih a b h
        simp only [Ogden68.RawCtx.plug, rawTreeNodeCount, List.map_append, List.map_cons,
          List.sum_append, List.sum_cons]
        omega
  have hstrict := hmono outer inner (c.plug inner) hlt
  have ht1_tree : t1.tree = outer.plug (c.plug inner) := by
    change outer.plug ((c.comp .hole).plug inner) = _; simp [Ogden68.RawCtx.plug_comp, Ogden68.RawCtx.plug]
  rw [ht1_tree, ← hplug] at hnc; omega

/-- Helper: in any reduced unambiguous grammar, if `B ∉ D(G)` then no rule of `B` contains `B` on
its right-hand side. -/
private theorem no_B_in_B_rules {N T : Type} {G : Ogden68.OgdenCFG N T}
    (hred : ∀ A : N, UsefulNT G A) (hunamb : Ogden68.IsUnambiguous G)
    {B : N} (hnot : ¬ InLoopSet G B) {β : List (Ogden68.Sym N T)} (hβ : (B, β) ∈ G.rules) :
    .nt B ∉ β := by
  intro hmem; rcases List.append_of_mem hmem with ⟨l_s, r_s, rfl⟩
  have hprod : ∀ s : Ogden68.Sym N T, ∃ t : Ogden68.RawTree N T, t.Valid G ∧ t.rootSym = s := by
    intro s; cases s with
    | tm a => exact ⟨.leaf a, by simp [Ogden68.RawTree.Valid], rfl⟩
    | nt C =>
        rcases hred C with ⟨tC, hC⟩; rcases rawTreeHasNT_exists_ctx hC with ⟨oc, sub, hp, hr⟩
        exact ⟨sub, (Ogden68.RawCtx.valid_of_plug_valid (hp.symm ▸ tC.valid)).2, hr⟩
  have hprod_list : ∀ xs : List (Ogden68.Sym N T),
      ∃ ts : List (Ogden68.RawTree N T), (∀ t ∈ ts, t.Valid G) ∧ ts.map Ogden68.RawTree.rootSym = xs := by
    intro xs; induction xs with
    | nil => exact ⟨[], (fun _ h => by cases h), rfl⟩
    | cons x xs ih =>
        rcases hprod x with ⟨t, hv, hr⟩; rcases ih with ⟨ts, hvs, hrs⟩
        exact ⟨t :: ts, fun u hu => by rcases List.mem_cons.mp hu with rfl | hu'; exacts [hv, hvs u hu'],
          by simp [hr, hrs]⟩
  rcases hprod_list l_s with ⟨l, hlv, hlr⟩; rcases hprod_list r_s with ⟨r, hrv, hrr⟩
  let c : Ogden68.RawCtx N T := .step B l .hole r
  have hcv : c.Valid G (.nt B) := ⟨by simpa [Ogden68.RawCtx.rootSym, hlr, hrr] using hβ, hlv, trivial, hrv⟩
  have hhole := no_nonhole_self_ctx_of_not_inLoopSet hunamb (hred B) hnot c hcv rfl; simp [c] at hhole

-- Helper: lifts a symbol list into `{A : N // P A}` when every nonterminal satisfies `P`.
private noncomputable def liftRhsPred {N T : Type} (P : N → Prop) [DecidablePred P] :
    List (Ogden68.Sym N T) → Option (List (Ogden68.Sym {A : N // P A} T))
  | [] => some []
  | .tm a :: xs => (liftRhsPred P xs).map (fun ys => .tm a :: ys)
  | .nt A :: xs => if h : P A then (liftRhsPred P xs).map (fun ys => .nt ⟨A, h⟩ :: ys) else none

private theorem liftRhsPred_eq_some_iff {N T : Type} (P : N → Prop) [DecidablePred P]
    (xs : List (Ogden68.Sym N T)) (ys : List (Ogden68.Sym {A : N // P A} T)) :
    liftRhsPred P xs = some ys ↔ ys.map (mapSymNT Subtype.val) = xs := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [liftRhsPred]
  | cons x xs ih =>
      cases x with
      | tm a =>
          simp only [liftRhsPred, Option.map_eq_some_iff]; constructor
          · rintro ⟨ys', hys', rfl⟩; simp [mapSymNT, (ih ys').mp hys']
          · intro h; cases ys with
            | nil => simp at h
            | cons y ys' =>
                cases y with
                | nt _ => simp [mapSymNT] at h
                | tm b =>
                    simp only [List.map_cons, mapSymNT, List.cons.injEq, Ogden68.Sym.tm.injEq] at h
                    exact ⟨ys', (ih ys').mpr h.2, by rw [h.1]⟩
      | nt A =>
          simp only [liftRhsPred]; by_cases hA : P A
          · simp only [hA, ↓reduceDIte, Option.map_eq_some_iff]; constructor
            · rintro ⟨ys', hys', rfl⟩; simp [mapSymNT, (ih ys').mp hys']
            · intro h; cases ys with
              | nil => simp at h
              | cons y ys' =>
                  cases y with
                  | tm _ => simp [mapSymNT] at h
                  | nt B =>
                      simp only [List.map_cons, mapSymNT, List.cons.injEq, Ogden68.Sym.nt.injEq] at h
                      have hBeq : B = ⟨A, hA⟩ := Subtype.ext h.1; exact ⟨ys', (ih ys').mpr h.2, by rw [hBeq]⟩
          · simp only [hA, ↓reduceDIte, reduceCtorEq, false_iff]; intro h; cases ys with
            | nil => simp at h
            | cons y ys' =>
                cases y with
                | tm _ => simp [mapSymNT] at h
                | nt B =>
                    simp only [List.map_cons, mapSymNT, List.cons.injEq, Ogden68.Sym.nt.injEq] at h
                    exact hA (h.1 ▸ B.2)

/-- Step 1 of `Lemma 4.6`: prunes a nonempty unambiguous grammar `G` to its useful nonterminals,
preserving language and unambiguity without increasing nonterminal count. -/
private theorem prune_useful_unambiguous {N T : Type} [Fintype N] [DecidableEq N]
    (G : Ogden68.OgdenCFG N T) (hunamb : Ogden68.IsUnambiguous G) (hne : ∃ w, Ogden68.Lang G w) :
    ∃ (N₁ : Type) (_ : Fintype N₁) (_ : DecidableEq N₁) (G₁ : Ogden68.OgdenCFG N₁ T),
      Fintype.card N₁ ≤ Fintype.card N ∧
      Ogden68.IsUnambiguous G₁ ∧
      (∀ A : N₁, UsefulNT G₁ A) ∧
      (∀ w, Ogden68.Lang G₁ w ↔ Ogden68.Lang G w) := by
  classical
  rcases hne with ⟨w₀, t₀, _⟩
  have hS : UsefulNT G G.start := by
    refine ⟨t₀, ?_⟩
    cases h : t₀.tree with
    | leaf _ => have hr := t₀.root_eq; rw [h] at hr; cases hr
    | node A cs =>
        have hr := t₀.root_eq; rw [h] at hr; exact (rawTreeHasNT_node G.start A cs).mpr (Or.inl (Ogden68.Sym.nt.inj hr))
  let N₁ := { A : N // UsefulNT G A }
  let rules₁ : List (N₁ × List (Ogden68.Sym N₁ T)) :=
    G.rules.filterMap fun r =>
      if hA : UsefulNT G r.1 then
        (liftRhsPred (UsefulNT G) r.2).map fun rhs' => (⟨r.1, hA⟩, rhs')
      else none
  let G₁ : Ogden68.OgdenCFG N₁ T := { start := ⟨G.start, hS⟩, rules := rules₁ }
  have hmem_rules₁ : ∀ (A : N₁) (rhs' : List (Ogden68.Sym N₁ T)),
      (A, rhs') ∈ G₁.rules ↔ (A.1, rhs'.map (mapSymNT Subtype.val)) ∈ G.rules := by
    intro A rhs'; simp only [G₁, rules₁, List.mem_filterMap]; constructor
    · rintro ⟨⟨B, rhs⟩, hr, hopt⟩; by_cases hB : UsefulNT G B
      · simp only [hB, ↓reduceDIte, Option.map_eq_some_iff] at hopt; rcases hopt with ⟨ys, hys, heq⟩
        have hBA : ⟨B, hB⟩ = A := (Prod.mk.inj heq).1; have hys' : ys = rhs' := (Prod.mk.inj heq).2; subst ys
        have hB1 : B = A.1 := congrArg Subtype.val hBA
        have hrhs := (liftRhsPred_eq_some_iff (UsefulNT G) rhs rhs').mp hys; rwa [← hB1, hrhs]
      · simp [hB] at hopt
    · intro hr; refine ⟨(A.1, rhs'.map (mapSymNT Subtype.val)), hr, ?_⟩
      simp only [A.2, ↓reduceDIte, Option.map_eq_some_iff]
      exact ⟨rhs', (liftRhsPred_eq_some_iff (UsefulNT G) _ _).mpr rfl, rfl⟩
  have hproj_valid : ∀ t : Ogden68.RawTree N₁ T, t.Valid G₁ → (mapTreeNT Subtype.val t).Valid G := by
    intro t; refine Ogden68.RawTree.ind (P := fun t => t.Valid G₁ → (mapTreeNT Subtype.val t).Valid G) ?_ ?_ t
    · intro _ _; simp [mapTreeNT, Ogden68.RawTree.Valid]
    · intro A cs ih hv; simp only [Ogden68.RawTree.Valid] at hv; simp only [mapTreeNT, Ogden68.RawTree.Valid]
      refine ⟨?_, ?_⟩
      · have hmap : (cs.map (mapTreeNT Subtype.val)).map Ogden68.RawTree.rootSym =
            (cs.map Ogden68.RawTree.rootSym).map (mapSymNT Subtype.val) := by
          simp only [List.map_map]; congr 1; funext x; exact mapTreeNT_rootSym Subtype.val x
        rw [hmap]; exact (hmem_rules₁ A _).mp hv.1
      · intro x hx; rcases List.mem_map.mp hx with ⟨c, hc, rfl⟩; exact ih c hc (hv.2 c hc)
  have hlift_raw : ∀ t : Ogden68.RawTree N T, t.Valid G →
      (∀ B, rawTreeHasNT B t → UsefulNT G B) →
      ∃ t' : Ogden68.RawTree N₁ T, t'.Valid G₁ ∧ mapTreeNT Subtype.val t' = t := by
    intro t
    refine Ogden68.RawTree.ind (P := fun t => t.Valid G →
        (∀ B, rawTreeHasNT B t → UsefulNT G B) →
        ∃ t' : Ogden68.RawTree N₁ T, t'.Valid G₁ ∧ mapTreeNT Subtype.val t' = t) ?_ ?_ t
    · intro a _ _; exact ⟨.leaf a, by simp [Ogden68.RawTree.Valid], by simp [mapTreeNT]⟩
    · intro A cs ih hv huse; simp only [Ogden68.RawTree.Valid] at hv
      have hA : UsefulNT G A := huse A ((rawTreeHasNT_node A A cs).mpr (Or.inl rfl))
      have hlift_list : ∀ xs : List (Ogden68.RawTree N T),
          (∀ x ∈ xs, ∃ x' : Ogden68.RawTree N₁ T, x'.Valid G₁ ∧ mapTreeNT Subtype.val x' = x) →
          ∃ xs' : List (Ogden68.RawTree N₁ T),
            (∀ x' ∈ xs', x'.Valid G₁) ∧ xs'.map (mapTreeNT Subtype.val) = xs := by
        intro xs hxs; induction xs with
        | nil => exact ⟨[], (fun _ h => by cases h), rfl⟩
        | cons u us ihu =>
            rcases hxs u List.mem_cons_self with ⟨u', hu'v, hu'e⟩
            rcases ihu (fun v hv => hxs v (List.mem_cons_of_mem _ hv)) with ⟨us', hus'v, hus'e⟩
            exact ⟨u' :: us',
              fun x hx => by rcases List.mem_cons.mp hx with rfl | hx'; exacts [hu'v, hus'v x hx'],
              by simp [hu'e, hus'e]⟩
      rcases hlift_list cs (fun c hc => ih c hc (hv.2 c hc)
          (fun B hB => huse B ((rawTreeHasNT_node B A cs).mpr (Or.inr ⟨c, hc, hB⟩)))) with
        ⟨cs', hcs'v, hcs'e⟩
      refine ⟨.node ⟨A, hA⟩ cs', ?_, by simp [mapTreeNT, hcs'e]⟩
      simp only [Ogden68.RawTree.Valid]; refine ⟨(hmem_rules₁ ⟨A, hA⟩ _).mpr ?_, hcs'v⟩
      have hmap : (cs'.map Ogden68.RawTree.rootSym).map (mapSymNT Subtype.val) = cs.map Ogden68.RawTree.rootSym := by
        rw [← hcs'e, List.map_map, List.map_map]; congr 1; funext x; exact (mapTreeNT_rootSym Subtype.val x).symm
      rw [hmap]; exact hv.1
  have hinj_map : ∀ (t₁ t₂ : Ogden68.RawTree N₁ T), mapTreeNT Subtype.val t₁ = mapTreeNT Subtype.val t₂ → t₁ = t₂ := by
    intro t₁
    refine Ogden68.RawTree.ind (P := fun t₁ => ∀ t₂,
        mapTreeNT Subtype.val t₁ = mapTreeNT Subtype.val t₂ → t₁ = t₂) ?_ ?_ t₁
    · intro a t₂ h; cases t₂ with
      | leaf b => simpa [mapTreeNT] using h
      | node _ _ => simp [mapTreeNT] at h
    · intro A cs ih t₂ h; cases t₂ with
      | leaf _ => simp [mapTreeNT] at h
      | node B bs =>
          simp only [mapTreeNT, Ogden68.RawTree.node.injEq] at h; have hAB : A = B := Subtype.ext h.1; subst hAB
          congr 1
          have hlist : ∀ xs ys : List (Ogden68.RawTree N₁ T),
              (∀ x ∈ xs, ∀ y, mapTreeNT Subtype.val x = mapTreeNT Subtype.val y → x = y) →
              xs.map (mapTreeNT Subtype.val) = ys.map (mapTreeNT Subtype.val) → xs = ys := by
            intro xs; induction xs with
            | nil => intro ys _ hm; cases ys with | nil => rfl | cons _ _ => simp at hm
            | cons x xs ihx =>
                intro ys hxy hm; cases ys with
                | nil => simp at hm
                | cons y ys =>
                    simp only [List.map_cons, List.cons.injEq] at hm
                    rw [hxy x List.mem_cons_self y hm.1, ihx ys (fun u hu => hxy u (List.mem_cons_of_mem _ hu)) hm.2]
          exact hlist cs bs ih h.2
  have hunamb₁ : Ogden68.IsUnambiguous G₁ := by
    intro t₁ t₂ hy
    let p₁ : Ogden68.ParseTree G := ⟨mapTreeNT Subtype.val t₁.tree,
      by rw [mapTreeNT_rootSym, t₁.root_eq]; rfl, hproj_valid t₁.tree t₁.valid⟩
    let p₂ : Ogden68.ParseTree G := ⟨mapTreeNT Subtype.val t₂.tree,
      by rw [mapTreeNT_rootSym, t₂.root_eq]; rfl, hproj_valid t₂.tree t₂.valid⟩
    have hpeq : p₁ = p₂ := hunamb p₁ p₂ (by
      simpa [p₁, p₂, Ogden68.ParseTree.yield, mapTreeNT_yield] using hy)
    exact Ogden68.ParseTree.ext (hinj_map _ _ (congrArg Ogden68.ParseTree.tree hpeq))
  have hhasNT_map : ∀ (A : N₁) (t' : Ogden68.RawTree N₁ T),
      rawTreeHasNT A.1 (mapTreeNT Subtype.val t') → rawTreeHasNT A t' := by
    intro A t'
    refine Ogden68.RawTree.ind (P := fun t' =>
        rawTreeHasNT A.1 (mapTreeNT Subtype.val t') → rawTreeHasNT A t') ?_ ?_ t'
    · intro _ h; simp [mapTreeNT, rawTreeHasNT] at h
    · intro B cs ih h; simp only [mapTreeNT, rawTreeHasNT_node] at h; rw [rawTreeHasNT_node]
      rcases h with hBA | ⟨x, hx, hxa⟩
      · exact Or.inl (Subtype.ext hBA)
      · rcases List.mem_map.mp hx with ⟨c, hc, rfl⟩; exact Or.inr ⟨c, hc, ih c hc hxa⟩
  refine ⟨N₁, inferInstance, inferInstance, G₁, Fintype.card_subtype_le _, hunamb₁, ?_, ?_⟩
  · intro A; rcases A.2 with ⟨t, ht⟩; rcases hlift_raw t.tree t.valid (fun B hB => ⟨t, hB⟩) with ⟨t', ht'v, ht'e⟩
    have hr' : t'.rootSym = .nt G₁.start := by
      cases h : t' with
      | leaf _ => rw [h] at ht'e; have := t.root_eq; rw [← ht'e, mapTreeNT] at this; cases this
      | node C _ =>
          rw [h] at ht'e; have hr := t.root_eq; rw [← ht'e, mapTreeNT] at hr
          exact congrArg Ogden68.Sym.nt (Subtype.ext (Ogden68.Sym.nt.inj hr))
    exact ⟨⟨t', hr', ht'v⟩, hhasNT_map A t' (ht'e.symm ▸ ht)⟩
  · intro w; constructor
    · rintro ⟨t', rfl⟩
      exact ⟨⟨mapTreeNT Subtype.val t'.tree,
        by rw [mapTreeNT_rootSym, t'.root_eq]; rfl, hproj_valid t'.tree t'.valid⟩,
        mapTreeNT_yield Subtype.val t'.tree⟩
    · rintro ⟨t, rfl⟩; rcases hlift_raw t.tree t.valid (fun B hB => ⟨t, hB⟩) with ⟨t', ht'v, ht'e⟩
      have hr' : t'.rootSym = .nt G₁.start := by
        cases h : t' with
        | leaf _ => rw [h] at ht'e; have := t.root_eq; rw [← ht'e, mapTreeNT] at this; cases this
        | node C _ =>
            rw [h] at ht'e; have hr := t.root_eq; rw [← ht'e, mapTreeNT] at hr
            exact congrArg Ogden68.Sym.nt (Subtype.ext (Ogden68.Sym.nt.inj hr))
      exact ⟨⟨t', hr', ht'v⟩, by change t'.yield = t.tree.yield; rw [← mapTreeNT_yield Subtype.val t', ht'e]⟩

/-- Finite expansion of all RHS strings obtained by independently replacing each occurrence of `B`
with an element of `bRules`. -/
private def inlineRhsList {N T : Type} [DecidableEq N] (B : N)
    (bRules : List (List (Ogden68.Sym {A : N // A ≠ B} T))) :
    List (Ogden68.Sym N T) → List (List (Ogden68.Sym {A : N // A ≠ B} T))
  | [] => [[]]
  | .tm a :: xs => (inlineRhsList B bRules xs).map (fun ys => .tm a :: ys)
  | .nt A :: xs =>
      if hA : A = B then
        bRules.flatMap (fun β' => (inlineRhsList B bRules xs).map (fun ys => β' ++ ys))
      else
        (inlineRhsList B bRules xs).map (fun ys => .nt ⟨A, hA⟩ :: ys)

/-- Collapses every internal node labeled `B` into its children list (used for `Lemma 4.6`). -/
private def collapseBTree {N T : Type} [DecidableEq N] (B : N) (d : {A : N // A ≠ B}) :
    Ogden68.RawTree N T → Ogden68.RawTree {A : N // A ≠ B} T
  | .leaf a => .leaf a
  | .node A cs =>
      if hA : A = B then .node d []
      else .node ⟨A, hA⟩ (collapseBList B d cs)
where
  collapseBList {N T : Type} [DecidableEq N] (B : N) (d : {A : N // A ≠ B}) :
      List (Ogden68.RawTree N T) → List (Ogden68.RawTree {A : N // A ≠ B} T)
    | [] => []
    | .leaf a :: rest => .leaf a :: collapseBList B d rest
    | .node C bs :: rest =>
        if hC : C = B then
          collapseBList B d bs ++ collapseBList B d rest
        else
          .node ⟨C, hC⟩ (collapseBList B d bs) :: collapseBList B d rest

/-- Step 2 of `Lemma 4.6`: inlines a single non-looping nonterminal `B ≠ G.start` in a reduced
unambiguous grammar `G`, strictly decreasing nonterminal cardinality while preserving `Lang` and
`IsUnambiguous`. -/
private theorem inline_nonlooping_unambiguous {N T : Type} [Fintype N] [DecidableEq N]
    (G : Ogden68.OgdenCFG N T) (hred : ∀ A : N, UsefulNT G A) (hunamb : Ogden68.IsUnambiguous G)
    (B : N) (hBS : B ≠ G.start) (hnot : ¬ InLoopSet G B) :
    ∃ (N' : Type) (_ : Fintype N') (_ : DecidableEq N') (G' : Ogden68.OgdenCFG N' T),
      Fintype.card N' < Fintype.card N ∧
      Ogden68.IsUnambiguous G' ∧
      (∀ w, Ogden68.Lang G' w ↔ Ogden68.Lang G w) := by
  classical
  let N' := { A : N // A ≠ B }; let d : N' := ⟨G.start, hBS.symm⟩
  have hnoB : ∀ β, (B, β) ∈ G.rules → .nt B ∉ β := fun β hβ => no_B_in_B_rules hred hunamb hnot hβ
  let bRules : List (List (Ogden68.Sym N' T)) :=
    G.rules.filterMap fun r =>
      if r.1 = B then liftRhsPred (· ≠ B) r.2 else none
  have hmem_bRules : ∀ β' : List (Ogden68.Sym N' T), β' ∈ bRules ↔ (B, β'.map (mapSymNT Subtype.val)) ∈ G.rules := by
    intro β'; simp only [bRules, List.mem_filterMap]; constructor
    · rintro ⟨⟨A, β⟩, hr, hopt⟩; by_cases hAB : A = B
      · simp only [hAB, ↓reduceIte] at hopt; rw [hAB, ← (liftRhsPred_eq_some_iff (· ≠ B) β β').mp hopt] at hr; exact hr
      · simp [hAB] at hopt
    · intro hr; exact ⟨(B, β'.map (mapSymNT Subtype.val)), hr, by simp [(liftRhsPred_eq_some_iff (· ≠ B) _ _).mpr rfl]⟩
  let rules' : List (N' × List (Ogden68.Sym N' T)) :=
    G.rules.flatMap fun r =>
      if hA : r.1 = B then [] else (inlineRhsList B bRules r.2).map (fun rhs' => (⟨r.1, hA⟩, rhs'))
  let G' : Ogden68.OgdenCFG N' T := { start := d, rules := rules' }
  have hmem_rules' : ∀ (A : N') (rhs' : List (Ogden68.Sym N' T)),
      (A, rhs') ∈ G'.rules ↔ ∃ rhs, (A.1, rhs) ∈ G.rules ∧ rhs' ∈ inlineRhsList B bRules rhs := by
    intro A rhs'; simp only [G', rules', List.mem_flatMap]; constructor
    · rintro ⟨⟨C, rhs⟩, hr, hmem⟩; by_cases hCB : C = B
      · simp [hCB] at hmem
      · simp only [hCB, ↓reduceDIte, List.mem_map] at hmem; rcases hmem with ⟨ys, hys, heq⟩
        have hCA : ⟨C, hCB⟩ = A := (Prod.mk.inj heq).1; have hys' : ys = rhs' := (Prod.mk.inj heq).2
        subst hys'; have hC1 : C = A.1 := congrArg Subtype.val hCA; exact ⟨rhs, hC1 ▸ hr, hys⟩
    · rintro ⟨rhs, hr, hys⟩; refine ⟨(A.1, rhs), hr, ?_⟩
      simp only [A.2, ↓reduceDIte, List.mem_map]; exact ⟨rhs', hys, rfl⟩
  -- Collapse preserves validity, yield, and produces inlined RHSs!
  have hcollapse : ∀ t : Ogden68.RawTree N T, t.Valid G →
      (t.rootSym ≠ .nt B →
        (collapseBTree B d t).Valid G' ∧
        (collapseBTree B d t).yield = t.yield ∧
        mapSymNT Subtype.val (collapseBTree B d t).rootSym = t.rootSym) ∧
      ((collapseBTree.collapseBList B d [t]).map Ogden68.RawTree.yield).flatten = t.yield ∧
      (∀ c ∈ collapseBTree.collapseBList B d [t], c.Valid G') ∧
      (collapseBTree.collapseBList B d [t]).map Ogden68.RawTree.rootSym ∈
        inlineRhsList B bRules [t.rootSym] := by
    intro t
    refine Ogden68.RawTree.ind (P := fun t => t.Valid G →
        (t.rootSym ≠ .nt B →
          (collapseBTree B d t).Valid G' ∧
          (collapseBTree B d t).yield = t.yield ∧
          mapSymNT Subtype.val (collapseBTree B d t).rootSym = t.rootSym) ∧
        ((collapseBTree.collapseBList B d [t]).map Ogden68.RawTree.yield).flatten = t.yield ∧
        (∀ c ∈ collapseBTree.collapseBList B d [t], c.Valid G') ∧
        (collapseBTree.collapseBList B d [t]).map Ogden68.RawTree.rootSym ∈
          inlineRhsList B bRules [t.rootSym]) ?_ ?_ t
    · intro a _
      refine ⟨fun _ => ⟨by simp [collapseBTree, Ogden68.RawTree.Valid],
        by simp [collapseBTree, Ogden68.RawTree.yield],
        by simp [collapseBTree, Ogden68.RawTree.rootSym, mapSymNT]⟩, ?_, ?_, ?_⟩
      · simp [collapseBTree.collapseBList, Ogden68.RawTree.yield]
      · intro c hc; simp only [collapseBTree.collapseBList, List.mem_singleton] at hc
        subst hc; simp [Ogden68.RawTree.Valid]
      · simp [collapseBTree.collapseBList, inlineRhsList, Ogden68.RawTree.rootSym]
    · intro A cs ih hv; simp only [Ogden68.RawTree.Valid] at hv
      have hlist : ∀ xs : List (Ogden68.RawTree N T),
          (∀ x ∈ xs,
            ((collapseBTree.collapseBList B d [x]).map Ogden68.RawTree.yield).flatten = x.yield ∧
            (∀ c ∈ collapseBTree.collapseBList B d [x], c.Valid G') ∧
            (collapseBTree.collapseBList B d [x]).map Ogden68.RawTree.rootSym ∈
              inlineRhsList B bRules [x.rootSym]) →
          ((collapseBTree.collapseBList B d xs).map Ogden68.RawTree.yield).flatten =
            (xs.map Ogden68.RawTree.yield).flatten ∧
          (∀ c ∈ collapseBTree.collapseBList B d xs, c.Valid G') ∧
          (collapseBTree.collapseBList B d xs).map Ogden68.RawTree.rootSym ∈
            inlineRhsList B bRules (xs.map Ogden68.RawTree.rootSym) := by
        intro xs; induction xs with
        | nil =>
            intro _
            exact ⟨by simp [collapseBTree.collapseBList],
              (fun _ h => by simp [collapseBTree.collapseBList] at h),
              by simp [collapseBTree.collapseBList, inlineRhsList]⟩
        | cons x xs ihx =>
            intro hxs; have hx := hxs x List.mem_cons_self
            rcases ihx (fun u hu => hxs u (List.mem_cons_of_mem _ hu)) with ⟨hy_xs, hv_xs, hr_xs⟩
            have hcat : collapseBTree.collapseBList B d (x :: xs) =
                collapseBTree.collapseBList B d [x] ++ collapseBTree.collapseBList B d xs := by
              cases x with
              | leaf _ => simp [collapseBTree.collapseBList]
              | node C bs => simp only [collapseBTree.collapseBList]; by_cases hC : C = B <;> simp [hC]
            refine ⟨?_, ?_, ?_⟩
            · rw [hcat, List.map_append, List.flatten_append, hx.1, hy_xs]; rfl
            · intro c hc; rw [hcat, List.mem_append] at hc; rcases hc with h1 | h2
              · exact hx.2.1 c h1
              · exact hv_xs c h2
            · rw [hcat, List.map_append, List.map_cons]; have h1 := hx.2.2; cases hrx : x.rootSym with
              | tm a =>
                  rw [hrx] at h1; simp only [inlineRhsList, List.mem_map, List.mem_singleton] at h1 ⊢
                  rcases h1 with ⟨_, rfl, heq⟩; exact ⟨_, hr_xs, by rw [← heq]; rfl⟩
              | nt C =>
                  rw [hrx] at h1; simp only [inlineRhsList] at h1 ⊢; by_cases hCB : C = B
                  · simp only [hCB, ↓reduceDIte, List.mem_flatMap, List.mem_map,
                      List.mem_singleton] at h1 ⊢
                    rcases h1 with ⟨β', hβ', _, rfl, heq⟩; exact ⟨β', hβ', _, hr_xs, by rw [← heq]; simp⟩
                  · simp only [hCB, ↓reduceDIte, List.mem_map, List.mem_singleton] at h1 ⊢; rcases h1 with ⟨_, rfl, heq⟩
                    exact ⟨_, hr_xs, by rw [← heq]; rfl⟩
      rcases hlist cs (fun c hc => (ih c hc (hv.2 c hc)).2) with ⟨hy_cs, hv_cs, hr_cs⟩
      by_cases hAB : A = B
      · subst A
        have hnoB_cs : ∀ c ∈ cs, c.rootSym ≠ .nt B := by
          intro c hc heq; exact hnoB _ hv.1 (heq ▸ List.mem_map_of_mem hc)
        have hsingle : collapseBTree.collapseBList B d [.node B cs] = collapseBTree.collapseBList B d cs := by
          simp [collapseBTree.collapseBList]
        have hcs_in_bRules : (collapseBTree.collapseBList B d cs).map Ogden68.RawTree.rootSym ∈ bRules := by
          rw [hmem_bRules]
          have hmap_eq : ∀ xs : List (Ogden68.RawTree N T),
              (∀ x ∈ xs, x.Valid G ∧ x.rootSym ≠ .nt B ∧
                mapSymNT Subtype.val (collapseBTree B d x).rootSym = x.rootSym) →
              ((collapseBTree.collapseBList B d xs).map Ogden68.RawTree.rootSym).map
                (mapSymNT Subtype.val) = xs.map Ogden68.RawTree.rootSym := by
            intro xs; induction xs with
            | nil => intro _; simp [collapseBTree.collapseBList]
            | cons x xs ihx =>
                intro hxs; have hx := hxs x List.mem_cons_self
                have hrest := ihx (fun u hu => hxs u (List.mem_cons_of_mem _ hu))
                cases x with
                | leaf a => simp [collapseBTree.collapseBList, Ogden68.RawTree.rootSym, mapSymNT, hrest]
                | node C bs =>
                    have hCB : C ≠ B := fun h => hx.2.1 (by simp [Ogden68.RawTree.rootSym, h])
                    simp only [collapseBTree.collapseBList, hCB, ↓reduceDIte, List.map_cons,
                      Ogden68.RawTree.rootSym, mapSymNT, List.cons.injEq, true_and]
                    exact hrest
          rw [hmap_eq cs (fun c hc => ⟨hv.2 c hc, hnoB_cs c hc, ((ih c hc (hv.2 c hc)).1 (hnoB_cs c hc)).2.2⟩)]
          exact hv.1
        refine ⟨fun hne => absurd rfl hne, ?_, ?_, ?_⟩
        · simpa [hsingle, Ogden68.RawTree.yield] using hy_cs
        · intro c hc; rw [hsingle] at hc; exact hv_cs c hc
        · rw [hsingle]; simp only [Ogden68.RawTree.rootSym, inlineRhsList, ↓reduceDIte,
            List.mem_flatMap, List.mem_map, List.mem_singleton]
          exact ⟨_, hcs_in_bRules, [], rfl, by simp⟩
      · have hnode_v : (Ogden68.RawTree.node ⟨A, hAB⟩ (collapseBTree.collapseBList B d cs)).Valid G' := by
          simp only [Ogden68.RawTree.Valid]; exact ⟨(hmem_rules' ⟨A, hAB⟩ _).mpr ⟨_, hv.1, hr_cs⟩, hv_cs⟩
        refine ⟨fun _ => ?_, ?_, ?_, ?_⟩
        · simp only [collapseBTree, hAB, ↓reduceDIte]
          exact ⟨hnode_v, by simpa [Ogden68.RawTree.yield] using hy_cs, rfl⟩
        · simp only [collapseBTree.collapseBList, hAB, ↓reduceDIte, List.map_singleton,
            List.flatten_singleton, Ogden68.RawTree.yield]
          exact hy_cs
        · intro c hc; simp only [collapseBTree.collapseBList, hAB, ↓reduceDIte, List.mem_singleton] at hc
          subst hc; exact hnode_v
        · simp only [collapseBTree.collapseBList, hAB, ↓reduceDIte, List.map_singleton,
            Ogden68.RawTree.rootSym, inlineRhsList, List.mem_singleton]
  -- Lift any valid `G'` tree back to a valid `G` tree collapsing to it with the same yield!
  have hlift : ∀ t' : Ogden68.RawTree N' T, t'.Valid G' →
      ∃ t : Ogden68.RawTree N T, t.Valid G ∧
        t.rootSym = mapSymNT Subtype.val t'.rootSym ∧
        t.yield = t'.yield ∧ collapseBTree B d t = t' := by
    intro t'
    refine Ogden68.RawTree.ind (P := fun t' => t'.Valid G' →
        ∃ t : Ogden68.RawTree N T, t.Valid G ∧
          t.rootSym = mapSymNT Subtype.val t'.rootSym ∧
          t.yield = t'.yield ∧ collapseBTree B d t = t') ?_ ?_ t'
    · intro a _
      exact ⟨.leaf a, by simp [Ogden68.RawTree.Valid], rfl, by simp [Ogden68.RawTree.yield], by simp [collapseBTree]⟩
    · intro A cs' ih hv'; simp only [Ogden68.RawTree.Valid] at hv'
      rcases (hmem_rules' A _).mp hv'.1 with ⟨rhs, hr, hinl⟩
      -- Helper: split `cs'` according to `rhs` and lift every piece!
      have hsplit : ∀ (rhs : List (Ogden68.Sym N T)) (xs' : List (Ogden68.RawTree N' T)),
          (∀ x' ∈ xs', ∃ x : Ogden68.RawTree N T, x.Valid G ∧
            x.rootSym = mapSymNT Subtype.val x'.rootSym ∧ x.yield = x'.yield ∧
            collapseBTree B d x = x') →
          xs'.map Ogden68.RawTree.rootSym ∈ inlineRhsList B bRules rhs →
          ∃ xs : List (Ogden68.RawTree N T),
            (∀ x ∈ xs, x.Valid G) ∧ xs.map Ogden68.RawTree.rootSym = rhs ∧
            (xs.map Ogden68.RawTree.yield).flatten = (xs'.map Ogden68.RawTree.yield).flatten ∧
            collapseBTree.collapseBList B d xs = xs' := by
        intro rhs; induction rhs with
        | nil =>
            intro xs' _ hm; simp only [inlineRhsList, List.mem_singleton] at hm
            have hnil : xs' = [] := List.map_eq_nil_iff.mp hm; subst hnil
            exact ⟨[], (fun _ h => by cases h), rfl, rfl, by simp [collapseBTree.collapseBList]⟩
        | cons s rhs ih_r =>
            intro xs' hlift_x hm; cases s with
            | tm a =>
                simp only [inlineRhsList, List.mem_map] at hm; rcases hm with ⟨ys, hys, heq⟩; cases xs' with
                | nil => simp at heq
                | cons x' rest' =>
                    simp only [List.map_cons, List.cons.injEq] at heq
                    rcases hlift_x x' List.mem_cons_self with ⟨x, hxv, hxr, hxy, hxc⟩
                    rcases ih_r rest' (fun u hu => hlift_x u (List.mem_cons_of_mem _ hu))
                      (heq.2 ▸ hys) with ⟨rest, hrv, hrr, hry, hrc⟩
                    have hx_leaf : x = .leaf a := by
                      cases x with
                      | leaf b => rw [← heq.1] at hxr; simp [Ogden68.RawTree.rootSym, mapSymNT] at hxr; rw [hxr]
                      | node _ _ => rw [← heq.1] at hxr; cases hxr
                    have hx'_leaf : x' = .leaf a := by rw [← hxc, hx_leaf]; simp [collapseBTree]
                    refine ⟨x :: rest, fun u hu => by
                        rcases List.mem_cons.mp hu with rfl | hu'; exacts [hxv, hrv u hu'],
                      by simp [hx_leaf, Ogden68.RawTree.rootSym, hrr],
                      by simp [hxy, hry],
                      by rw [hx_leaf, hx'_leaf]; simp [collapseBTree.collapseBList, hrc]⟩
            | nt C =>
                simp only [inlineRhsList] at hm; by_cases hCB : C = B
                · subst C; simp only [↓reduceDIte, List.mem_flatMap, List.mem_map] at hm
                  rcases hm with ⟨β', hβ', ys, hys, heq⟩; let l' := xs'.take β'.length; let r' := xs'.drop β'.length
                  have hxs'_eq : xs' = l' ++ r' := (List.take_append_drop β'.length xs').symm
                  have hl'_r : l'.map Ogden68.RawTree.rootSym = β' := by
                    have h1 := congrArg (List.take β'.length) heq.symm
                    rw [← List.map_take, List.take_left] at h1; exact h1
                  have hr'_r : r'.map Ogden68.RawTree.rootSym = ys := by
                    have h1 := congrArg (List.drop β'.length) heq.symm
                    rw [← List.map_drop, List.drop_left] at h1; exact h1
                  -- Lift each child in `l'`
                  have hlift_l : ∀ us' : List (Ogden68.RawTree N' T),
                      (∀ u' ∈ us', ∃ u : Ogden68.RawTree N T, u.Valid G ∧
                        u.rootSym = mapSymNT Subtype.val u'.rootSym ∧ u.yield = u'.yield ∧
                        collapseBTree B d u = u') →
                      ∃ us : List (Ogden68.RawTree N T),
                        (∀ u ∈ us, u.Valid G) ∧
                        us.map Ogden68.RawTree.rootSym =
                          (us'.map Ogden68.RawTree.rootSym).map (mapSymNT Subtype.val) ∧
                        (us.map Ogden68.RawTree.yield).flatten =
                          (us'.map Ogden68.RawTree.yield).flatten ∧
                        collapseBTree.collapseBList B d us = us' := by
                    intro us'; induction us' with
                    | nil =>
                        intro _; exact ⟨[], (fun _ h => by cases h), rfl, rfl, by simp [collapseBTree.collapseBList]⟩
                    | cons u' vs' ihu =>
                        intro hus; rcases hus u' List.mem_cons_self with ⟨u, huv, hur, huy, huc⟩
                        rcases ihu (fun v hv => hus v (List.mem_cons_of_mem _ hv)) with ⟨vs, hvsv, hvsr, hvsy, hvsc⟩
                        have hcol_u : collapseBTree.collapseBList B d (u :: vs) =
                            u' :: collapseBTree.collapseBList B d vs := by
                          cases u with
                          | leaf a =>
                              have : u' = .leaf a := by rw [← huc]; simp [collapseBTree]
                              rw [this]; simp [collapseBTree.collapseBList]
                          | node D ds =>
                              have hDB : D ≠ B := by
                                cases hru : u'.rootSym with
                                | tm _ => rw [hru] at hur; cases hur
                                | nt D' =>
                                    rw [hru] at hur; simp [Ogden68.RawTree.rootSym, mapSymNT] at hur
                                    rw [hur]; exact D'.2
                              simp only [collapseBTree, hDB, ↓reduceDIte] at huc
                              simp [collapseBTree.collapseBList, hDB, huc]
                        exact ⟨u :: vs, fun w hw => by
                            rcases List.mem_cons.mp hw with rfl | hw'; exacts [huv, hvsv w hw'],
                          by simp [hur, hvsr], by simp [huy, hvsy], by rw [hcol_u, hvsc]⟩
                  rcases hlift_l l' (fun u' hu' =>
                      hlift_x u' (hxs'_eq ▸ List.mem_append_left _ hu')) with
                    ⟨l, hlv, hlr, hly, hlc⟩
                  rcases ih_r r' (fun u' hu' =>
                      hlift_x u' (hxs'_eq ▸ List.mem_append_right _ hu'))
                    (hr'_r.symm ▸ hys) with ⟨r, hrv, hrr, hry, hrc⟩
                  have hnodeB : (Ogden68.RawTree.node B l).Valid G := by
                    simp only [Ogden68.RawTree.Valid]; exact ⟨by rw [hlr, hl'_r]; exact (hmem_bRules β').mp hβ', hlv⟩
                  refine ⟨.node B l :: r, fun u hu => by
                      rcases List.mem_cons.mp hu with rfl | hu'; exacts [hnodeB, hrv u hu'],
                    by simp [Ogden68.RawTree.rootSym, hrr],
                    by rw [hxs'_eq]; simp [Ogden68.RawTree.yield, hly, hry],
                    by rw [hxs'_eq]; simp [collapseBTree.collapseBList, hlc, hrc]⟩
                · simp only [hCB, ↓reduceDIte, List.mem_map] at hm; rcases hm with ⟨ys, hys, heq⟩; cases xs' with
                  | nil => simp at heq
                  | cons x' rest' =>
                      simp only [List.map_cons, List.cons.injEq] at heq
                      rcases hlift_x x' List.mem_cons_self with ⟨x, hxv, hxr, hxy, hxc⟩
                      rcases ih_r rest' (fun u hu => hlift_x u (List.mem_cons_of_mem _ hu))
                        (heq.2 ▸ hys) with ⟨rest, hrv, hrr, hry, hrc⟩
                      have hx_node : ∃ ds, x = .node C ds := by
                        cases x with
                        | leaf _ => rw [← heq.1] at hxr; cases hxr
                        | node D ds =>
                            rw [← heq.1] at hxr; simp [Ogden68.RawTree.rootSym, mapSymNT] at hxr
                            exact ⟨ds, by rw [hxr]⟩
                      rcases hx_node with ⟨ds, rfl⟩; simp only [collapseBTree, hCB, ↓reduceDIte] at hxc
                      refine ⟨.node C ds :: rest, fun u hu => by
                          rcases List.mem_cons.mp hu with rfl | hu'; exacts [hxv, hrv u hu'],
                        by simp [Ogden68.RawTree.rootSym, hrr],
                        by simp [hxy, hry],
                        by simp [collapseBTree.collapseBList, hCB, hxc, hrc]⟩
      rcases hsplit rhs cs' (fun c' hc' => ih c' hc' (hv'.2 c' hc')) hinl with ⟨cs, hcsv, hcsr, hcsy, hcsc⟩
      refine ⟨.node A.1 cs, ?_, rfl, by simp [Ogden68.RawTree.yield, hcsy], ?_⟩
      · simp only [Ogden68.RawTree.Valid]; exact ⟨hcsr.symm ▸ hr, hcsv⟩
      · simp [collapseBTree, A.2, hcsc]
  have hcard : Fintype.card N' < Fintype.card N := by
    have h1 := Fintype.card_subtype_compl (fun A : N => A = B)
    have h2 : Fintype.card { A : N // A = B } = 1 := Fintype.card_unique
    have hpos : 0 < Fintype.card N := Fintype.card_pos_iff.mpr ⟨B⟩
    change Fintype.card { A : N // ¬ A = B } < Fintype.card N; omega
  have hunamb' : Ogden68.IsUnambiguous G' := by
    intro t₁' t₂' hy; rcases hlift t₁'.tree t₁'.valid with ⟨t₁, h1v, h1r, h1y, h1c⟩
    rcases hlift t₂'.tree t₂'.valid with ⟨t₂, h2v, h2r, h2y, h2c⟩
    let hp1 : Ogden68.ParseTree G := ⟨t₁, by rw [h1r, t₁'.root_eq]; rfl, h1v⟩
    let hp2 : Ogden68.ParseTree G := ⟨t₂, by rw [h2r, t₂'.root_eq]; rfl, h2v⟩
    have heq : hp1 = hp2 := hunamb hp1 hp2 (by
      simpa [hp1, hp2, Ogden68.ParseTree.yield, h1y, h2y] using hy)
    have htree : t₁ = t₂ := congrArg Ogden68.ParseTree.tree heq
    exact Ogden68.ParseTree.ext (by rw [← h1c, ← h2c, htree])
  refine ⟨N', inferInstance, inferInstance, G', hcard, hunamb', fun w => ⟨?_, ?_⟩⟩
  · rintro ⟨t', rfl⟩; rcases hlift t'.tree t'.valid with ⟨t, hv, hr, hy, _⟩
    exact ⟨⟨t, by rw [hr, t'.root_eq]; rfl, hv⟩, hy⟩
  · rintro ⟨t, rfl⟩
    have hneB : t.tree.rootSym ≠ .nt B := by rw [t.root_eq]; exact fun h => hBS (Ogden68.Sym.nt.inj h).symm
    rcases (hcollapse t.tree t.valid).1 hneB with ⟨hv', hy', hr'⟩
    have hroot' : (collapseBTree B d t.tree).rootSym = .nt G'.start := by
      cases h : collapseBTree B d t.tree with
      | leaf _ => rw [h] at hr'; rw [t.root_eq] at hr'; cases hr'
      | node C _ =>
          rw [h] at hr'; rw [t.root_eq] at hr'; exact congrArg Ogden68.Sym.nt (Subtype.ext (Ogden68.Sym.nt.inj hr'))
    exact ⟨⟨collapseBTree B d t.tree, hroot', hv'⟩, hy'⟩

/-- **`Lemma 4.6` (Almost-looping unambiguous CFGs, GJLZ24):** Every unambiguous CFG `G` admits an
equivalent unambiguous almost-looping CFG `G'` (`L(G') = L(G)`). -/
theorem gjlz24_lemma_4_6 {N T : Type} [Fintype N] [DecidableEq N]
    (G : Ogden68.OgdenCFG N T) (hunamb : Ogden68.IsUnambiguous G) :
    ∃ (N' : Type) (_ : Fintype N') (_ : DecidableEq N') (G' : Ogden68.OgdenCFG N' T),
      Ogden68.IsUnambiguous G' ∧ IsAlmostLooping G' ∧
      ∀ w, Ogden68.Lang G' w ↔ Ogden68.Lang G w := by
  classical
  have hmain : ∀ n : ℕ, ∀ (N : Type) [Fintype N] [DecidableEq N] (G : Ogden68.OgdenCFG N T),
      Fintype.card N ≤ n → Ogden68.IsUnambiguous G →
      ∃ (N' : Type) (_ : Fintype N') (_ : DecidableEq N') (G' : Ogden68.OgdenCFG N' T),
        Ogden68.IsUnambiguous G' ∧ IsAlmostLooping G' ∧
        ∀ w, Ogden68.Lang G' w ↔ Ogden68.Lang G w := by
    intro n; induction n using Nat.strong_induction_on with
    | h n ih =>
        intro N hFN hDN G hcard hunamb; by_cases hne : ∃ w, Ogden68.Lang G w
        · rcases prune_useful_unambiguous G hunamb hne with
            ⟨N₁, hFN₁, hDN₁, G₁, hcard₁, hunamb₁, hred₁, hlang₁⟩
          by_cases hall : ∀ A : N₁, A ≠ G₁.start → InLoopSet G₁ A
          · refine ⟨N₁, hFN₁, hDN₁, G₁, hunamb₁, ⟨⟨fun A _ => hred₁ A, fun h => absurd
                (let ⟨w, hw⟩ := hne; ⟨w, (hlang₁ w).mpr hw⟩) h⟩, hall, ?_⟩, hlang₁⟩
            by_cases hS : InLoopSet G₁ G₁.start
            · exact Or.inl hS
            · right; intro t
              by_contra hgt; push Not at hgt
              cases ht : t.tree with
              | leaf _ => have hr := t.root_eq; rw [ht] at hr; cases hr
              | node A cs =>
                  have hAS : A = G₁.start := Ogden68.Sym.nt.inj (ht ▸ t.root_eq); subst hAS; rw [ht] at hgt
                  rcases rawTreeCountNT_gt_one_imp_child_hasNT hgt with ⟨ch, hch, hnt⟩
                  rcases List.append_of_mem hch with ⟨l, r, rfl⟩
                  rcases rawTreeHasNT_exists_ctx hnt with ⟨subc, sub, hplug, hsubr⟩
                  let c : Ogden68.RawCtx N₁ T := .step G₁.start l subc r
                  have hplug_full : c.plug sub = t.tree := by simp [c, Ogden68.RawCtx.plug, hplug, ht]
                  have hv := Ogden68.RawCtx.valid_of_plug_valid (hplug_full.symm ▸ t.valid)
                  have hhole := no_nonhole_self_ctx_of_not_inLoopSet hunamb₁ (hred₁ G₁.start) hS
                    c (hsubr ▸ hv.1) rfl
                  simp [c] at hhole
          · push Not at hall
            rcases hall with ⟨B, hBS, hnotB⟩
            rcases inline_nonlooping_unambiguous G₁ hred₁ hunamb₁ B hBS hnotB with
              ⟨N₂, hFN₂, hDN₂, G₂, hcard₂, hunamb₂, hlang₂⟩
            rcases ih (Fintype.card N₂) (lt_of_lt_of_le hcard₂ (le_trans hcard₁ hcard))
                N₂ G₂ (le_refl _) hunamb₂ with
              ⟨N', hFN', hDN', G', hunamb', halm', hlang'⟩
            exact ⟨N', hFN', hDN', G', hunamb', halm', fun w => (hlang' w).trans ((hlang₂ w).trans (hlang₁ w))⟩
        · let G₀ : Ogden68.OgdenCFG Unit T := { start := (), rules := [] }
          have hno : ∀ t : Ogden68.ParseTree G₀, False := by
            intro t; cases h : t.tree with
            | leaf _ => have hr := t.root_eq; rw [h] at hr; cases hr
            | node _ _ => have hv := t.valid; rw [h] at hv; simp [Ogden68.RawTree.Valid, G₀] at hv
          refine ⟨Unit, inferInstance, inferInstance, G₀, fun t₁ => False.elim (hno t₁),
            ⟨⟨fun _ ⟨w, t, _⟩ => False.elim (hno t), fun _ => rfl⟩,
             fun A hA => absurd (Subsingleton.elim A ()) hA,
             Or.inr (fun t => False.elim (hno t))⟩,
            fun w => ⟨fun ⟨t, _⟩ => False.elim (hno t), fun hw => absurd ⟨w, hw⟩ hne⟩⟩
  exact hmain (Fintype.card N) N G (le_refl _) hunamb

/-! ## Section 4: Regular Closure (`Theorem 7.1`) -/

/-- Prefix language `Pref(L) = {u | ∃ v, u ++ v ∈ L}` (used in `[GJLZ24-P2-1]`). -/
def InPref {α : Type} (L : List α → Prop) (u : List α) : Prop :=
  ∃ v, L (u ++ v)

/-- Sink-completed PDA `P'` over `Option Q` (`some q` simulates `P`, `none` is a non-final dead
sink absorbing all further input letters, `[GJLZ24-P2-1]`). -/
def hdSinkCompletePDA {Q α Γ : Type} (P : PDA Q α Γ) : PDA (Option Q) α Γ where
  qI := some P.qI
  trans τ :=
    (∃ τ₀ : PDATransition Q α Γ, P.trans τ₀ ∧
      τ = ⟨some τ₀.src, τ₀.top, τ₀.lbl, some τ₀.dst, τ₀.op⟩) ∨
    (∃ (q : Q) (top : Option Γ) (a : α), τ = ⟨some q, top, some a, none, StackOp.stay top⟩) ∨
    (∃ (top : Option Γ) (a : α), τ = ⟨none, top, some a, none, StackOp.stay top⟩)
  wf := by
    intro τ hτ; rcases hτ with ⟨τ₀, ht, rfl⟩ | ⟨_, top, _, rfl⟩ | ⟨top, _, rfl⟩
    · exact P.wf τ₀ ht
    · exact StackOp.compat_stay top
    · exact StackOp.compat_stay top
  final
    | some q => P.final q
    | none => False

/-- Lifts a `P`-transition into `hdSinkCompletePDA P`. -/
def liftOptTrans {Q α Γ : Type} (τ : PDATransition Q α Γ) : PDATransition (Option Q) α Γ :=
  ⟨some τ.src, τ.top, τ.lbl, some τ.dst, τ.op⟩

/-- Projects a `hdSinkCompletePDA P` transition back to `Q` using default state `q0`. -/
def projOptTrans {Q α Γ : Type} (q0 : Q) (τ : PDATransition (Option Q) α Γ) :
    PDATransition Q α Γ :=
  ⟨τ.src.getD q0, τ.top, τ.lbl, τ.dst.getD q0, τ.op⟩

/-- Sink-completed total resolver `r'` (`[GJLZ24-P2-1]`): queries `runLabel ρ' ++ [a] ∈ Pref(L(P))`
before following `r`, otherwise jumps to or remains in the non-final sink `none`. -/
noncomputable def hdSinkCompleteResolver {Q α Γ : Type} (P : PDA Q α Γ) (r : Resolver Q α Γ) :
    Resolver (Option Q) α Γ := fun ρ' a => by
  classical
  let c' := evalRunConfig (hdSinkCompletePDA P).initConfig ρ'
  exact if h : c'.1.isSome ∧ InPref P.Accepts (runLabel ρ' ++ [a]) then
    liftOptTrans (r (ρ'.map (projOptTrans P.qI)) a)
  else
    ⟨c'.1, c'.2.head?, some a, none, StackOp.stay c'.2.head?⟩

/-- Every valid run of `hdSinkCompletePDA P` ending in `some q` lifts from a valid run of `P`. -/
private theorem hdSinkComplete_back {Q α Γ : Type} {P : PDA Q α Γ} :
    ∀ (ρ' : List (PDATransition (Option Q) α Γ)) (q : Option Q) (s : List Γ)
      (c_end : Config (Option Q) Γ),
      (hdSinkCompletePDA P).IsRunFrom (q, s) ρ' c_end →
      c_end.1.isSome →
      ∃ q₀ q₁ ρ₀, q = some q₀ ∧ c_end.1 = some q₁ ∧
        ρ' = ρ₀.map liftOptTrans ∧ P.IsRunFrom (q₀, s) ρ₀ (q₁, c_end.2) := by
  intro ρ'; induction ρ' with
  | nil =>
      intro q s c_end hr hsome; simp only [PDA.isRunFrom_nil] at hr; subst hr; cases q with
      | none => simp at hsome
      | some q₀ => exact ⟨q₀, q₀, [], rfl, rfl, rfl, rfl⟩
  | cons τ ρ' ih =>
      intro q s c_end ⟨c₁, hst, htl⟩ hsome; rcases hst.1 with ⟨τ₀, ht₀, rfl⟩ | ⟨q₀, top, a, rfl⟩ | ⟨top, a, rfl⟩
      · have hq : q = some τ₀.src := hst.2.1.symm; have hc1 : c₁ = (some τ₀.dst, τ₀.op.toPush ++ s.tail) := hst.2.2.2
        rcases ih (some τ₀.dst) (τ₀.op.toPush ++ s.tail) c_end (hc1 ▸ htl) hsome with ⟨q₁, q₂, ρ₀, hq1, hend, hmap, hr₀⟩
        have hdst : q₁ = τ₀.dst := Option.some.inj hq1.symm; subst hdst
        exact ⟨τ₀.src, q₂, τ₀ :: ρ₀, hq, hend, by simp [liftOptTrans, hmap],
          ⟨(τ₀.dst, τ₀.op.toPush ++ s.tail), ⟨ht₀, rfl, hst.2.2.1, rfl⟩, hr₀⟩⟩
      · have hc1 : c₁ = (none, c₁.2) := Prod.ext (by simp [hst.2.2.2]) rfl
        rcases ih none c₁.2 c_end (hc1 ▸ htl) hsome with ⟨_, _, _, hcontra, _⟩; cases hcontra
      · have hc1 : c₁ = (none, c₁.2) := Prod.ext (by simp [hst.2.2.2]) rfl
        rcases ih none c₁.2 c_end (hc1 ▸ htl) hsome with ⟨_, _, _, hcontra, _⟩; cases hcontra

/-- Every word `w : List α` admits a valid resolver-following run of `hdSinkCompletePDA P`
(totality of `[GJLZ24-P2-1]`), whose endpoint is final iff `P.Accepts w`. -/
theorem hdSinkComplete_total {Q α Γ : Type} {P : PDA Q α Γ} {r : Resolver Q α Γ}
    (hr : IsResolver P r) (w : List α) :
    ∃ ρ' c_end, (hdSinkCompletePDA P).IsRun ρ' c_end ∧
      FollowsResolver (hdSinkCompleteResolver P r) w ρ' ∧
      ((hdSinkCompletePDA P).final c_end.1 ↔ P.Accepts w) := by
  classical
  have hlift_run : ∀ {c c' : Config Q Γ} {ρ : List (PDATransition Q α Γ)},
      P.IsRunFrom c ρ c' →
      (hdSinkCompletePDA P).IsRunFrom (some c.1, c.2) (ρ.map liftOptTrans) (some c'.1, c'.2) := by
    intro c c' ρ; induction ρ generalizing c with
    | nil => intro h; simp only [PDA.isRunFrom_nil] at h; subst h; rfl
    | cons τ ρ ih =>
        intro ⟨c₁, hst, htl⟩
        exact ⟨(some c₁.1, c₁.2),
          ⟨Or.inl ⟨τ, hst.1, rfl⟩, congrArg some hst.2.1, hst.2.2.1,
            by rw [hst.2.2.2]; rfl⟩,
          ih htl⟩
  have hmap_lbl : ∀ ρ : List (PDATransition Q α Γ), runLabel (ρ.map liftOptTrans) = runLabel ρ := by
    intro ρ; induction ρ with
    | nil => rfl
    | cons τ ρ ih => rw [List.map_cons, runLabel_cons_eq, runLabel_cons_eq, ih]; rfl
  have hmap_proj : ∀ ρ : List (PDATransition Q α Γ), (ρ.map liftOptTrans).map (projOptTrans P.qI) = ρ := by
    intro ρ; induction ρ with
    | nil => rfl
    | cons τ ρ ih => simp [liftOptTrans, projOptTrans, ih]
  have htake_pref : ∀ (ρ : List (PDATransition Q α Γ)) (u v : List α),
      runLabel ρ = u ++ v →
      ∃ k ≤ ρ.length, NoTrailingEps (ρ.take k) ∧ runLabel (ρ.take k) = u := by
    intro ρ; induction ρ with
    | nil =>
        intro u v h
        have hu : u = [] := by
          have := congrArg List.length h; simp at this; exact List.eq_nil_of_length_eq_zero (by omega)
        subst hu; exact ⟨0, le_refl 0, noTrailingEps_nil, rfl⟩
    | cons τ ρ ih =>
        intro u v h; cases u with
        | nil => exact ⟨0, Nat.zero_le _, noTrailingEps_nil, rfl⟩
        | cons a u' =>
            cases hτ : τ.lbl with
            | none =>
                rw [runLabel_cons_none _ _ hτ] at h; rcases ih (a :: u') v h with ⟨k, hk, hnte, hl⟩
                have hne : ρ.take k ≠ [] := by intro h0; rw [h0] at hl; simp at hl
                exact ⟨k + 1, Nat.succ_le_succ hk,
                  noTrailingEps_append_of_ne_nil (ρ₁ := [τ]) hne hnte,
                  by simpa [runLabel_cons_none _ _ hτ] using hl⟩
            | some b =>
                rw [runLabel_cons_some _ _ b hτ] at h; simp only [List.cons_append, List.cons.injEq] at h
                rcases h with ⟨rfl, htail⟩; rcases ih u' v htail with ⟨k, hk, hnte, hl⟩
                have hnte' : NoTrailingEps (τ :: ρ.take k) := by
                  cases htk : ρ.take k with
                  | nil => exact noTrailingEps_singleton_some hτ
                  | cons _ _ => exact noTrailingEps_append_of_ne_nil (ρ₁ := [τ]) (by simp) (htk ▸ hnte)
                exact ⟨k + 1, Nat.succ_le_succ hk, hnte', by simp [runLabel_cons_some _ _ b hτ, hl]⟩
  have hpref_run : ∀ u, InPref P.Accepts u →
      ∃ ρ₀ c₀, P.IsRun ρ₀ c₀ ∧ FollowsResolver r u ρ₀ ∧ (P.final c₀.1 ↔ P.Accepts u) := by
    intro u ⟨v, hv⟩; rcases hr (u ++ v) hv with ⟨ρ_wv, c_wv, hr_wv, hf_wv, hfol_wv⟩
    rcases htake_pref ρ_wv u v hfol_wv.2.1 with ⟨k, hk, hnte_u, hlab_u⟩; let ρ_u := ρ_wv.take k
    have hsp : ρ_wv = ρ_u ++ ρ_wv.drop k := (List.take_append_drop k ρ_wv).symm
    rcases (PDA.isRunFrom_append _ _ _ _ _).mp (hsp ▸ hr_wv) with ⟨c_u, hr_u, _⟩
    have hfol_u : FollowsResolver r u ρ_u := by
      refine ⟨hnte_u, hlab_u, ?_⟩
      intro j hj a ha; have hj' : j < ρ_wv.length := by simp [ρ_u] at hj; omega
      have htk : ρ_u.take j = ρ_wv.take j := by simp only [ρ_u, List.take_take]; congr 1; simp [ρ_u] at hj; omega
      have hlt_u : (runLabel (ρ_u.take j)).length < u.length := by
        rw [← hlab_u]; exact runLabel_take_lt_of_noTrailingEps hnte_u hj
      have ha_wv : (u ++ v)[(runLabel (ρ_wv.take j)).length]? = some a := by
        rw [← htk, List.getElem?_append_left hlt_u]; exact ha
      have hget : ρ_u[j]'hj = ρ_wv[j]'hj' := List.getElem_take; rw [hget, htk]; exact hfol_wv.2.2 j hj' a ha_wv
    refine ⟨ρ_u, c_u, hr_u, hfol_u, ⟨fun hf => ⟨ρ_u, c_u, hr_u, hlab_u, hf⟩, fun hacc => ?_⟩⟩
    rcases hr u hacc with ⟨ρ_a, c_a, hr_a, hf_a, hfol_a⟩; have heq : ρ_u = ρ_a := followsResolver_unique hfol_u hfol_a
    subst heq; rw [P.isRunFrom_unique_end hr_u hr_a]; exact hf_a
  have hlift_pref : ∀ u, InPref P.Accepts u →
      ∃ (ρ' : List (PDATransition (Option Q) α Γ)) (c₀ : Config Q Γ),
        (hdSinkCompletePDA P).IsRun ρ' (some c₀.1, c₀.2) ∧
        FollowsResolver (hdSinkCompleteResolver P r) u ρ' ∧
        ((hdSinkCompletePDA P).final (some c₀.1) ↔ P.Accepts u) := by
    intro u hu; rcases hpref_run u hu with ⟨ρ₀, c₀, hr₀, hfol₀, hfin₀⟩
    refine ⟨ρ₀.map liftOptTrans, c₀, hlift_run hr₀, ?_, hfin₀⟩
    refine ⟨?_, by rw [hmap_lbl]; exact hfol₀.2.1, ?_⟩
    · intro τ hlast; have h1 : (ρ₀.map liftOptTrans).getLast? = (ρ₀.getLast?).map liftOptTrans := List.getLast?_map
      rw [h1, Option.map_eq_some_iff] at hlast; rcases hlast with ⟨τ₀, hl₀, rfl⟩; exact hfol₀.1 τ₀ hl₀
    · intro k hk a ha; have hk0 : k < ρ₀.length := by simpa using hk
      have htk : (ρ₀.map liftOptTrans).take k = (ρ₀.take k).map liftOptTrans := (List.map_take (f := liftOptTrans)).symm
      have hsub_run : P.IsRun (ρ₀.take k) (evalRunConfig P.initConfig (ρ₀.take k)) := by
        have hsp : ρ₀ = ρ₀.take k ++ ρ₀.drop k := (List.take_append_drop k ρ₀).symm
        rcases (PDA.isRunFrom_append _ _ _ _ _).mp (hsp ▸ hr₀) with ⟨c_k, hr_k, _⟩
        rwa [evalRunConfig_eq_of_isRunFrom hr_k]
      have hev_k : evalRunConfig (hdSinkCompletePDA P).initConfig ((ρ₀.take k).map liftOptTrans) =
          (some (evalRunConfig P.initConfig (ρ₀.take k)).1,
            (evalRunConfig P.initConfig (ρ₀.take k)).2) :=
        evalRunConfig_eq_of_isRunFrom (hlift_run hsub_run)
      have hpref_ka : InPref P.Accepts (runLabel (ρ₀.take k) ++ [a]) := by
        rcases hu with ⟨v, hv⟩
        have hlen_lt : (runLabel (ρ₀.take k)).length < u.length := by
          rw [← hfol₀.2.1]; exact runLabel_take_lt_of_noTrailingEps hfol₀.1 hk0
        have hu_pref : runLabel (ρ₀.take k) <+: u := by
          rw [← hfol₀.2.1]; refine ⟨runLabel (ρ₀.drop k), ?_⟩; rw [← runLabel_append, List.take_append_drop]
        rcases hu_pref with ⟨rem, hrem⟩
        have ha_eq : u[(runLabel (ρ₀.take k)).length]? = some a := by rwa [htk, hmap_lbl] at ha
        cases rem with
        | nil => have := congrArg List.length hrem; simp at this; omega
        | cons b rem' =>
            have hget : (runLabel (ρ₀.take k) ++ b :: rem')[(runLabel (ρ₀.take k)).length]? = some b := by simp
            rw [hrem, ha_eq] at hget
            exact ⟨rem' ++ v, by rw [Option.some.inj hget]; simpa [← hrem, List.append_assoc] using hv⟩
      rw [List.getElem_map, htk]; unfold hdSinkCompleteResolver; dsimp only; rw [hev_k, hmap_lbl, hmap_proj]
      simp only [Option.isSome_some, hpref_ka, and_self, ↓reduceDIte]
      exact congrArg liftOptTrans (hfol₀.2.2 k hk0 a (by rwa [htk, hmap_lbl] at ha))
  have hsink_run : ∀ (suf : List α) (s : List Γ) (ρ_pre : List (PDATransition (Option Q) α Γ)),
      evalRunConfig (hdSinkCompletePDA P).initConfig ρ_pre = (none, s) →
      ∃ ρ_s, (hdSinkCompletePDA P).IsRunFrom (none, s) ρ_s (none, s) ∧
        NoTrailingEps ρ_s ∧ runLabel ρ_s = suf ∧
        ∀ (k : ℕ) (hk : k < ρ_s.length) (a : α),
          suf[(runLabel (ρ_s.take k)).length]? = some a →
          ρ_s[k]'hk = hdSinkCompleteResolver P r (ρ_pre ++ ρ_s.take k) a := by
    intro suf; induction suf with
    | nil => intro s ρ_pre _; exact ⟨[], rfl, noTrailingEps_nil, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    | cons a suf ih =>
        intro s ρ_pre hpre; let τ : PDATransition (Option Q) α Γ := ⟨none, s.head?, some a, none, StackOp.stay s.head?⟩
        have hst : (hdSinkCompletePDA P).step (none, s) τ (none, s) :=
          ⟨Or.inr (Or.inr ⟨s.head?, a, rfl⟩), rfl, rfl,
            by simp only [τ, StackOp.toPush_stay_append_tail]⟩
        have hpre' : evalRunConfig (hdSinkCompletePDA P).initConfig (ρ_pre ++ [τ]) = (none, s) := by
          rw [evalRunConfig_append, hpre, evalRunConfig, evalRunConfig]; simp only [τ, StackOp.toPush_stay_append_tail]
        rcases ih s (ρ_pre ++ [τ]) hpre' with ⟨ρ_s, hr_s, hnte_s, hl_s, hres_s⟩
        have hnte' : NoTrailingEps (τ :: ρ_s) := by
          cases hρ : ρ_s with
          | nil => exact noTrailingEps_singleton_some rfl
          | cons _ _ => exact noTrailingEps_append_of_ne_nil (ρ₁ := [τ]) (by simp) (hρ ▸ hnte_s)
        refine ⟨τ :: ρ_s, ⟨_, hst, hr_s⟩, hnte', by simp [τ, hl_s], ?_⟩
        intro k hk ch hch; cases k with
        | zero =>
            simp at hch; subst hch; unfold hdSinkCompleteResolver; dsimp only
            simp only [List.take_zero, List.append_nil]; rw [hpre]; simp [τ]
        | succ k' =>
            have hch' : suf[(runLabel (ρ_s.take k')).length]? = some ch := by simpa [τ] using hch
            simpa [List.append_assoc] using hres_s k' (Nat.lt_of_succ_lt_succ hk) ch hch'
  by_cases hw_pref : InPref P.Accepts w
  · rcases hlift_pref w hw_pref with ⟨ρ', c₀, hr', hfol', hfin'⟩; exact ⟨ρ', (some c₀.1, c₀.2), hr', hfol', hfin'⟩
  · have hw_not : ¬ P.Accepts w := fun h => hw_pref ⟨[], by simpa using h⟩
    by_cases h0_pref : InPref P.Accepts []
    · have hex_m : ∃ m < w.length, InPref P.Accepts (w.take m) ∧
          ¬ InPref P.Accepts (w.take (m + 1)) := by
        have hfind : ∀ k ≤ w.length, ¬ InPref P.Accepts (w.take k) →
            ∃ m < k, InPref P.Accepts (w.take m) ∧ ¬ InPref P.Accepts (w.take (m + 1)) := by
          intro k; induction k with
          | zero => intro _ h0; exact absurd h0_pref h0
          | succ k ih =>
              intro hkle hnot; by_cases hk : InPref P.Accepts (w.take k)
              · exact ⟨k, Nat.lt_succ_self k, hk, hnot⟩
              · rcases ih (Nat.le_of_succ_le hkle) hk with ⟨m, hmk, hm1, hm2⟩
                exact ⟨m, Nat.lt_succ_of_lt hmk, hm1, hm2⟩
        exact hfind w.length (le_refl _) (by simpa using hw_pref)
      rcases hex_m with ⟨m, hmlt, hm_in, hm_out⟩; let a := w[m]'hmlt
      have hw_split : w = w.take m ++ [a] ++ w.drop (m + 1) := by
        conv_lhs => rw [← List.take_append_drop (m + 1) w, List.take_succ_eq_append_getElem hmlt]
      have hnot_ma : ¬ InPref P.Accepts (w.take m ++ [a]) := by rwa [← List.take_succ_eq_append_getElem hmlt]
      rcases hlift_pref (w.take m) hm_in with ⟨ρ_m, c_m, hr_m, hfol_m, _⟩
      have he_m : evalRunConfig (hdSinkCompletePDA P).initConfig ρ_m = (some c_m.1, c_m.2) :=
        evalRunConfig_eq_of_isRunFrom hr_m
      let τ_jump : PDATransition (Option Q) α Γ := ⟨some c_m.1, c_m.2.head?, some a, none, StackOp.stay c_m.2.head?⟩
      have hst_j : (hdSinkCompletePDA P).step (some c_m.1, c_m.2) τ_jump (none, c_m.2) :=
        ⟨Or.inr (Or.inl ⟨c_m.1, c_m.2.head?, a, rfl⟩), rfl, rfl,
          by simp only [τ_jump, StackOp.toPush_stay_append_tail]⟩
      have he_mj : evalRunConfig (hdSinkCompletePDA P).initConfig (ρ_m ++ [τ_jump]) = (none, c_m.2) := by
        rw [evalRunConfig_append, he_m, evalRunConfig, evalRunConfig]
        simp only [τ_jump, StackOp.toPush_stay_append_tail]
      rcases hsink_run (w.drop (m + 1)) c_m.2 (ρ_m ++ [τ_jump]) he_mj with ⟨ρ_s, hr_s, hnte_s, hl_s, hres_s⟩
      have hres_j : ∀ (k : ℕ) (hk : k < [τ_jump].length) (ch : α),
          ([a])[(runLabel ([τ_jump].take k)).length]? = some ch →
          [τ_jump][k]'hk = hdSinkCompleteResolver P r ([] ++ ρ_m ++ [τ_jump].take k) ch := by
        intro k hk ch hch; have h0 : k = 0 := by simpa using hk
        subst h0; simp at hch; subst hch
        simp only [List.nil_append, List.take_zero, List.append_nil, List.getElem_cons_zero]
        unfold hdSinkCompleteResolver; dsimp only; rw [he_m, hfol_m.2.1]; simp [hnot_ma, τ_jump]
      have hres_mj := followsResolver_append hfol_m.1 hfol_m.2.1
        (fun k hk ch hch => by simpa using hfol_m.2.2 k hk ch hch) hres_j
      have hnte_mj : NoTrailingEps (ρ_m ++ [τ_jump]) :=
        noTrailingEps_append_of_ne_nil (by simp) (noTrailingEps_singleton_some rfl)
      have hres_all := followsResolver_append hnte_mj (by simp [hfol_m.2.1, τ_jump])
        hres_mj (by simpa only [List.nil_append] using hres_s)
      have hnte_all : NoTrailingEps (ρ_m ++ [τ_jump] ++ ρ_s) := by
        cases h : ρ_s with
        | nil => simpa [h] using hnte_mj
        | cons _ _ => exact noTrailingEps_append_of_ne_nil (by simp) (h ▸ hnte_s)
      refine ⟨ρ_m ++ [τ_jump] ++ ρ_s, (none, c_m.2),
        (PDA.isRunFrom_append _ _ _ _ _).mpr ⟨_,
          (PDA.isRunFrom_append _ _ _ _ _).mpr ⟨_, hr_m,
            (PDA.isRunFrom_singleton _ _ _ _).mpr hst_j⟩, hr_s⟩,
        ⟨hnte_all, by rw [hw_split]; simp [hfol_m.2.1, τ_jump, hl_s], ?_⟩,
        ⟨fun hf => False.elim hf, fun h => absurd h hw_not⟩⟩
      intro k hk ch hch
      simpa [← hw_split, List.append_assoc] using
        hres_all k hk ch (by simpa [← hw_split, List.append_assoc] using hch)
    · cases w with
      | nil =>
          exact ⟨[], (some P.qI, []), rfl, followsResolver_nil _,
            ⟨fun hf => absurd ⟨[], (P.qI, []), rfl, rfl, hf⟩ hw_not, fun h => absurd h hw_not⟩⟩
      | cons a u =>
          let τ0 : PDATransition (Option Q) α Γ := ⟨some P.qI, none, some a, none, .keepBot⟩
          have hst0 : (hdSinkCompletePDA P).step (some P.qI, []) τ0 (none, []) :=
            ⟨Or.inr (Or.inl ⟨P.qI, none, a, rfl⟩), rfl, rfl, rfl⟩
          have he0 : evalRunConfig (hdSinkCompletePDA P).initConfig [τ0] = (none, []) := by
            simp [evalRunConfig, PDA.initConfig, hdSinkCompletePDA, τ0, StackOp.toPush]
          rcases hsink_run u [] [τ0] he0 with ⟨ρ_s, hr_s, hnte_s, hl_s, hres_s⟩
          have hnot_a : ¬ InPref P.Accepts [a] := fun ⟨v, hv⟩ => h0_pref ⟨a :: v, hv⟩
          have hres0 : ∀ (k : ℕ) (hk : k < [τ0].length) (ch : α),
              ([a])[(runLabel ([τ0].take k)).length]? = some ch →
              [τ0][k]'hk = hdSinkCompleteResolver P r ([] ++ [τ0].take k) ch := by
            intro k hk ch hch; have h0 : k = 0 := by simpa using hk
            subst h0; simp at hch; subst hch; unfold hdSinkCompleteResolver; dsimp only
            simp [evalRunConfig, PDA.initConfig, hdSinkCompletePDA, hnot_a, τ0, StackOp.stay]
          have hres_all := followsResolver_append (noTrailingEps_singleton_some (τ := τ0) rfl)
            (by simp [τ0]) hres0 (by simpa using hres_s)
          have hnte_all : NoTrailingEps ([τ0] ++ ρ_s) := by
            cases h : ρ_s with
            | nil => exact noTrailingEps_singleton_some rfl
            | cons _ _ => exact noTrailingEps_append_of_ne_nil (by simp) (h ▸ hnte_s)
          refine ⟨[τ0] ++ ρ_s, (none, []),
            (PDA.isRunFrom_append _ _ _ _ _).mpr
              ⟨_, (PDA.isRunFrom_singleton _ _ _ _).mpr hst0, hr_s⟩,
            ⟨hnte_all, by simp [τ0, hl_s], ?_⟩,
            ⟨fun hf => False.elim hf, fun h => absurd h hw_not⟩⟩
          intro k hk ch hch; simpa using hres_all k hk ch (by simpa using hch)

/-- Product of a total HD-PDA `P'` with a deterministic finite automaton `A : RS59DFA S α` under
any Boolean acceptance combiner `op : Bool → Bool → Bool` (`Theorem 7.1`). -/
noncomputable def hdProductDFA {Q S α Γ : Type} (P : PDA Q α Γ) (A : RS59DFA S α)
    (op : Bool → Bool → Bool) : PDA (Q × S) α Γ where
  qI := (P.qI, A.start)
  trans τ :=
    (∃ (τ₀ : PDATransition Q α Γ) (s : S), P.trans τ₀ ∧ τ₀.lbl = none ∧
      τ = ⟨(τ₀.src, s), τ₀.top, none, (τ₀.dst, s), τ₀.op⟩) ∨
    (∃ (τ₀ : PDATransition Q α Γ) (s : S) (a : α), P.trans τ₀ ∧ τ₀.lbl = some a ∧
      τ = ⟨(τ₀.src, s), τ₀.top, some a, (τ₀.dst, A.step s a), τ₀.op⟩)
  wf := by
    intro τ hτ; rcases hτ with ⟨τ₀, _, ht, _, rfl⟩ | ⟨τ₀, _, _, ht, _, rfl⟩ <;> exact P.wf τ₀ ht
  final qs := by classical exact op (decide (P.final qs.1)) (A.accept qs.2) = true

/-- Boolean combination closure `op(L, R) ∈ HD-CFL` for any `L ∈ HD-CFL`, regular `R`, and
monotone-in-`L` Boolean combiner (`L ∪ R`, `L ∩ R`, `L \ R`) (`Theorem 7.1`). -/
theorem hdCFL_boolOp_rs59DFA {α S : Type} [Fintype S] [DecidableEq S]
    {L : List α → Prop} (hL : IsHDCFL L) (A : RS59DFA S α) (op : Bool → Bool → Bool)
    (hmono : ∀ b, op false b = true → op true b = true) :
    IsHDCFL (fun w => op (by classical exact decide (L w)) (A.accepts w) = true) := by
  classical
  rcases hL with ⟨Q, Γ, hFQ, hDQ, hFG, hDG, P, ⟨r, hr⟩, hLP⟩; let P' := hdSinkCompletePDA P
  let r' := hdSinkCompleteResolver P r; let Pprod := hdProductDFA P' A op
  let projT : PDATransition (Option Q × S) α Γ → PDATransition (Option Q) α Γ :=
    fun τ => ⟨τ.src.1, τ.top, τ.lbl, τ.dst.1, τ.op⟩
  let r_prod : Resolver (Option Q × S) α Γ := fun ρ_p a =>
    let s := (evalRunConfig Pprod.initConfig ρ_p).1.2; let τ' := r' (ρ_p.map projT) a; match τ'.lbl with
    | none => ⟨(τ'.src, s), τ'.top, none, (τ'.dst, s), τ'.op⟩
    | some b => ⟨(τ'.src, s), τ'.top, some b, (τ'.dst, A.step s b), τ'.op⟩
  have hproj_run : ∀ (ρ_p : List (PDATransition (Option Q × S) α Γ)) (q : Option Q) (s : S)
      (st : List Γ) (c_end : Config (Option Q × S) Γ),
      Pprod.IsRunFrom ((q, s), st) ρ_p c_end →
      P'.IsRunFrom (q, st) (ρ_p.map projT) (c_end.1.1, c_end.2) ∧
      c_end.1.2 = A.evalFrom s (runLabel ρ_p) ∧
      runLabel (ρ_p.map projT) = runLabel ρ_p := by
    intro ρ_p; induction ρ_p with
    | nil => intro q s st c_end h; simp only [PDA.isRunFrom_nil] at h; subst h; exact ⟨rfl, rfl, rfl⟩
    | cons τ ρ_p ih =>
        intro q s st c_end ⟨c₁, hst, htl⟩; rcases hst.1 with ⟨τ₀, s₀, ht₀, hl₀, rfl⟩ | ⟨τ₀, s₀, a, ht₀, hl₀, rfl⟩
        · have hqs : (τ₀.src, s₀) = (q, s) := hst.2.1; have hq : τ₀.src = q := (Prod.mk.inj hqs).1
          have hs : s₀ = s := (Prod.mk.inj hqs).2
          have hpeq : projT ⟨(τ₀.src, s₀), τ₀.top, none, (τ₀.dst, s₀), τ₀.op⟩ = τ₀ := by cases τ₀; simp_all [projT]
          have hc1 : c₁ = ((τ₀.dst, s), τ₀.op.toPush ++ st.tail) := by rw [← hs]; exact hst.2.2.2
          rcases ih τ₀.dst s (τ₀.op.toPush ++ st.tail) c_end (hc1 ▸ htl) with ⟨hr', hev, hlb⟩
          refine ⟨⟨(τ₀.dst, τ₀.op.toPush ++ st.tail), ⟨hpeq.symm ▸ ht₀, hq, hst.2.2.1, rfl⟩, hr'⟩,
            by simpa [runLabel] using hev,
            by rw [List.map_cons, runLabel_cons_eq, runLabel_cons_eq, hlb]⟩
        · have hqs : (τ₀.src, s₀) = (q, s) := hst.2.1; have hq : τ₀.src = q := (Prod.mk.inj hqs).1
          have hs : s₀ = s := (Prod.mk.inj hqs).2
          have hpeq : projT ⟨(τ₀.src, s₀), τ₀.top, some a, (τ₀.dst, A.step s₀ a), τ₀.op⟩ = τ₀ := by
            cases τ₀; simp_all [projT]
          have hc1 : c₁ = ((τ₀.dst, A.step s a), τ₀.op.toPush ++ st.tail) := by rw [← hs]; exact hst.2.2.2
          rcases ih τ₀.dst (A.step s a) (τ₀.op.toPush ++ st.tail) c_end (hc1 ▸ htl) with ⟨hr', hev, hlb⟩
          refine ⟨⟨(τ₀.dst, τ₀.op.toPush ++ st.tail), ⟨hpeq.symm ▸ ht₀, hq, hst.2.2.1, rfl⟩, hr'⟩,
            by simpa [runLabel, RS59DFA.evalFrom_cons] using hev,
            by rw [List.map_cons, runLabel_cons_eq, runLabel_cons_eq, hlb]⟩
  have hlift_glob : ∀ (ρ' : List (PDATransition (Option Q) α Γ)) (c_end : Config (Option Q) Γ),
      P'.IsRun ρ' c_end →
      ∃ ρ_p, Pprod.IsRun ρ_p ((c_end.1, A.eval (runLabel ρ')), c_end.2) ∧
        ρ_p.map projT = ρ' ∧ runLabel ρ_p = runLabel ρ' ∧
        (NoTrailingEps ρ' → NoTrailingEps ρ_p) ∧
        ∀ (w : List α), FollowsResolver r' w ρ' → FollowsResolver r_prod w ρ_p := by
    intro ρ' c_end hr'
    have haux : ∀ (ρ' : List (PDATransition (Option Q) α Γ)) (q : Option Q) (s : S)
        (st : List Γ) (c_end : Config (Option Q) Γ),
        P'.IsRunFrom (q, st) ρ' c_end →
        ∃ ρ_p, Pprod.IsRunFrom ((q, s), st) ρ_p ((c_end.1, A.evalFrom s (runLabel ρ')), c_end.2) ∧
          ρ_p.map projT = ρ' ∧ runLabel ρ_p = runLabel ρ' := by
      intro ρ'; induction ρ' with
      | nil => intro q s st c_end h; simp only [PDA.isRunFrom_nil] at h; subst h; exact ⟨[], rfl, rfl, rfl⟩
      | cons τ' ρ' ih =>
          intro q s st c_end ⟨c₁, hst, htl⟩; let s' := match τ'.lbl with | none => s | some a => A.step s a
          let τ_p : PDATransition (Option Q × S) α Γ :=
            match τ'.lbl with
            | none => ⟨(τ'.src, s), τ'.top, none, (τ'.dst, s), τ'.op⟩
            | some a => ⟨(τ'.src, s), τ'.top, some a, (τ'.dst, A.step s a), τ'.op⟩
          have htr_p : Pprod.trans τ_p := by
            cases h : τ'.lbl with
            | none => exact Or.inl ⟨τ', s, hst.1, h, by simp [τ_p, h]⟩
            | some a => exact Or.inr ⟨τ', s, a, hst.1, h, by simp [τ_p, h]⟩
          have hst_p : Pprod.step ((q, s), st) τ_p ((c₁.1, s'), c₁.2) := by
            have hfst : c₁.1 = τ'.dst := congrArg Prod.fst hst.2.2.2
            have hsnd : c₁.2 = τ'.op.toPush ++ st.tail := congrArg Prod.snd hst.2.2.2; cases h : τ'.lbl with
            | none =>
                exact ⟨htr_p, by simp [τ_p, h, hst.2.1], by simp [τ_p, h, hst.2.2.1], by simp [τ_p, s', h, hfst, hsnd]⟩
            | some a =>
                exact ⟨htr_p, by simp [τ_p, h, hst.2.1], by simp [τ_p, h, hst.2.2.1], by simp [τ_p, s', h, hfst, hsnd]⟩
          rcases ih c₁.1 s' c₁.2 c_end htl with ⟨ρ_p, hr_p, hmap_p, hlab_p⟩
          have hev_eq : A.evalFrom s' (runLabel ρ') = A.evalFrom s (runLabel (τ' :: ρ')) := by
            cases h : τ'.lbl with
            | none => simp [s', h, runLabel_cons_none _ _ h]
            | some a => simp [s', h, runLabel_cons_some _ _ a h, RS59DFA.evalFrom_cons]
          refine ⟨τ_p :: ρ_p, ⟨_, hst_p, hev_eq ▸ hr_p⟩,
            by cases τ' with | mk _ _ lbl _ _ => cases lbl <;> simp [projT, τ_p, hmap_p],
            by rw [runLabel_cons_eq, runLabel_cons_eq, hlab_p]; cases h : τ'.lbl <;> simp [τ_p, h]⟩
    rcases haux ρ' P'.qI A.start [] c_end hr' with ⟨ρ_p, hr_p, hmap_p, hlab_p⟩
    have hnte : NoTrailingEps ρ' → NoTrailingEps ρ_p := by
      intro hnte' τ hlast; have h1 : (ρ_p.map projT).getLast? = ρ_p.getLast?.map projT := List.getLast?_map
      rw [hmap_p, hlast] at h1; exact hnte' (projT τ) (by simpa using h1)
    refine ⟨ρ_p, hr_p, hmap_p, hlab_p, hnte, fun w hfol' => ⟨hnte hfol'.1, hlab_p.trans hfol'.2.1, ?_⟩⟩
    intro k hk a ha; have hlen : ρ_p.length = ρ'.length := by rw [← hmap_p, List.length_map]
    have hk' : k < ρ'.length := hlen ▸ hk
    have htk : (ρ_p.take k).map projT = ρ'.take k := by rw [← hmap_p, List.map_take]
    have hlab_k : runLabel (ρ_p.take k) = runLabel (ρ'.take k) := by
      have hpl : ∀ l : List (PDATransition (Option Q × S) α Γ), runLabel (l.map projT) = runLabel l := by
        intro l; induction l with
        | nil => rfl
        | cons u us ihu => rw [List.map_cons, runLabel_cons_eq, runLabel_cons_eq, ihu]
      rw [← htk, hpl]
    have hstep' : ρ'[k]'hk' = r' (ρ'.take k) a := hfol'.2.2 k hk' a (hlab_k ▸ ha)
    have hget_proj : projT (ρ_p[k]'hk) = ρ'[k]'hk' := by
      have h1 := congrArg (fun l => l[k]?) hmap_p
      rw [List.getElem?_map, List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hk'] at h1; exact Option.some.inj h1
    have hsp : ρ_p = ρ_p.take k ++ ρ_p[k]'hk :: ρ_p.drop (k + 1) := by
      conv_lhs => rw [← List.take_append_drop k ρ_p, List.drop_eq_getElem_cons hk]
    rcases (PDA.isRunFrom_append _ _ _ _ _).mp (hsp ▸ hr_p) with ⟨c_k, hr_k, ⟨_, hst_k, _⟩⟩
    have hev_k : evalRunConfig Pprod.initConfig (ρ_p.take k) = c_k := evalRunConfig_eq_of_isRunFrom hr_k
    unfold r_prod; dsimp only; rw [hev_k, htk, ← hstep', ← hget_proj]
    rcases hst_k.1 with ⟨τ₀, s₀, _, hl₀, hτk⟩ | ⟨τ₀, s₀, b, _, hl₀, hτk⟩
    · have hs : s₀ = c_k.1.2 := by have := congrArg Prod.snd hst_k.2.1; rw [hτk] at this; exact this
      rw [hτk, ← hs]
    · have hs : s₀ = c_k.1.2 := by have := congrArg Prod.snd hst_k.2.1; rw [hτk] at this; exact this
      rw [hτk, ← hs]
  have hiff : ∀ w, Pprod.Accepts w ↔ op (decide (L w)) (A.accepts w) = true := by
    intro w; constructor
    · rintro ⟨ρ_p, c_end, hr_p, rfl, hf_p⟩; rcases hproj_run ρ_p P'.qI A.start [] c_end hr_p with ⟨hr', hev, hlb⟩
      have hA_eq : A.accept c_end.1.2 = decide (A.accepts (runLabel ρ_p)) := by
        rw [hev]; change A.accept (A.eval (runLabel ρ_p)) = decide (A.accept (A.eval (runLabel ρ_p)) = true); simp
      change op (decide (P'.final c_end.1.1)) (A.accept c_end.1.2) = true at hf_p; rw [hA_eq] at hf_p
      by_cases hPf : P'.final c_end.1.1
      · have hPw : P.Accepts (runLabel ρ_p) := by
          rcases hdSinkComplete_back (ρ_p.map projT) (some P.qI) [] (c_end.1.1, c_end.2) hr'
              (by cases h1 : c_end.1.1 with
                  | none => rw [h1] at hPf; exact False.elim hPf
                  | some _ => rfl) with ⟨q₀, q₁, ρ₀, hq0, hq1, hmap0, hr₀⟩
          have hq0' : q₀ = P.qI := Option.some.inj hq0.symm; subst hq0'
          have hfin1 : P.final q₁ := by rw [hq1] at hPf; exact hPf
          have hlb0 : runLabel ρ₀ = runLabel ρ_p := by
            have : ∀ l : List (PDATransition Q α Γ), runLabel (l.map liftOptTrans) = runLabel l := by
              intro l; induction l with
              | nil => rfl
              | cons u us ihu => rw [List.map_cons, runLabel_cons_eq, runLabel_cons_eq, ihu]; rfl
            rw [← this ρ₀, ← hmap0, hlb]
          exact ⟨ρ₀, (q₁, c_end.2), hr₀, hlb0, hfin1⟩
        have hLw : L (runLabel ρ_p) := (hLP _).mp hPw; simpa [hPf, hLw] using hf_p
      · by_cases hLw : L (runLabel ρ_p)
        · exact hmono _ (by simpa [hPf] using hf_p) |> fun h => by simpa [hLw] using h
        · simpa [hPf, hLw] using hf_p
    · intro hop; rcases hdSinkComplete_total hr w with ⟨ρ', c_end, hr', hfol', hfin'⟩
      rcases hlift_glob ρ' c_end hr' with ⟨ρ_p, hr_p, _, hlab_p, _, _⟩
      refine ⟨ρ_p, ((c_end.1, A.eval w), c_end.2), hfol'.2.1 ▸ hr_p, hlab_p.trans hfol'.2.1, ?_⟩
      have hdec : decide (P'.final c_end.1) = decide (L w) := by simp only [decide_eq_decide]; exact hfin'.trans (hLP w)
      have hdecA : A.accept (A.eval w) = decide (A.accepts w) := by
        change A.accept (A.eval w) = decide (A.accept (A.eval w) = true); simp
      change op (decide (P'.final c_end.1)) (A.accept (A.eval w)) = true; rw [hdec, hdecA]; exact hop
  refine ⟨Option Q × S, Γ, inferInstance, inferInstance, hFG, hDG, Pprod, ⟨r_prod, ?_⟩, hiff⟩
  intro w hw; have hop := (hiff w).mp hw; rcases hdSinkComplete_total hr w with ⟨ρ', c_end, hr', hfol', hfin'⟩
  rcases hlift_glob ρ' c_end hr' with ⟨ρ_p, hr_p, _, hlab_p, _, hfol_p⟩
  refine ⟨ρ_p, ((c_end.1, A.eval w), c_end.2), hfol'.2.1 ▸ hr_p, ?_, hfol_p w hfol'⟩
  have hdec : decide (P'.final c_end.1) = decide (L w) := by simp only [decide_eq_decide]; exact hfin'.trans (hLP w)
  have hdecA : A.accept (A.eval w) = decide (A.accepts w) := by
    change A.accept (A.eval w) = decide (A.accept (A.eval w) = true); simp
  change op (decide (P'.final c_end.1)) (A.accept (A.eval w)) = true; rw [hdec, hdecA]; exact hop

/-- **`Theorem 7.1` (Closure with regular languages, GJLZ24, `[GJLZ24-P2-1]`):** If `L ∈ HD-CFL`
and `R` is regular (recognized by an `RS59DFA`), then `L ∪ R`, `L ∩ R`, and `L \ R` are in
`HD-CFL`, whereas `R \ L` need not be in `HD-CFL` (witnessed by `Σ* \ B₂ = B₂ᶜ ∉ HD-CFL`). -/
theorem gjlz24_theorem_7_1 :
    (∀ {α S : Type} [Fintype S] [DecidableEq S] {L : List α → Prop},
      IsHDCFL L → ∀ (A : RS59DFA S α),
        IsHDCFL (fun w => L w ∨ A.accepts w) ∧
        IsHDCFL (fun w => L w ∧ A.accepts w) ∧
        IsHDCFL (fun w => L w ∧ ¬ A.accepts w)) ∧
    (∃ (A : RS59DFA Unit AlphaB2), IsHDCFL langB2 ∧
      ¬ IsHDCFL (fun w => A.accepts w ∧ ¬ langB2 w)) := by
  constructor
  · intro α S hFS hDS L hL A; refine ⟨?_, ?_, ?_⟩
    · have h := hdCFL_boolOp_rs59DFA hL A (· || ·) (fun b _ => by simp)
      have heq : (fun w => ((by classical exact decide (L w)) || A.accepts w) = true) =
          (fun w => L w ∨ A.accepts w) := by funext w; classical simp
      exact heq ▸ h
    · have h := hdCFL_boolOp_rs59DFA hL A (· && ·) (fun b hb => by simp at hb)
      have heq : (fun w => ((by classical exact decide (L w)) && A.accepts w) = true) =
          (fun w => L w ∧ A.accepts w) := by funext w; classical simp
      exact heq ▸ h
    · have h := hdCFL_boolOp_rs59DFA hL A (fun b1 b2 => b1 && !b2) (fun b hb => by simp at hb)
      have heq : (fun w => ((by classical exact decide (L w)) && !A.accepts w) = true) =
          (fun w => L w ∧ ¬ A.accepts w) := by funext w; classical simp
      exact heq ▸ h
  · let A_univ : RS59DFA Unit AlphaB2 := { start := (), step := fun _ _ => (), accept := fun _ => true }
    refine ⟨A_univ, gjlz24_lemma_4_2, ?_⟩
    intro h
    have heq : (fun w => A_univ.accepts w ∧ ¬ langB2 w) = (fun w => ¬ langB2 w) := by
      funext w; have : A_univ.accepts w = true := rfl; simp [this]
    exact gjlz24_lemma_4_3 (gjlz24_lemma_3_1_hdcfl_subset_cfl (heq ▸ h))


/-! ## Section 5: Prefix Extraction and Left-Quotient Closure on HD-CFL -/

/-- Prefix extraction for `FollowsResolver`: any resolver-following run on `u ++ v` has a prefix
`ρ.take k` (`k ≤ ρ.length`) that is a resolver-following run on `u` (with `NoTrailingEps`). -/
theorem followsResolver_take_prefix {Q α Γ : Type} {r : Resolver Q α Γ}
    {u v : List α} {ρ : List (PDATransition Q α Γ)}
    (hfol : FollowsResolver r (u ++ v) ρ) :
    ∃ k, k ≤ ρ.length ∧ FollowsResolver r u (ρ.take k) := by
  classical
  have hreach : ∀ (ρ' : List (PDATransition Q α Γ)) (t : ℕ), t ≤ (runLabel ρ').length →
      ∃ k, k ≤ ρ'.length ∧ (runLabel (ρ'.take k)).length = t := by
    intro ρ'; induction ρ' with
    | nil => intro t ht; simp at ht; exact ⟨0, le_refl 0, by simp [ht]⟩
    | cons τ ρ' ih =>
        intro t ht; cases t with
        | zero => exact ⟨0, Nat.zero_le _, by simp⟩
        | succ t' =>
            cases hlbl : τ.lbl with
            | none =>
                rw [runLabel_cons_none _ _ hlbl] at ht; rcases ih (t' + 1) ht with ⟨k, hk, hlen⟩
                exact ⟨k + 1, Nat.succ_le_succ hk, by simp [List.take_succ_cons, hlbl, hlen]⟩
            | some a =>
                rw [runLabel_cons_some _ _ a hlbl, List.length_cons] at ht
                rcases ih t' (Nat.le_of_succ_le_succ ht) with ⟨k, hk, hlen⟩
                exact ⟨k + 1, Nat.succ_le_succ hk, by simp [List.take_succ_cons, hlbl, hlen]⟩
  have hex : ∃ k, k ≤ ρ.length ∧ (runLabel (ρ.take k)).length = u.length :=
    hreach ρ u.length (by rw [hfol.2.1, List.length_append]; omega)
  let k := Nat.find hex; have hk_spec := Nat.find_spec hex
  have hlab_k : runLabel (ρ.take k) = u := by
    have hsp := congrArg runLabel (List.take_append_drop k ρ); rw [runLabel_append, hfol.2.1] at hsp
    have htk := congrArg (List.take u.length) hsp; rw [← hk_spec.2, List.take_left, hk_spec.2, List.take_left] at htk
    exact htk
  have hnte_k : NoTrailingEps (ρ.take k) := by
    cases hk0 : k with
    | zero => simp [noTrailingEps_nil]
    | succ k' =>
        have hk'_lt : k' < ρ.length := by omega
        have hlt_len : (runLabel (ρ.take k')).length ≠ u.length := fun heq =>
          Nat.find_min hex (by omega : k' < k) ⟨by omega, heq⟩
        have htake_eq : ρ.take (k' + 1) = ρ.take k' ++ [ρ[k']'hk'_lt] := List.take_succ_eq_append_getElem hk'_lt
        have hne_none : (ρ[k']'hk'_lt).lbl ≠ none := by
          intro hnone; apply hlt_len; have h1 := congrArg (fun x => (runLabel x).length) htake_eq
          rw [runLabel_append, List.length_append, show runLabel [ρ[k']'hk'_lt] = [] from by
            simp [runLabel, hnone]] at h1
          rw [← hk0] at h1; rw [← hk_spec.2, h1]; simp
        rw [htake_eq]; cases hl : (ρ[k']'hk'_lt).lbl with
        | none => exact absurd hl hne_none
        | some a => exact noTrailingEps_append_of_ne_nil (by simp) (noTrailingEps_singleton_some hl)
  refine ⟨k, hk_spec.1, hnte_k, hlab_k, ?_⟩
  intro i hi a ha; have hi_lt : i < k := by rw [List.length_take_of_le hk_spec.1] at hi; exact hi
  have hi_ρ : i < ρ.length := lt_of_lt_of_le hi_lt hk_spec.1
  have htk_i : (ρ.take k).take i = ρ.take i := by rw [List.take_take, Nat.min_eq_left (le_of_lt hi_lt)]
  have hlt_u : (runLabel (ρ.take i)).length < u.length := by
    rw [← hlab_k]; exact runLabel_take_lt_of_noTrailingEps hnte_k hi |> fun h => by simpa [htk_i] using h
  rw [htk_i] at ha ⊢; rw [List.getElem_take]
  exact hfol.2.2 i hi_ρ a (by rw [List.getElem?_append_left hlt_u]; exact ha)

/-- Embedding `{a, b} ↪ {a, b, c}` used in Section 7 non-closure reductions. -/
def embAB : AlphaAB → Ogden68.Alpha3
  | .a => .a
  | .b => .b

/-- `embAB` is injective. -/
theorem embAB_injective : Function.Injective embAB := by
  intro x y h; cases x <;> cases y <;> first | rfl | cases h

/-- Left-quotient and alphabet-restriction closure on `HD-CFL` (`[GJLZ24-P2-5]`): for any fixed prefix
`pref` over `Alpha3`, if `L []` and `{pref ++ u.map embAB | L u} ∈ HD-CFL`, then `L ∈ HD-CFL`.
Handles an arbitrary non-empty stack `γ_c` pushed by the canonical `pref`-run via a finite `ε`-push
initialization layer while accepting `ε` immediately at the initial state with zero trailing `ε`. -/
theorem stripPrefix_hdcfl (pref : List Ogden68.Alpha3) {L : List AlphaAB → Prop} (h0 : L [])
    (h : IsHDCFL fun w : List Ogden68.Alpha3 => ∃ u, L u ∧ w = pref ++ u.map embAB) :
    IsHDCFL L := by
  classical
  rcases h with ⟨Q, Γ, hFQ, hDQ, hFG, hDG, P, ⟨r, hr⟩, hLP⟩
  rcases hr pref ((hLP pref).mpr ⟨[], h0, by simp⟩) with ⟨ρ_c, ⟨q_c, γ_c⟩, hr_c, hf_c, hfol_c⟩
  let m := γ_c.length; let Q' := Fin (m + 1) ⊕ Q
  let P' : PDA Q' AlphaAB Γ :=
    { qI := .inl ⟨0, Nat.zero_lt_succ m⟩
      trans := fun τ =>
        (∃ (i : Fin m) (top : Option Γ),
          τ = ⟨.inl ⟨i.1, by omega⟩, top, none, .inl ⟨i.1 + 1, by omega⟩,
            StackOp.pushOn top (γ_c[m - (i.1 + 1)]'(by omega))⟩) ∨
        (∃ top : Option Γ, τ = ⟨.inl ⟨m, Nat.lt_succ_self m⟩, top, none, .inr q_c, StackOp.stay top⟩) ∨
        (∃ τ₀ : PDATransition Q Ogden68.Alpha3 Γ, P.trans τ₀ ∧ τ₀.lbl = none ∧
          τ = ⟨.inr τ₀.src, τ₀.top, none, .inr τ₀.dst, τ₀.op⟩) ∨
        (∃ (τ₀ : PDATransition Q Ogden68.Alpha3 Γ) (ch : AlphaAB), P.trans τ₀ ∧ τ₀.lbl = some (embAB ch) ∧
          τ = ⟨.inr τ₀.src, τ₀.top, some ch, .inr τ₀.dst, τ₀.op⟩)
      wf := fun τ hτ => by
        rcases hτ with ⟨_, top, rfl⟩ | ⟨top, rfl⟩ | ⟨τ₀, ht₀, _, rfl⟩ | ⟨τ₀, _, ht₀, _, rfl⟩
        · exact StackOp.compat_pushOn top _
        · exact StackOp.compat_stay top
        · exact P.wf τ₀ ht₀
        · exact P.wf τ₀ ht₀
      final | .inl i => i.1 = 0 | .inr q => P.final q }
  let liftT (τ : PDATransition Q Ogden68.Alpha3 Γ) : PDATransition Q' AlphaAB Γ :=
    ⟨.inr τ.src, τ.top,
      match τ.lbl with | none => none | some .a => some .a | some .b => some .b | some .c => none,
      .inr τ.dst, τ.op⟩
  let unliftT (τ : PDATransition Q' AlphaAB Γ) : PDATransition Q Ogden68.Alpha3 Γ :=
    ⟨match τ.src with | .inl _ => P.qI | .inr q => q, τ.top, τ.lbl.map embAB,
      match τ.dst with | .inl _ => P.qI | .inr q => q, τ.op⟩
  let initStep (i : Fin m) : PDATransition Q' AlphaAB Γ :=
    let top := (γ_c.drop (m - i.1)).head?
    ⟨.inl ⟨i.1, by omega⟩, top, none, .inl ⟨i.1 + 1, by omega⟩,
      StackOp.pushOn top (γ_c[m - (i.1 + 1)]'(by omega))⟩
  let enterStep : PDATransition Q' AlphaAB Γ :=
    ⟨.inl ⟨m, Nat.lt_succ_self m⟩, γ_c.head?, none, .inr q_c, StackOp.stay γ_c.head?⟩
  let ρ_init : List (PDATransition Q' AlphaAB Γ) := List.ofFn initStep ++ [enterStep]
  let r' : Resolver Q' AlphaAB Γ := fun ρ' next =>
    if hlt : ρ'.length < m then initStep ⟨ρ'.length, hlt⟩
    else if ρ'.length = m then enterStep
    else liftT (r (ρ_c ++ (ρ'.drop (m + 1)).map unliftT) (embAB next))
  have hdrop_cons : ∀ (i : Fin m), γ_c[m - (i.1 + 1)]'(by omega) :: γ_c.drop (m - i.1) = γ_c.drop (m - (i.1 + 1)) := by
    intro i; have h1 : m - (i.1 + 1) < γ_c.length := by omega
    have h3 : m - i.1 = m - (i.1 + 1) + 1 := by omega
    rw [h3]; exact (List.drop_eq_getElem_cons h1).symm
  have hunlift : ∀ (ρ : List (PDATransition Q' AlphaAB Γ)) (q₁ : Q) (s₁ : List Γ) (c_end : Config Q' Γ),
      P'.IsRunFrom (.inr q₁, s₁) ρ c_end →
      ∃ q₂ ρ₀, c_end.1 = .inr q₂ ∧ P.IsRunFrom (q₁, s₁) ρ₀ (q₂, c_end.2) ∧
        runLabel ρ₀ = (runLabel ρ).map embAB := by
    intro ρ; induction ρ with
    | nil => intro q₁ s₁ c_end hr; rw [PDA.isRunFrom_nil] at hr; subst hr; exact ⟨q₁, [], rfl, rfl, rfl⟩
    | cons τ ρ ih =>
        intro q₁ s₁ c_end ⟨c₁, hst, htl⟩
        rcases hst.1 with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨τ₀, ht₀, hl₀, rfl⟩ | ⟨τ₀, ch, ht₀, hl₀, rfl⟩
        · have h0 := hst.2.1; cases h0
        · have h0 := hst.2.1; cases h0
        · have hsrc : τ₀.src = q₁ := Sum.inr.inj hst.2.1
          rcases ih τ₀.dst _ c_end (hst.2.2.2 ▸ htl) with ⟨q₂, ρ₀, hce, hr₀, hlab₀⟩
          exact ⟨q₂, τ₀ :: ρ₀, hce, ⟨_, ⟨ht₀, hsrc, hst.2.2.1, rfl⟩, hr₀⟩,
            by rw [runLabel_cons_none _ _ hl₀, runLabel_cons_none _ _ rfl, hlab₀]⟩
        · have hsrc : τ₀.src = q₁ := Sum.inr.inj hst.2.1
          rcases ih τ₀.dst _ c_end (hst.2.2.2 ▸ htl) with ⟨q₂, ρ₀, hce, hr₀, hlab₀⟩
          exact ⟨q₂, τ₀ :: ρ₀, hce, ⟨_, ⟨ht₀, hsrc, hst.2.2.1, rfl⟩, hr₀⟩,
            by rw [runLabel_cons_some _ _ _ hl₀, runLabel_cons_some _ _ ch rfl, List.map_cons, hlab₀]⟩
  have hinit_sound : ∀ (rem : ℕ) (i : Fin (m + 1)), m - i.1 = rem →
      ∀ ρ c_end, P'.IsRunFrom (.inl i, γ_c.drop (m - i.1)) ρ c_end → P'.final c_end.1 →
      (i.1 = 0 ∧ ρ = []) ∨
        (∃ ρ_sim, P'.IsRunFrom (.inr q_c, γ_c) ρ_sim c_end ∧ runLabel ρ_sim = runLabel ρ) := by
    intro rem; induction rem with
    | zero =>
        intro i hrem ρ c_end hr hf; have him : i.1 = m := by have := i.isLt; omega
        cases ρ with
        | nil => rw [PDA.isRunFrom_nil] at hr; subst hr; exact Or.inl ⟨hf, rfl⟩
        | cons τ ρ' =>
            rcases hr with ⟨c₁, hst, htl⟩
            rcases hst.1 with ⟨j, _, rfl⟩ | ⟨top, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩
            · have := Fin.mk.inj (Sum.inl.inj hst.2.1); omega
            · have htop : top = (γ_c.drop (m - i.1)).head? := hst.2.2.1
              have h0d : γ_c.drop (m - i.1) = γ_c := by rw [him, Nat.sub_self, List.drop_zero]
              have hc1 : c₁ = (.inr q_c, γ_c) := by
                have := hst.2.2.2; rw [htop, StackOp.toPush_stay_append_tail, h0d] at this; exact this
              exact Or.inr ⟨ρ', hc1 ▸ htl, by rw [runLabel_cons_none _ _ rfl]⟩
            · have h0 := hst.2.1; cases h0
            · have h0 := hst.2.1; cases h0
    | succ rem ih =>
        intro i hrem ρ c_end hr hf; cases ρ with
        | nil => rw [PDA.isRunFrom_nil] at hr; subst hr; exact Or.inl ⟨hf, rfl⟩
        | cons τ ρ' =>
            rcases hr with ⟨c₁, hst, htl⟩
            rcases hst.1 with ⟨j, top, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩
            · have hji : j.1 = i.1 := Fin.mk.inj (Sum.inl.inj hst.2.1)
              have htop : top = (γ_c.drop (m - i.1)).head? := hst.2.2.1
              have hc1 : c₁ = (.inl ⟨i.1 + 1, by omega⟩, γ_c.drop (m - (i.1 + 1))) := by
                have h2 := hst.2.2.2; rw [htop, StackOp.toPush_pushOn_append_tail] at h2
                have h3 : γ_c[m - (j.1 + 1)]'(by omega) = γ_c[m - (i.1 + 1)]'(by omega) := by congr 1; omega
                rw [h3, hdrop_cons ⟨i.1, by omega⟩] at h2
                simpa [Fin.ext_iff, hji] using h2
              rcases ih ⟨i.1 + 1, by omega⟩ (by dsimp; omega) ρ' c_end (hc1 ▸ htl) hf with ⟨h0i, _⟩ | ⟨ρ_sim, hrs, hls⟩
              · exact absurd h0i (Nat.succ_ne_zero _)
              · exact Or.inr ⟨ρ_sim, hrs, by rw [runLabel_cons_none _ _ rfl, hls]⟩
            · have := Fin.mk.inj (Sum.inl.inj hst.2.1); omega
            · have h0 := hst.2.1; cases h0
            · have h0 := hst.2.1; cases h0
  have hinit_pref : ∀ (k : ℕ) (hk : k ≤ m),
      P'.IsRunFrom P'.initConfig ((List.ofFn initStep).take k)
        (.inl ⟨k, by omega⟩, γ_c.drop (m - k)) := by
    intro k; induction k with
    | zero => intro _; simp [P', PDA.initConfig, m]
    | succ k ih =>
        intro hk; have hklt : k < (List.ofFn initStep).length := by simp; omega
        rw [List.take_succ_eq_append_getElem hklt, PDA.isRunFrom_append]
        refine ⟨(.inl ⟨k, by omega⟩, γ_c.drop (m - k)), ih (by omega),
          (PDA.isRunFrom_singleton _ _ _ _).mpr ?_⟩
        simp only [List.getElem_ofFn]; refine ⟨Or.inl ⟨⟨k, by omega⟩, _, rfl⟩, rfl, rfl, ?_⟩
        simp only [initStep, StackOp.toPush_pushOn_append_tail, hdrop_cons ⟨k, by omega⟩]
  have hρ_init_run : P'.IsRunFrom P'.initConfig ρ_init (.inr q_c, γ_c) := by
    have h1 := hinit_pref m (le_refl m); rw [List.take_of_length_le (by simp), Nat.sub_self, List.drop_zero] at h1
    refine (PDA.isRunFrom_append _ _ _ _ _).mpr ⟨_, h1, (PDA.isRunFrom_singleton _ _ _ _).mpr ?_⟩
    exact ⟨Or.inr (Or.inl ⟨γ_c.head?, rfl⟩), rfl, rfl, by simp [enterStep, StackOp.toPush_stay_append_tail]⟩
  have hρ_init_lab : runLabel ρ_init = [] := by
    have haux : ∀ (l : List (PDATransition Q' AlphaAB Γ)), (∀ τ ∈ l, τ.lbl = none) → runLabel l = [] := by
      intro l; induction l with
      | nil => intro _; rfl
      | cons t l ih =>
          intro h; rw [runLabel_cons_none _ _ (h t List.mem_cons_self),
            ih fun x hx => h x (List.mem_cons_of_mem _ hx)]
    exact haux ρ_init fun τ hτ => by
      simp only [ρ_init, List.mem_append, List.mem_ofFn, List.mem_singleton] at hτ
      rcases hτ with ⟨i, rfl⟩ | rfl <;> rfl
  have hρ_init_len : ρ_init.length = m + 1 := by simp [ρ_init]
  have hcomplete : ∀ u, L u → ∃ ρ c_end, P'.IsRun ρ c_end ∧ P'.final c_end.1 ∧ FollowsResolver r' u ρ := by
    intro u hu; cases u with
    | nil => exact ⟨[], P'.initConfig, rfl, rfl, noTrailingEps_nil, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    | cons ch0 u' =>
        have hPacc : P.Accepts (pref ++ (ch0 :: u').map embAB) := (hLP _).mpr ⟨ch0 :: u', hu, rfl⟩
        rcases hr _ hPacc with ⟨ρ, c_end, hrρ, hfρ, hfolρ⟩
        rcases followsResolver_take_prefix hfolρ with ⟨k, hk, hfol_k⟩
        have hρc_eq : ρ.take k = ρ_c := followsResolver_unique hfol_k hfol_c; let ρ_tail := ρ.drop k
        have hsp : ρ = ρ_c ++ ρ_tail := by rw [← hρc_eq]; exact (List.take_append_drop k ρ).symm
        have htail_lab : runLabel ρ_tail = (ch0 :: u').map embAB := by
          have h1 := congrArg runLabel hsp; rw [runLabel_append, hfolρ.2.1, hfol_c.2.1] at h1
          exact (List.append_cancel_left h1).symm
        have htail_ne : ρ_tail ≠ [] := fun h => by rw [h] at htail_lab; simp at htail_lab
        have htail_nte : NoTrailingEps ρ_tail := fun τ hlast =>
          hfolρ.1 τ (by rw [hsp, List.getLast?_append_of_ne_nil _ htail_ne]; exact hlast)
        rcases (PDA.isRunFrom_append _ _ _ _ _).mp (hsp ▸ hrρ) with ⟨cm, hr1, hr_tail⟩
        have hcm : cm = (q_c, γ_c) := P.isRunFrom_unique_end hr1 hr_c; subst hcm
        have hno_c : ∀ τ ∈ ρ_tail, τ.lbl ≠ some .c := fun τ hτ hlc => by
          have hmem_l : ∀ (l : List (PDATransition Q Ogden68.Alpha3 Γ)), τ ∈ l → .c ∈ runLabel l := by
            intro l; induction l with
            | nil => intro h; simp at h
            | cons x xs ih =>
                intro ht; rcases List.mem_cons.mp ht with rfl | ht'
                · rw [runLabel_cons_some _ _ .c hlc]; exact List.mem_cons_self
                · cases hxl : x.lbl with
                  | none => rw [runLabel_cons_none _ _ hxl]; exact ih ht'
                  | some y => rw [runLabel_cons_some _ _ y hxl]; exact List.mem_cons_of_mem _ (ih ht')
          have hmc : Ogden68.Alpha3.c ∈ (ch0 :: u').map embAB := htail_lab ▸ hmem_l ρ_tail hτ
          rcases List.mem_map.mp hmc with ⟨ch1, _, hch1⟩; cases ch1 <;> cases hch1
        have hlift_run : ∀ (l : List (PDATransition Q Ogden68.Alpha3 Γ)) (c₁ c₂ : Config Q Γ),
            P.IsRunFrom c₁ l c₂ → (∀ τ ∈ l, τ.lbl ≠ some .c) →
            P'.IsRunFrom (.inr c₁.1, c₁.2) (l.map liftT) (.inr c₂.1, c₂.2) ∧
            (runLabel (l.map liftT)).map embAB = runLabel l ∧
            (l.map liftT).map unliftT = l := by
          intro l; induction l with
          | nil => intro c₁ c₂ h _; rw [PDA.isRunFrom_nil] at h; subst h; exact ⟨rfl, rfl, rfl⟩
          | cons τ l ih =>
              intro c₁ c₂ ⟨cm, hst, htl⟩ hnc
              rcases ih cm c₂ htl (fun x hx => hnc x (List.mem_cons_of_mem _ hx)) with ⟨hrl, hlabl, hunl⟩
              have hτnc := hnc τ List.mem_cons_self
              have hdst : (Sum.inr cm.1, cm.2) = ((liftT τ).dst, (liftT τ).op.toPush ++ c₁.2.tail) := by rw [hst.2.2.2]
              have hstep : P'.step (.inr c₁.1, c₁.2) (liftT τ) (.inr cm.1, cm.2) := by
                cases htlb : τ.lbl with
                | none =>
                    exact ⟨Or.inr (Or.inr (Or.inl ⟨τ, hst.1, htlb, by simp [liftT, htlb]⟩)),
                      congrArg Sum.inr hst.2.1, hst.2.2.1, hdst⟩
                | some s => cases s with
                  | a => exact ⟨Or.inr (Or.inr (Or.inr ⟨τ, .a, hst.1, htlb, by simp [liftT, htlb]⟩)),
                      congrArg Sum.inr hst.2.1, hst.2.2.1, hdst⟩
                  | b => exact ⟨Or.inr (Or.inr (Or.inr ⟨τ, .b, hst.1, htlb, by simp [liftT, htlb]⟩)),
                      congrArg Sum.inr hst.2.1, hst.2.2.1, hdst⟩
                  | c => exact absurd htlb hτnc
              have hlab1 : (runLabel (liftT τ :: l.map liftT)).map embAB = runLabel (τ :: l) := by
                cases htlb : τ.lbl with
                | none => rw [runLabel_cons_none _ _ (by simp [liftT, htlb]), runLabel_cons_none _ _ htlb, hlabl]
                | some s => cases s with
                  | a =>
                      rw [runLabel_cons_some _ _ .a (by simp [liftT, htlb]), runLabel_cons_some _ _ .a htlb,
                        List.map_cons, hlabl]; rfl
                  | b =>
                      rw [runLabel_cons_some _ _ .b (by simp [liftT, htlb]), runLabel_cons_some _ _ .b htlb,
                        List.map_cons, hlabl]; rfl
                  | c => exact absurd htlb hτnc
              have hun1 : unliftT (liftT τ) = τ := by
                cases τ with | mk s1 t1 l1 d1 o1 =>
                cases l1 with | none => rfl | some s => cases s with
                  | a => rfl | b => rfl | c => exact absurd rfl hτnc
              exact ⟨⟨_, hstep, hrl⟩, hlab1, by simp [hun1, hunl]⟩
        rcases hlift_run ρ_tail (q_c, γ_c) c_end hr_tail hno_c with ⟨hr_sim, hlab_sim_m, _⟩
        have hlab_sim : runLabel (ρ_tail.map liftT) = ch0 :: u' :=
          (List.map_injective_iff.mpr embAB_injective) (hlab_sim_m.trans htail_lab)
        have hnte_sim : NoTrailingEps (ρ_tail.map liftT) := fun τ' hlast => by
          rw [List.getLast?_map, Option.map_eq_some_iff] at hlast; rcases hlast with ⟨τ, hτl, rfl⟩
          have h1 := htail_nte τ hτl; have h2 := hno_c τ (List.mem_of_getLast? hτl); cases hl : τ.lbl with
          | none => simp [hl] at h1
          | some s => cases s with | a => simp [liftT, hl] | b => simp [liftT, hl] | c => exact absurd hl h2
        refine ⟨ρ_init ++ ρ_tail.map liftT, (.inr c_end.1, c_end.2),
          (PDA.isRunFrom_append _ _ _ _ _).mpr ⟨_, hρ_init_run, hr_sim⟩, hfρ,
          noTrailingEps_append_of_ne_nil (by simp [htail_ne]) hnte_sim,
          by rw [runLabel_append, hρ_init_lab, List.nil_append, hlab_sim], ?_⟩
        intro idx hidx ch hch
        have htk_len : ((ρ_init ++ ρ_tail.map liftT).take idx).length = idx := by
          rw [List.length_take, Nat.min_eq_left (le_of_lt hidx)]
        by_cases hlt : idx < m
        · have hidx1 : idx < (List.ofFn initStep).length := by simp; omega
          rw [List.getElem_append_left (by rw [hρ_init_len]; omega)]
          simp only [ρ_init, List.getElem_append_left hidx1, List.getElem_ofFn, r', htk_len, hlt, ↓reduceDIte]
        · by_cases heq : idx = m
          · subst heq; rw [List.getElem_append_left (by rw [hρ_init_len]; omega)]
            simp only [ρ_init, List.getElem_append_right (by simp : (List.ofFn initStep).length ≤ m),
              List.length_ofFn, Nat.sub_self, List.getElem_cons_zero, r', htk_len, Nat.lt_irrefl,
              ↓reduceDIte, ↓reduceIte]
          · have hge : m + 1 ≤ idx := by omega
            let j := idx - (m + 1)
            have hj : j < ρ_tail.length := by rw [List.length_append, hρ_init_len, List.length_map] at hidx; omega
            have htk_full : (ρ_init ++ ρ_tail.map liftT).take idx = ρ_init ++ (ρ_tail.take j).map liftT := by
              rw [List.take_append, List.take_of_length_le (by rw [hρ_init_len]; omega), hρ_init_len, List.map_take]
            have hdrop_tk : ((ρ_init ++ ρ_tail.map liftT).take idx).drop (m + 1) = (ρ_tail.take j).map liftT := by
              rw [htk_full, List.drop_append_of_le_length (by rw [hρ_init_len]),
                show ρ_init.drop (m + 1) = [] from by rw [← hρ_init_len, List.drop_length], List.nil_append]
            have hun_j : ((ρ_tail.take j).map liftT).map unliftT = ρ_tail.take j := by
              rcases P.isRunFrom_take hr_tail j with ⟨cj, hrj, _⟩
              exact (hlift_run (ρ_tail.take j) (q_c, γ_c) cj hrj fun t ht =>
                hno_c t (List.mem_of_mem_take ht)).2.2
            have hlab_j_len : (runLabel ((ρ_init ++ ρ_tail.map liftT).take idx)).length =
                (runLabel (ρ_tail.take j)).length := by
              rw [htk_full, runLabel_append, hρ_init_lab, List.nil_append]
              rcases P.isRunFrom_take hr_tail j with ⟨cj, hrj, _⟩
              have hm_eq := (hlift_run (ρ_tail.take j) (q_c, γ_c) cj hrj fun t ht =>
                hno_c t (List.mem_of_mem_take ht)).2.1
              rw [← hm_eq, List.length_map]
            have hidx_ρ : ρ_c.length + j < ρ.length := by rw [hsp, List.length_append]; omega
            have htk_ρ : ρ.take (ρ_c.length + j) = ρ_c ++ ρ_tail.take j := by
              rw [hsp, List.take_append, List.take_of_length_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
            have hch_ρ : (pref ++ (ch0 :: u').map embAB)[(runLabel (ρ.take (ρ_c.length + j))).length]? =
                some (embAB ch) := by
              rw [htk_ρ, runLabel_append, hfol_c.2.1, List.length_append,
                List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
                List.getElem?_map, ← hlab_j_len, hch]; rfl
            have hres_ρ := hfolρ.2.2 (ρ_c.length + j) hidx_ρ (embAB ch) hch_ρ
            have hget_ρ : ρ[ρ_c.length + j]'hidx_ρ = ρ_tail[j]'hj := by
              have h1 : ρ[ρ_c.length + j]'hidx_ρ = (ρ_c ++ ρ_tail)[ρ_c.length + j]'(hsp ▸ hidx_ρ) := by simp only [hsp]
              rw [h1, List.getElem_append_right (Nat.le_add_right _ _)]; simp
            rw [hget_ρ, htk_ρ] at hres_ρ
            have hget_lhs : (ρ_init ++ ρ_tail.map liftT)[idx]'hidx = liftT (ρ_tail[j]'hj) := by
              rw [List.getElem_append_right (by rw [hρ_init_len]; exact hge), List.getElem_map]; congr 2; omega
            rw [hget_lhs]
            simp only [r', htk_len, show ¬ idx < m by omega, show idx ≠ m by omega, ↓reduceDIte, ↓reduceIte,
              hdrop_tk, hun_j]
            exact congrArg liftT hres_ρ
  have hiff : ∀ u, P'.Accepts u ↔ L u := by
    intro u; constructor
    · rintro ⟨ρ, c_end, hr, rfl, hf⟩
      have hr0 : P'.IsRunFrom (.inl ⟨0, Nat.zero_lt_succ m⟩, γ_c.drop (m - 0)) ρ c_end := by
        rw [Nat.sub_zero, List.drop_length]; exact hr
      rcases hinit_sound m ⟨0, Nat.zero_lt_succ m⟩ (Nat.sub_zero m) ρ c_end hr0 hf with ⟨_, rfl⟩ | ⟨ρ_sim, hrs, hls⟩
      · exact h0
      · rcases hunlift ρ_sim q_c γ_c c_end hrs with ⟨q₂, ρ₀, hce, hr₀, hlab₀⟩
        have hPa : P.Accepts (pref ++ (runLabel ρ).map embAB) :=
          ⟨ρ_c ++ ρ₀, (q₂, c_end.2), (PDA.isRunFrom_append _ _ _ _ _).mpr ⟨_, hr_c, hr₀⟩,
            by rw [runLabel_append, hfol_c.2.1, hlab₀, hls], by rw [hce] at hf; exact hf⟩
        rcases (hLP _).mp hPa with ⟨u', hu', heq⟩
        rwa [(List.map_injective_iff.mpr embAB_injective) (List.append_cancel_left heq)]
    · intro hu; rcases hcomplete u hu with ⟨ρ, c_end, hr, hf, hfol⟩; exact ⟨ρ, c_end, hr, hfol.2.1, hf⟩
  exact ⟨Q', Γ, inferInstance, inferInstance, hFG, hDG, P', ⟨r', fun u hu => hcomplete u ((hiff u).mp hu)⟩, hiff⟩

end PNP.GJLZ24
