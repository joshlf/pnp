/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.RelativizedWPHPRestingCore
import PNP.KrajicekResKWPHPSwitchCore

/-!
# AMO `k`-DNF Switching Lemma & Restriction Calculus for `relWPHPCNF`

This module develops the restriction-transfer calculus and the exact finite-counting `k`-DNF
switching lemma for the relativized weak pigeonhole principle `relWPHPCNF m r n` under
structured partial-matching restrictions inspired by Atserias–Müller–Oliva (*J. Symbolic Logic*
80(2):450–476, 2015; *CCC 2013*), Segerlind–Buss–Impagliazzo (*SIAM J. Comput.* 2004), and
Krajíček (*Fundamenta Mathematicae* 2001).

## Main Components

1. **Section 1 (General `Res(k)` Substitution & Restriction Transfer Calculus):**
   - Defines partial-assignment + variable-renaming substitutions `VarSubst N M`, literal/term/DNF
     /clause substitution (`substLit`, `substTerm`, `substDNF`, `substClause`), and proves
     `resK_subst_transfer`: any `ResKProof k cnf₁` translates into a `ResKProof k cnf₂` of
     explicitly bounded line count (`2 * π.lineCount`) and symbol size
     (`≤ (2 * W + 2) * π.symbolSize`) whenever `σ` covers `cnf₁` from `cnf₂`.
   - Instantiates exact `Res(k)` restriction transfers for `relWPHPCNF`:
     - `relWPHP_resK_resting_mono` (shrinking resting universe `r₂ → r₁`),
     - `relWPHP_resK_restrict_canonical` (canonical `t`-matching `relWPHPCNF m r n →
       relWPHPCNF (m - t) (r - t) (n - t)`),
     - `relWPHP_resK_collapse_to_wphp` (resting-layer collapse `relWPHPCNF m r n →
       wphpSurplusCNF m n` for `m ≤ r`),
     - `relWPHP_resK_collapse_to_php` (strict collapse `relWPHPCNF (n + 1) r n → phpCNF n`).

2. **Section 2 (AMO Structured Hole-Matching Restriction Space & Exact-Counting `k`-DNF Switching
   Lemma):**
   - Defines the AMO resting-hole restriction `amoHoleRes` over `holeSpace n G`, the active-slot
     projection `relCollapseSubst`, and the canonical hole-splitting decision tree
     `amoSwitchTree` over `ResKDNF (relVarCount (2 * n) r n)`.
   - Proves by exact finite counting over `holeSpace n G` (`amo_kdNf_switching_lemma`,
     `amo_kdNf_switching_eval`, `amo_kdNf_switching_height_le`) that for every `n ≥ 2 ^ 20`,
     every `r ≥ 2 * n`, every `1 ≤ k' < 2 * krD n`, every `s₀ : Nat`, and every `k'`-DNF `F`
     over `relVarCount (2 * n) r n`:
     - the failure set satisfies `krCountTrue fail (holeSpace n G) * 2 ^ (s₀ + 8) ≤ (holeSpace n G).length`;
     - on every non-failing outcome `u`, `amoSwitchTree` agrees with `applyResDNF (amoHoleRes ...) F`
       on all hole-injective assignments and has height `≤ amoHeightBound n k' s₀`, querying only
       active resting-hole variables `q_{j, k}` (`j < 2 * n`).

3. **Section 3 (AMO `Res(k)`-to-Shallow-Decision-Tree & Narrow-`DAGRes` Simulation):**
   - Proves `amo_resK_to_shallow_tree`: every `Res(k)` refutation `π` of `relWPHPCNF (2 * n) r n`
     with `π.symbolSize ≤ 2 ^ s₀` collapses under a single surviving `GoodHoleOutcome G u`
     restriction `amoHoleRes n r hn0 hr G u` so that every line of `π` is computed on
     hole-injective assignments by a decision tree of height `≤ amoHeightBound n (max k 1) s₀`.
   - Proves `amo_resK_to_narrow_dagRes`: converts `π : ResKProof k (relWPHPCNF (2 * n) r n)` with
     `π.lineCount ≤ 2 ^ s₀` into a `DAGResProof` of the restricted `wphpSurplusCNF (2 * n) n`
     of width `≤ 3 * max (2 * krD n) (amoHeightBound n (max k 1) (s₀ + 1))`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.AMORelWPHPSwitching

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.ResKCoreAndHierarchy
open PNP.ParallelKtAndWeakProofBarrier
open PNP.ResKSwitchingCore hiding countTrue sumMap
open PNP.WeakPigeonholeComposition
open PNP.BussPudlakLiarGame
open PNP.AC0FregePHPLowerBound
open PNP.KrajicekResKWPHPExpanderCore
open PNP.KrajicekResKWPHPLowerBound
open PNP.KrajicekResKWPHPSwitchCore
open PNP.RelativizedWPHPResting

/-! ## Section 1: General `Res(k)` Substitution & Restriction Transfer Calculus -/

/-- A combined partial assignment and variable renaming `Fin N → Bool ⊕ Fin M`:
`Sum.inl b` fixes the variable to constant `b`; `Sum.inr u` renames it to target variable `u`. -/
abbrev VarSubst (N M : Nat) := Fin N → Bool ⊕ Fin M

/-- Pull back a target assignment `a : Assignment M` along `σ : VarSubst N M`. -/
def pullAssign {N M : Nat} (σ : VarSubst N M) (a : Assignment M) : Assignment N :=
  fun v =>
    match σ v with
    | .inl b => b
    | .inr u => a u

/-- Evaluate a literal under substitution `σ`: `Sum.inl b` if fixed to constant `b`, `Sum.inr l'`
if renamed to target literal `l'`. -/
def substLit {N M : Nat} (σ : VarSubst N M) (l : Lit N) : Bool ⊕ Lit M :=
  match σ l.var with
  | .inl b => .inl (b == l.sign)
  | .inr u => .inr ⟨u, l.sign⟩

/-- Semantic agreement of `substLit` with `pullAssign`. -/
theorem substLit_eval {N M : Nat} (σ : VarSubst N M) (l : Lit N) (a : Assignment M) :
    match substLit σ l with
    | .inl b => l.eval (pullAssign σ a) = b
    | .inr l' => l.eval (pullAssign σ a) = l'.eval a := by
  dsimp only [substLit, Lit.eval, pullAssign]
  cases σ l.var <;> rfl

/-- `substLit` commutes with `negLit`. -/
theorem substLit_negLit {N M : Nat} (σ : VarSubst N M) (l : Lit N) :
    substLit σ (negLit l) =
      match substLit σ l with
      | .inl b => .inl (!b)
      | .inr l' => .inr (negLit l') := by
  dsimp only [substLit, negLit]
  cases h : σ l.var with
  | inl b => cases b <;> cases l.sign <;> rfl
  | inr u => rfl

/-- Check whether literal `l` is forced to `true` by `σ`. -/
def litTrueBySubst {N M : Nat} (σ : VarSubst N M) (l : Lit N) : Bool :=
  match substLit σ l with
  | .inl true => true
  | _ => false

/-- Check whether literal `l` is forced to `false` by `σ`. -/
def litFalseBySubst {N M : Nat} (σ : VarSubst N M) (l : Lit N) : Bool :=
  match substLit σ l with
  | .inl false => true
  | _ => false

/-- Substitute a conjunctive term `t : ResKTerm N`: `none` if any literal is falsified, otherwise
keep only the renamed non-constant literals. -/
def substTerm {N M : Nat} (σ : VarSubst N M) : ResKTerm N → Option (ResKTerm M)
  | [] => some []
  | l :: ls =>
      match substLit σ l with
      | .inl false => none
      | .inl true => substTerm σ ls
      | .inr l' => (substTerm σ ls).map (l' :: ·)

/-- Substitute a DNF line `F : ResKDNF N` by dropping killed terms and keeping surviving ones. -/
def substDNF {N M : Nat} (σ : VarSubst N M) (F : ResKDNF N) : ResKDNF M :=
  F.filterMap (substTerm σ)

/-- Check whether a clause `c : Clause N` is satisfied by a constant literal under `σ`. -/
def clauseSatBySubst {N M : Nat} (σ : VarSubst N M) (c : Clause N) : Bool :=
  c.any (litTrueBySubst σ)

/-- Collect the renamed surviving literals of a clause `c : Clause N` under `σ`. -/
def substClause {N M : Nat} (σ : VarSubst N M) (c : Clause N) : Clause M :=
  c.filterMap fun l =>
    match substLit σ l with
    | .inr l' => some l'
    | .inl _ => none

/-- Length of a substituted term never exceeds the original term's length. -/
theorem substTerm_length_le {N M : Nat} (σ : VarSubst N M) :
    ∀ {t : ResKTerm N} {t' : ResKTerm M}, substTerm σ t = some t' → t'.length ≤ t.length
  | [], _, h => by cases h; exact Nat.le_refl 0
  | l :: ls, t', h => by
      dsimp only [substTerm] at h
      cases hl : substLit σ l with
      | inl b =>
          rw [hl] at h
          cases b with
          | false => cases h
          | true => exact Nat.le_trans (substTerm_length_le σ h) (Nat.le_succ _)
      | inr l' =>
          rw [hl] at h
          cases hrest : substTerm σ ls with
          | none => rw [hrest] at h; cases h
          | some ts =>
              rw [hrest] at h
              cases h
              exact Nat.succ_le_succ (substTerm_length_le σ hrest)

/-- Membership characterization for literals in `substTerm σ t = some t'`. -/
theorem mem_substTerm_iff {N M : Nat} (σ : VarSubst N M) :
    ∀ {t : ResKTerm N} {t' : ResKTerm M}, substTerm σ t = some t' →
      ∀ l' : Lit M, l' ∈ t' ↔ ∃ l ∈ t, substLit σ l = .inr l'
  | [], _, h, l' => by
      cases h
      simp
  | l :: ls, t', h, l' => by
      dsimp only [substTerm] at h
      cases hl : substLit σ l with
      | inl b =>
          rw [hl] at h
          cases b with
          | false => cases h
          | true =>
              rw [mem_substTerm_iff σ h l']
              constructor
              · rintro ⟨x, hx, hxe⟩; exact ⟨x, List.mem_cons_of_mem l hx, hxe⟩
              · rintro ⟨x, hx, hxe⟩
                rcases List.mem_cons.mp hx with rfl | hxs
                · rw [hl] at hxe; cases hxe
                · exact ⟨x, hxs, hxe⟩
      | inr l0 =>
          rw [hl] at h
          cases hrest : substTerm σ ls with
          | none => rw [hrest] at h; cases h
          | some ts =>
              rw [hrest] at h
              cases h
              rw [List.mem_cons, mem_substTerm_iff σ hrest l']
              constructor
              · rintro (rfl | ⟨x, hx, hxe⟩)
                · exact ⟨l, List.mem_cons_self, hl⟩
                · exact ⟨x, List.mem_cons_of_mem l hx, hxe⟩
              · rintro ⟨x, hx, hxe⟩
                rcases List.mem_cons.mp hx with rfl | hxs
                · rw [hl] at hxe; cases hxe; exact Or.inl rfl
                · exact Or.inr ⟨x, hxs, hxe⟩

/-- `substTerm σ t = none` iff some literal of `t` is forced to `false` by `σ`. -/
theorem substTerm_eq_none_iff {N M : Nat} (σ : VarSubst N M) :
    ∀ (t : ResKTerm N), substTerm σ t = none ↔ ∃ l ∈ t, substLit σ l = .inl false
  | [] => by simp [substTerm]
  | l :: ls => by
      dsimp only [substTerm]
      cases hl : substLit σ l with
      | inl b =>
          cases b with
          | false =>
              simp only [true_iff]
              exact ⟨l, List.mem_cons_self, hl⟩
          | true =>
              rw [substTerm_eq_none_iff σ ls]
              constructor
              · rintro ⟨x, hx, hxf⟩; exact ⟨x, List.mem_cons_of_mem l hx, hxf⟩
              · rintro ⟨x, hx, hxf⟩
                rcases List.mem_cons.mp hx with rfl | hxs
                · rw [hl] at hxf; cases hxf
                · exact ⟨x, hxs, hxf⟩
      | inr l' =>
          cases hrest : substTerm σ ls with
          | none =>
              have ⟨x, hx, hxf⟩ := (substTerm_eq_none_iff σ ls).mp hrest
              simp only [Option.map_none, true_iff]
              exact ⟨x, List.mem_cons_of_mem l hx, hxf⟩
          | some ts =>
              simp only [Option.map_some, reduceCtorEq, false_iff]
              rintro ⟨x, hx, hxf⟩
              rcases List.mem_cons.mp hx with rfl | hxs
              · rw [hl] at hxf; cases hxf
              · have hnone := (substTerm_eq_none_iff σ ls).mpr ⟨x, hxs, hxf⟩
                rw [hrest] at hnone; cases hnone

/-- Subterm inclusion is preserved by `substTerm`: if `s ⊆ t` and `t` survives, then `s` survives
with `s' ⊆ t'`. -/
theorem substTerm_mono_sub {N M : Nat} (σ : VarSubst N M) {s t : ResKTerm N} {t' : ResKTerm M}
    (hsub : ∀ l ∈ s, l ∈ t) (ht : substTerm σ t = some t') :
    ∃ s' : ResKTerm M, substTerm σ s = some s' ∧ ∀ l' ∈ s', l' ∈ t' := by
  cases hs : substTerm σ s with
  | none =>
      exfalso
      obtain ⟨l, hls, hlf⟩ := (substTerm_eq_none_iff σ s).mp hs
      have htn := (substTerm_eq_none_iff σ t).mpr ⟨l, hsub l hls, hlf⟩
      rw [ht] at htn; cases htn
  | some s' =>
      refine ⟨s', rfl, fun l' hl' => ?_⟩
      obtain ⟨l, hls, hle⟩ := (mem_substTerm_iff σ hs l').mp hl'
      exact (mem_substTerm_iff σ ht l').mpr ⟨l, hsub l hls, hle⟩

/-- Semantic evaluation of `substTerm` against `pullAssign`. -/
theorem substTerm_eval {N M : Nat} (σ : VarSubst N M) (a : Assignment M) :
    ∀ t : ResKTerm N,
      match substTerm σ t with
      | none => t.eval (pullAssign σ a) = false
      | some t' => t'.eval a = t.eval (pullAssign σ a)
  | [] => rfl
  | l :: ls => by
      dsimp only [substTerm]
      have hle := substLit_eval σ l a
      have ih := substTerm_eval σ a ls
      cases hl : substLit σ l with
      | inl b =>
          rw [hl] at hle
          cases b with
          | false =>
              dsimp only [ResKTerm.eval]
              simp [hle]
          | true =>
              cases hrest : substTerm σ ls with
              | none =>
                  rw [hrest] at ih
                  dsimp only [ResKTerm.eval] at ih ⊢
                  simp [hle, ih]
              | some ts =>
                  rw [hrest] at ih
                  dsimp only [ResKTerm.eval] at ih ⊢
                  simp [hle, ih]
      | inr l' =>
          rw [hl] at hle
          cases hrest : substTerm σ ls with
          | none =>
              rw [hrest] at ih
              dsimp only [ResKTerm.eval] at ih ⊢
              simp [ih]
          | some ts =>
              rw [hrest] at ih
              dsimp only [ResKTerm.eval] at ih ⊢
              simp [hle, ih]

/-- Semantic evaluation of `substDNF` against `pullAssign`. -/
theorem substDNF_eval {N M : Nat} (σ : VarSubst N M) (F : ResKDNF N) (a : Assignment M) :
    (substDNF σ F).eval a = F.eval (pullAssign σ a) := by
  induction F with
  | nil => rfl
  | cons t ts ih =>
      dsimp only [substDNF, List.filterMap_cons]
      have ht := substTerm_eval σ a t
      cases hst : substTerm σ t with
      | none =>
          rw [hst] at ht
          change (substDNF σ ts).eval a =
            (t.eval (pullAssign σ a) || ResKDNF.eval ts (pullAssign σ a))
          rw [ht, Bool.false_or, ih]
      | some t' =>
          rw [hst] at ht
          change (t'.eval a || (substDNF σ ts).eval a) =
            (t.eval (pullAssign σ a) || ResKDNF.eval ts (pullAssign σ a))
          rw [ht, ih]

/-- `substDNF` preserves the `k`-DNF width bound. -/
theorem isKDNF_substDNF {N M k : Nat} (σ : VarSubst N M) {F : ResKDNF N}
    (hF : isKDNF k F = true) : isKDNF k (substDNF σ F) = true := by
  refine isKDNF_eq_true_iff.mpr fun t' ht' => ?_
  obtain ⟨t, ht, hst⟩ := List.mem_filterMap.mp ht'
  exact Nat.le_trans (substTerm_length_le σ hst) (isKDNF_eq_true_iff.mp hF t ht)

/-- `substDNF` never increases `dnfSize`. -/
theorem dnfSize_substDNF_le {N M : Nat} (σ : VarSubst N M) :
    ∀ F : ResKDNF N, dnfSize (substDNF σ F) ≤ dnfSize F
  | [] => Nat.le_refl 1
  | t :: ts => by
      dsimp only [substDNF, List.filterMap_cons]
      have ih := dnfSize_substDNF_le σ ts
      cases hst : substTerm σ t with
      | none =>
          dsimp only [dnfSize]
          exact Nat.le_trans ih (Nat.le_add_left _ _)
      | some t' =>
          change termSize t' + dnfSize (substDNF σ ts) ≤ termSize t + dnfSize ts
          dsimp only [termSize]
          have hlen := substTerm_length_le σ hst
          omega

/-- When `clauseSatBySubst σ c = true`, the empty term `[]` belongs to
`substDNF σ (clauseToDNF c)`. -/
theorem nil_mem_substDNF_clauseToDNF {N M : Nat} (σ : VarSubst N M) {c : Clause N}
    (hsat : clauseSatBySubst σ c = true) : [] ∈ substDNF σ (clauseToDNF c) := by
  obtain ⟨l, hlc, hlt⟩ := List.any_eq_true.mp hsat
  refine List.mem_filterMap.mpr ⟨[l], List.mem_map.mpr ⟨l, hlc, rfl⟩, ?_⟩
  dsimp only [litTrueBySubst] at hlt
  cases hl : substLit σ l with
  | inl b =>
      rw [hl] at hlt
      cases b with
      | false => cases hlt
      | true => dsimp only [substTerm]; rw [hl]
  | inr _ => rw [hl] at hlt; cases hlt

/-- Every literal `l' ∈ substClause σ c` contributes `[l'] ∈ substDNF σ (clauseToDNF c)`. -/
theorem singleton_mem_substDNF_clauseToDNF {N M : Nat} (σ : VarSubst N M) {c : Clause N}
    {l' : Lit M} (hl' : l' ∈ substClause σ c) : [l'] ∈ substDNF σ (clauseToDNF c) := by
  obtain ⟨l, hlc, hres⟩ := List.mem_filterMap.mp hl'
  refine List.mem_filterMap.mpr ⟨[l], List.mem_map.mpr ⟨l, hlc, rfl⟩, ?_⟩
  cases hl : substLit σ l with
  | inl _ => rw [hl] at hres; cases hres
  | inr l0 =>
      rw [hl] at hres
      cases hres
      dsimp only [substTerm]; rw [hl]; rfl

/-- Fixed-stride 2-step translation of a single `ResKStep N` along `σ : VarSubst N M`. -/
private def transResKStepPair {N M : Nat} (σ : VarSubst N M) (cnf₂ : CNF M) (c₀ : Clause M)
    (baseIdx : Nat) : ResKStep N → List (ResKStep M)
  | .axiomClause c =>
      let F' := substDNF σ (clauseToDNF c)
      if clauseSatBySubst σ c then
        [.axiomClause c₀, .weaken baseIdx F']
      else
        let c' := (cnf₂.find? (fun d => d.all (fun l => decide (l ∈ substClause σ c)))).getD c₀
        [.axiomClause c', .weaken baseIdx F']
  | .weaken idx F =>
      [.axiomClause c₀, .weaken (2 * idx + 1) (substDNF σ F)]
  | .andIntro i₁ i₂ t₁ t₂ t F =>
      let F' := substDNF σ F
      match substTerm σ t₁, substTerm σ t₂, substTerm σ t with
      | some t₁', some t₂', some t' =>
          [.axiomClause c₀, .andIntro (2 * i₁ + 1) (2 * i₂ + 1) t₁' t₂' t' F']
      | none, _, _ =>
          [.axiomClause c₀, .weaken (2 * i₁ + 1) F']
      | _, none, _ =>
          [.axiomClause c₀, .weaken (2 * i₂ + 1) F']
      | some _, some _, none =>
          [.axiomClause c₀, .weaken (2 * i₁ + 1) F']
  | .cut i₁ i₂ t F =>
      let F' := substDNF σ F
      match substTerm σ t with
      | none => [.axiomClause c₀, .weaken (2 * i₁ + 1) F']
      | some t' => [.axiomClause c₀, .cut (2 * i₁ + 1) (2 * i₂ + 1) t' F']

/-- Recursive translation of a list of `ResKStep N`s into a fixed-stride `2 * steps.length`
list of `ResKStep M`s. -/
private def transResKStepsAux {N M : Nat} (σ : VarSubst N M) (cnf₂ : CNF M) (c₀ : Clause M) :
    Nat → List (ResKStep N) → List (ResKStep M)
  | _, [] => []
  | baseIdx, s :: ss =>
      transResKStepPair σ cnf₂ c₀ baseIdx s ++ transResKStepsAux σ cnf₂ c₀ (baseIdx + 2) ss

private theorem transResKStepPair_length {N M : Nat} (σ : VarSubst N M) (cnf₂ : CNF M)
    (c₀ : Clause M) (baseIdx : Nat) (s : ResKStep N) :
    (transResKStepPair σ cnf₂ c₀ baseIdx s).length = 2 := by
  cases s with
  | axiomClause c =>
      dsimp only [transResKStepPair]
      by_cases h : clauseSatBySubst σ c = true <;> simp [h]
  | weaken _ _ => rfl
  | andIntro _ _ t₁ t₂ t _ =>
      dsimp only [transResKStepPair]
      cases substTerm σ t₁ <;> cases substTerm σ t₂ <;> cases substTerm σ t <;> rfl
  | cut _ _ t _ =>
      dsimp only [transResKStepPair]
      cases substTerm σ t <;> rfl

private theorem transResKStepPair_second_dnf {N M : Nat} (σ : VarSubst N M) (cnf₂ : CNF M)
    (c₀ : Clause M) (baseIdx : Nat) (s : ResKStep N) :
    ∃ s₀ s₁ : ResKStep M, transResKStepPair σ cnf₂ c₀ baseIdx s = [s₀, s₁] ∧
      s₁.dnf = substDNF σ s.dnf := by
  cases s with
  | axiomClause c =>
      dsimp only [transResKStepPair, ResKStep.dnf]
      by_cases h : clauseSatBySubst σ c = true
      · simp only [h, ite_true]
        exact ⟨_, _, rfl, rfl⟩
      · simp only [h, ite_false]
        exact ⟨_, _, rfl, rfl⟩
  | weaken _ _ => exact ⟨_, _, rfl, rfl⟩
  | andIntro _ _ t₁ t₂ t _ =>
      dsimp only [transResKStepPair, ResKStep.dnf]
      cases substTerm σ t₁ <;> cases substTerm σ t₂ <;> cases substTerm σ t <;>
        exact ⟨_, _, rfl, rfl⟩
  | cut _ _ t _ =>
      dsimp only [transResKStepPair, ResKStep.dnf]
      cases substTerm σ t <;> exact ⟨_, _, rfl, rfl⟩

private theorem transResKStepsAux_length {N M : Nat} (σ : VarSubst N M) (cnf₂ : CNF M)
    (c₀ : Clause M) : ∀ (baseIdx : Nat) (ss : List (ResKStep N)),
      (transResKStepsAux σ cnf₂ c₀ baseIdx ss).length = 2 * ss.length
  | _, [] => rfl
  | baseIdx, s :: ss => by
      dsimp only [transResKStepsAux]
      rw [List.length_append, transResKStepPair_length, transResKStepsAux_length σ cnf₂ c₀,
        List.length_cons]
      omega

private theorem transResKStepsAux_getLast_dnf {N M : Nat} (σ : VarSubst N M) (cnf₂ : CNF M)
    (c₀ : Clause M) : ∀ (baseIdx : Nat) (ss : List (ResKStep N)) (hne : ss ≠ []),
      ((transResKStepsAux σ cnf₂ c₀ baseIdx ss).getLast (by
        intro heq
        have hl := congrArg List.length heq
        rw [transResKStepsAux_length, List.length_nil] at hl
        have := List.length_pos_of_ne_nil hne
        omega)).dnf = substDNF σ (ss.getLast hne).dnf
  | baseIdx, [s], _ => by
      obtain ⟨s₀, s₁, hpair, hdnf⟩ := transResKStepPair_second_dnf σ cnf₂ c₀ baseIdx s
      have htr : transResKStepsAux σ cnf₂ c₀ baseIdx [s] = [s₀, s₁] := by
        dsimp only [transResKStepsAux]; rw [hpair, List.append_nil]
      simp only [htr, List.getLast_cons_cons, List.getLast_singleton]
      exact hdnf
  | baseIdx, s₁ :: s₂ :: ss, _ => by
      have hne2 : s₂ :: ss ≠ [] := List.cons_ne_nil _ _
      have hne_tr : transResKStepsAux σ cnf₂ c₀ (baseIdx + 2) (s₂ :: ss) ≠ [] := by
        intro heq
        have hl := congrArg List.length heq
        rw [transResKStepsAux_length] at hl
        simp at hl
      have hlast :
          (transResKStepsAux σ cnf₂ c₀ baseIdx (s₁ :: s₂ :: ss)).getLast (by
            intro heq
            have hl := congrArg List.length heq
            rw [transResKStepsAux_length] at hl
            simp at hl) =
          (transResKStepsAux σ cnf₂ c₀ (baseIdx + 2) (s₂ :: ss)).getLast hne_tr := by
        dsimp only [transResKStepsAux]
        exact List.getLast_append_of_ne_nil _ hne_tr
      rw [hlast]
      exact transResKStepsAux_getLast_dnf σ cnf₂ c₀ (baseIdx + 2) (s₂ :: ss) hne2

private theorem transResKStepsAux_symbolSize_le {N M : Nat} (σ : VarSubst N M) (cnf₂ : CNF M)
    (c₀ : Clause M) (W : Nat) (hc₀W : c₀.length ≤ W)
    (hcnf₂W : ∀ c ∈ cnf₂, c.length ≤ W) :
    ∀ (baseIdx : Nat) (ss : List (ResKStep N)),
      resKStepsSymbolSize (transResKStepsAux σ cnf₂ c₀ baseIdx ss) ≤
        (2 * W + 2) * resKStepsSymbolSize ss
  | _, [] => Nat.le_refl 0
  | baseIdx, s :: ss => by
      dsimp only [transResKStepsAux]
      rw [ResKCoreAndHierarchy.resKStepsSymbolSize_append]
      have ih := transResKStepsAux_symbolSize_le σ cnf₂ c₀ W hc₀W hcnf₂W (baseIdx + 2) ss
      have hpair : resKStepsSymbolSize (transResKStepPair σ cnf₂ c₀ baseIdx s) ≤
          (2 * W + 1) + dnfSize s.dnf := by
        have hax_sz : ∀ c : Clause M, c.length ≤ W →
            dnfSize (ResKStep.axiomClause c).dnf ≤ 2 * W + 1 := fun c hc => by
          dsimp only [ResKStep.dnf]
          rw [dnfSize_clauseToDNF]
          omega
        cases s with
        | axiomClause c =>
            dsimp only [transResKStepPair]
            by_cases hsat : clauseSatBySubst σ c = true
            · simp only [hsat, ite_true, resKStepsSymbolSize, Nat.add_zero]
              exact Nat.add_le_add (hax_sz c₀ hc₀W) (dnfSize_substDNF_le σ _)
            · simp only [hsat, ite_false, resKStepsSymbolSize, Nat.add_zero]
              let c' := (cnf₂.find? (fun d => d.all (fun l => decide (l ∈ substClause σ c)))).getD c₀
              have hc'W : c'.length ≤ W := by
                dsimp only [c']
                cases hfind : cnf₂.find? (fun d => d.all (fun l => decide (l ∈ substClause σ c))) with
                | none => exact hc₀W
                | some d => exact hcnf₂W d (List.mem_of_find?_eq_some hfind)
              exact Nat.add_le_add (hax_sz c' hc'W) (dnfSize_substDNF_le σ _)
        | weaken idx F =>
            dsimp only [transResKStepPair, resKStepsSymbolSize]
            rw [Nat.add_zero]
            exact Nat.add_le_add (hax_sz c₀ hc₀W) (dnfSize_substDNF_le σ F)
        | andIntro i₁ i₂ t₁ t₂ t F =>
            dsimp only [transResKStepPair]
            cases substTerm σ t₁ <;> cases substTerm σ t₂ <;> cases substTerm σ t <;>
              (dsimp only [resKStepsSymbolSize]; rw [Nat.add_zero];
                exact Nat.add_le_add (hax_sz c₀ hc₀W) (dnfSize_substDNF_le σ F))
        | cut i₁ i₂ t F =>
            dsimp only [transResKStepPair]
            cases substTerm σ t <;>
              (dsimp only [resKStepsSymbolSize]; rw [Nat.add_zero];
                exact Nat.add_le_add (hax_sz c₀ hc₀W) (dnfSize_substDNF_le σ F))
      have h1 : 1 ≤ dnfSize s.dnf := one_le_dnfSize s.dnf
      have hstep : (2 * W + 1) + dnfSize s.dnf ≤ (2 * W + 2) * dnfSize s.dnf := by
        have hmul : (2 * W + 1) * 1 ≤ (2 * W + 1) * dnfSize s.dnf :=
          Nat.mul_le_mul_left _ h1
        rw [Nat.mul_one] at hmul
        calc (2 * W + 1) + dnfSize s.dnf
            ≤ (2 * W + 1) * dnfSize s.dnf + dnfSize s.dnf := Nat.add_le_add_right hmul _
          _ = (2 * W + 2) * dnfSize s.dnf := by ring
      dsimp only [resKStepsSymbolSize]
      calc resKStepsSymbolSize (transResKStepPair σ cnf₂ c₀ baseIdx s) +
              resKStepsSymbolSize (transResKStepsAux σ cnf₂ c₀ (baseIdx + 2) ss)
          ≤ (2 * W + 2) * dnfSize s.dnf + (2 * W + 2) * resKStepsSymbolSize ss :=
              Nat.add_le_add (Nat.le_trans hpair hstep) ih
        _ = (2 * W + 2) * (dnfSize s.dnf + resKStepsSymbolSize ss) := by ring

private theorem transResKStepsAux_valid {N M k : Nat} (hk : 1 ≤ k) (σ : VarSubst N M)
    {cnf₁ : CNF N} {cnf₂ : CNF M} {c₀ : Clause M} (hc₀ : c₀ ∈ cnf₂)
    (hcov : ∀ c ∈ cnf₁, clauseSatBySubst σ c = true ∨
      ∃ c' ∈ cnf₂, ∀ l ∈ c', l ∈ substClause σ c) :
    ∀ (steps : List (ResKStep N)) (prev : List (ResKDNF N)) (prev' : List (ResKDNF M)),
      prev'.length = 2 * prev.length →
      (∀ (i : Nat) (G : ResKDNF N), prev[i]? = some G → prev'[2 * i + 1]? = some (substDNF σ G)) →
      resKStepsValid k cnf₁ prev steps = true →
      resKStepsValid k cnf₂ prev' (transResKStepsAux σ cnf₂ c₀ prev'.length steps) = true
  | [], _, _, _, _, _ => rfl
  | s :: ss, prev, prev', hlen, hsync, hval => by
      dsimp only [resKStepsValid] at hval
      obtain ⟨hs_val, hss_val⟩ := Bool.and_eq_true _ _ |>.mp hval
      dsimp only [transResKStepsAux]
      rw [resKStepsValid_append]
      have hstep_valid :
          resKStepsValid k cnf₂ prev' (transResKStepPair σ cnf₂ c₀ prev'.length s) = true := by
        have hax_val : ∀ {c : Clause M}, c ∈ cnf₂ →
            (ResKStep.axiomClause c).isValid k cnf₂ prev' = true := fun hc => by
          dsimp only [ResKStep.isValid]
          simp [hk, hc]
        have hget_base : ∀ (c : Clause M),
            let l := prev' ++ [(ResKStep.axiomClause c).dnf]
            l[prev'.length]? = some (clauseToDNF c) := by
          intro c
          dsimp only
          rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
          rfl
        have hsync_ext : ∀ (s₀ : ResKStep M) (i : Nat) (G : ResKDNF N),
            prev[i]? = some G →
              let l := prev' ++ [s₀.dnf]
              l[2 * i + 1]? = some (substDNF σ G) := by
          intro s₀ i G hi
          dsimp only
          have h1 := hsync i G hi
          obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp h1
          rw [List.getElem?_append_left hlt, h1]
        have hkdF : isKDNF k (substDNF σ s.dnf) = true :=
          isKDNF_substDNF σ (ResKStep.isKDNF_of_valid hs_val)
        cases s with
        | axiomClause c =>
            dsimp only [ResKStep.isValid] at hs_val
            have hc₁ : c ∈ cnf₁ := of_decide_eq_true ((Bool.and_eq_true _ _).mp hs_val).2
            dsimp only [transResKStepPair]
            by_cases hsat : clauseSatBySubst σ c = true
            · simp only [hsat, ite_true, resKStepsValid, Bool.and_true]
              rw [hax_val hc₀, Bool.true_and]
              dsimp only [ResKStep.isValid]
              rw [hget_base c₀]
              refine (Bool.and_eq_true _ _).mpr ⟨hkdF, List.all_eq_true.mpr fun t _ => ?_⟩
              exact List.any_eq_true.mpr ⟨[], nil_mem_substDNF_clauseToDNF σ hsat, rfl⟩
            · simp only [hsat, Bool.false_eq_true, ite_false, resKStepsValid, Bool.and_true]
              rcases hcov c hc₁ with hsat' | ⟨d₀, hd₀, hd₀_sub⟩
              · exact absurd hsat' hsat
              have hex_find : ∃ d ∈ cnf₂,
                  d.all (fun l => decide (l ∈ substClause σ c)) = true :=
                ⟨d₀, hd₀, List.all_eq_true.mpr fun l hl => decide_eq_true (hd₀_sub l hl)⟩
              cases hfind : cnf₂.find? (fun d => d.all (fun l => decide (l ∈ substClause σ c))) with
              | none =>
                  exfalso
                  obtain ⟨d, hd, hdp⟩ := hex_find
                  have hne := List.find?_eq_none.mp hfind d hd
                  rw [hdp] at hne; exact hne rfl
              | some d =>
                  have hd_mem : d ∈ cnf₂ := List.mem_of_find?_eq_some hfind
                  have hd_p := List.find?_some (p := fun x : Clause M =>
                    x.all (fun l => decide (l ∈ substClause σ c))) hfind
                  have hd_all : ∀ l ∈ d, l ∈ substClause σ c := fun l hl =>
                    of_decide_eq_true (List.all_eq_true.mp hd_p l hl)
                  dsimp only [Option.getD_some, resKStepsValid]
                  rw [hax_val hd_mem, Bool.true_and]
                  dsimp only [ResKStep.isValid]
                  rw [hget_base d]
                  refine (Bool.and_eq_true _ _).mpr ⟨hkdF, List.all_eq_true.mpr fun t ht => ?_⟩
                  obtain ⟨l, hld, rfl⟩ := List.mem_map.mp ht
                  refine List.any_eq_true.mpr
                    ⟨[l], singleton_mem_substDNF_clauseToDNF σ (hd_all l hld), ?_⟩
                  simp [termSubBool]
        | weaken idx F =>
            dsimp only [ResKStep.isValid] at hs_val
            cases hget : prev[idx]? with
            | none => rw [hget] at hs_val; cases hs_val
            | some G =>
                rw [hget] at hs_val
                have hall := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp hs_val).2
                dsimp only [transResKStepPair, resKStepsValid]
                rw [hax_val hc₀, Bool.true_and, Bool.and_true]
                dsimp only [ResKStep.isValid]
                rw [hsync_ext _ idx G hget]
                refine (Bool.and_eq_true _ _).mpr ⟨hkdF, List.all_eq_true.mpr fun t' ht' => ?_⟩
                obtain ⟨t, htG, hst⟩ := List.mem_filterMap.mp ht'
                obtain ⟨s₀, hs₀F, hsub⟩ := List.any_eq_true.mp (hall t htG)
                obtain ⟨s₀', hs₀'eq, hsub'⟩ :=
                  substTerm_mono_sub σ (termSubBool_eq_true_iff.mp hsub) hst
                exact List.any_eq_true.mpr
                  ⟨s₀', List.mem_filterMap.mpr ⟨s₀, hs₀F, hs₀'eq⟩,
                    termSubBool_eq_true_iff.mpr hsub'⟩
        | andIntro i₁ i₂ t₁ t₂ t F =>
            dsimp only [ResKStep.isValid] at hs_val
            cases h1 : prev[i₁]? with
            | none => rw [h1] at hs_val; cases hs_val
            | some G₁ =>
                cases h2 : prev[i₂]? with
                | none => rw [h1, h2] at hs_val; cases hs_val
                | some G₂ =>
                    rw [h1, h2] at hs_val
                    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                      Bool.or_eq_true] at hs_val
                    obtain ⟨⟨⟨⟨⟨⟨_, ht₁G₁⟩, ht₂G₂⟩, htF⟩, htl⟩, hG₁sub⟩, hG₂sub⟩ := hs_val
                    dsimp only [transResKStepPair]
                    cases hst1 : substTerm σ t₁ with
                    | none =>
                        dsimp only [resKStepsValid]
                        rw [hax_val hc₀, Bool.true_and, Bool.and_true]
                        dsimp only [ResKStep.isValid]
                        rw [hsync_ext _ i₁ G₁ h1]
                        refine (Bool.and_eq_true _ _).mpr ⟨hkdF, List.all_eq_true.mpr fun s' hs' => ?_⟩
                        obtain ⟨s0, hs0G₁, hs0eq⟩ := List.mem_filterMap.mp hs'
                        rcases hG₁sub s0 hs0G₁ with rfl | hs0F
                        · rw [hst1] at hs0eq; cases hs0eq
                        · exact List.any_eq_true.mpr
                            ⟨s', List.mem_filterMap.mpr ⟨s0, hs0F, hs0eq⟩,
                              termSubBool_eq_true_iff.mpr fun _ h => h⟩
                    | some t₁' =>
                        cases hst2 : substTerm σ t₂ with
                        | none =>
                            dsimp only [resKStepsValid]
                            rw [hax_val hc₀, Bool.true_and, Bool.and_true]
                            dsimp only [ResKStep.isValid]
                            rw [hsync_ext _ i₂ G₂ h2]
                            refine (Bool.and_eq_true _ _).mpr
                              ⟨hkdF, List.all_eq_true.mpr fun s' hs' => ?_⟩
                            obtain ⟨s0, hs0G₂, hs0eq⟩ := List.mem_filterMap.mp hs'
                            rcases hG₂sub s0 hs0G₂ with rfl | hs0F
                            · rw [hst2] at hs0eq; cases hs0eq
                            · exact List.any_eq_true.mpr
                                ⟨s', List.mem_filterMap.mpr ⟨s0, hs0F, hs0eq⟩,
                                  termSubBool_eq_true_iff.mpr fun _ h => h⟩
                        | some t₂' =>
                            cases hst : substTerm σ t with
                            | none =>
                                exfalso
                                obtain ⟨l, hlt, hlf⟩ := (substTerm_eq_none_iff σ t).mp hst
                                rcases htl l hlt with hl₁ | hl₂
                                · have hn := (substTerm_eq_none_iff σ t₁).mpr ⟨l, hl₁, hlf⟩
                                  rw [hst1] at hn; cases hn
                                · have hn := (substTerm_eq_none_iff σ t₂).mpr ⟨l, hl₂, hlf⟩
                                  rw [hst2] at hn; cases hn
                            | some t' =>
                                dsimp only [resKStepsValid]
                                rw [hax_val hc₀, Bool.true_and, Bool.and_true]
                                dsimp only [ResKStep.isValid]
                                rw [hsync_ext _ i₁ G₁ h1, hsync_ext _ i₂ G₂ h2]
                                simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                                  Bool.or_eq_true]
                                refine ⟨⟨⟨⟨⟨⟨hkdF,
                                  List.mem_filterMap.mpr ⟨t₁, ht₁G₁, hst1⟩⟩,
                                  List.mem_filterMap.mpr ⟨t₂, ht₂G₂, hst2⟩⟩,
                                  List.mem_filterMap.mpr ⟨t, htF, hst⟩⟩, ?_⟩, ?_⟩, ?_⟩
                                · intro l' hl'
                                  obtain ⟨l, hlt, hle⟩ := (mem_substTerm_iff σ hst l').mp hl'
                                  rcases htl l hlt with hl₁ | hl₂
                                  · exact Or.inl ((mem_substTerm_iff σ hst1 l').mpr ⟨l, hl₁, hle⟩)
                                  · exact Or.inr ((mem_substTerm_iff σ hst2 l').mpr ⟨l, hl₂, hle⟩)
                                · intro s' hs'
                                  obtain ⟨s0, hs0G₁, hs0eq⟩ := List.mem_filterMap.mp hs'
                                  rcases hG₁sub s0 hs0G₁ with rfl | hs0F
                                  · rw [hst1] at hs0eq; exact Or.inl (Option.some.inj hs0eq).symm
                                  · exact Or.inr (List.mem_filterMap.mpr ⟨s0, hs0F, hs0eq⟩)
                                · intro s' hs'
                                  obtain ⟨s0, hs0G₂, hs0eq⟩ := List.mem_filterMap.mp hs'
                                  rcases hG₂sub s0 hs0G₂ with rfl | hs0F
                                  · rw [hst2] at hs0eq; exact Or.inl (Option.some.inj hs0eq).symm
                                  · exact Or.inr (List.mem_filterMap.mpr ⟨s0, hs0F, hs0eq⟩)
        | cut i₁ i₂ t F =>
            dsimp only [ResKStep.isValid] at hs_val
            cases h1 : prev[i₁]? with
            | none => rw [h1] at hs_val; cases hs_val
            | some G₁ =>
                cases h2 : prev[i₂]? with
                | none => rw [h1, h2] at hs_val; cases hs_val
                | some G₂ =>
                    rw [h1, h2] at hs_val
                    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                      Bool.or_eq_true, List.any_eq_true] at hs_val
                    obtain ⟨⟨⟨_, htle⟩, hG₁sub⟩, hG₂sub⟩ := hs_val
                    dsimp only [transResKStepPair]
                    cases hst : substTerm σ t with
                    | none =>
                        dsimp only [resKStepsValid]
                        rw [hax_val hc₀, Bool.true_and, Bool.and_true]
                        dsimp only [ResKStep.isValid]
                        rw [hsync_ext _ i₁ G₁ h1]
                        refine (Bool.and_eq_true _ _).mpr ⟨hkdF, List.all_eq_true.mpr fun s' hs' => ?_⟩
                        obtain ⟨s0, hs0G₁, hs0eq⟩ := List.mem_filterMap.mp hs'
                        rcases hG₁sub s0 hs0G₁ with rfl | hs0F
                        · rw [hst] at hs0eq; cases hs0eq
                        · exact List.any_eq_true.mpr
                            ⟨s', List.mem_filterMap.mpr ⟨s0, hs0F, hs0eq⟩,
                              termSubBool_eq_true_iff.mpr fun _ h => h⟩
                    | some t' =>
                        dsimp only [resKStepsValid]
                        rw [hax_val hc₀, Bool.true_and, Bool.and_true]
                        dsimp only [ResKStep.isValid]
                        rw [hsync_ext _ i₁ G₁ h1, hsync_ext _ i₂ G₂ h2]
                        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                          Bool.or_eq_true, List.any_eq_true]
                        refine ⟨⟨⟨hkdF, Nat.le_trans (substTerm_length_le σ hst) htle⟩, ?_⟩, ?_⟩
                        · intro s' hs'
                          obtain ⟨s0, hs0G₁, hs0eq⟩ := List.mem_filterMap.mp hs'
                          rcases hG₁sub s0 hs0G₁ with rfl | hs0F
                          · rw [hst] at hs0eq; exact Or.inl (Option.some.inj hs0eq).symm
                          · exact Or.inr (List.mem_filterMap.mpr ⟨s0, hs0F, hs0eq⟩)
                        · intro s' hs'
                          obtain ⟨s0, hs0G₂, hs0eq⟩ := List.mem_filterMap.mp hs'
                          rcases hG₂sub s0 hs0G₂ with ⟨l, hlt, rfl⟩ | hs0F
                          · have hnl := substLit_negLit σ l
                            dsimp only [substTerm] at hs0eq
                            cases hl : substLit σ l with
                            | inl b =>
                                rw [hl] at hnl
                                cases b with
                                | false =>
                                    have htn := (substTerm_eq_none_iff σ t).mpr ⟨l, hlt, hl⟩
                                    rw [hst] at htn; cases htn
                                | true =>
                                    rw [hnl] at hs0eq; cases hs0eq
                            | inr l' =>
                                rw [hl] at hnl
                                rw [hnl] at hs0eq
                                cases hs0eq
                                exact Or.inl ⟨l', (mem_substTerm_iff σ hst l').mpr ⟨l, hlt, hl⟩, rfl⟩
                          · exact Or.inr (List.mem_filterMap.mpr ⟨s0, hs0F, hs0eq⟩)
      rw [hstep_valid, Bool.true_and]
      obtain ⟨s₀, s₁, hpair, hdnf⟩ := transResKStepPair_second_dnf σ cnf₂ c₀ prev'.length s
      have hlen' : (prev' ++ (transResKStepPair σ cnf₂ c₀ prev'.length s).map ResKStep.dnf).length =
          prev'.length + 2 := by
        rw [List.length_append, List.length_map, transResKStepPair_length]
      rw [← hlen']
      refine transResKStepsAux_valid hk σ hc₀ hcov ss (prev ++ [s.dnf])
        (prev' ++ (transResKStepPair σ cnf₂ c₀ prev'.length s).map ResKStep.dnf)
        (by rw [hlen', hlen, List.length_append, List.length_singleton]; omega) ?_ hss_val
      intro i G hi
      by_cases hilt : i < prev.length
      · rw [List.getElem?_append_left hilt] at hi
        have h1 := hsync i G hi
        obtain ⟨h1lt, _⟩ := List.getElem?_eq_some_iff.mp h1
        rw [List.getElem?_append_left h1lt, h1]
      · have hieq : i = prev.length := by
          obtain ⟨hbound, _⟩ := List.getElem?_eq_some_iff.mp hi
          rw [List.length_append, List.length_singleton] at hbound
          omega
        subst hieq
        rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero] at hi
        cases hi
        rw [hpair, List.map_cons, List.map_singleton,
          List.getElem?_append_right (by omega), hlen]
        have hidx : 2 * prev.length + 1 - 2 * prev.length = 1 := by omega
        rw [hidx, List.getElem?_cons_succ, List.getElem?_cons_zero, hdnf]

/-- Any valid `ResKProof k cnf` forces `1 ≤ k` (the first step must be an `axiomClause`). -/
theorem one_le_k_of_resKProof {k N : Nat} {cnf : CNF N} (π : ResKProof k cnf) : 1 ≤ k := by
  cases hsteps : π.steps with
  | nil => exact absurd hsteps π.nonempty
  | cons s ss =>
      have hv := π.valid
      rw [hsteps] at hv
      dsimp only [resKStepsValid] at hv
      have hs := ((Bool.and_eq_true _ _).mp hv).1
      cases s with
      | axiomClause c =>
          dsimp only [ResKStep.isValid] at hs
          exact of_decide_eq_true ((Bool.and_eq_true _ _).mp hs).1
      | weaken _ _ => dsimp only [ResKStep.isValid] at hs; simp at hs
      | andIntro _ _ _ _ _ _ => dsimp only [ResKStep.isValid] at hs; simp at hs
      | cut _ _ _ _ => dsimp only [ResKStep.isValid] at hs; simp at hs

/-- **General `Res(k)` Substitution & Restriction Transfer Theorem (`resK_subst_transfer`):**
If `σ : VarSubst N M` covers every clause of `cnf₁` (either satisfied by a constant literal or
subsumed by a clause of `cnf₂`), and `c₀ ∈ cnf₂` with all clauses of `cnf₂` of length `≤ W`,
then every `ResKProof k cnf₁` translates into a `ResKProof k cnf₂` with exact line count
`2 * π.lineCount` and symbol size `≤ (2 * W + 2) * π.symbolSize`. -/
def resK_subst_transfer {k N M : Nat} (σ : VarSubst N M) {cnf₁ : CNF N} {cnf₂ : CNF M}
    (c₀ : Clause M) (hc₀ : c₀ ∈ cnf₂) (W : Nat) (hcnf₂W : ∀ c ∈ cnf₂, c.length ≤ W)
    (hcov : ∀ c ∈ cnf₁, clauseSatBySubst σ c = true ∨
      ∃ c' ∈ cnf₂, ∀ l ∈ c', l ∈ substClause σ c)
    (π : ResKProof k cnf₁) :
    { π' : ResKProof k cnf₂ //
      π'.lineCount = 2 * π.lineCount ∧ π'.symbolSize ≤ (2 * W + 2) * π.symbolSize } := by
  have hk : 1 ≤ k := one_le_k_of_resKProof π
  let steps' := transResKStepsAux σ cnf₂ c₀ 0 π.steps
  have hne' : steps' ≠ [] := by
    intro heq
    have hl := congrArg List.length heq
    dsimp only [steps'] at hl
    rw [transResKStepsAux_length, List.length_nil] at hl
    have := List.length_pos_of_ne_nil π.nonempty
    omega
  let π' : ResKProof k cnf₂ :=
    { steps := steps'
      valid := transResKStepsAux_valid hk σ hc₀ hcov π.steps [] [] rfl
        (fun _ _ h => by cases h) π.valid
      nonempty := hne'
      last_nil := by
        have hl := transResKStepsAux_getLast_dnf σ cnf₂ c₀ 0 π.steps π.nonempty
        rw [π.last_nil] at hl
        exact hl }
  refine ⟨π', ?_, ?_⟩
  · dsimp only [ResKProof.lineCount, π', steps']
    exact transResKStepsAux_length σ cnf₂ c₀ 0 π.steps
  · dsimp only [ResKProof.symbolSize, π', steps']
    have hsz := transResKStepsAux_symbolSize_le σ cnf₂ c₀ W (hcnf₂W c₀ hc₀) hcnf₂W 0 π.steps
    have h1 : 1 ≤ 2 * W + 2 := by omega
    calc resKStepsSymbolSize (transResKStepsAux σ cnf₂ c₀ 0 π.steps) + 1
        ≤ (2 * W + 2) * resKStepsSymbolSize π.steps + (2 * W + 2) := Nat.add_le_add hsz h1
      _ = (2 * W + 2) * (resKStepsSymbolSize π.steps + 1) := by ring

/-! ### Instantiations for `relWPHPCNF`: Resting Monotonicity, Canonical Restriction, & Collapse -/

/-- Substitution shrinking the resting universe from `r₂` to `r₁ ≤ r₂` by setting all resting
places `j ≥ r₁` inactive (`R_j = false`, `p_{i, j} = false`, `q_{j, k} = false`). -/
def restingShrinkSubst {m r₁ r₂ n : Nat} (_h : r₁ ≤ r₂) :
    VarSubst (relVarCount m r₂ n) (relVarCount m r₁ n) :=
  fun v =>
    match relDecode v with
    | .pig i j => if hj : j.val < r₁ then .inr (pVar i ⟨j.val, hj⟩) else .inl false
    | .act j => if hj : j.val < r₁ then .inr (aVar ⟨j.val, hj⟩) else .inl false
    | .hole j k => if hj : j.val < r₁ then .inr (qVar ⟨j.val, hj⟩ k) else .inl false

/-- **Resting-Universe Monotonicity of `relWPHPCNF` in `Res(k)`:**
For `r₁ ≤ r₂` and `0 < m`, any `Res(k)` refutation of `relWPHPCNF m r₂ n` restricts to a `Res(k)`
refutation of `relWPHPCNF m r₁ n` of line count `2 * π.lineCount`. -/
def relWPHP_resK_resting_mono {k m r₁ r₂ n : Nat} (hm : 0 < m) (hr : r₁ ≤ r₂)
    (π : ResKProof k (relWPHPCNF m r₂ n)) :
    { π' : ResKProof k (relWPHPCNF m r₁ n) //
      π'.lineCount = 2 * π.lineCount ∧
      π'.symbolSize ≤ (2 * max (max r₁ (n + 1)) 4 + 2) * π.symbolSize } := by
  let c₀ := pigeonClause (m := m) (r := r₁) n ⟨0, hm⟩
  refine resK_subst_transfer (restingShrinkSubst hr) c₀ (pigeonClause_mem _)
    (max (max r₁ (n + 1)) 4) (fun _ hc => relWPHPCNF_clause_length_le hc) ?_ π
  intro c hc
  rcases mem_relWPHPCNF_iff.mp hc with
    ⟨i, rfl⟩ | ⟨i, i', j, hlt, rfl⟩ | ⟨i, j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, j', k, hlt, rfl⟩
  · refine Or.inr ⟨pigeonClause n i, pigeonClause_mem i, fun l' hl' => ?_⟩
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hl'
    refine List.mem_filterMap.mpr
      ⟨⟨pVar i ⟨j.val, Nat.lt_of_lt_of_le j.isLt hr⟩, true⟩,
        List.mem_map.mpr ⟨⟨j.val, Nat.lt_of_lt_of_le j.isLt hr⟩, List.mem_finRange _, rfl⟩, ?_⟩
    dsimp only [substLit, restingShrinkSubst]
    rw [relDecode_pVar]
    simp [j.isLt]
  · by_cases hj : j.val < r₁
    · refine Or.inr ⟨pigInjClause n i i' ⟨j.val, hj⟩, pigInjClause_mem hlt _, fun l' hl' => ?_⟩
      simp only [pigInjClause, List.mem_cons, List.not_mem_nil, or_false] at hl'
      rcases hl' with rfl | rfl
      · refine List.mem_filterMap.mpr ⟨⟨pVar i j, false⟩, by simp [pigInjClause], ?_⟩
        dsimp only [substLit, restingShrinkSubst]; rw [relDecode_pVar]; simp [hj]
      · refine List.mem_filterMap.mpr ⟨⟨pVar i' j, false⟩, by simp [pigInjClause], ?_⟩
        dsimp only [substLit, restingShrinkSubst]; rw [relDecode_pVar]; simp [hj]
    · left
      refine List.any_eq_true.mpr ⟨⟨pVar i j, false⟩, by simp [pigInjClause], ?_⟩
      dsimp only [litTrueBySubst, substLit, restingShrinkSubst]; rw [relDecode_pVar]; simp [hj]
  · by_cases hj : j.val < r₁
    · refine Or.inr ⟨landClause n i ⟨j.val, hj⟩, landClause_mem i _, fun l' hl' => ?_⟩
      simp only [landClause, List.mem_cons, List.not_mem_nil, or_false] at hl'
      rcases hl' with rfl | rfl
      · refine List.mem_filterMap.mpr ⟨⟨pVar i j, false⟩, by simp [landClause], ?_⟩
        dsimp only [substLit, restingShrinkSubst]; rw [relDecode_pVar]; simp [hj]
      · refine List.mem_filterMap.mpr ⟨⟨aVar j, true⟩, by simp [landClause], ?_⟩
        dsimp only [substLit, restingShrinkSubst]; rw [relDecode_aVar]; simp [hj]
    · left
      refine List.any_eq_true.mpr ⟨⟨pVar i j, false⟩, by simp [landClause], ?_⟩
      dsimp only [litTrueBySubst, substLit, restingShrinkSubst]; rw [relDecode_pVar]; simp [hj]
  · by_cases hj : j.val < r₁
    · refine Or.inr ⟨slotClause ⟨j.val, hj⟩, slotClause_mem _, fun l' hl' => ?_⟩
      rcases List.mem_cons.mp hl' with rfl | hl'
      · refine List.mem_filterMap.mpr ⟨⟨aVar j, false⟩, List.mem_cons_self, ?_⟩
        dsimp only [substLit, restingShrinkSubst]; rw [relDecode_aVar]; simp [hj]
      · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hl'
        refine List.mem_filterMap.mpr
          ⟨⟨qVar j k, true⟩, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩), ?_⟩
        dsimp only [substLit, restingShrinkSubst]; rw [relDecode_qVar]; simp [hj]
    · left
      refine List.any_eq_true.mpr ⟨⟨aVar j, false⟩, List.mem_cons_self, ?_⟩
      dsimp only [litTrueBySubst, substLit, restingShrinkSubst]; rw [relDecode_aVar]; simp [hj]
  · by_cases hj : j.val < r₁
    · by_cases hj' : j'.val < r₁
      · refine Or.inr ⟨holeInjClause ⟨j.val, hj⟩ ⟨j'.val, hj'⟩ k,
          holeInjClause_mem (j := ⟨j.val, hj⟩) (j' := ⟨j'.val, hj'⟩) hlt k, fun l' hl' => ?_⟩
        simp only [holeInjClause, List.mem_cons, List.not_mem_nil, or_false] at hl'
        rcases hl' with rfl | rfl | rfl | rfl
        · refine List.mem_filterMap.mpr ⟨⟨aVar j, false⟩, by simp [holeInjClause], ?_⟩
          dsimp only [substLit, restingShrinkSubst]; rw [relDecode_aVar]; simp [hj]
        · refine List.mem_filterMap.mpr ⟨⟨aVar j', false⟩, by simp [holeInjClause], ?_⟩
          dsimp only [substLit, restingShrinkSubst]; rw [relDecode_aVar]; simp [hj']
        · refine List.mem_filterMap.mpr ⟨⟨qVar j k, false⟩, by simp [holeInjClause], ?_⟩
          dsimp only [substLit, restingShrinkSubst]; rw [relDecode_qVar]; simp [hj]
        · refine List.mem_filterMap.mpr ⟨⟨qVar j' k, false⟩, by simp [holeInjClause], ?_⟩
          dsimp only [substLit, restingShrinkSubst]; rw [relDecode_qVar]; simp [hj']
      · left
        refine List.any_eq_true.mpr ⟨⟨aVar j', false⟩, by simp [holeInjClause], ?_⟩
        dsimp only [litTrueBySubst, substLit, restingShrinkSubst]; rw [relDecode_aVar]; simp [hj']
    · left
      refine List.any_eq_true.mpr ⟨⟨aVar j, false⟩, by simp [holeInjClause], ?_⟩
      dsimp only [litTrueBySubst, substLit, restingShrinkSubst]; rw [relDecode_aVar]; simp [hj]

/-- Substitution implementing the canonical `t`-matching restriction from `relWPHPCNF m r n` onto
`relWPHPCNF (m - t) (r - t) (n - t)`. -/
def amoCanonicalSubst (m r n t : Nat) :
    VarSubst (relVarCount m r n) (relVarCount (m - t) (r - t) (n - t)) :=
  fun v =>
    match relDecode v with
    | .pig i j =>
        if hi : i.val < t then .inl (decide (i.val = j.val))
        else if hj : j.val < t then .inl false
        else .inr (pVar ⟨i.val - t, by omega⟩ ⟨j.val - t, by omega⟩)
    | .act j =>
        if hj : j.val < t then .inl true
        else .inr (aVar ⟨j.val - t, by omega⟩)
    | .hole j k =>
        if hj : j.val < t then .inl (decide (j.val = k.val))
        else if hk : k.val < t then .inl false
        else .inr (qVar ⟨j.val - t, by omega⟩ ⟨k.val - t, by omega⟩)

/-- **Canonical `t`-Matching `Res(k)` Reduction (`relWPHP_resK_restrict_canonical`):**
Any `Res(k)` refutation of `relWPHPCNF m r n` restricts under the canonical `t`-matching to a
`Res(k)` refutation of the smaller instance `relWPHPCNF (m - t) (r - t) (n - t)`. -/
def relWPHP_resK_restrict_canonical {k m r n t : Nat} (ht_m : t < m) (ht_r : t ≤ r) (ht_n : t ≤ n)
    (π : ResKProof k (relWPHPCNF m r n)) :
    { π' : ResKProof k (relWPHPCNF (m - t) (r - t) (n - t)) //
      π'.lineCount = 2 * π.lineCount ∧
      π'.symbolSize ≤ (2 * max (max (r - t) (n - t + 1)) 4 + 2) * π.symbolSize } := by
  let c₀ := pigeonClause (m := m - t) (r := r - t) (n - t) ⟨0, by omega⟩
  refine resK_subst_transfer (amoCanonicalSubst m r n t) c₀ (pigeonClause_mem _)
    (max (max (r - t) (n - t + 1)) 4) (fun _ hc => relWPHPCNF_clause_length_le hc) ?_ π
  intro c hc
  rcases mem_relWPHPCNF_iff.mp hc with
    ⟨i, rfl⟩ | ⟨i, i', j, hlt, rfl⟩ | ⟨i, j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, j', k, hlt, rfl⟩
  · by_cases hi : i.val < t
    · left
      refine List.any_eq_true.mpr
        ⟨⟨pVar i ⟨i.val, Nat.lt_of_lt_of_le hi ht_r⟩, true⟩,
          List.mem_map.mpr ⟨⟨i.val, Nat.lt_of_lt_of_le hi ht_r⟩, List.mem_finRange _, rfl⟩, ?_⟩
      dsimp only [litTrueBySubst, substLit, amoCanonicalSubst]; rw [relDecode_pVar]; simp [hi]
    · refine Or.inr ⟨pigeonClause (n - t) ⟨i.val - t, by omega⟩, pigeonClause_mem _, fun l' hl' => ?_⟩
      obtain ⟨j', _, rfl⟩ := List.mem_map.mp hl'
      let j : Fin r := ⟨j'.val + t, by omega⟩
      refine List.mem_filterMap.mpr
        ⟨⟨pVar i j, true⟩, List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩, ?_⟩
      have hjt : ¬ j.val < t := by dsimp only [j]; omega
      dsimp only [substLit, amoCanonicalSubst]; rw [relDecode_pVar]
      simp only [hi, dite_false, hjt, Option.some.injEq, Lit.mk.injEq, and_true]
      congr 1; apply Fin.ext; dsimp only [j]; omega
  · by_cases hi : i.val < t
    · by_cases hij : i.val = j.val
      · left
        refine List.any_eq_true.mpr ⟨⟨pVar i' j, false⟩, by simp [pigInjClause], ?_⟩
        dsimp only [litTrueBySubst, substLit, amoCanonicalSubst]; rw [relDecode_pVar]
        by_cases hi' : i'.val < t
        · simp [hi', show i'.val ≠ j.val by omega]
        · simp [hi', show j.val < t by omega]
      · left
        refine List.any_eq_true.mpr ⟨⟨pVar i j, false⟩, by simp [pigInjClause], ?_⟩
        dsimp only [litTrueBySubst, substLit, amoCanonicalSubst]; rw [relDecode_pVar]
        simp [hi, hij]
    · have hi' : ¬ i'.val < t := by omega
      by_cases hj : j.val < t
      · left
        refine List.any_eq_true.mpr ⟨⟨pVar i j, false⟩, by simp [pigInjClause], ?_⟩
        dsimp only [litTrueBySubst, substLit, amoCanonicalSubst]; rw [relDecode_pVar]
        simp [hi, hj]
      · refine Or.inr ⟨pigInjClause (n - t) ⟨i.val - t, by omega⟩ ⟨i'.val - t, by omega⟩
          ⟨j.val - t, by omega⟩, pigInjClause_mem (by dsimp; omega) _, fun l' hl' => ?_⟩
        simp only [pigInjClause, List.mem_cons, List.not_mem_nil, or_false] at hl'
        rcases hl' with rfl | rfl
        · refine List.mem_filterMap.mpr ⟨⟨pVar i j, false⟩, by simp [pigInjClause], ?_⟩
          dsimp only [substLit, amoCanonicalSubst]; rw [relDecode_pVar]; simp [hi, hj]
        · refine List.mem_filterMap.mpr ⟨⟨pVar i' j, false⟩, by simp [pigInjClause], ?_⟩
          dsimp only [substLit, amoCanonicalSubst]; rw [relDecode_pVar]; simp [hi', hj]
  · by_cases hj : j.val < t
    · left
      refine List.any_eq_true.mpr ⟨⟨aVar j, true⟩, by simp [landClause], ?_⟩
      dsimp only [litTrueBySubst, substLit, amoCanonicalSubst]; rw [relDecode_aVar]; simp [hj]
    · by_cases hi : i.val < t
      · left
        refine List.any_eq_true.mpr ⟨⟨pVar i j, false⟩, by simp [landClause], ?_⟩
        dsimp only [litTrueBySubst, substLit, amoCanonicalSubst]; rw [relDecode_pVar]
        simp [hi, show i.val ≠ j.val by omega]
      · refine Or.inr ⟨landClause (n - t) ⟨i.val - t, by omega⟩ ⟨j.val - t, by omega⟩,
          landClause_mem _ _, fun l' hl' => ?_⟩
        simp only [landClause, List.mem_cons, List.not_mem_nil, or_false] at hl'
        rcases hl' with rfl | rfl
        · refine List.mem_filterMap.mpr ⟨⟨pVar i j, false⟩, by simp [landClause], ?_⟩
          dsimp only [substLit, amoCanonicalSubst]; rw [relDecode_pVar]; simp [hi, hj]
        · refine List.mem_filterMap.mpr ⟨⟨aVar j, true⟩, by simp [landClause], ?_⟩
          dsimp only [substLit, amoCanonicalSubst]; rw [relDecode_aVar]; simp [hj]
  · by_cases hj : j.val < t
    · left
      refine List.any_eq_true.mpr
        ⟨⟨qVar j ⟨j.val, Nat.lt_of_lt_of_le hj ht_n⟩, true⟩,
          List.mem_cons_of_mem _
            (List.mem_map.mpr ⟨⟨j.val, Nat.lt_of_lt_of_le hj ht_n⟩, List.mem_finRange _, rfl⟩), ?_⟩
      dsimp only [litTrueBySubst, substLit, amoCanonicalSubst]; rw [relDecode_qVar]; simp [hj]
    · refine Or.inr ⟨slotClause ⟨j.val - t, by omega⟩, slotClause_mem _, fun l' hl' => ?_⟩
      rcases List.mem_cons.mp hl' with rfl | hl'
      · refine List.mem_filterMap.mpr ⟨⟨aVar j, false⟩, List.mem_cons_self, ?_⟩
        dsimp only [substLit, amoCanonicalSubst]; rw [relDecode_aVar]; simp [hj]
      · obtain ⟨k', _, rfl⟩ := List.mem_map.mp hl'
        let k : Fin n := ⟨k'.val + t, by omega⟩
        refine List.mem_filterMap.mpr
          ⟨⟨qVar j k, true⟩, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩), ?_⟩
        have hkt : ¬ k.val < t := by dsimp only [k]; omega
        dsimp only [substLit, amoCanonicalSubst]; rw [relDecode_qVar]
        simp only [hj, dite_false, hkt, Option.some.injEq, Lit.mk.injEq, and_true]
        congr 1; apply Fin.ext; dsimp only [k]; omega
  · by_cases hj : j.val < t
    · by_cases hjk : j.val = k.val
      · left
        refine List.any_eq_true.mpr ⟨⟨qVar j' k, false⟩, by simp [holeInjClause], ?_⟩
        dsimp only [litTrueBySubst, substLit, amoCanonicalSubst]; rw [relDecode_qVar]
        by_cases hj' : j'.val < t
        · simp [hj', show j'.val ≠ k.val by omega]
        · simp [hj', show k.val < t by omega]
      · left
        refine List.any_eq_true.mpr ⟨⟨qVar j k, false⟩, by simp [holeInjClause], ?_⟩
        dsimp only [litTrueBySubst, substLit, amoCanonicalSubst]; rw [relDecode_qVar]
        simp [hj, hjk]
    · have hj' : ¬ j'.val < t := by omega
      by_cases hk : k.val < t
      · left
        refine List.any_eq_true.mpr ⟨⟨qVar j k, false⟩, by simp [holeInjClause], ?_⟩
        dsimp only [litTrueBySubst, substLit, amoCanonicalSubst]; rw [relDecode_qVar]
        simp [hj, hk]
      · refine Or.inr ⟨holeInjClause ⟨j.val - t, by omega⟩ ⟨j'.val - t, by omega⟩
          ⟨k.val - t, by omega⟩, holeInjClause_mem (by dsimp; omega) _, fun l' hl' => ?_⟩
        simp only [holeInjClause, List.mem_cons, List.not_mem_nil, or_false] at hl'
        rcases hl' with rfl | rfl | rfl | rfl
        · refine List.mem_filterMap.mpr ⟨⟨aVar j, false⟩, by simp [holeInjClause], ?_⟩
          dsimp only [substLit, amoCanonicalSubst]; rw [relDecode_aVar]; simp [hj]
        · refine List.mem_filterMap.mpr ⟨⟨aVar j', false⟩, by simp [holeInjClause], ?_⟩
          dsimp only [substLit, amoCanonicalSubst]; rw [relDecode_aVar]; simp [hj']
        · refine List.mem_filterMap.mpr ⟨⟨qVar j k, false⟩, by simp [holeInjClause], ?_⟩
          dsimp only [substLit, amoCanonicalSubst]; rw [relDecode_qVar]; simp [hj, hk]
        · refine List.mem_filterMap.mpr ⟨⟨qVar j' k, false⟩, by simp [holeInjClause], ?_⟩
          dsimp only [substLit, amoCanonicalSubst]; rw [relDecode_qVar]; simp [hj', hk]

/-- Resting-layer collapse substitution from `relWPHPCNF m r n` (`m ≤ r`) onto `wphpSurplusCNF m n`:
fixes `p_{i, j} := (i = j)`, `R_j := (j < m)`, `q_{j, k} := false` for `j ≥ m`, and renames
`q_{j, k}` (`j < m`) to `wphpVar m n ⟨j, _⟩ k`. -/
def relCollapseSubst {m r n : Nat} (_hmr : m ≤ r) :
    VarSubst (relVarCount m r n) (m * n) :=
  fun v =>
    match relDecode v with
    | .pig i j => .inl (decide (i.val = j.val))
    | .act j => .inl (decide (j.val < m))
    | .hole j k => if hj : j.val < m then .inr (wphpVar m n ⟨j.val, hj⟩ k) else .inl false

/-- Every clause of `wphpSurplusCNF m n` has length at most `max n 2`. -/
theorem wphpSurplusCNF_clause_length_le {m n : Nat} {c : Clause (m * n)}
    (hc : c ∈ wphpSurplusCNF m n) : c.length ≤ max n 2 := by
  dsimp only [wphpSurplusCNF, weakPhpCNF] at hc
  rcases List.mem_append.mp hc with h1 | h2
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h1
    simp only [weakPhpTotalityClause, List.length_map, List.length_finRange]; omega
  · obtain ⟨i₁, _, h2⟩ := List.mem_flatMap.mp h2
    obtain ⟨i₂, _, h2⟩ := List.mem_flatMap.mp h2
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp h2
    simp only [weakPhpInjectivityClause, List.length_cons, List.length_nil]; omega

/-- **Resting-Layer Collapse Transfer (`relWPHP_resK_collapse_to_wphp`):**
For any `0 < m ≤ r`, every `Res(k)` refutation of `relWPHPCNF m r n` collapses into a `Res(k)`
refutation of `wphpSurplusCNF m n` with exact line count `2 * π.lineCount` and symbol size
`≤ (2 * max n 2 + 2) * π.symbolSize`. -/
def relWPHP_resK_collapse_to_wphp {k m r n : Nat} (hm : 0 < m) (hmr : m ≤ r)
    (π : ResKProof k (relWPHPCNF m r n)) :
    { π' : ResKProof k (wphpSurplusCNF m n) //
      π'.lineCount = 2 * π.lineCount ∧
      π'.symbolSize ≤ (2 * max n 2 + 2) * π.symbolSize } := by
  let c₀ := wphpTotalityClause m n ⟨0, hm⟩
  refine resK_subst_transfer (relCollapseSubst hmr) c₀ (wphpTotalityClause_mem _)
    (max n 2) (fun _ hc => wphpSurplusCNF_clause_length_le hc) ?_ π
  intro c hc
  rcases mem_relWPHPCNF_iff.mp hc with
    ⟨i, rfl⟩ | ⟨i, i', j, hlt, rfl⟩ | ⟨i, j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, j', k, hlt, rfl⟩
  · left
    refine List.any_eq_true.mpr
      ⟨⟨pVar i ⟨i.val, Nat.lt_of_lt_of_le i.isLt hmr⟩, true⟩,
        List.mem_map.mpr ⟨⟨i.val, Nat.lt_of_lt_of_le i.isLt hmr⟩, List.mem_finRange _, rfl⟩, ?_⟩
    dsimp only [litTrueBySubst, substLit, relCollapseSubst]; rw [relDecode_pVar]; simp
  · left
    by_cases h1 : i.val = j.val
    · refine List.any_eq_true.mpr ⟨⟨pVar i' j, false⟩, by simp [pigInjClause], ?_⟩
      dsimp only [litTrueBySubst, substLit, relCollapseSubst]; rw [relDecode_pVar]
      simp [show i'.val ≠ j.val by omega]
    · refine List.any_eq_true.mpr ⟨⟨pVar i j, false⟩, by simp [pigInjClause], ?_⟩
      dsimp only [litTrueBySubst, substLit, relCollapseSubst]; rw [relDecode_pVar]; simp [h1]
  · left
    by_cases h1 : i.val = j.val
    · refine List.any_eq_true.mpr ⟨⟨aVar j, true⟩, by simp [landClause], ?_⟩
      dsimp only [litTrueBySubst, substLit, relCollapseSubst]; rw [relDecode_aVar]
      simp [show j.val < m by omega]
    · refine List.any_eq_true.mpr ⟨⟨pVar i j, false⟩, by simp [landClause], ?_⟩
      dsimp only [litTrueBySubst, substLit, relCollapseSubst]; rw [relDecode_pVar]; simp [h1]
  · by_cases hj : j.val < m
    · refine Or.inr ⟨wphpTotalityClause m n ⟨j.val, hj⟩, wphpTotalityClause_mem _, fun l' hl' => ?_⟩
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hl'
      refine List.mem_filterMap.mpr
        ⟨⟨qVar j k, true⟩, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩), ?_⟩
      dsimp only [substLit, relCollapseSubst]; rw [relDecode_qVar]; simp [hj, wphpVar]
    · left
      refine List.any_eq_true.mpr ⟨⟨aVar j, false⟩, List.mem_cons_self, ?_⟩
      dsimp only [litTrueBySubst, substLit, relCollapseSubst]; rw [relDecode_aVar]; simp [hj]
  · by_cases hj : j.val < m
    · by_cases hj' : j'.val < m
      · refine Or.inr ⟨wphpInjectivityClause m n ⟨j.val, hj⟩ ⟨j'.val, hj'⟩ k,
          wphpInjectivityClause_mem (i₁ := ⟨j.val, hj⟩) (i₂ := ⟨j'.val, hj'⟩) hlt k,
          fun l' hl' => ?_⟩
        simp only [wphpInjectivityClause, weakPhpInjectivityClause, List.mem_cons,
          List.not_mem_nil, or_false] at hl'
        rcases hl' with rfl | rfl
        · refine List.mem_filterMap.mpr ⟨⟨qVar j k, false⟩, by simp [holeInjClause], ?_⟩
          dsimp only [substLit, relCollapseSubst]; rw [relDecode_qVar]; simp [hj, wphpVar]
        · refine List.mem_filterMap.mpr ⟨⟨qVar j' k, false⟩, by simp [holeInjClause], ?_⟩
          dsimp only [substLit, relCollapseSubst]; rw [relDecode_qVar]; simp [hj', wphpVar]
      · left
        refine List.any_eq_true.mpr ⟨⟨aVar j', false⟩, by simp [holeInjClause], ?_⟩
        dsimp only [litTrueBySubst, substLit, relCollapseSubst]; rw [relDecode_aVar]; simp [hj']
    · left
      refine List.any_eq_true.mpr ⟨⟨aVar j, false⟩, by simp [holeInjClause], ?_⟩
      dsimp only [litTrueBySubst, substLit, relCollapseSubst]; rw [relDecode_aVar]; simp [hj]

/-- **Strict Collapse Transfer (`relWPHP_resK_collapse_to_php`):**
For any `n + 1 ≤ r`, every `Res(k)` refutation of `relWPHPCNF (n + 1) r n` collapses into a
`Res(k)` refutation of `phpCNF n` with exact line count `2 * π.lineCount` and symbol size
`≤ (2 * max n 2 + 2) * π.symbolSize`. -/
def relWPHP_resK_collapse_to_php {k r n : Nat} (hr : n + 1 ≤ r)
    (π : ResKProof k (relWPHPCNF (n + 1) r n)) :
    { π' : ResKProof k (phpCNF n) //
      π'.lineCount = 2 * π.lineCount ∧
      π'.symbolSize ≤ (2 * max n 2 + 2) * π.symbolSize } := by
  have h1 := relWPHP_resK_collapse_to_wphp (Nat.succ_pos n) hr π
  have hcnf : wphpSurplusCNF (n + 1) n = phpCNF n := rfl
  exact hcnf ▸ h1

/-! ## Section 2: AMO Hole-Matching Restriction Space & Exact-Counting `k`-DNF Switching Lemma -/

/-- AMO structured partial-matching restriction on `relWPHPCNF (2 * n) r n` (`2 * n ≤ r`)
induced by a sparse bipartite expander `G : SparseWPHPGraph n` and hole outcome
`u ∈ holeSpace n G`: sends pigeon `i` to resting place `i`, activates `j < 2 * n`, deactivates
`j ≥ 2 * n`, kills non-edges of `G`, and matches each chosen hole `k` according to `u[k]?`. -/
def amoHoleRes (n r : Nat) (hn0 : 0 < n) (_hr : 2 * n ≤ r) (G : SparseWPHPGraph n)
    (u : List (Option (Fin (2 * n)))) : PartialRes (relVarCount (2 * n) r n) :=
  fun v =>
    match relDecode v with
    | .pig i j => some (decide (i.val = j.val))
    | .act j => some (decide (j.val < 2 * n))
    | .hole j k =>
        if hj : j.val < 2 * n then
          holeRes n hn0 G u (wphpVar (2 * n) n ⟨j.val, hj⟩ k)
        else some false

/-- Project an assignment on `relWPHPCNF (2 * n) r n` (`2 * n ≤ r`) onto the `2 * n * n` active
resting-hole variables `q_{i, k}` (`i < 2 * n`). -/
def projWphpAssign {n r : Nat} (hn0 : 0 < n) (hr : 2 * n ≤ r)
    (a : Assignment (relVarCount (2 * n) r n)) : Assignment (2 * n * n) :=
  fun v =>
    let p := decodeWphpPigeon hn0 v
    let k := decodeWphpHole hn0 v
    a (qVar ⟨p.val, Nat.lt_of_lt_of_le p.isLt hr⟩ k)

/-- Hole injectivity predicate on assignments to `relWPHPCNF (2 * n) r n`: no two active resting
places `i₁ ≠ i₂ < 2 * n` simultaneously occupy the same hole `k`. -/
def RelHoleInjective (n r : Nat) (hn0 : 0 < n) (hr : 2 * n ≤ r)
    (a : Assignment (relVarCount (2 * n) r n)) : Prop :=
  HoleInjective n (projWphpAssign hn0 hr a)

/-- Lift a decision tree on `2 * n * n` hole-matching variables to a decision tree on
`relVarCount (2 * n) r n` querying only active resting-hole variables `q_{i, k}` (`i < 2 * n`). -/
def amoLiftDT {n r : Nat} (hn0 : 0 < n) (hr : 2 * n ≤ r) :
    ResKDT (2 * n * n) → ResKDT (relVarCount (2 * n) r n)
  | .leaf b => .leaf b
  | .branch v lo hi =>
      let p := decodeWphpPigeon hn0 v
      let k := decodeWphpHole hn0 v
      .branch (qVar ⟨p.val, Nat.lt_of_lt_of_le p.isLt hr⟩ k)
        (amoLiftDT hn0 hr lo) (amoLiftDT hn0 hr hi)

/-- `amoLiftDT` preserves decision-tree height identically. -/
theorem amoLiftDT_height {n r : Nat} (hn0 : 0 < n) (hr : 2 * n ≤ r) :
    ∀ T : ResKDT (2 * n * n), (amoLiftDT hn0 hr T).height = T.height
  | .leaf _ => rfl
  | .branch _ lo hi => by
      dsimp only [amoLiftDT, ResKDT.height]
      rw [amoLiftDT_height hn0 hr lo, amoLiftDT_height hn0 hr hi]

/-- `amoLiftDT` evaluates identically to `T` under `projWphpAssign`. -/
theorem amoLiftDT_eval {n r : Nat} (hn0 : 0 < n) (hr : 2 * n ≤ r)
    (a : Assignment (relVarCount (2 * n) r n)) :
    ∀ T : ResKDT (2 * n * n), (amoLiftDT hn0 hr T).eval a = T.eval (projWphpAssign hn0 hr a)
  | .leaf _ => rfl
  | .branch v lo hi => by
      dsimp only [amoLiftDT, ResKDT.eval, projWphpAssign]
      rw [amoLiftDT_eval hn0 hr a lo, amoLiftDT_eval hn0 hr a hi]
      rfl

/-- Predicate asserting that every variable queried by `T` is an active resting-hole variable
`q_{j, k}` with `j < 2 * n`. -/
def DTQueriesActiveHole {n r : Nat} : ResKDT (relVarCount (2 * n) r n) → Prop
  | .leaf _ => True
  | .branch v lo hi =>
      (∃ (j : Fin r) (k : Fin n), j.val < 2 * n ∧ v = qVar j k) ∧
      DTQueriesActiveHole lo ∧ DTQueriesActiveHole hi

/-- Every lifted decision tree `amoLiftDT hn0 hr T` queries only active resting-hole variables. -/
theorem amoLiftDT_queries_active {n r : Nat} (hn0 : 0 < n) (hr : 2 * n ≤ r) :
    ∀ T : ResKDT (2 * n * n), DTQueriesActiveHole (amoLiftDT hn0 hr T)
  | .leaf _ => trivial
  | .branch v lo hi =>
      ⟨⟨⟨(decodeWphpPigeon hn0 v).val, Nat.lt_of_lt_of_le (decodeWphpPigeon hn0 v).isLt hr⟩,
        decodeWphpHole hn0 v, (decodeWphpPigeon hn0 v).isLt, rfl⟩,
        amoLiftDT_queries_active hn0 hr lo, amoLiftDT_queries_active hn0 hr hi⟩

/-- Exact factorization of `patchAssign (amoHoleRes ...)` through `relCollapseSubst` and
`holeRes`. -/
theorem patchAssign_amoHoleRes_eq {n r : Nat} (hn0 : 0 < n) (hr : 2 * n ≤ r)
    (G : SparseWPHPGraph n) (u : List (Option (Fin (2 * n))))
    (a : Assignment (relVarCount (2 * n) r n)) :
    patchAssign (amoHoleRes n r hn0 hr G u) a =
      pullAssign (relCollapseSubst hr)
        (patchAssign (holeRes n hn0 G u) (projWphpAssign hn0 hr a)) := by
  funext v
  dsimp only [patchAssign, amoHoleRes, pullAssign, relCollapseSubst]
  cases hv : relDecode v with
  | pig i j => rfl
  | act j => rfl
  | hole j k =>
      by_cases hj : j.val < 2 * n
      · simp only [hj, dite_true]
        have hproj : projWphpAssign hn0 hr a (wphpVar (2 * n) n ⟨j.val, hj⟩ k) = a (qVar j k) := by
          dsimp only [projWphpAssign]
          congr 1
          have h1 : decodeWphpPigeon hn0 (wphpVar (2 * n) n ⟨j.val, hj⟩ k) = ⟨j.val, hj⟩ :=
            decodeWphpPigeon_wphpVar hn0 ⟨j.val, hj⟩ k
          have h2 : decodeWphpHole hn0 (wphpVar (2 * n) n ⟨j.val, hj⟩ k) = k :=
            decodeWphpHole_wphpVar hn0 ⟨j.val, hj⟩ k
          have hj_eq : (⟨(decodeWphpPigeon hn0 (wphpVar (2 * n) n ⟨j.val, hj⟩ k)).val,
              Nat.lt_of_lt_of_le (decodeWphpPigeon hn0 (wphpVar (2 * n) n ⟨j.val, hj⟩ k)).isLt hr⟩ :
              Fin r) = j := by
            apply Fin.ext; simp [h1]
          rw [hj_eq, h2]
        have hvq : v = qVar j k := by
          cases h2 : v with
          | mk val hlt =>
              apply Fin.ext
              have hdec : relDecode ⟨val, hlt⟩ = .hole j k := by rwa [← h2]
              unfold relDecode at hdec
              split at hdec
              · cases hdec
              · split at hdec
                · cases hdec
                · rename_i hnot1 hnot2
                  cases hdec
                  change val = 2 * n * r + r + ((val - 2 * n * r - r) / n * n +
                    (val - 2 * n * r - r) % n)
                  have hdm := Nat.div_add_mod (val - 2 * n * r - r) n
                  rw [Nat.mul_comm] at hdm
                  have hge : 2 * n * r + r ≤ val := by
                    change ¬ (val < 2 * n * r + r) at hnot2; omega
                  omega
        rw [hproj, hvq]
      · simp [hj]

/-- Restriction-evaluation factorization for DNFs under `amoHoleRes`. -/
theorem applyResDNF_amoHoleRes_eval {n r : Nat} (hn0 : 0 < n) (hr : 2 * n ≤ r)
    (G : SparseWPHPGraph n) (u : List (Option (Fin (2 * n))))
    (F : ResKDNF (relVarCount (2 * n) r n)) (a : Assignment (relVarCount (2 * n) r n)) :
    (applyResDNF (amoHoleRes n r hn0 hr G u) F).eval a =
      (applyResDNF (holeRes n hn0 G u) (substDNF (relCollapseSubst hr) F)).eval
        (projWphpAssign hn0 hr a) := by
  rw [applyResDNF_eval, applyResDNF_eval, substDNF_eval, patchAssign_amoHoleRes_eq]

/-- Projecting a patched `amoHoleRes` assignment recovers the patched `holeRes` assignment. -/
theorem projWphpAssign_patchAssign_amoHoleRes {n r : Nat} (hn0 : 0 < n) (hr : 2 * n ≤ r)
    (G : SparseWPHPGraph n) (u : List (Option (Fin (2 * n))))
    (a : Assignment (relVarCount (2 * n) r n)) :
    projWphpAssign hn0 hr (patchAssign (amoHoleRes n r hn0 hr G u) a) =
      patchAssign (holeRes n hn0 G u) (projWphpAssign hn0 hr a) := by
  funext v
  rw [patchAssign_amoHoleRes_eq]
  dsimp only [projWphpAssign, pullAssign, relCollapseSubst]
  rw [relDecode_qVar]
  have hp := (decodeWphpPigeon hn0 v).isLt
  simp only [hp, dite_true]
  congr 1
  apply Fin.ext
  dsimp only [wphpVar, weakPhpVar, decodeWphpPigeon, decodeWphpHole]
  have hdm := Nat.div_add_mod v.val n
  rw [Nat.mul_comm] at hdm
  exact hdm

/-! ### Self-Contained Canonical Hole-Splitting Switching Tree & Exact Finite Counting -/

/-- Partial restriction on `2 * n * n` variables induced by sparse graph `G` and explicit hole
choices `choices : List (Fin n × Option (Fin (2 * n)))`. -/
def amoChoiceRes (n : Nat) (hn0 : 0 < n) (G : SparseWPHPGraph n)
    (choices : List (Fin n × Option (Fin (2 * n)))) : PartialRes (2 * n * n) :=
  fun v =>
    let p := decodeWphpPigeon hn0 v
    let j := decodeWphpHole hn0 v
    if !G.adj p j then some false
    else match choices.find? (fun cj => decide (cj.1 = j)) with
      | some (_, some p') => some (decide (p = p'))
      | some (_, none) => some false
      | none => none

/-- Check whether a term contains two distinct positive literals targeting the same hole `j`. -/
def amoPosHoleClash (n : Nat) (hn0 : 0 < n) (t : ResKTerm (2 * n * n)) : Bool :=
  t.any fun l₁ =>
    l₁.sign && t.any fun l₂ =>
      l₂.sign && decide (decodeWphpHole hn0 l₁.var = decodeWphpHole hn0 l₂.var) &&
        decide (decodeWphpPigeon hn0 l₁.var ≠ decodeWphpPigeon hn0 l₂.var)

/-- Clean and simplify a `k'`-DNF `F` under `amoChoiceRes n hn0 G choices`: drop killed terms,
tautological/contradictory terms, and positive hole-clashing terms, deduplicating each survivor. -/
def amoCleanApply (n : Nat) (hn0 : 0 < n) (G : SparseWPHPGraph n)
    (choices : List (Fin n × Option (Fin (2 * n)))) (F : ResKDNF (2 * n * n)) :
    ResKDNF (2 * n * n) :=
  ((applyResDNF (amoChoiceRes n hn0 G choices) F).map dedupLits).filter fun t =>
    isNonTautClause t && !(amoPosHoleClash n hn0 t)

/-- Coordinate specification `Nat → Option (Option (Fin (2 * n)))` extracted from `choices`. -/
def amoChoicesFixed {n : Nat} (choices : List (Fin n × Option (Fin (2 * n)))) :
    Nat → Option (Option (Fin (2 * n))) :=
  fun idx =>
    match choices.find? (fun cj => decide (cj.1.val = idx)) with
    | some (_, o) => some o
    | none => none

/-- Agreement predicate: assignment `a` vanishes outside `G` and realizes every choice in
`choices` (`some p` forces `x_{p, j} = true` and `x_{p', j} = false` for `p' ≠ p`; `none` forces
`x_{p, j} = false` for all `p`). -/
def AMOAgreeChoices {n : Nat} (hn0 : 0 < n) (G : SparseWPHPGraph n)
    (choices : List (Fin n × Option (Fin (2 * n)))) (a : Assignment (2 * n * n)) : Prop :=
  (∀ v : Fin (2 * n * n), G.adj (decodeWphpPigeon hn0 v) (decodeWphpHole hn0 v) = false →
    a v = false) ∧
  (∀ c ∈ choices, match c.2 with
    | some p' => ∀ p : Fin (2 * n), a (wphpVar (2 * n) n p c.1) = decide (p = p')
    | none => ∀ p : Fin (2 * n), a (wphpVar (2 * n) n p c.1) = false)

/-- Agreement between a hole outcome `u ∈ holeSpace n G` and an assignment `a` (every matched
hole `u[j]? = some (some p')` is realized by `a`). -/
def AMOUMatchesAssign {n : Nat} (hn0 : 0 < n) (G : SparseWPHPGraph n)
    (u : List (Option (Fin (2 * n)))) (a : Assignment (2 * n * n)) : Prop :=
  (∀ v : Fin (2 * n * n), G.adj (decodeWphpPigeon hn0 v) (decodeWphpHole hn0 v) = false →
    a v = false) ∧
  (∀ (j : Fin n) (p' : Fin (2 * n)), u[j.val]? = some (some p') →
    ∀ p : Fin (2 * n), a (wphpVar (2 * n) n p j) = decide (p = p'))

/-- Patching any assignment with `holeRes n hn0 G u` for `u ∈ holeSpace n G` satisfies
`AMOUMatchesAssign`. -/
theorem amoUMatchesAssign_patchAssign_mem {n : Nat} (hn0 : 0 < n) (G : SparseWPHPGraph n)
    {u : List (Option (Fin (2 * n)))} (hu : u ∈ holeSpace n G) (a : Assignment (2 * n * n)) :
    AMOUMatchesAssign hn0 G u (patchAssign (holeRes n hn0 G u) a) := by
  refine ⟨fun v hna => ?_, fun j p' hup p => ?_⟩
  · dsimp only [patchAssign, holeRes]; rw [hna]; rfl
  · dsimp only [patchAssign, holeRes]
    rw [decodeWphpPigeon_wphpVar, decodeWphpHole_wphpVar]
    by_cases hadj : G.adj p j = true
    · simp only [hadj, Bool.not_true, Bool.false_eq_true, ite_false, hup, Option.getD_some]
      by_cases hpeq : p = p' <;> simp [hpeq]
    · have hnaf : G.adj p j = false := Bool.eq_false_iff.mpr hadj
      simp only [hnaf, Bool.not_false, ite_true, Option.getD_some]
      have hmem_opt : some p' ∈ holeOpts n G j := by
        have hp := mem_prodLists_simple.mp hu
        let Ls := (List.finRange n).map (holeOpts n G)
        have hLget : Ls[j.val]? = some (holeOpts n G j) := by
          dsimp only [Ls]
          rw [List.getElem?_map, List.getElem?_eq_getElem (by rw [List.length_finRange]; exact j.isLt)]
          simp
        exact hp.2 j.val (some p') (holeOpts n G j) hup hLget
      dsimp only [holeOpts] at hmem_opt
      rcases List.mem_append.mp hmem_opt with h1 | h2
      · obtain ⟨q, hq, hqe⟩ := List.mem_map.mp h1
        have hqp : q = p' := Option.some.inj hqe
        subst hqp
        have hadj' : G.adj q j = true := (mem_holeNbrs_iff G j q).mp hq
        have hne : p ≠ q := fun heq => by subst heq; rw [hadj'] at hnaf; cases hnaf
        simp [hne]
      · have := List.eq_of_mem_replicate h2; cases this

/-- Helper: under `HoleInjective n a`, two distinct pigeons cannot occupy the same hole `j`. -/
theorem amoHoleInjective_ne {n : Nat} {a : Assignment (2 * n * n)} (ha : HoleInjective n a)
    {p₁ p₂ : Fin (2 * n)} {j : Fin n} (hne : p₁ ≠ p₂)
    (h1 : a (wphpVar (2 * n) n p₁ j) = true) (h2 : a (wphpVar (2 * n) n p₂ j) = true) : False := by
  have hne_val : p₁.val ≠ p₂.val := fun hv => hne (Fin.ext hv)
  rcases Nat.lt_or_gt_of_ne hne_val with hlt | hlt
  · have hi := ha p₁ p₂ j hlt
    rw [h1, h2] at hi; cases hi
  · have hi := ha p₂ p₁ j hlt
    rw [h1, h2] at hi; cases hi

/-- Patching a hole-injective assignment with `holeRes` preserves `HoleInjective`. -/
theorem amoPatchAssign_holeRes_inj {n : Nat} (hn0 : 0 < n) (G : SparseWPHPGraph n)
    (u : List (Option (Fin (2 * n)))) (a : Assignment (2 * n * n)) (ha : HoleInjective n a) :
    HoleInjective n (patchAssign (holeRes n hn0 G u) a) :=
  fun p₁ p₂ j hlt => patchAssign_holeRes_inj hn0 G u a ha p₁ p₂ j hlt

private theorem amo_posHoleClash_eval_false {n : Nat} (hn0 : 0 < n) {t : ResKTerm (2 * n * n)}
    (hcl : amoPosHoleClash n hn0 t = true) {a : Assignment (2 * n * n)} (ha : HoleInjective n a) :
    t.eval a = false := by
  dsimp only [amoPosHoleClash] at hcl
  obtain ⟨l₁, hl₁, h1⟩ := List.any_eq_true.mp hcl
  obtain ⟨hs1, h2⟩ := Bool.and_eq_true _ _ |>.mp h1
  obtain ⟨l₂, hl₂, h3⟩ := List.any_eq_true.mp h2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
  obtain ⟨⟨hs2, hjeq⟩, hpne⟩ := h3
  cases ht : t.eval a with
  | false => rfl
  | true =>
      exfalso
      have he1 := (ResKTerm.eval_eq_true_iff t a).mp ht l₁ hl₁
      have he2 := (ResKTerm.eval_eq_true_iff t a).mp ht l₂ hl₂
      dsimp only [Lit.eval] at he1 he2
      rw [hs1] at he1; rw [hs2] at he2
      have ha1 : a l₁.var = true := by simpa using he1
      have ha2 : a l₂.var = true := by simpa using he2
      have hv1 : wphpVar (2 * n) n (decodeWphpPigeon hn0 l₁.var) (decodeWphpHole hn0 l₁.var) =
          l₁.var := by
        apply Fin.ext; dsimp only [wphpVar, weakPhpVar, decodeWphpPigeon, decodeWphpHole]
        have hdm := Nat.div_add_mod l₁.var.val n; rw [Nat.mul_comm] at hdm; exact hdm
      have hv2 : wphpVar (2 * n) n (decodeWphpPigeon hn0 l₂.var) (decodeWphpHole hn0 l₂.var) =
          l₂.var := by
        apply Fin.ext; dsimp only [wphpVar, weakPhpVar, decodeWphpPigeon, decodeWphpHole]
        have hdm := Nat.div_add_mod l₂.var.val n; rw [Nat.mul_comm] at hdm; exact hdm
      rw [← hv1] at ha1
      rw [← hv2, ← hjeq] at ha2
      exact amoHoleInjective_ne ha hpne ha1 ha2

private theorem amo_patchAssign_choiceRes_eq {n : Nat} (hn0 : 0 < n) (G : SparseWPHPGraph n)
    (choices : List (Fin n × Option (Fin (2 * n)))) (a : Assignment (2 * n * n))
    (hag : AMOAgreeChoices hn0 G choices a) :
    patchAssign (amoChoiceRes n hn0 G choices) a = a := by
  funext v
  dsimp only [patchAssign, amoChoiceRes]
  by_cases hadj : G.adj (decodeWphpPigeon hn0 v) (decodeWphpHole hn0 v) = true
  · simp only [hadj, Bool.not_true, Bool.false_eq_true, ite_false]
    cases hfind : choices.find? (fun cj => decide (cj.1 = decodeWphpHole hn0 v)) with
    | none => rfl
    | some cj =>
        have hmem : cj ∈ choices := List.mem_of_find?_eq_some hfind
        have hjeq : cj.1 = decodeWphpHole hn0 v :=
          of_decide_eq_true (List.find?_some (p := fun cj : Fin n × Option (Fin (2 * n)) =>
            decide (cj.1 = decodeWphpHole hn0 v)) hfind)
        have hv : v = wphpVar (2 * n) n (decodeWphpPigeon hn0 v) cj.1 := by
          rw [hjeq]; apply Fin.ext
          dsimp only [wphpVar, weakPhpVar, decodeWphpPigeon, decodeWphpHole]
          have hdm := Nat.div_add_mod v.val n; rw [Nat.mul_comm] at hdm; exact hdm.symm
        have h2 := hag.2 cj hmem
        rcases cj with ⟨j0, (_ | p')⟩
        · dsimp only [Option.getD_some] at h2 ⊢
          have ha_eq : a v = a (wphpVar (2 * n) n (decodeWphpPigeon hn0 v) j0) := congrArg a hv
          rw [ha_eq, h2 (decodeWphpPigeon hn0 v)]
        · dsimp only [Option.getD_some] at h2 ⊢
          have ha_eq : a v = a (wphpVar (2 * n) n (decodeWphpPigeon hn0 v) j0) := congrArg a hv
          rw [ha_eq, h2 (decodeWphpPigeon hn0 v)]
  · have hnaf : G.adj (decodeWphpPigeon hn0 v) (decodeWphpHole hn0 v) = false :=
      Bool.eq_false_iff.mpr hadj
    simp only [hnaf, Bool.not_false, ite_true, Option.getD_some]
    exact (hag.1 v hnaf).symm

/-- Semantic equivalence of `amoCleanApply` on hole-injective assignments agreeing with
`choices`. -/
theorem amoCleanApply_eval {n : Nat} (hn0 : 0 < n) (G : SparseWPHPGraph n)
    (choices : List (Fin n × Option (Fin (2 * n)))) (F : ResKDNF (2 * n * n))
    {a : Assignment (2 * n * n)} (ha : HoleInjective n a)
    (hag : AMOAgreeChoices hn0 G choices a) :
    (amoCleanApply n hn0 G choices F).eval a = F.eval a := by
  have hdedup_eval : ∀ t : ResKTerm (2 * n * n), ResKTerm.eval (dedupLits t) a = t.eval a :=
    fun t => by
    cases h1 : ResKTerm.eval (dedupLits t) a <;> cases h2 : t.eval a <;> try rfl
    · exfalso
      have hall := (ResKTerm.eval_eq_true_iff t a).mp h2
      have hdt : ResKTerm.eval (dedupLits t) a = true :=
        (ResKTerm.eval_eq_true_iff _ a).mpr fun l hl => hall l (mem_dedupLits.mp hl)
      rw [hdt] at h1; cases h1
    · exfalso
      have hall := (ResKTerm.eval_eq_true_iff _ a).mp h1
      have hdt : t.eval a = true :=
        (ResKTerm.eval_eq_true_iff _ a).mpr fun l hl => hall l (mem_dedupLits.mpr hl)
      rw [hdt] at h2; cases h2
  have hnt_false : ∀ t : ResKTerm (2 * n * n), isNonTautClause t = false → t.eval a = false := by
    intro t hnt
    cases ht : t.eval a with
    | false => rfl
    | true =>
        exfalso
        have hall := (ResKTerm.eval_eq_true_iff t a).mp ht
        have hnt_t : isNonTautClause t = true := by
          dsimp only [isNonTautClause]
          refine List.all_eq_true.mpr fun l hl => ?_
          cases hm : memBool (negLit l) t with
          | false => rfl
          | true =>
              have hnl : negLit l ∈ t := kr_memBool_iff.mp hm
              have h1 := hall l hl
              have h2 := hall (negLit l) hnl
              simp [Lit.eval_negLit, h1] at h2
        rw [hnt_t] at hnt; cases hnt
  have hres : (applyResDNF (amoChoiceRes n hn0 G choices) F).eval a = F.eval a := by
    rw [applyResDNF_eval, amo_patchAssign_choiceRes_eq hn0 G choices a hag]
  rw [← hres]
  cases hL : (amoCleanApply n hn0 G choices F).eval a <;>
    cases hR : (applyResDNF (amoChoiceRes n hn0 G choices) F).eval a <;> try rfl
  · exfalso
    obtain ⟨t, ht, htev⟩ := (ResKDNF.eval_eq_true_iff _ a).mp hR
    have hdt : ResKTerm.eval (dedupLits t) a = true := by rw [hdedup_eval]; exact htev
    have hnt : isNonTautClause (dedupLits t) = true := by
      cases hc : isNonTautClause (dedupLits t) with
      | true => rfl
      | false => rw [hnt_false _ hc] at hdt; cases hdt
    have hncl : amoPosHoleClash n hn0 (dedupLits t) = false := by
      cases hc : amoPosHoleClash n hn0 (dedupLits t) with
      | false => rfl
      | true => rw [amo_posHoleClash_eval_false hn0 hc ha] at hdt; cases hdt
    have hmem : dedupLits t ∈ amoCleanApply n hn0 G choices F :=
      List.mem_filter.mpr ⟨List.mem_map.mpr ⟨t, ht, rfl⟩, by simp [hnt, hncl]⟩
    have ht' : (amoCleanApply n hn0 G choices F).eval a = true :=
      (ResKDNF.eval_eq_true_iff _ a).mpr ⟨dedupLits t, hmem, hdt⟩
    rw [ht'] at hL; cases hL
  · exfalso
    obtain ⟨t', ht', ht'ev⟩ := (ResKDNF.eval_eq_true_iff _ a).mp hL
    have hmap := (List.mem_filter.mp ht').1
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hmap
    have htev : ResKTerm.eval t a = true := by rwa [hdedup_eval] at ht'ev
    have ht' : (applyResDNF (amoChoiceRes n hn0 G choices) F).eval a = true :=
      (ResKDNF.eval_eq_true_iff _ a).mpr ⟨t, ht, htev⟩
    rw [ht'] at hR; cases hR

/-- Structural properties of every term surviving `amoCleanApply`. -/
theorem mem_amoCleanApply_props {n : Nat} (hn0 : 0 < n) (G : SparseWPHPGraph n)
    (choices : List (Fin n × Option (Fin (2 * n)))) (F : ResKDNF (2 * n * n)) {k' : Nat}
    (hkd : ∀ t ∈ F, t.length ≤ k') {t : ResKTerm (2 * n * n)}
    (ht : t ∈ amoCleanApply n hn0 G choices F) :
    t.Nodup ∧ isNonTautClause t = true ∧ t.length ≤ k' ∧
    amoPosHoleClash n hn0 t = false ∧
    ∀ l ∈ t, G.adj (decodeWphpPigeon hn0 l.var) (decodeWphpHole hn0 l.var) = true ∧
      amoChoicesFixed choices (decodeWphpHole hn0 l.var).val = none := by
  have ⟨hmap, hfilt⟩ := List.mem_filter.mp ht
  obtain ⟨hnt, hncl⟩ := Bool.and_eq_true _ _ |>.mp hfilt
  have hncl' : amoPosHoleClash n hn0 t = false := by
    cases hc : amoPosHoleClash n hn0 t <;> simp [hc] at hncl ⊢
  obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp hmap
  obtain ⟨t₁, ht₁, hres⟩ := List.mem_filterMap.mp ht₀
  dsimp only [applyResTerm] at hres
  split at hres
  case isTrue => cases hres
  case isFalse hnk =>
    have ht₀eq : t₀ = t₁.filter (fun l => !(litSatBy (amoChoiceRes n hn0 G choices) l)) :=
      (Option.some.inj hres).symm
    refine ⟨nodup_dedupLits t₀, hnt,
      Nat.le_trans (length_dedupLits_le t₀)
        (by rw [ht₀eq]; exact Nat.le_trans (List.length_filter_le _ _) (hkd t₁ ht₁)),
      hncl', fun l hl => ?_⟩
    have hl0 : l ∈ t₀ := mem_dedupLits.mp hl
    rw [ht₀eq] at hl0
    have ⟨hl1, hns⟩ := List.mem_filter.mp hl0
    have hns' : litSatBy (amoChoiceRes n hn0 G choices) l = false := by
      cases hs : litSatBy (amoChoiceRes n hn0 G choices) l <;> simp [hs] at hns ⊢
    have hnk' : litKilledBy (amoChoiceRes n hn0 G choices) l = false := by
      cases hk : litKilledBy (amoChoiceRes n hn0 G choices) l with
      | false => rfl
      | true => exact absurd (List.any_eq_true.mpr ⟨l, hl1, hk⟩) hnk
    have hnone : amoChoiceRes n hn0 G choices l.var = none := by
      cases hr : amoChoiceRes n hn0 G choices l.var with
      | none => rfl
      | some b =>
          exfalso
          dsimp only [litSatBy] at hns'
          dsimp only [litKilledBy] at hnk'
          rw [hr] at hns' hnk'
          cases b <;> cases l.sign <;> simp_all
    dsimp only [amoChoiceRes] at hnone
    by_cases hadj : G.adj (decodeWphpPigeon hn0 l.var) (decodeWphpHole hn0 l.var) = true
    · simp only [hadj, Bool.not_true, Bool.false_eq_true, ite_false] at hnone
      refine ⟨hadj, ?_⟩
      dsimp only [amoChoicesFixed]
      cases hfind : choices.find? (fun cj => decide (cj.1.val = (decodeWphpHole hn0 l.var).val)) with
      | none => rfl
      | some cj =>
          exfalso
          have hmem := List.mem_of_find?_eq_some hfind
          have heq : cj.1 = decodeWphpHole hn0 l.var :=
            Fin.ext (of_decide_eq_true (List.find?_some (p := fun cj : Fin n × Option (Fin (2 * n)) =>
              decide (cj.1.val = (decodeWphpHole hn0 l.var).val)) hfind))
          cases hfind2 : choices.find? (fun cj => decide (cj.1 = decodeWphpHole hn0 l.var)) with
          | none =>
              have hne := List.find?_eq_none.mp hfind2 cj hmem
              exact hne (decide_eq_true heq)
          | some cj' =>
              rw [hfind2] at hnone
              rcases cj' with ⟨_, (_ | _)⟩ <;> cases hnone
    · have hnaf : G.adj (decodeWphpPigeon hn0 l.var) (decodeWphpHole hn0 l.var) = false :=
        Bool.eq_false_iff.mpr hadj
      simp [hnaf] at hnone

/-- If every term of `F` mentions at least one hole present in `choices`, then every surviving
term of `amoCleanApply n hn0 G choices F` strictly shrinks in length. -/
theorem mem_amoCleanApply_shrink {n : Nat} (hn0 : 0 < n) (G : SparseWPHPGraph n)
    (choices : List (Fin n × Option (Fin (2 * n)))) (F : ResKDNF (2 * n * n)) {r : Nat}
    (hkd : ∀ t ∈ F, t.length ≤ r + 1)
    (hhit : ∀ t ∈ F, ∃ l ∈ t, amoChoicesFixed choices (decodeWphpHole hn0 l.var).val ≠ none)
    {t : ResKTerm (2 * n * n)} (ht : t ∈ amoCleanApply n hn0 G choices F) :
    t.length ≤ r := by
  have ⟨hmap, _⟩ := List.mem_filter.mp ht
  obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp hmap
  obtain ⟨t₁, ht₁, hres⟩ := List.mem_filterMap.mp ht₀
  dsimp only [applyResTerm] at hres
  split at hres
  case isTrue => cases hres
  case isFalse hnk =>
    have ht₀eq : t₀ = t₁.filter (fun l => !(litSatBy (amoChoiceRes n hn0 G choices) l)) :=
      (Option.some.inj hres).symm
    obtain ⟨l₀, hl₀, hfix⟩ := hhit t₁ ht₁
    have hsat : litSatBy (amoChoiceRes n hn0 G choices) l₀ = true := by
      have hne_none : amoChoiceRes n hn0 G choices l₀.var ≠ none := by
        dsimp only [amoChoiceRes]
        by_cases hadj : G.adj (decodeWphpPigeon hn0 l₀.var) (decodeWphpHole hn0 l₀.var) = true
        · simp only [hadj, Bool.not_true, Bool.false_eq_true, ite_false]
          dsimp only [amoChoicesFixed] at hfix
          cases hf1 : choices.find? (fun cj => decide (cj.1.val = (decodeWphpHole hn0 l₀.var).val)) with
          | none => rw [hf1] at hfix; exact absurd rfl hfix
          | some cj =>
              have hmem := List.mem_of_find?_eq_some hf1
              have heq : cj.1 = decodeWphpHole hn0 l₀.var :=
                Fin.ext (of_decide_eq_true (List.find?_some
                  (p := fun cj : Fin n × Option (Fin (2 * n)) =>
                    decide (cj.1.val = (decodeWphpHole hn0 l₀.var).val)) hf1))
              cases hf2 : choices.find? (fun cj => decide (cj.1 = decodeWphpHole hn0 l₀.var)) with
              | none => exact absurd (decide_eq_true heq) (List.find?_eq_none.mp hf2 cj hmem)
              | some cj' => rcases cj' with ⟨_, (_ | _)⟩ <;> simp
        · have hnaf : G.adj (decodeWphpPigeon hn0 l₀.var) (decodeWphpHole hn0 l₀.var) = false :=
            Bool.eq_false_iff.mpr hadj
          simp [hnaf]
      cases hrv : amoChoiceRes n hn0 G choices l₀.var with
      | none => exact absurd hrv hne_none
      | some b =>
          have hnk0 : litKilledBy (amoChoiceRes n hn0 G choices) l₀ = false := by
            cases hk : litKilledBy (amoChoiceRes n hn0 G choices) l₀ with
            | false => rfl
            | true => exact absurd (List.any_eq_true.mpr ⟨l₀, hl₀, hk⟩) hnk
          dsimp only [litSatBy, litKilledBy] at hnk0 ⊢
          rw [hrv] at hnk0 ⊢
          cases b <;> cases hs : l₀.sign <;> simp [hs] at hnk0 ⊢
    have hfilt_lt : ∀ (ls : List (Lit (2 * n * n))) (p : Lit (2 * n * n) → Bool),
        (∃ x ∈ ls, p x = false) → (ls.filter p).length < ls.length := by
      intro ls p
      induction ls with
      | nil => rintro ⟨_, h, _⟩; cases h
      | cons x xs ih =>
          rintro ⟨y, hy, hpy⟩
          rcases List.mem_cons.mp hy with rfl | hys
          · simp only [List.filter_cons, hpy, Bool.false_eq_true, ite_false, List.length_cons]
            exact Nat.lt_succ_of_le (List.length_filter_le p xs)
          · have hlt := ih ⟨y, hys, hpy⟩
            cases hpx : p x with
            | true =>
                simp only [List.filter_cons, hpx, ite_true, List.length_cons]
                exact Nat.succ_lt_succ hlt
            | false =>
                simp only [List.filter_cons, hpx, Bool.false_eq_true, ite_false, List.length_cons]
                exact Nat.lt_succ_of_lt hlt
    have hlt := hfilt_lt t₁ (fun l => !(litSatBy (amoChoiceRes n hn0 G choices) l))
      ⟨l₀, hl₀, by simp [hsat]⟩
    have hle1 : (dedupLits t₀).length ≤ t₀.length := length_dedupLits_le t₀
    have hlen1 : t₁.length ≤ r + 1 := hkd t₁ ht₁
    have hle2 : t₀.length < t₁.length := ht₀eq ▸ hlt
    omega

/-- Distinct holes mentioned by a term `t : ResKTerm (2 * n * n)`. -/
def amoTermHoles (n : Nat) (hn0 : 0 < n) (t : ResKTerm (2 * n * n)) : List (Fin n) :=
  dedupLits (t.map (fun l => decodeWphpHole hn0 l.var))

/-- Greedy maximal hole-disjoint term packing over `F : ResKDNF (2 * n * n)`. -/
def amoGreedyBlocksAux (n : Nat) (hn0 : 0 < n) :
    List (Fin n) → ResKDNF (2 * n * n) → ResKDNF (2 * n * n)
  | _, [] => []
  | used, t :: ts =>
      if (amoTermHoles n hn0 t).any (fun j => memBool j used) then
        amoGreedyBlocksAux n hn0 used ts
      else
        t :: amoGreedyBlocksAux n hn0 (amoTermHoles n hn0 t ++ used) ts

/-- Maximal hole-disjoint term packing of `F`. -/
def amoGreedyBlocks (n : Nat) (hn0 : 0 < n) (F : ResKDNF (2 * n * n)) : ResKDNF (2 * n * n) :=
  amoGreedyBlocksAux n hn0 [] F

private theorem amoGreedyBlocksAux_props (n : Nat) (hn0 : 0 < n) :
    ∀ (used : List (Fin n)) (F : ResKDNF (2 * n * n)),
      (∀ t ∈ amoGreedyBlocksAux n hn0 used F, t ∈ F) ∧
      (∀ t ∈ amoGreedyBlocksAux n hn0 used F, ∀ j ∈ amoTermHoles n hn0 t, j ∉ used) ∧
      ((amoGreedyBlocksAux n hn0 used F).flatMap (amoTermHoles n hn0)).Nodup ∧
      (∀ t ∈ F, t = [] ∨ ∃ j ∈ amoTermHoles n hn0 t,
        j ∈ used ∨ j ∈ (amoGreedyBlocksAux n hn0 used F).flatMap (amoTermHoles n hn0))
  | _, [] => by
      refine ⟨?_, ?_, List.nodup_nil, ?_⟩
      · intro _ h; cases h
      · intro _ h; cases h
      · intro _ h; cases h
  | used, t :: ts => by
      dsimp only [amoGreedyBlocksAux]
      by_cases hhit : (amoTermHoles n hn0 t).any (fun j => memBool j used) = true
      · simp only [hhit, ite_true]
        have ⟨hsub, hdisj, hnd, hcov⟩ := amoGreedyBlocksAux_props n hn0 used ts
        refine ⟨fun x hx => List.mem_cons_of_mem t (hsub x hx), hdisj, hnd, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hxs
        · obtain ⟨j, hj, hju⟩ := List.any_eq_true.mp hhit
          exact Or.inr ⟨j, hj, Or.inl (kr_memBool_iff.mp hju)⟩
        · exact hcov x hxs
      · simp only [hhit, Bool.false_eq_true, ite_false]
        have hdisj_t : ∀ j ∈ amoTermHoles n hn0 t, j ∉ used := fun j hj hju =>
          hhit (List.any_eq_true.mpr ⟨j, hj, kr_memBool_iff.mpr hju⟩)
        have ⟨hsub, hdisj, hnd, hcov⟩ :=
          amoGreedyBlocksAux_props n hn0 (amoTermHoles n hn0 t ++ used) ts
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hxs
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem t (hsub x hxs)
        · intro x hx j hj hju
          rcases List.mem_cons.mp hx with rfl | hxs
          · exact hdisj_t j hj hju
          · exact hdisj x hxs j hj (List.mem_append_right _ hju)
        · rw [List.flatMap_cons]
          refine List.nodup_append.mpr ⟨nodup_dedupLits _, hnd, fun j₁ hj₁ j₂ hj₂ heq => ?_⟩
          subst heq
          obtain ⟨x, hx, hjx⟩ := List.mem_flatMap.mp hj₂
          exact hdisj x hx j₁ hjx (List.mem_append_left _ hj₁)
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hxs
          · cases ht : x with
            | nil => exact Or.inl rfl
            | cons l ls =>
                refine Or.inr ⟨decodeWphpHole hn0 l.var,
                  mem_dedupLits.mpr (List.mem_map.mpr ⟨l, List.mem_cons_self, rfl⟩),
                  Or.inr (List.mem_flatMap.mpr ⟨l :: ls, List.mem_cons_self,
                    mem_dedupLits.mpr (List.mem_map.mpr ⟨l, List.mem_cons_self, rfl⟩)⟩)⟩
          · rcases hcov x hxs with rfl | ⟨j, hj, hju | hjr⟩
            · exact Or.inl rfl
            · rcases List.mem_append.mp hju with hjt | hju'
              · exact Or.inr ⟨j, hj, Or.inr (List.mem_flatMap.mpr ⟨t, List.mem_cons_self, hjt⟩)⟩
              · exact Or.inr ⟨j, hj, Or.inl hju'⟩
            · obtain ⟨y, hy, hjy⟩ := List.mem_flatMap.mp hjr
              exact Or.inr ⟨j, hj,
                Or.inr (List.mem_flatMap.mpr ⟨y, List.mem_cons_of_mem t hy, hjy⟩)⟩

/-- Construct a hole-matching witness block `List (Fin n × Fin (2 * n))` forcing term `b` to
evaluate to `true` whenever `u` realizes the block. -/
def amoBlockWitness (n : Nat) (hn0 : 0 < n) (G : SparseWPHPGraph n)
    (b : ResKTerm (2 * n * n)) : List (Fin n × Fin (2 * n)) :=
  (amoTermHoles n hn0 b).map fun j =>
    match b.find? (fun l => l.sign && decide (decodeWphpHole hn0 l.var = j)) with
    | some l => (j, decodeWphpPigeon hn0 l.var)
    | none =>
        match (holeNbrs G j).find? (fun p => !(memBool ⟨wphpVar (2 * n) n p j, false⟩ b)) with
        | some p => (j, p)
        | none => (j, ⟨0, by omega⟩)

private theorem amoBlockWitness_props {n : Nat} (hn0 : 0 < n) (G : SparseWPHPGraph n)
    {b : ResKTerm (2 * n * n)} {k' : Nat} (hk' : k' < 2 * krD n)
    (hb_len : b.length ≤ k') (hb_ne : b ≠ [])
    (hb_adj : ∀ l ∈ b, G.adj (decodeWphpPigeon hn0 l.var) (decodeWphpHole hn0 l.var) = true) :
    1 ≤ (amoBlockWitness n hn0 G b).length ∧
    (amoBlockWitness n hn0 G b).length ≤ k' ∧
    (amoBlockWitness n hn0 G b).map Prod.fst = amoTermHoles n hn0 b ∧
    ∀ pj ∈ amoBlockWitness n hn0 G b, some pj.2 ∈ holeOpts n G pj.1 := by
  have hlen : (amoBlockWitness n hn0 G b).length = (amoTermHoles n hn0 b).length :=
    List.length_map _
  have hpos : 1 ≤ (amoBlockWitness n hn0 G b).length := by
    rw [hlen]
    cases hb : b with
    | nil => exact absurd hb hb_ne
    | cons l ls =>
        have hmem : decodeWphpHole hn0 l.var ∈ amoTermHoles n hn0 (l :: ls) :=
          mem_dedupLits.mpr (List.mem_map.mpr ⟨l, List.mem_cons_self, rfl⟩)
        exact List.length_pos_of_mem hmem
  have hle : (amoBlockWitness n hn0 G b).length ≤ k' := by
    rw [hlen]
    exact Nat.le_trans (length_dedupLits_le _) (by rw [List.length_map]; exact hb_len)
  have hfst : (amoBlockWitness n hn0 G b).map Prod.fst = amoTermHoles n hn0 b := by
    dsimp only [amoBlockWitness]
    rw [List.map_map]
    have hid : (fun j : Fin n =>
      (match b.find? (fun l : Lit (2 * n * n) => l.sign && decide (decodeWphpHole hn0 l.var = j)) with
      | some l => (j, decodeWphpPigeon hn0 l.var)
      | none =>
          match (holeNbrs G j).find? (fun p : Fin (2 * n) =>
              !(memBool (⟨wphpVar (2 * n) n p j, false⟩ : Lit (2 * n * n)) b)) with
          | some p => (j, p)
          | none => (j, ⟨0, by omega⟩)).1) = id := by
      funext j
      cases b.find? (fun l : Lit (2 * n * n) => l.sign && decide (decodeWphpHole hn0 l.var = j)) with
      | some _ => rfl
      | none =>
          cases (holeNbrs G j).find? (fun p : Fin (2 * n) =>
              !(memBool (⟨wphpVar (2 * n) n p j, false⟩ : Lit (2 * n * n)) b)) <;> rfl
    change (amoTermHoles n hn0 b).map _ = amoTermHoles n hn0 b
    rw [show (Prod.fst ∘ _) = id from hid, List.map_id]
  refine ⟨hpos, hle, hfst, fun pj hpj => ?_⟩
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hpj
  cases hf1 : b.find? (fun l => l.sign && decide (decodeWphpHole hn0 l.var = j)) with
  | some l =>
      have hmem := List.mem_of_find?_eq_some hf1
      have hp := Bool.and_eq_true _ _ |>.mp (List.find?_some
        (p := fun l : Lit (2 * n * n) => l.sign && decide (decodeWphpHole hn0 l.var = j)) hf1)
      have hjeq : decodeWphpHole hn0 l.var = j := of_decide_eq_true hp.2
      have hadj : G.adj (decodeWphpPigeon hn0 l.var) j = true := by rw [← hjeq]; exact hb_adj l hmem
      exact List.mem_append_left _ (List.mem_map.mpr ⟨_, (mem_holeNbrs_iff G j _).mpr hadj, rfl⟩)
  | none =>
      cases hf2 : (holeNbrs G j).find? (fun p => !(memBool ⟨wphpVar (2 * n) n p j, false⟩ b)) with
      | some p =>
          exact List.mem_append_left _ (List.mem_map.mpr ⟨p, List.mem_of_find?_eq_some hf2, rfl⟩)
      | none =>
          exfalso
          have hsub : ∀ p ∈ holeNbrs G j, p ∈ b.map (fun l => decodeWphpPigeon hn0 l.var) := by
            intro p hp
            have hne := List.find?_eq_none.mp hf2 p hp
            have hmb : memBool ⟨wphpVar (2 * n) n p j, false⟩ b = true := by
              cases h : memBool ⟨wphpVar (2 * n) n p j, false⟩ b with
              | true => rfl
              | false => simp [h] at hne
            have hmem : ⟨wphpVar (2 * n) n p j, false⟩ ∈ b := kr_memBool_iff.mp hmb
            refine List.mem_map.mpr ⟨⟨wphpVar (2 * n) n p j, false⟩, hmem, ?_⟩
            exact decodeWphpPigeon_wphpVar hn0 p j
          have hle_deg :=
            PNP.PigeonholeTreeResolution.nodup_length_le_of_subset
              (holeNbrs G j) (b.map (fun l => decodeWphpPigeon hn0 l.var)) (holeNbrs_nodup G j) hsub
          rw [List.length_map] at hle_deg
          have hdeg := G.holeDeg_ge j
          change 2 * krD n ≤ (holeNbrs G j).length at hdeg
          omega

private theorem amoBlockWitness_sat {n : Nat} (hn0 : 0 < n) (G : SparseWPHPGraph n)
    {b : ResKTerm (2 * n * n)} {k' : Nat} (hk' : k' < 2 * krD n)
    (hb_nt : isNonTautClause b = true) (hb_len : b.length ≤ k')
    (hb_cl : amoPosHoleClash n hn0 b = false)
    {u : List (Option (Fin (2 * n)))} {a : Assignment (2 * n * n)}
    (huma : AMOUMatchesAssign hn0 G u a)
    (hmatch : (amoBlockWitness n hn0 G b).all (fun pj => u[pj.1.val]? == some (some pj.2)) = true) :
    b.eval a = true := by
  refine (ResKTerm.eval_eq_true_iff b a).mpr fun l hl => ?_
  let j := decodeWphpHole hn0 l.var
  let p := decodeWphpPigeon hn0 l.var
  have hv : l.var = wphpVar (2 * n) n p j := by
    apply Fin.ext; dsimp only [wphpVar, weakPhpVar, p, j, decodeWphpPigeon, decodeWphpHole]
    have hdm := Nat.div_add_mod l.var.val n; rw [Nat.mul_comm] at hdm; exact hdm.symm
  have hj_mem : j ∈ amoTermHoles n hn0 b :=
    mem_dedupLits.mpr (List.mem_map.mpr ⟨l, hl, rfl⟩)
  have hpair_mem : (j, (match b.find? (fun l' => l'.sign && decide (decodeWphpHole hn0 l'.var = j)) with
      | some l' => decodeWphpPigeon hn0 l'.var
      | none =>
          match (holeNbrs G j).find? (fun p' => !(memBool ⟨wphpVar (2 * n) n p' j, false⟩ b)) with
          | some p' => p'
          | none => ⟨0, by omega⟩)) ∈ amoBlockWitness n hn0 G b := by
    refine List.mem_map.mpr ⟨j, hj_mem, ?_⟩
    cases b.find? (fun l' => l'.sign && decide (decodeWphpHole hn0 l'.var = j)) with
    | some _ => rfl
    | none =>
        cases (holeNbrs G j).find? (fun p' => !(memBool ⟨wphpVar (2 * n) n p' j, false⟩ b)) <;> rfl
  have hu_j : u[j.val]? = some (some (match b.find? (fun l' => l'.sign && decide (decodeWphpHole hn0 l'.var = j)) with
      | some l' => decodeWphpPigeon hn0 l'.var
      | none =>
          match (holeNbrs G j).find? (fun p' => !(memBool ⟨wphpVar (2 * n) n p' j, false⟩ b)) with
          | some p' => p'
          | none => ⟨0, by omega⟩)) :=
    beq_iff_eq.mp (List.all_eq_true.mp hmatch _ hpair_mem)
  dsimp only [Lit.eval]
  rw [hv]
  cases hf1 : b.find? (fun l' => l'.sign && decide (decodeWphpHole hn0 l'.var = j)) with
  | some l' =>
      rw [hf1] at hu_j
      have ha_p := huma.2 j (decodeWphpPigeon hn0 l'.var) hu_j p
      rw [ha_p]
      have hl'mem := List.mem_of_find?_eq_some hf1
      have hl'p := Bool.and_eq_true _ _ |>.mp (List.find?_some
        (p := fun l' : Lit (2 * n * n) => l'.sign && decide (decodeWphpHole hn0 l'.var = j)) hf1)
      have hl'j : decodeWphpHole hn0 l'.var = j := of_decide_eq_true hl'p.2
      cases hls : l.sign with
      | true =>
          have hpeq : p = decodeWphpPigeon hn0 l'.var := by
            by_contra hne
            have hcl_t : amoPosHoleClash n hn0 b = true := by
              dsimp only [amoPosHoleClash]
              refine List.any_eq_true.mpr ⟨l, hl, ?_⟩
              simp only [hls, Bool.true_and]
              refine List.any_eq_true.mpr ⟨l', hl'mem, ?_⟩
              simp [hl'p.1, hl'j, j, p, hne]
            rw [hcl_t] at hb_cl; cases hb_cl
          simp [hpeq]
      | false =>
          have hpne : p ≠ decodeWphpPigeon hn0 l'.var := by
            intro hpeq
            have hveq : l'.var = l.var := by
              rw [hv]
              apply Fin.ext
              dsimp only [wphpVar, weakPhpVar]
              rw [← hl'j, hpeq]
              dsimp only [decodeWphpPigeon, decodeWphpHole]
              have hdm := Nat.div_add_mod l'.var.val n; rw [Nat.mul_comm] at hdm; exact hdm.symm
            have hnl : negLit l = l' := by
              cases l; cases l'; dsimp only [negLit] at hveq hls hl'p ⊢
              simp [hls, hl'p.1, hveq]
            have hnt_l := List.all_eq_true.mp hb_nt l hl
            have hmb : memBool (negLit l) b = true := kr_memBool_iff.mpr (hnl ▸ hl'mem)
            simp [hmb] at hnt_l
          simp [hpne]
  | none =>
      rw [hf1] at hu_j
      have hls : l.sign = false := by
        cases hs : l.sign with
        | false => rfl
        | true =>
            have hne := List.find?_eq_none.mp hf1 l hl
            simp [hs, j] at hne
      rw [hls]
      cases hf2 : (holeNbrs G j).find? (fun p' => !(memBool ⟨wphpVar (2 * n) n p' j, false⟩ b)) with
      | some p' =>
          rw [hf2] at hu_j
          have ha_p := huma.2 j p' hu_j p
          rw [ha_p]
          have hpne : p ≠ p' := by
            intro hpeq
            subst hpeq
            have hp' := List.find?_some (p := fun p' : Fin (2 * n) =>
              !(memBool (⟨wphpVar (2 * n) n p' j, false⟩ : Lit (2 * n * n)) b)) hf2
            have hl_eq : (⟨wphpVar (2 * n) n p j, false⟩ : Lit (2 * n * n)) = l := by
              cases l; simp at hv hls; simp [hv, hls]
            have hmb : memBool ⟨wphpVar (2 * n) n p j, false⟩ b = true :=
              kr_memBool_iff.mpr (hl_eq ▸ hl)
            simp [hmb] at hp'
          simp [hpne]
      | none =>
          exfalso
          have hsub : ∀ q ∈ holeNbrs G j, q ∈ b.map (fun l' => decodeWphpPigeon hn0 l'.var) := by
            intro q hq
            have hne := List.find?_eq_none.mp hf2 q hq
            have hmb : memBool ⟨wphpVar (2 * n) n q j, false⟩ b = true := by
              cases h : memBool ⟨wphpVar (2 * n) n q j, false⟩ b with
              | true => rfl
              | false => simp [h] at hne
            refine List.mem_map.mpr ⟨⟨wphpVar (2 * n) n q j, false⟩, kr_memBool_iff.mp hmb, ?_⟩
            exact decodeWphpPigeon_wphpVar hn0 q j
          have hle_deg :=
            PNP.PigeonholeTreeResolution.nodup_length_le_of_subset
              (holeNbrs G j) (b.map (fun l' => decodeWphpPigeon hn0 l'.var)) (holeNbrs_nodup G j) hsub
          rw [List.length_map] at hle_deg
          have hdeg := G.holeDeg_ge j
          change 2 * krD n ≤ (holeNbrs G j).length at hdeg
          omega

/-- Canonical AMO hole-splitting switching tree over `holeSpace n G`. -/
inductive AMOSwitchNode (n : Nat) where
  -- Constant leaf `b`.
  | leaf (b : Bool)
  -- Caught node with `R` hole-disjoint witness blocks certifying `true` unless all blocks fail.
  | caught (blocks : List (List (Fin n × Fin (2 * n))))
  -- Split on hole `j`: neighbor list `ps`, per-neighbor child map `child`, and `openChild`.
  | splitHole (j : Fin n) (ps : List (Fin (2 * n)))
      (child : Fin (2 * n) → AMOSwitchNode n) (openChild : AMOSwitchNode n)

/-- Compile an `AMOSwitchNode n` into a binary decision tree `ResKDT (2 * n * n)`. -/
def AMOSwitchNode.toDT {n : Nat} : AMOSwitchNode n → ResKDT (2 * n * n)
  | .leaf b => .leaf b
  | .caught _ => .leaf true
  | .splitHole j ps child openChild =>
      ps.foldr (fun p acc => .branch (wphpVar (2 * n) n p j) acc (child p).toDT) openChild.toDT

/-- Decidable failure predicate of `AMOSwitchNode n` on a hole outcome `u ∈ holeSpace n G`. -/
def AMOSwitchNode.failPred {n : Nat} : AMOSwitchNode n → List (Option (Fin (2 * n))) → Bool
  | .leaf _, _ => false
  | .caught blocks, u =>
      !(blocks.any fun b => b.all fun pj => u[pj.1.val]? == some (some pj.2))
  | .splitHole j ps child openChild, u =>
      match u[j.val]? with
      | some (some p) => (child p).failPred u
      | _ => openChild.failPred u || ps.any fun p => (child p).failPred u

/-- Switching branching factor `amoB n k' = 1 + k' * (ceilLog2 n + 11) * (krQ0 n) ^ k'`. -/
def amoB (n k' : Nat) : Nat :=
  1 + k' * (ceilLog2 n + 11) * (krQ0 n) ^ k'

/-- Exponent budget at recursion depth `d`. -/
def amoEDepth (n k' s₀ d : Nat) : Nat :=
  (s₀ + 8) * (amoB n k') ^ d

/-- Packing threshold at recursion depth `d`. -/
def amoRDepth (n k' s₀ d : Nat) : Nat :=
  (krQ0 n) ^ k' * amoEDepth n k' s₀ d

/-- Explicit height bound for the recursive AMO switching tree at remaining width `r` and depth `d`. -/
def amoHeightBoundRec (n k' s₀ : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | r + 1, d => k' * amoRDepth n k' s₀ d * (18 * krD n) + amoHeightBoundRec n k' s₀ r (d + 1)

/-- Top-level height bound of the AMO `k'`-DNF switching tree. -/
def amoHeightBound (n k' s₀ : Nat) : Nat :=
  amoHeightBoundRec n k' s₀ k' 0

/-- Closed-form polynomial-in-`amoB` upper bound on `amoHeightBoundRec`. -/
theorem amoHeightBoundRec_le (n k' s₀ r₀ : Nat) :
    ∀ r d : Nat, d + r ≤ r₀ →
      amoHeightBoundRec n k' s₀ r d ≤
        r * (k' * (krQ0 n) ^ k' * (amoB n k') ^ r₀ * (18 * krD n) * (s₀ + 8))
  | 0, _, _ => Nat.zero_le _
  | r + 1, d, hdr => by
      dsimp only [amoHeightBoundRec]
      have hih := amoHeightBoundRec_le n k' s₀ r₀ r (d + 1) (by omega)
      have hB1 : 1 ≤ amoB n k' := by dsimp only [amoB]; omega
      have hBd : (amoB n k') ^ d ≤ (amoB n k') ^ r₀ := Nat.pow_le_pow_right hB1 (by omega)
      have hstep : k' * amoRDepth n k' s₀ d * (18 * krD n) ≤
          k' * (krQ0 n) ^ k' * (amoB n k') ^ r₀ * (18 * krD n) * (s₀ + 8) := by
        dsimp only [amoRDepth, amoEDepth]
        calc k' * ((krQ0 n) ^ k' * ((s₀ + 8) * (amoB n k') ^ d)) * (18 * krD n)
            = (amoB n k') ^ d * (k' * (krQ0 n) ^ k' * (18 * krD n) * (s₀ + 8)) := by ring
          _ ≤ (amoB n k') ^ r₀ * (k' * (krQ0 n) ^ k' * (18 * krD n) * (s₀ + 8)) :=
              Nat.mul_le_mul_right _ hBd
          _ = k' * (krQ0 n) ^ k' * (amoB n k') ^ r₀ * (18 * krD n) * (s₀ + 8) := by ring
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      exact Nat.add_le_add hih hstep

/-- Closed-form upper bound on `amoHeightBound n k' s₀`. -/
theorem amoHeightBound_le (n k' s₀ : Nat) :
    amoHeightBound n k' s₀ ≤
      k' * k' * (krQ0 n) ^ k' * (amoB n k') ^ k' * (18 * krD n) * (s₀ + 8) := by
  have h := amoHeightBoundRec_le n k' s₀ k' k' 0 (by omega)
  calc amoHeightBound n k' s₀
      ≤ k' * (k' * (krQ0 n) ^ k' * (amoB n k') ^ k' * (18 * krD n) * (s₀ + 8)) := h
    _ = k' * k' * (krQ0 n) ^ k' * (amoB n k') ^ k' * (18 * krD n) * (s₀ + 8) := by ring

/-- Split sequentially on every hole in `js`, passing the accumulated choices to `cont`. -/
def amoSplitHoles {n : Nat} (G : SparseWPHPGraph n)
    (cont : List (Fin n × Option (Fin (2 * n))) → AMOSwitchNode n) :
    List (Fin n) → List (Fin n × Option (Fin (2 * n))) → AMOSwitchNode n
  | [], choices => cont choices
  | j :: js, choices =>
      .splitHole j (holeNbrs G j)
        (fun p => amoSplitHoles G cont js ((j, some p) :: choices))
        (amoSplitHoles G cont js ((j, none) :: choices))

/-- Recursive construction of the canonical AMO `k'`-DNF switching tree. -/
def amoBuildNode (n : Nat) (hn0 : 0 < n) (G : SparseWPHPGraph n) (k' s₀ : Nat) :
    Nat → Nat → ResKDNF (2 * n * n) → List (Fin n × Option (Fin (2 * n))) → AMOSwitchNode n
  | 0, _, F, _ => .leaf (decide ([] ∈ F))
  | r + 1, d, F, choices =>
      if [] ∈ F then .leaf true
      else
        let D := amoGreedyBlocks n hn0 F
        let R := amoRDepth n k' s₀ d
        if R ≤ D.length then
          .caught ((D.take R).map (amoBlockWitness n hn0 G))
        else
          let js := D.flatMap (amoTermHoles n hn0)
          amoSplitHoles G
            (fun choices' =>
              amoBuildNode n hn0 G k' s₀ r (d + 1) (amoCleanApply n hn0 G choices' F) choices')
            js choices

private theorem amoFoldrDT_height_le {n : Nat} (j : Fin n) (H : Nat)
    (child : Fin (2 * n) → AMOSwitchNode n) (oc : AMOSwitchNode n) :
    ∀ ps : List (Fin (2 * n)),
      oc.toDT.height ≤ H → (∀ p ∈ ps, (child p).toDT.height ≤ H) →
      (ps.foldr (fun p acc => ResKDT.branch (wphpVar (2 * n) n p j) acc (child p).toDT)
        oc.toDT).height ≤ ps.length + H
  | [], hoc, _ => by simpa using hoc
  | p :: rest, hoc, hcs => by
      dsimp only [List.foldr_cons, ResKDT.height]
      have h1 : (child p).toDT.height ≤ H := hcs p List.mem_cons_self
      have h2 := amoFoldrDT_height_le j H child oc rest hoc
        (fun q hq => hcs q (List.mem_cons_of_mem p hq))
      simp only [List.length_cons]
      omega

private theorem amoSplitHoles_height_le {n : Nat} (G : SparseWPHPGraph n)
    (cont : List (Fin n × Option (Fin (2 * n))) → AMOSwitchNode n) (H : Nat)
    (hcont : ∀ choices, (cont choices).toDT.height ≤ H) :
    ∀ (js : List (Fin n)) (choices : List (Fin n × Option (Fin (2 * n)))),
      (amoSplitHoles G cont js choices).toDT.height ≤ js.length * (18 * krD n) + H
  | [], choices => by simpa [amoSplitHoles] using hcont choices
  | j :: js, choices => by
      dsimp only [amoSplitHoles, AMOSwitchNode.toDT]
      have hch : ∀ p ∈ holeNbrs G j,
          (amoSplitHoles G cont js ((j, some p) :: choices)).toDT.height ≤
            js.length * (18 * krD n) + H := fun p _ =>
        amoSplitHoles_height_le G cont H hcont js ((j, some p) :: choices)
      have hoc := amoSplitHoles_height_le G cont H hcont js ((j, none) :: choices)
      have hle := amoFoldrDT_height_le j (js.length * (18 * krD n) + H) _ _ (holeNbrs G j) hoc hch
      have hdeg := G.holeDeg_le j
      change (holeNbrs G j).length ≤ 18 * krD n at hdeg
      simp only [List.length_cons]
      calc ResKDT.height ((holeNbrs G j).foldr
            (fun p acc => ResKDT.branch (wphpVar (2 * n) n p j) acc
              (amoSplitHoles G cont js ((j, some p) :: choices)).toDT)
            (amoSplitHoles G cont js ((j, none) :: choices)).toDT)
          ≤ (holeNbrs G j).length + (js.length * (18 * krD n) + H) := hle
        _ ≤ 18 * krD n + (js.length * (18 * krD n) + H) := Nat.add_le_add_right hdeg _
        _ = (js.length + 1) * (18 * krD n) + H := by ring

/-- Height bound for `amoBuildNode`: every compiled decision tree has height at most
`amoHeightBoundRec n k' s₀ r d`. -/
theorem amoBuildNode_height_le (n : Nat) (hn0 : 0 < n) (G : SparseWPHPGraph n) (k' s₀ : Nat) :
    ∀ (r d : Nat) (F : ResKDNF (2 * n * n)) (choices : List (Fin n × Option (Fin (2 * n)))),
      (∀ t ∈ F, t.length ≤ k') →
      (amoBuildNode n hn0 G k' s₀ r d F choices).toDT.height ≤ amoHeightBoundRec n k' s₀ r d
  | 0, _, _, _, _ => Nat.le_refl 0
  | r + 1, d, F, choices, hF => by
      dsimp only [amoBuildNode]
      by_cases hnil : [] ∈ F
      · simp [hnil, AMOSwitchNode.toDT, ResKDT.height]
      · simp only [hnil, ite_false]
        let D := amoGreedyBlocks n hn0 F
        let R := amoRDepth n k' s₀ d
        by_cases hR : R ≤ D.length
        · change (if R ≤ D.length then (AMOSwitchNode.caught ((D.take R).map (amoBlockWitness n hn0 G)))
            else _).toDT.height ≤ _
          simp [hR, AMOSwitchNode.toDT, ResKDT.height]
        · change (if R ≤ D.length then _
            else amoSplitHoles G (fun choices' =>
              amoBuildNode n hn0 G k' s₀ r (d + 1) (amoCleanApply n hn0 G choices' F) choices')
              (D.flatMap (amoTermHoles n hn0)) choices).toDT.height ≤ _
          simp only [hR, ite_false]
          have hcont : ∀ choices',
              (amoBuildNode n hn0 G k' s₀ r (d + 1)
                (amoCleanApply n hn0 G choices' F) choices').toDT.height ≤
                amoHeightBoundRec n k' s₀ r (d + 1) := fun choices' =>
            amoBuildNode_height_le n hn0 G k' s₀ r (d + 1) _ choices'
              (fun t ht => (mem_amoCleanApply_props hn0 G choices' F hF ht).2.2.1)
          have hsh := amoSplitHoles_height_le G _ _ hcont (D.flatMap (amoTermHoles n hn0)) choices
          have hjs_le : (D.flatMap (amoTermHoles n hn0)).length ≤ k' * R := by
            have hfm : ∀ (ls : ResKDNF (2 * n * n)), (∀ t ∈ ls, t.length ≤ k') →
                (ls.flatMap (amoTermHoles n hn0)).length ≤ k' * ls.length := by
              intro ls hls
              induction ls with
              | nil => simp
              | cons t ts ih =>
                  rw [List.flatMap_cons, List.length_append, List.length_cons]
                  have ht : (amoTermHoles n hn0 t).length ≤ k' :=
                    Nat.le_trans (length_dedupLits_le _)
                      (by rw [List.length_map]; exact hls t List.mem_cons_self)
                  have hts := ih (fun x hx => hls x (List.mem_cons_of_mem t hx))
                  calc (amoTermHoles n hn0 t).length + (ts.flatMap (amoTermHoles n hn0)).length
                      ≤ k' + k' * ts.length := Nat.add_le_add ht hts
                    _ = k' * (ts.length + 1) := by ring
            have hDsub := (amoGreedyBlocksAux_props n hn0 [] F).1
            have h1 := hfm D (fun t ht => hF t (hDsub t ht))
            have hDlt : D.length ≤ R := by omega
            exact Nat.le_trans h1 (Nat.mul_le_mul_left k' hDlt)
          dsimp only [amoHeightBoundRec]
          calc (amoSplitHoles G _ (D.flatMap (amoTermHoles n hn0)) choices).toDT.height
              ≤ (D.flatMap (amoTermHoles n hn0)).length * (18 * krD n) +
                  amoHeightBoundRec n k' s₀ r (d + 1) := hsh
            _ ≤ k' * R * (18 * krD n) + amoHeightBoundRec n k' s₀ r (d + 1) :=
                Nat.add_le_add_right (Nat.mul_le_mul_right _ hjs_le) _

private theorem amoFoldrDT_eval_some {n : Nat} (j : Fin n) (a : Assignment (2 * n * n))
    (ha : HoleInjective n a) (child : Fin (2 * n) → AMOSwitchNode n) (oc : AMOSwitchNode n) :
    ∀ (ps : List (Fin (2 * n))) (p : Fin (2 * n)),
      p ∈ ps → ps.Nodup → a (wphpVar (2 * n) n p j) = true →
      (ps.foldr (fun q acc => ResKDT.branch (wphpVar (2 * n) n q j) acc (child q).toDT)
        oc.toDT).eval a = (child p).toDT.eval a
  | [], _, hmem, _, _ => by cases hmem
  | p' :: rest, p, hmem, hnd, hap => by
      dsimp only [List.foldr_cons, ResKDT.eval]
      rcases List.mem_cons.mp hmem with rfl | hrest
      · simp [hap]
      · have hne : p' ≠ p := fun heq => (List.nodup_cons.mp hnd).1 (heq ▸ hrest)
        have hf : a (wphpVar (2 * n) n p' j) = false := by
          cases h : a (wphpVar (2 * n) n p' j) with
          | false => rfl
          | true => exact False.elim (amoHoleInjective_ne ha hne h hap)
        simp only [hf, Bool.false_eq_true, ite_false]
        exact amoFoldrDT_eval_some j a ha child oc rest p hrest (List.nodup_cons.mp hnd).2 hap

private theorem amoFoldrDT_eval_none {n : Nat} (j : Fin n) (a : Assignment (2 * n * n))
    (child : Fin (2 * n) → AMOSwitchNode n) (oc : AMOSwitchNode n) :
    ∀ (ps : List (Fin (2 * n))),
      (∀ p ∈ ps, a (wphpVar (2 * n) n p j) = false) →
      (ps.foldr (fun q acc => ResKDT.branch (wphpVar (2 * n) n q j) acc (child q).toDT)
        oc.toDT).eval a = oc.toDT.eval a
  | [], _ => rfl
  | p' :: rest, hall => by
      dsimp only [List.foldr_cons, ResKDT.eval]
      rw [hall p' List.mem_cons_self]
      exact amoFoldrDT_eval_none j a child oc rest (fun q hq => hall q (List.mem_cons_of_mem p' hq))

private theorem amoSplitHoles_eval {n : Nat} (hn0 : 0 < n) (G : SparseWPHPGraph n)
    (cont : List (Fin n × Option (Fin (2 * n))) → AMOSwitchNode n)
    (u : List (Option (Fin (2 * n)))) (a : Assignment (2 * n * n))
    (ha : HoleInjective n a) (huma : AMOUMatchesAssign hn0 G u a) {F_val : Bool} :
    ∀ (js : List (Fin n)) (choices : List (Fin n × Option (Fin (2 * n)))),
      (∀ choices', (∀ c ∈ choices, c ∈ choices') →
        (∀ j ∈ js, ∃ o, (j, o) ∈ choices') →
        AMOAgreeChoices hn0 G choices' a →
        (cont choices').failPred u = false →
        (cont choices').toDT.eval a = F_val) →
      AMOAgreeChoices hn0 G choices a →
      (amoSplitHoles G cont js choices).failPred u = false →
      (amoSplitHoles G cont js choices).toDT.eval a = F_val
  | [], choices, hcont, hag, hfail =>
      hcont choices (fun _ h => h) (fun _ h => by cases h) hag hfail
  | j :: js, choices, hcont, hag, hfail => by
      simp only [amoSplitHoles, AMOSwitchNode.toDT, AMOSwitchNode.failPred] at hfail ⊢
      have liftCont : ∀ (o : Option (Fin (2 * n))),
          ∀ choices', (∀ c ∈ (j, o) :: choices, c ∈ choices') →
            (∀ j' ∈ js, ∃ o', (j', o') ∈ choices') →
            AMOAgreeChoices hn0 G choices' a →
            (cont choices').failPred u = false →
            (cont choices').toDT.eval a = F_val := by
        intro o choices' hsub hjs' hag' hfail'
        refine hcont choices' (fun c hc => hsub c (List.mem_cons_of_mem _ hc)) (fun j' hj' => ?_)
          hag' hfail'
        rcases List.mem_cons.mp hj' with rfl | hrest
        · exact ⟨o, hsub (j', o) List.mem_cons_self⟩
        · exact hjs' j' hrest
      by_cases hex : ∃ p ∈ holeNbrs G j, a (wphpVar (2 * n) n p j) = true
      · obtain ⟨p, hp_nbr, hap⟩ := hex
        rw [amoFoldrDT_eval_some j a ha _ _ (holeNbrs G j) p hp_nbr (holeNbrs_nodup G j) hap]
        have hfail_p : (amoSplitHoles G cont js ((j, some p) :: choices)).failPred u = false := by
          cases huj : u[j.val]? with
          | none =>
              rw [huj] at hfail
              have hany := (Bool.or_eq_false_iff.mp hfail).2
              cases hf : (amoSplitHoles G cont js ((j, some p) :: choices)).failPred u with
              | false => rfl
              | true =>
                  have ht : (holeNbrs G j).any (fun q =>
                      (amoSplitHoles G cont js ((j, some q) :: choices)).failPred u) = true :=
                    List.any_eq_true.mpr ⟨p, hp_nbr, hf⟩
                  rw [ht] at hany; cases hany
          | some o =>
              cases o with
              | none =>
                  rw [huj] at hfail
                  have hany := (Bool.or_eq_false_iff.mp hfail).2
                  cases hf : (amoSplitHoles G cont js ((j, some p) :: choices)).failPred u with
                  | false => rfl
                  | true =>
                      have ht : (holeNbrs G j).any (fun q =>
                          (amoSplitHoles G cont js ((j, some q) :: choices)).failPred u) = true :=
                        List.any_eq_true.mpr ⟨p, hp_nbr, hf⟩
                      rw [ht] at hany; cases hany
              | some p' =>
                  rw [huj] at hfail
                  have ha_p := huma.2 j p' huj p
                  rw [ha_p] at hap
                  have hpeq : p = p' := of_decide_eq_true hap
                  subst hpeq
                  exact hfail
        have hag' : AMOAgreeChoices hn0 G ((j, some p) :: choices) a := by
          refine ⟨hag.1, fun c hc => ?_⟩
          rcases List.mem_cons.mp hc with rfl | hc'
          · intro q
            by_cases hqp : q = p
            · subst hqp; simp [hap]
            · simp only [hqp, decide_false]
              cases hq : a (wphpVar (2 * n) n q j) with
              | false => rfl
              | true => exact False.elim (amoHoleInjective_ne ha hqp hq hap)
          · exact hag.2 c hc'
        exact amoSplitHoles_eval hn0 G cont u a ha huma js ((j, some p) :: choices)
          (liftCont (some p)) hag' hfail_p
      · have hall_f : ∀ p ∈ holeNbrs G j, a (wphpVar (2 * n) n p j) = false := by
          intro p hp_nbr
          cases hap : a (wphpVar (2 * n) n p j) with
          | false => rfl
          | true => exact absurd ⟨p, hp_nbr, hap⟩ hex
        rw [amoFoldrDT_eval_none j a _ _ (holeNbrs G j) hall_f]
        have hfail_oc : (amoSplitHoles G cont js ((j, none) :: choices)).failPred u = false := by
          cases huj : u[j.val]? with
          | none => rw [huj] at hfail; exact (Bool.or_eq_false_iff.mp hfail).1
          | some o =>
              cases o with
              | none => rw [huj] at hfail; exact (Bool.or_eq_false_iff.mp hfail).1
              | some p' =>
                  exfalso
                  have hap' : a (wphpVar (2 * n) n p' j) = true := by
                    simpa using huma.2 j p' huj p'
                  by_cases hadj : G.adj p' j = true
                  · exact hex ⟨p', (mem_holeNbrs_iff G j p').mpr hadj, hap'⟩
                  · have hnaf : G.adj p' j = false := Bool.eq_false_iff.mpr hadj
                    have hf := huma.1 (wphpVar (2 * n) n p' j)
                      (by rw [decodeWphpPigeon_wphpVar, decodeWphpHole_wphpVar]; exact hnaf)
                    rw [hf] at hap'; cases hap'
        have hag' : AMOAgreeChoices hn0 G ((j, none) :: choices) a := by
          refine ⟨hag.1, fun c hc => ?_⟩
          rcases List.mem_cons.mp hc with rfl | hc'
          · intro q
            by_cases hadj : G.adj q j = true
            · cases haq : a (wphpVar (2 * n) n q j) with
              | false => rfl
              | true => exact absurd ⟨q, (mem_holeNbrs_iff G j q).mpr hadj, haq⟩ hex
            · have hnaf : G.adj q j = false := Bool.eq_false_iff.mpr hadj
              exact huma.1 (wphpVar (2 * n) n q j)
                (by rw [decodeWphpPigeon_wphpVar, decodeWphpHole_wphpVar]; exact hnaf)
          · exact hag.2 c hc'
        exact amoSplitHoles_eval hn0 G cont u a ha huma js ((j, none) :: choices)
          (liftCont none) hag' hfail_oc

/-- Semantic correctness of `amoBuildNode` on every non-failing outcome `u` and every
hole-injective assignment `a` matching `u` and `choices`. -/
theorem amoBuildNode_eval {n : Nat} (hn0 : 0 < n) (G : SparseWPHPGraph n) (k' s₀ : Nat)
    (hk_lt : k' < 2 * krD n) :
    ∀ (r d : Nat) (F : ResKDNF (2 * n * n)) (choices : List (Fin n × Option (Fin (2 * n))))
      (u : List (Option (Fin (2 * n)))) (a : Assignment (2 * n * n)),
      r ≤ k' →
      (∀ t ∈ F, t.Nodup ∧ isNonTautClause t = true ∧ t.length ≤ r ∧
        amoPosHoleClash n hn0 t = false ∧
        ∀ l ∈ t, G.adj (decodeWphpPigeon hn0 l.var) (decodeWphpHole hn0 l.var) = true) →
      (amoBuildNode n hn0 G k' s₀ r d F choices).failPred u = false →
      HoleInjective n a → AMOAgreeChoices hn0 G choices a → AMOUMatchesAssign hn0 G u a →
      (amoBuildNode n hn0 G k' s₀ r d F choices).toDT.eval a = F.eval a
  | 0, _, F, _, _, a, _, hF, _, _, _, _ => by
      dsimp only [amoBuildNode, AMOSwitchNode.toDT, ResKDT.eval]
      by_cases hnil : [] ∈ F
      · simp only [hnil, decide_true]
        symm; exact (ResKDNF.eval_eq_true_iff F a).mpr ⟨[], hnil, rfl⟩
      · simp only [hnil, decide_false]
        cases hev : F.eval a with
        | false => rfl
        | true =>
            exfalso
            obtain ⟨t, ht, _⟩ := (ResKDNF.eval_eq_true_iff F a).mp hev
            have h0 : t.length ≤ 0 := (hF t ht).2.2.1
            have htnil : t = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero h0)
            subst htnil; exact hnil ht
  | r + 1, d, F, choices, u, a, hrk, hF, hfail, ha, hag, huma => by
      dsimp only [amoBuildNode] at hfail ⊢
      by_cases hnil : [] ∈ F
      · simp only [hnil, ite_true, AMOSwitchNode.toDT, ResKDT.eval]
        symm; exact (ResKDNF.eval_eq_true_iff F a).mpr ⟨[], hnil, rfl⟩
      · simp only [hnil, ite_false] at hfail ⊢
        let D := amoGreedyBlocks n hn0 F
        let R := amoRDepth n k' s₀ d
        by_cases hR : R ≤ D.length
        · change (if R ≤ D.length then (AMOSwitchNode.caught ((D.take R).map (amoBlockWitness n hn0 G)))
            else _).failPred u = false at hfail
          change (if R ≤ D.length then (AMOSwitchNode.caught ((D.take R).map (amoBlockWitness n hn0 G)))
            else _).toDT.eval a = F.eval a
          simp only [hR, ite_true] at hfail ⊢
          dsimp only [AMOSwitchNode.toDT, ResKDT.eval, AMOSwitchNode.failPred] at hfail ⊢
          have hany : ((D.take R).map (amoBlockWitness n hn0 G)).any
              (fun b => b.all fun pj => u[pj.1.val]? == some (some pj.2)) = true := by
            simpa using hfail
          obtain ⟨w, hw_mem, hw_all⟩ := List.any_eq_true.mp hany
          obtain ⟨b, hb_take, rfl⟩ := List.mem_map.mp hw_mem
          have hb_D : b ∈ D := List.mem_of_mem_take hb_take
          have hb_F : b ∈ F := (amoGreedyBlocksAux_props n hn0 [] F).1 b hb_D
          have hbp := hF b hb_F
          have hbsat := amoBlockWitness_sat hn0 G hk_lt hbp.2.1 (Nat.le_trans hbp.2.2.1 hrk)
            hbp.2.2.2.1 huma hw_all
          symm; exact (ResKDNF.eval_eq_true_iff F a).mpr ⟨b, hb_F, hbsat⟩
        · change (if R ≤ D.length then _
            else amoSplitHoles G (fun choices' =>
              amoBuildNode n hn0 G k' s₀ r (d + 1) (amoCleanApply n hn0 G choices' F) choices')
              (D.flatMap (amoTermHoles n hn0)) choices).failPred u = false at hfail
          change (if R ≤ D.length then _
            else amoSplitHoles G (fun choices' =>
              amoBuildNode n hn0 G k' s₀ r (d + 1) (amoCleanApply n hn0 G choices' F) choices')
              (D.flatMap (amoTermHoles n hn0)) choices).toDT.eval a = F.eval a
          simp only [hR, ite_false] at hfail ⊢
          refine amoSplitHoles_eval hn0 G _ u a ha huma (F_val := F.eval a)
            (D.flatMap (amoTermHoles n hn0)) choices ?_ hag hfail
          intro choices' _ hjs_in hag' hfail'
          have hhit_F : ∀ t ∈ F, ∃ l ∈ t,
              amoChoicesFixed choices' (decodeWphpHole hn0 l.var).val ≠ none := by
            intro t ht
            rcases (amoGreedyBlocksAux_props n hn0 [] F).2.2.2 t ht with rfl | ⟨j, hj, hnil' | hjD⟩
            · exact absurd ht hnil
            · cases hnil'
            · obtain ⟨l, hlt, hlj⟩ := List.mem_map.mp (mem_dedupLits.mp hj)
              obtain ⟨o, ho⟩ := hjs_in j hjD
              refine ⟨l, hlt, ?_⟩
              dsimp only [amoChoicesFixed]
              rw [hlj]
              cases hf : choices'.find? (fun cj => decide (cj.1.val = j.val)) with
              | some _ => simp
              | none => exact absurd (decide_eq_true rfl) (List.find?_eq_none.mp hf (j, o) ho)
          have hF' : ∀ t ∈ amoCleanApply n hn0 G choices' F,
              t.Nodup ∧ isNonTautClause t = true ∧ t.length ≤ r ∧
              amoPosHoleClash n hn0 t = false ∧
              ∀ l ∈ t, G.adj (decodeWphpPigeon hn0 l.var) (decodeWphpHole hn0 l.var) = true := by
            intro t ht
            have hp := mem_amoCleanApply_props hn0 G choices' F (fun x hx => (hF x hx).2.2.1) ht
            have hsh := mem_amoCleanApply_shrink hn0 G choices' F
              (fun x hx => (hF x hx).2.2.1) hhit_F ht
            exact ⟨hp.1, hp.2.1, hsh, hp.2.2.2.1, fun l hl => (hp.2.2.2.2 l hl).1⟩
          have hrec := amoBuildNode_eval hn0 G k' s₀ hk_lt r (d + 1)
            (amoCleanApply n hn0 G choices' F) choices' u a (by omega) hF' hfail' ha hag' huma
          rw [hrec, amoCleanApply_eval hn0 G choices' F ha hag']

private theorem amoChoicesFixed_cons {n : Nat} (j : Fin n) (o : Option (Fin (2 * n)))
    (choices : List (Fin n × Option (Fin (2 * n)))) :
    amoChoicesFixed ((j, o) :: choices) = holeSetFixed (amoChoicesFixed choices) j.val o := by
  funext idx
  dsimp only [amoChoicesFixed, holeSetFixed, List.find?]
  by_cases h : j.val = idx
  · subst h; simp
  · simp [h, Ne.symm h]

private theorem amoSplitHoles_failPred_indep {n : Nat} (G : SparseWPHPGraph n)
    (cont : List (Fin n × Option (Fin (2 * n))) → AMOSwitchNode n) (e : Nat) :
    ∀ (js : List (Fin n)) (choices : List (Fin n × Option (Fin (2 * n))))
      (u v : List (Option (Fin (2 * n)))),
      (∀ j ∈ js, j.val ≠ e) →
      (∀ choices', (∀ c ∈ choices, c ∈ choices') →
        (cont choices').failPred u = (cont choices').failPred v) →
      (∀ idx, idx ≠ e → u[idx]? = v[idx]?) →
      (amoSplitHoles G cont js choices).failPred u =
        (amoSplitHoles G cont js choices).failPred v
  | [], choices, _, _, _, hcont, _ => hcont choices (fun _ h => h)
  | j :: js, choices, u, v, hjne, hcont, huv => by
      simp only [amoSplitHoles, AMOSwitchNode.failPred]
      have hje : j.val ≠ e := hjne j List.mem_cons_self
      have hj_eq : u[j.val]? = v[j.val]? := huv j.val hje
      rw [hj_eq]
      have hsub_ind : ∀ o : Option (Fin (2 * n)),
          (amoSplitHoles G cont js ((j, o) :: choices)).failPred u =
            (amoSplitHoles G cont js ((j, o) :: choices)).failPred v := fun o =>
        amoSplitHoles_failPred_indep G cont e js ((j, o) :: choices) u v
          (fun j' hj' => hjne j' (List.mem_cons_of_mem j hj'))
          (fun c' hc' => hcont c' (fun c hc => hc' c (List.mem_cons_of_mem _ hc))) huv
      have hany_eq : ∀ (ps : List (Fin (2 * n))),
          ps.any (fun q => (amoSplitHoles G cont js ((j, some q) :: choices)).failPred u) =
          ps.any (fun q => (amoSplitHoles G cont js ((j, some q) :: choices)).failPred v) := by
        intro ps
        induction ps with
        | nil => rfl
        | cons q qs ih =>
            dsimp only [List.any_cons]
            rw [hsub_ind (some q), ih]
      cases v[j.val]? with
      | none => rw [hsub_ind none, hany_eq]
      | some o =>
          cases o with
          | none => rw [hsub_ind none, hany_eq]
          | some p => exact hsub_ind (some p)

private theorem amoBuildNode_failPred_indep (n : Nat) (hn0 : 0 < n) (G : SparseWPHPGraph n)
    (k' s₀ e : Nat) :
    ∀ (r d : Nat) (F : ResKDNF (2 * n * n)) (choices : List (Fin n × Option (Fin (2 * n))))
      (u v : List (Option (Fin (2 * n)))),
      (∀ t ∈ F, ∀ l ∈ t, (decodeWphpHole hn0 l.var).val ≠ e) →
      (∀ idx, idx ≠ e → u[idx]? = v[idx]?) →
      (amoBuildNode n hn0 G k' s₀ r d F choices).failPred u =
        (amoBuildNode n hn0 G k' s₀ r d F choices).failPred v
  | 0, _, _, _, _, _, _, _ => rfl
  | r + 1, d, F, choices, u, v, hFe, huv => by
      dsimp only [amoBuildNode]
      by_cases hnil : [] ∈ F
      · simp [hnil, AMOSwitchNode.failPred]
      · simp only [hnil, ite_false]
        let D := amoGreedyBlocks n hn0 F
        let R := amoRDepth n k' s₀ d
        by_cases hR : R ≤ D.length
        · change (if R ≤ D.length then (AMOSwitchNode.caught ((D.take R).map (amoBlockWitness n hn0 G)))
            else _).failPred u =
            (if R ≤ D.length then (AMOSwitchNode.caught ((D.take R).map (amoBlockWitness n hn0 G)))
            else _).failPred v
          simp only [hR, ite_true, AMOSwitchNode.failPred]
          congr 1
          have hall_congr : ∀ (xs : List (Fin n × Fin (2 * n)))
              (f g : Fin n × Fin (2 * n) → Bool),
              (∀ x ∈ xs, f x = g x) → xs.all f = xs.all g := by
            intro xs f g hfg
            induction xs with
            | nil => rfl
            | cons x xs' ih =>
                simp only [List.all_cons, hfg x List.mem_cons_self,
                  ih (fun y hy => hfg y (List.mem_cons_of_mem x hy))]
          have hall_eq : ∀ b ∈ D.take R,
              (amoBlockWitness n hn0 G b).all (fun pj => u[pj.1.val]? == some (some pj.2)) =
              (amoBlockWitness n hn0 G b).all (fun pj => v[pj.1.val]? == some (some pj.2)) := by
            intro b hb
            have hbF : b ∈ F := (amoGreedyBlocksAux_props n hn0 [] F).1 b (List.mem_of_mem_take hb)
            refine hall_congr _ _ _ fun pj hpj => ?_
            obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hpj
            obtain ⟨l, hlb, hlj⟩ := List.mem_map.mp (mem_dedupLits.mp hj)
            have hne : j.val ≠ e := by rw [← hlj]; exact hFe b hbF l hlb
            have := huv j.val hne
            cases b.find? (fun l' => l'.sign && decide (decodeWphpHole hn0 l'.var = j)) with
            | some _ => simp [this]
            | none =>
                cases (holeNbrs G j).find? (fun p' => !(memBool ⟨wphpVar (2 * n) n p' j, false⟩ b)) <;>
                  simp [this]
          have hmap_congr : ∀ (bs : List (ResKTerm (2 * n * n))),
              (∀ b ∈ bs,
                (amoBlockWitness n hn0 G b).all (fun pj => u[pj.1.val]? == some (some pj.2)) =
                (amoBlockWitness n hn0 G b).all (fun pj => v[pj.1.val]? == some (some pj.2))) →
              (bs.map (amoBlockWitness n hn0 G)).any
                (fun w => w.all fun pj => u[pj.1.val]? == some (some pj.2)) =
              (bs.map (amoBlockWitness n hn0 G)).any
                (fun w => w.all fun pj => v[pj.1.val]? == some (some pj.2)) := by
            intro bs hbs
            induction bs with
            | nil => rfl
            | cons b bs' ih =>
                simp only [List.map_cons, List.any_cons]
                rw [hbs b List.mem_cons_self, ih (fun x hx => hbs x (List.mem_cons_of_mem b hx))]
          exact hmap_congr (D.take R) hall_eq
        · change (if R ≤ D.length then _
            else amoSplitHoles G (fun choices' =>
              amoBuildNode n hn0 G k' s₀ r (d + 1) (amoCleanApply n hn0 G choices' F) choices')
              (D.flatMap (amoTermHoles n hn0)) choices).failPred u =
            (if R ≤ D.length then _
            else amoSplitHoles G (fun choices' =>
              amoBuildNode n hn0 G k' s₀ r (d + 1) (amoCleanApply n hn0 G choices' F) choices')
              (D.flatMap (amoTermHoles n hn0)) choices).failPred v
          simp only [hR, ite_false]
          refine amoSplitHoles_failPred_indep G _ e (D.flatMap (amoTermHoles n hn0)) choices u v ?_
            ?_ huv
          · intro j hj
            obtain ⟨b, hbD, hjb⟩ := List.mem_flatMap.mp hj
            have hbF : b ∈ F := (amoGreedyBlocksAux_props n hn0 [] F).1 b hbD
            obtain ⟨l, hlb, hlj⟩ := List.mem_map.mp (mem_dedupLits.mp hjb)
            rw [← hlj]; exact hFe b hbF l hlb
          · intro choices' _
            refine amoBuildNode_failPred_indep n hn0 G k' s₀ e r (d + 1) _ choices' u v ?_ huv
            intro t ht l hl
            obtain ⟨hmap, _⟩ := List.mem_filter.mp ht
            obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp hmap
            obtain ⟨t₁, ht₁, hres⟩ := List.mem_filterMap.mp ht₀
            dsimp only [applyResTerm] at hres
            split at hres
            case isTrue => cases hres
            case isFalse =>
              have ht₀eq := (Option.some.inj hres).symm
              have hl0 := mem_dedupLits.mp hl
              rw [ht₀eq] at hl0
              exact hFe t₁ ht₁ l (List.mem_filter.mp hl0).1

private theorem amoHoleSubSpace_countTrue_indep {α : Type} :
    ∀ (Ls : List (List α)) (fixed : Nat → Option α) (e : Nat) (x₁ x₂ : α) (P : List α → Bool),
      (∀ u v : List α, (∀ idx, idx ≠ e → u[idx]? = v[idx]?) → P u = P v) →
      krCountTrue P (holeSubSpace Ls (holeSetFixed fixed e x₁)) =
        krCountTrue P (holeSubSpace Ls (holeSetFixed fixed e x₂))
  | [], _, _, _, _, _, _ => rfl
  | L :: Ls, fixed, 0, x₁, x₂, P, hP => by
      dsimp only [holeSubSpace, holeSetFixed]
      simp only [ite_true]
      have h1 : (fun idx => if idx + 1 = 0 then some x₁ else fixed (idx + 1)) =
          fun idx => fixed (idx + 1) := by funext idx; simp
      have h2 : (fun idx => if idx + 1 = 0 then some x₂ else fixed (idx + 1)) =
          fun idx => fixed (idx + 1) := by funext idx; simp
      rw [h1, h2, krCountTrue_map, krCountTrue_map]
      have hcongr : ∀ (xs : List (List α)),
          krCountTrue (fun y => P (x₁ :: y)) xs = krCountTrue (fun y => P (x₂ :: y)) xs := by
        intro xs
        induction xs with
        | nil => rfl
        | cons y ys ih =>
            have hpeq : P (x₁ :: y) = P (x₂ :: y) := hP (x₁ :: y) (x₂ :: y) fun idx hne => by
              cases idx with
              | zero => exact absurd rfl hne
              | succ m => rfl
            simp only [krCountTrue, hpeq, ih]
      exact hcongr _
  | L :: Ls, fixed, e + 1, x₁, x₂, P, hP => by
      dsimp only [holeSubSpace]
      have h0_1 : holeSetFixed fixed (e + 1) x₁ 0 = fixed 0 := by dsimp only [holeSetFixed]; simp
      have h0_2 : holeSetFixed fixed (e + 1) x₂ 0 = fixed 0 := by dsimp only [holeSetFixed]; simp
      have hshift : ∀ x : α, (fun idx => holeSetFixed fixed (e + 1) x (idx + 1)) =
          holeSetFixed (fun idx => fixed (idx + 1)) e x := by
        intro x; funext idx; dsimp only [holeSetFixed]; simp
      rw [h0_1, h0_2, hshift x₁, hshift x₂]
      have hP_cons : ∀ y : α,
          ∀ u v : List α, (∀ idx, idx ≠ e → u[idx]? = v[idx]?) → P (y :: u) = P (y :: v) := by
        intro y u v huv
        exact hP (y :: u) (y :: v) fun idx hne => by
          cases idx with
          | zero => rfl
          | succ m => exact huv m (fun h => hne (congrArg Nat.succ h))
      cases fixed 0 with
      | some y =>
          rw [krCountTrue_map, krCountTrue_map]
          exact amoHoleSubSpace_countTrue_indep Ls (fun idx => fixed (idx + 1)) e x₁ x₂
            (fun ys => P (y :: ys)) (hP_cons y)
      | none =>
          rw [krCountTrue_flatMap, krCountTrue_flatMap]
          have hsum_eq : ∀ (ys : List α),
              krSumMap (fun y => krCountTrue P
                ((holeSubSpace Ls (holeSetFixed (fun idx => fixed (idx + 1)) e x₁)).map (y :: ·))) ys =
              krSumMap (fun y => krCountTrue P
                ((holeSubSpace Ls (holeSetFixed (fun idx => fixed (idx + 1)) e x₂)).map (y :: ·))) ys := by
            intro ys
            induction ys with
            | nil => rfl
            | cons y ys' ih =>
                dsimp only [krSumMap]
                rw [krCountTrue_map, krCountTrue_map,
                  amoHoleSubSpace_countTrue_indep Ls (fun idx => fixed (idx + 1)) e x₁ x₂
                    (fun zs => P (y :: zs)) (hP_cons y), ih]
          exact hsum_eq L

private theorem amoEighteen_krD_add_one_le {n : Nat} (hn : 2 ^ 20 ≤ n) :
    18 * krD n + 1 ≤ 2 ^ (ceilLog2 n + 11) := by
  have hR20 : 20 ≤ ceilLog2 n := by
    have h := ceilLog2_mono (2 ^ 20) n hn; rwa [ceilLog2_two_pow] at h
  have hRpow : ceilLog2 n + 1 ≤ 2 ^ (ceilLog2 n) := by
    have haux : ∀ m : Nat, 1 ≤ m → m + 1 ≤ 2 ^ m := fun m => by
      induction m with
      | zero => omega
      | succ m ih =>
          intro _
          cases m with
          | zero => decide
          | succ m' =>
              have := ih (by omega)
              rw [Nat.pow_succ]; omega
    exact haux (ceilLog2 n) (by omega)
  dsimp only [krD]
  calc 18 * (64 * ceilLog2 n) + 1
      ≤ 2048 * (ceilLog2 n + 1) := by omega
    _ = 2 ^ 11 * (ceilLog2 n + 1) := by ring
    _ ≤ 2 ^ 11 * 2 ^ (ceilLog2 n) := Nat.mul_le_mul_left _ hRpow
    _ = 2 ^ (ceilLog2 n + 11) := by rw [← Nat.pow_add, Nat.add_comm]

private theorem amoSplitHoles_fail_count {n : Nat} (hn : 2 ^ 20 ≤ n) (G : SparseWPHPGraph n)
    (cont : List (Fin n × Option (Fin (2 * n))) → AMOSwitchNode n) (E_child : Nat)
    (hcont_indep : ∀ ch (j₀ : Fin n) u v,
      (∃ o, (j₀, o) ∈ ch) → (∀ idx, idx ≠ j₀.val → u[idx]? = v[idx]?) →
      (cont ch).failPred u = (cont ch).failPred v)
    (hcont_bound : ∀ ch,
      krCountTrue (fun u => (cont ch).failPred u)
          (holeSubSpace ((List.finRange n).map (holeOpts n G)) (amoChoicesFixed ch)) *
          2 ^ E_child ≤
        (holeSubSpace ((List.finRange n).map (holeOpts n G)) (amoChoicesFixed ch)).length) :
    ∀ (js : List (Fin n)) (choices : List (Fin n × Option (Fin (2 * n)))),
      js.Nodup → (∀ j ∈ js, amoChoicesFixed choices j.val = none) →
      krCountTrue (fun u => (amoSplitHoles G cont js choices).failPred u)
          (holeSubSpace ((List.finRange n).map (holeOpts n G)) (amoChoicesFixed choices)) *
          2 ^ E_child ≤
        2 ^ ((ceilLog2 n + 11) * js.length) *
          (holeSubSpace ((List.finRange n).map (holeOpts n G)) (amoChoicesFixed choices)).length
  | [], choices, _, _ => by
      simp only [amoSplitHoles, List.length_nil, Nat.mul_zero, Nat.pow_zero, Nat.one_mul]
      exact hcont_bound choices
  | j :: js, choices, hnd, hfree => by
      let Ls := (List.finRange n).map (holeOpts n G)
      have hLs_len : Ls.length = n := by dsimp only [Ls]; rw [List.length_map, List.length_finRange]
      have hj_lt : j.val < Ls.length := hLs_len.symm ▸ j.isLt
      have hj_free : amoChoicesFixed choices j.val = none := hfree j List.mem_cons_self
      have hjs_nd : js.Nodup := (List.nodup_cons.mp hnd).2
      have hj_nin : j ∉ js := (List.nodup_cons.mp hnd).1
      have hLget : Ls[j.val]'hj_lt = holeOpts n G j := by
        dsimp only [Ls]; simp only [List.getElem_map, List.getElem_finRange]; rfl
      have hLlen : (Ls[j.val]'hj_lt).length = krQ0 n := by
        rw [hLget]; exact holeOpts_length hn G j
      let Qsub := (holeSubSpace Ls (holeSetFixed (amoChoicesFixed choices) j.val none)).length
      have hQ0_pos : 0 < krQ0 n := by
        dsimp only [krQ0, krD]
        have hR : 20 ≤ ceilLog2 n := by
          have h := ceilLog2_mono (2 ^ 20) n hn; rwa [ceilLog2_two_pow] at h
        exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by omega))) (by omega)
      have hlen_fix : (holeSubSpace Ls (amoChoicesFixed choices)).length = krQ0 n * Qsub := by
        have hl := holeSubSpace_length_setFixed Ls (amoChoicesFixed choices) hj_lt hj_free none
        rwa [hLlen] at hl
      have hlen_x : ∀ x : Option (Fin (2 * n)),
          (holeSubSpace Ls (holeSetFixed (amoChoicesFixed choices) j.val x)).length = Qsub := by
        intro x
        have hl := holeSubSpace_length_setFixed Ls (amoChoicesFixed choices) hj_lt hj_free x
        rw [hLlen, hlen_fix] at hl
        exact (Nat.mul_left_cancel hQ0_pos hl).symm
      have hfree_js : ∀ (o : Option (Fin (2 * n))) (j' : Fin n), j' ∈ js →
          amoChoicesFixed ((j, o) :: choices) j'.val = none := by
        intro o j' hj'
        rw [amoChoicesFixed_cons]
        dsimp only [holeSetFixed]
        have hne : j'.val ≠ j.val := fun h => hj_nin ((Fin.ext h) ▸ hj')
        simp [hne]
        exact hfree j' (List.mem_cons_of_mem j hj')
      have hind_child : ∀ (o : Option (Fin (2 * n))) (u v : List (Option (Fin (2 * n)))),
          (∀ idx, idx ≠ j.val → u[idx]? = v[idx]?) →
          (amoSplitHoles G cont js ((j, o) :: choices)).failPred u =
            (amoSplitHoles G cont js ((j, o) :: choices)).failPred v := fun o u v huv =>
        amoSplitHoles_failPred_indep G cont j.val js ((j, o) :: choices) u v
          (fun j' hj' h => hj_nin ((Fin.ext h) ▸ hj'))
          (fun c' hc' => hcont_indep c' j u v ⟨o, hc' (j, o) List.mem_cons_self⟩ huv) huv
      have hchild_bd : ∀ o : Option (Fin (2 * n)),
          krCountTrue (fun u => (amoSplitHoles G cont js ((j, o) :: choices)).failPred u)
              (holeSubSpace Ls (holeSetFixed (amoChoicesFixed choices) j.val o)) * 2 ^ E_child ≤
            2 ^ ((ceilLog2 n + 11) * js.length) * Qsub := by
        intro o
        have hih := amoSplitHoles_fail_count hn G cont E_child hcont_indep hcont_bound js
          ((j, o) :: choices) hjs_nd (hfree_js o)
        rw [amoChoicesFixed_cons] at hih
        rwa [hlen_x o] at hih
      have hcount_congr : ∀ (xs : List (List (Option (Fin (2 * n))))) (P Q : List (Option (Fin (2 * n))) → Bool),
          (∀ u ∈ xs, P u = Q u) → krCountTrue P xs = krCountTrue Q xs := by
        intro xs P Q heq
        induction xs with
        | nil => rfl
        | cons u us ih =>
            dsimp only [krCountTrue]
            rw [heq u List.mem_cons_self, ih (fun z hz => heq z (List.mem_cons_of_mem u hz))]
      have hstep : ∀ x ∈ Ls[j.val]'hj_lt,
          krCountTrue (fun u => (amoSplitHoles G cont (j :: js) choices).failPred u)
              (holeSubSpace Ls (holeSetFixed (amoChoicesFixed choices) j.val x)) * 2 ^ E_child ≤
            2 ^ ((ceilLog2 n + 11) * (js.length + 1)) * Qsub := by
        intro x _
        cases hx : x with
        | some p =>
            have hsub_eq :
                krCountTrue (fun u => (amoSplitHoles G cont (j :: js) choices).failPred u)
                  (holeSubSpace Ls (holeSetFixed (amoChoicesFixed choices) j.val (some p))) =
                krCountTrue (fun u => (amoSplitHoles G cont js ((j, some p) :: choices)).failPred u)
                  (holeSubSpace Ls (holeSetFixed (amoChoicesFixed choices) j.val (some p))) := by
              refine hcount_congr _ _ _ fun u hu => ?_
              have hfix_u := (mem_holeSubSpace_props Ls _ u hu).2 j.val (some p) hj_lt
                (by dsimp only [holeSetFixed]; simp)
              simp only [amoSplitHoles, AMOSwitchNode.failPred, hfix_u]
            rw [hsub_eq]
            have h1 := hchild_bd (some p)
            have hpow_le : 2 ^ ((ceilLog2 n + 11) * js.length) ≤
                2 ^ ((ceilLog2 n + 11) * (js.length + 1)) :=
              Nat.pow_le_pow_right Nat.zero_lt_two (Nat.mul_le_mul_left _ (Nat.le_succ _))
            exact Nat.le_trans h1 (Nat.mul_le_mul_right Qsub hpow_le)
        | none =>
            let Snone := holeSubSpace Ls (holeSetFixed (amoChoicesFixed choices) j.val none)
            have hsub_eq :
                krCountTrue (fun u => (amoSplitHoles G cont (j :: js) choices).failPred u) Snone =
                krCountTrue (fun u =>
                  (none :: (holeNbrs G j).map some).any fun o =>
                    (amoSplitHoles G cont js ((j, o) :: choices)).failPred u) Snone := by
              refine hcount_congr _ _ _ fun u hu => ?_
              have hfix_u := (mem_holeSubSpace_props Ls _ u hu).2 j.val none hj_lt
                (by dsimp only [holeSetFixed]; simp)
              simp only [amoSplitHoles, AMOSwitchNode.failPred, hfix_u, List.any_cons, List.any_map]
              rfl
            rw [hsub_eq]
            have hsum := krCountTrue_any_le_sumMap
              (fun o u => (amoSplitHoles G cont js ((j, o) :: choices)).failPred u)
              (none :: (holeNbrs G j).map some) Snone
            have hterm : ∀ o ∈ (none :: (holeNbrs G j).map some),
                krCountTrue (fun u => (amoSplitHoles G cont js ((j, o) :: choices)).failPred u) Snone *
                  2 ^ E_child ≤ 2 ^ ((ceilLog2 n + 11) * js.length) * Qsub := by
              intro o _
              have heq_ind := amoHoleSubSpace_countTrue_indep Ls (amoChoicesFixed choices) j.val none o
                (fun u => (amoSplitHoles G cont js ((j, o) :: choices)).failPred u) (hind_child o)
              dsimp only [Snone]
              rw [heq_ind]
              exact hchild_bd o
            have hpush : krCountTrue (fun u =>
                (none :: (holeNbrs G j).map some).any fun o =>
                  (amoSplitHoles G cont js ((j, o) :: choices)).failPred u) Snone * 2 ^ E_child ≤
                (1 + (holeNbrs G j).length) * (2 ^ ((ceilLog2 n + 11) * js.length) * Qsub) := by
              calc krCountTrue _ Snone * 2 ^ E_child
                  ≤ krSumMap (fun o => krCountTrue _ Snone) (none :: (holeNbrs G j).map some) *
                      2 ^ E_child := Nat.mul_le_mul_right _ hsum
                _ = 2 ^ E_child * krSumMap _ _ := Nat.mul_comm _ _
                _ = krSumMap (fun o => 2 ^ E_child * krCountTrue _ Snone) _ := kr_mul_sumMap _ _ _
                _ = krSumMap (fun o => krCountTrue _ Snone * 2 ^ E_child) _ := by
                      congr 1; funext o; ring
                _ ≤ krSumMap (fun _ => 2 ^ ((ceilLog2 n + 11) * js.length) * Qsub) _ :=
                      krSumMap_le_sumMap _ hterm
                _ = (none :: (holeNbrs G j).map some).length *
                      (2 ^ ((ceilLog2 n + 11) * js.length) * Qsub) := krSumMap_const _ _
                _ = (1 + (holeNbrs G j).length) *
                      (2 ^ ((ceilLog2 n + 11) * js.length) * Qsub) := by
                      simp only [List.length_cons, List.length_map]; ring
            have hdeg := G.holeDeg_le j
            change (holeNbrs G j).length ≤ 18 * krD n at hdeg
            have h18 := Nat.le_trans (by omega : 1 + (holeNbrs G j).length ≤ 18 * krD n + 1)
              (amoEighteen_krD_add_one_le hn)
            calc krCountTrue _ Snone * 2 ^ E_child
                ≤ (1 + (holeNbrs G j).length) *
                    (2 ^ ((ceilLog2 n + 11) * js.length) * Qsub) := hpush
              _ ≤ 2 ^ (ceilLog2 n + 11) * (2 ^ ((ceilLog2 n + 11) * js.length) * Qsub) :=
                    Nat.mul_le_mul_right _ h18
              _ = (2 ^ (ceilLog2 n + 11) * 2 ^ ((ceilLog2 n + 11) * js.length)) * Qsub := by ring
              _ = 2 ^ ((ceilLog2 n + 11) * (js.length + 1)) * Qsub := by
                    rw [← Nat.pow_add]; congr 2; ring
      have hfub := holeSubSpace_fubini Ls (amoChoicesFixed choices) j.val hj_lt hj_free
        (fun u => (amoSplitHoles G cont (j :: js) choices).failPred u)
      change krCountTrue _ (holeSubSpace Ls (amoChoicesFixed choices)) * 2 ^ E_child ≤
        2 ^ ((ceilLog2 n + 11) * (js.length + 1)) *
          (holeSubSpace Ls (amoChoicesFixed choices)).length
      rw [hfub, hlen_fix]
      calc krSumMap _ (Ls[j.val]'hj_lt) * 2 ^ E_child
          = 2 ^ E_child * krSumMap _ (Ls[j.val]'hj_lt) := Nat.mul_comm _ _
        _ = krSumMap (fun x => 2 ^ E_child * krCountTrue _ _) (Ls[j.val]'hj_lt) :=
              kr_mul_sumMap _ _ _
        _ = krSumMap (fun x => krCountTrue _ _ * 2 ^ E_child) (Ls[j.val]'hj_lt) := by
              congr 1; funext x; ring
        _ ≤ krSumMap (fun _ => 2 ^ ((ceilLog2 n + 11) * (js.length + 1)) * Qsub)
              (Ls[j.val]'hj_lt) := krSumMap_le_sumMap _ hstep
        _ = (Ls[j.val]'hj_lt).length * (2 ^ ((ceilLog2 n + 11) * (js.length + 1)) * Qsub) :=
              krSumMap_const _ _
        _ = krQ0 n * (2 ^ ((ceilLog2 n + 11) * (js.length + 1)) * Qsub) := by rw [hLlen]
        _ = 2 ^ ((ceilLog2 n + 11) * (js.length + 1)) * (krQ0 n * Qsub) := by ring

/-- **Core Exact-Counting Failure Bound for `amoBuildNode`:**
Conditioned on any fixed hole choices `choices`, the fraction of outcomes in `holeSubSpace` where
`amoBuildNode` fails is at most `2 ^ (-amoEDepth n k' s₀ d)`. -/
theorem amoBuildNode_fail_count {n : Nat} (hn : 2 ^ 20 ≤ n) (G : SparseWPHPGraph n)
    (k' s₀ : Nat) (hk1 : 1 ≤ k') (hk_lt : k' < 2 * krD n) :
    ∀ (r d : Nat) (F : ResKDNF (2 * n * n)) (choices : List (Fin n × Option (Fin (2 * n)))),
      (∀ t ∈ F, t.Nodup ∧ isNonTautClause t = true ∧ t.length ≤ k' ∧
        amoPosHoleClash n (by omega) t = false ∧
        ∀ l ∈ t, G.adj (decodeWphpPigeon (by omega) l.var) (decodeWphpHole (by omega) l.var) = true ∧
          amoChoicesFixed choices (decodeWphpHole (by omega) l.var).val = none) →
      krCountTrue (fun u => (amoBuildNode n (by omega) G k' s₀ r d F choices).failPred u)
          (holeSubSpace ((List.finRange n).map (holeOpts n G)) (amoChoicesFixed choices)) *
          2 ^ amoEDepth n k' s₀ d ≤
        (holeSubSpace ((List.finRange n).map (holeOpts n G)) (amoChoicesFixed choices)).length
  | 0, d, F, choices, _ => by
      have hzero : krCountTrue (fun u =>
          (amoBuildNode n (by omega) G k' s₀ 0 d F choices).failPred u)
          (holeSubSpace ((List.finRange n).map (holeOpts n G)) (amoChoicesFixed choices)) = 0 :=
        krCountTrue_eq_zero_of_all_false _ fun _ _ => rfl
      rw [hzero, Nat.zero_mul]; exact Nat.zero_le _
  | r + 1, d, F, choices, hF => by
      have hn0 : 0 < n := by omega
      dsimp only [amoBuildNode]
      by_cases hnil : [] ∈ F
      · simp only [hnil, ite_true]
        have hzero : krCountTrue (fun u => (AMOSwitchNode.leaf true : AMOSwitchNode n).failPred u)
            (holeSubSpace ((List.finRange n).map (holeOpts n G)) (amoChoicesFixed choices)) = 0 :=
          krCountTrue_eq_zero_of_all_false _ fun _ _ => rfl
        rw [hzero, Nat.zero_mul]; exact Nat.zero_le _
      · simp only [hnil, ite_false]
        let D := amoGreedyBlocks n hn0 F
        let R := amoRDepth n k' s₀ d
        by_cases hR : R ≤ D.length
        · change krCountTrue (fun u =>
              (if R ≤ D.length then AMOSwitchNode.caught ((D.take R).map (amoBlockWitness n hn0 G))
                else _).failPred u) _ * _ ≤ _
          simp only [hR, ite_true, AMOSwitchNode.failPred]
          let taken := (D.take R).map (amoBlockWitness n hn0 G)
          have htake_ok : ∀ b ∈ D.take R, b ∈ F ∧ b ≠ [] := fun b hb => by
            have hbF : b ∈ F := (amoGreedyBlocksAux_props n hn0 [] F).1 b (List.mem_of_mem_take hb)
            exact ⟨hbF, fun h => hnil (h ▸ hbF)⟩
          have hflat_eq : ∀ ts : List (ResKTerm (2 * n * n)), (∀ b ∈ ts, b ∈ F ∧ b ≠ []) →
              (ts.map (amoBlockWitness n hn0 G)).flatMap (fun bw => bw.map (fun pj => pj.1.val)) =
                (ts.flatMap (amoTermHoles n hn0)).map Fin.val := by
            intro ts hts
            induction ts with
            | nil => rfl
            | cons b bs ih =>
                obtain ⟨hbF, hbne⟩ := hts b List.mem_cons_self
                have hbp := hF b hbF
                have hbw := amoBlockWitness_props hn0 G hk_lt hbp.2.2.1 hbne
                  (fun l hl => (hbp.2.2.2.2 l hl).1)
                have h1 : (amoBlockWitness n hn0 G b).map (fun pj => pj.1.val) =
                    (amoTermHoles n hn0 b).map Fin.val := by
                  have hc : (fun pj : Fin n × Fin (2 * n) => pj.1.val) = Fin.val ∘ Prod.fst := rfl
                  rw [hc, ← List.map_map, hbw.2.2.1]
                rw [List.map_cons, List.flatMap_cons, List.flatMap_cons, List.map_append, h1,
                  ih (fun x hx => hts x (List.mem_cons_of_mem b hx))]
          have htake_nd : ((D.take R).flatMap (amoTermHoles n hn0)).Nodup := by
            have happ : D.take R ++ D.drop R = D := List.take_append_drop R D
            have hnd_all : (D.flatMap (amoTermHoles n hn0)).Nodup :=
              (amoGreedyBlocksAux_props n hn0 [] F).2.2.1
            rw [← happ, List.flatMap_append] at hnd_all
            exact (List.nodup_append.mp hnd_all).1
          have htaken_nd : (taken.flatMap (fun bw => bw.map (fun pj => pj.1.val))).Nodup := by
            dsimp only [taken]; rw [hflat_eq _ htake_ok]
            exact htake_nd.map (fun _ _ hab => Fin.ext hab)
          have hbw_props : ∀ bw ∈ taken, 1 ≤ bw.length ∧ bw.length ≤ k' ∧
              ∀ pj ∈ bw, amoChoicesFixed choices pj.1.val = none ∧ some pj.2 ∈ holeOpts n G pj.1 := by
            intro bw hbw
            obtain ⟨b, hb_take, rfl⟩ := List.mem_map.mp hbw
            obtain ⟨hbF, hbne⟩ := htake_ok b hb_take
            have hbp := hF b hbF
            have hbw_p := amoBlockWitness_props hn0 G hk_lt hbp.2.2.1 hbne
              (fun l hl => (hbp.2.2.2.2 l hl).1)
            refine ⟨hbw_p.1, hbw_p.2.1, fun pj hpj => ⟨?_, hbw_p.2.2.2 pj hpj⟩⟩
            have hj_map : pj.1 ∈ (amoBlockWitness n hn0 G b).map Prod.fst :=
              List.mem_map.mpr ⟨pj, hpj, rfl⟩
            rw [hbw_p.2.2.1] at hj_map
            obtain ⟨l, hl, hlj⟩ := List.mem_map.mp (mem_dedupLits.mp hj_map)
            exact hlj ▸ (hbp.2.2.2.2 l hl).2
          have hav := holeSubSpace_blocks_avoid_count hn G taken (amoChoicesFixed choices)
            htaken_nd hbw_props
          have htaken_len : taken.length = (krQ0 n) ^ k' * amoEDepth n k' s₀ d := by
            dsimp only [taken, R, D]
            rw [List.length_map, List.length_take_of_le hR]; rfl
          have hQ0_ge2 : 2 ≤ krQ0 n := by
            dsimp only [krQ0, krD]
            have hR20 : 20 ≤ ceilLog2 n := by
              have h := ceilLog2_mono (2 ^ 20) n hn; rwa [ceilLog2_two_pow] at h
            exact Nat.le_trans (by decide : 2 ≤ 8192 * 20 ^ 2 * (64 * 20))
              (Nat.mul_le_mul (Nat.mul_le_mul_left 8192 (Nat.pow_le_pow_left hR20 2))
                (Nat.mul_le_mul_left 64 hR20))
          let A := (krQ0 n) ^ k'
          let E := amoEDepth n k' s₀ d
          have hA_ge2 : 2 ≤ A := Nat.le_trans hQ0_ge2 (Nat.le_self_pow (by omega) _)
          have hApow_pos : 0 < A ^ (A * E) := Nat.pow_pos (by omega)
          have hpow_E : 2 ^ E * (A - 1) ^ (A * E) ≤ A ^ (A * E) := by
            have h := Nat.pow_le_pow_left (kr_pred_pow_mul_two_le A hA_ge2) E
            rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at h
            exact h
          have hav' : krCountTrue (fun u => !(taken.any fun bw =>
              bw.all fun pj => u[pj.1.val]? == some (some pj.2)))
              (holeSubSpace ((List.finRange n).map (holeOpts n G)) (amoChoicesFixed choices)) *
              A ^ (A * E) ≤
              (A - 1) ^ (A * E) *
                (holeSubSpace ((List.finRange n).map (holeOpts n G)) (amoChoicesFixed choices)).length := by
            rw [← htaken_len]; exact hav
          have hfin : (krCountTrue (fun u => !(taken.any fun bw =>
              bw.all fun pj => u[pj.1.val]? == some (some pj.2)))
              (holeSubSpace ((List.finRange n).map (holeOpts n G)) (amoChoicesFixed choices)) *
              2 ^ E) * A ^ (A * E) ≤
              (holeSubSpace ((List.finRange n).map (holeOpts n G)) (amoChoicesFixed choices)).length *
                A ^ (A * E) := by
            calc (krCountTrue _ _ * 2 ^ E) * A ^ (A * E)
                = (krCountTrue _ _ * A ^ (A * E)) * 2 ^ E := by ring
              _ ≤ ((A - 1) ^ (A * E) * (holeSubSpace _ _).length) * 2 ^ E :=
                    Nat.mul_le_mul_right (2 ^ E) hav'
              _ = (2 ^ E * (A - 1) ^ (A * E)) * (holeSubSpace _ _).length := by ring
              _ ≤ A ^ (A * E) * (holeSubSpace _ _).length := Nat.mul_le_mul_right _ hpow_E
              _ = (holeSubSpace _ _).length * A ^ (A * E) := by ring
          exact Nat.le_of_mul_le_mul_right hfin hApow_pos
        · change krCountTrue (fun u =>
              (if R ≤ D.length then _
                else amoSplitHoles G (fun choices' =>
                  amoBuildNode n hn0 G k' s₀ r (d + 1) (amoCleanApply n hn0 G choices' F) choices')
                  (D.flatMap (amoTermHoles n hn0)) choices).failPred u) _ * _ ≤ _
          simp only [hR, ite_false]
          let js := D.flatMap (amoTermHoles n hn0)
          have hjs_nd : js.Nodup := (amoGreedyBlocksAux_props n hn0 [] F).2.2.1
          have hjs_free : ∀ j ∈ js, amoChoicesFixed choices j.val = none := by
            intro j hj
            obtain ⟨b, hbD, hjb⟩ := List.mem_flatMap.mp hj
            have hbF := (amoGreedyBlocksAux_props n hn0 [] F).1 b hbD
            obtain ⟨l, hl, hlj⟩ := List.mem_map.mp (mem_dedupLits.mp hjb)
            exact hlj ▸ (hF b hbF).2.2.2.2 l hl |>.2
          have hjs_len : js.length ≤ k' * R := by
            have hfm : ∀ bs : ResKDNF (2 * n * n), (∀ b ∈ bs, b.length ≤ k') →
                (bs.flatMap (amoTermHoles n hn0)).length ≤ k' * bs.length := by
              intro bs hbs
              induction bs with
              | nil => simp
              | cons b bs' ih =>
                  rw [List.flatMap_cons, List.length_append, List.length_cons]
                  have hb : (amoTermHoles n hn0 b).length ≤ k' :=
                    Nat.le_trans (length_dedupLits_le _)
                      (by rw [List.length_map]; exact hbs b List.mem_cons_self)
                  have hrest := ih (fun x hx => hbs x (List.mem_cons_of_mem b hx))
                  calc (amoTermHoles n hn0 b).length + (bs'.flatMap (amoTermHoles n hn0)).length
                      ≤ k' + k' * bs'.length := Nat.add_le_add hb hrest
                    _ = k' * (bs'.length + 1) := by ring
            have h1 := hfm D (fun b hb => (hF b ((amoGreedyBlocksAux_props n hn0 [] F).1 b hb)).2.2.1)
            have hDlt : D.length ≤ R := by omega
            exact Nat.le_trans h1 (Nat.mul_le_mul_left k' hDlt)
          have hcont_indep : ∀ ch (j₀ : Fin n) u v,
              (∃ o, (j₀, o) ∈ ch) → (∀ idx, idx ≠ j₀.val → u[idx]? = v[idx]?) →
              (amoBuildNode n hn0 G k' s₀ r (d + 1) (amoCleanApply n hn0 G ch F) ch).failPred u =
              (amoBuildNode n hn0 G k' s₀ r (d + 1) (amoCleanApply n hn0 G ch F) ch).failPred v := by
            intro ch j₀ u v ⟨o₀, ho₀⟩ huv
            refine amoBuildNode_failPred_indep n hn0 G k' s₀ j₀.val r (d + 1)
              (amoCleanApply n hn0 G ch F) ch u v (fun t ht l hl he => ?_) huv
            have hnone := (mem_amoCleanApply_props hn0 G ch F (fun x hx => (hF x hx).2.2.1) ht).2.2.2.2 l hl |>.2
            dsimp only [amoChoicesFixed] at hnone
            rw [he] at hnone
            cases hf : ch.find? (fun cj => decide (cj.1.val = j₀.val)) with
            | some _ => rw [hf] at hnone; cases hnone
            | none => exact absurd (decide_eq_true rfl) (List.find?_eq_none.mp hf (j₀, o₀) ho₀)
          have hcont_bound : ∀ ch,
              krCountTrue (fun u =>
                (amoBuildNode n hn0 G k' s₀ r (d + 1) (amoCleanApply n hn0 G ch F) ch).failPred u)
                (holeSubSpace ((List.finRange n).map (holeOpts n G)) (amoChoicesFixed ch)) *
                2 ^ amoEDepth n k' s₀ (d + 1) ≤
              (holeSubSpace ((List.finRange n).map (holeOpts n G)) (amoChoicesFixed ch)).length := fun ch =>
            amoBuildNode_fail_count hn G k' s₀ hk1 hk_lt r (d + 1)
              (amoCleanApply n hn0 G ch F) ch
              (fun t ht => mem_amoCleanApply_props hn0 G ch F (fun x hx => (hF x hx).2.2.1) ht)
          have hsh := amoSplitHoles_fail_count hn G
            (fun ch => amoBuildNode n hn0 G k' s₀ r (d + 1) (amoCleanApply n hn0 G ch F) ch)
            (amoEDepth n k' s₀ (d + 1)) hcont_indep hcont_bound js choices hjs_nd hjs_free
          have hexp_eq : amoEDepth n k' s₀ (d + 1) =
              amoEDepth n k' s₀ d + (ceilLog2 n + 11) * (k' * R) := by
            dsimp only [amoEDepth, amoRDepth, R, amoB]
            rw [Nat.pow_succ]; ring
          have hexp_ge : amoEDepth n k' s₀ d + (ceilLog2 n + 11) * js.length ≤
              amoEDepth n k' s₀ (d + 1) := by
            rw [hexp_eq]
            exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hjs_len) _
          have hpow_le : 2 ^ amoEDepth n k' s₀ d * 2 ^ ((ceilLog2 n + 11) * js.length) ≤
              2 ^ amoEDepth n k' s₀ (d + 1) := by
            rw [← Nat.pow_add]
            exact Nat.pow_le_pow_right Nat.zero_lt_two hexp_ge
          let cnt := krCountTrue
            (fun u => (amoSplitHoles G (fun ch =>
              amoBuildNode n hn0 G k' s₀ r (d + 1) (amoCleanApply n hn0 G ch F) ch)
              js choices).failPred u)
            (holeSubSpace ((List.finRange n).map (holeOpts n G)) (amoChoicesFixed choices))
          let subLen := (holeSubSpace ((List.finRange n).map (holeOpts n G))
            (amoChoicesFixed choices)).length
          have hmul : (cnt * 2 ^ amoEDepth n k' s₀ d) *
              2 ^ ((ceilLog2 n + 11) * js.length) ≤
              subLen * 2 ^ ((ceilLog2 n + 11) * js.length) := by
            calc (cnt * 2 ^ amoEDepth n k' s₀ d) * 2 ^ ((ceilLog2 n + 11) * js.length)
                = cnt * (2 ^ amoEDepth n k' s₀ d * 2 ^ ((ceilLog2 n + 11) * js.length)) := by
                    ring
              _ ≤ cnt * 2 ^ amoEDepth n k' s₀ (d + 1) :=
                    Nat.mul_le_mul_left cnt hpow_le
              _ ≤ 2 ^ ((ceilLog2 n + 11) * js.length) * subLen := hsh
              _ = subLen * 2 ^ ((ceilLog2 n + 11) * js.length) := by ring
          exact Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos Nat.zero_lt_two)

/-- Canonical AMO `k'`-DNF switching node for a `k'`-DNF `F` over `relWPHPCNF (2 * n) r n`. -/
def amoSwitchNodeOf {n r : Nat} (hn0 : 0 < n) (hr : 2 * n ≤ r) (G : SparseWPHPGraph n)
    (k' s₀ : Nat) (F : ResKDNF (relVarCount (2 * n) r n)) : AMOSwitchNode n :=
  amoBuildNode n hn0 G k' s₀ k' 0 (amoCleanApply n hn0 G [] (substDNF (relCollapseSubst hr) F)) []

/-- Decision tree on `relVarCount (2 * n) r n` produced by the AMO switching lemma. -/
def amoSwitchDT {n r : Nat} (hn0 : 0 < n) (hr : 2 * n ≤ r) (G : SparseWPHPGraph n)
    (k' s₀ : Nat) (F : ResKDNF (relVarCount (2 * n) r n)) : ResKDT (relVarCount (2 * n) r n) :=
  amoLiftDT hn0 hr (amoSwitchNodeOf hn0 hr G k' s₀ F).toDT

/-- Failure predicate of the AMO switching lemma on `holeSpace n G`. -/
def amoSwitchFail {n r : Nat} (hn0 : 0 < n) (hr : 2 * n ≤ r) (G : SparseWPHPGraph n)
    (k' s₀ : Nat) (F : ResKDNF (relVarCount (2 * n) r n)) :
    List (Option (Fin (2 * n))) → Bool :=
  (amoSwitchNodeOf hn0 hr G k' s₀ F).failPred

/-- **AMO `k`-DNF Switching Lemma (`amo_kdNf_switching_lemma`, exact finite counting):**
For every `n ≥ 2 ^ 20`, every `r ≥ 2 * n`, every `G : SparseWPHPGraph n`, every
`1 ≤ k' < 2 * krD n`, every `s₀ : Nat`, and every `k'`-DNF `F : ResKDNF (relVarCount (2 * n) r n)`,
the fraction of hole-matching outcomes `u ∈ holeSpace n G` on which `amoSwitchDT` fails is at most
`2 ^ (-(s₀ + 8))`:
`krCountTrue (amoSwitchFail ...) (holeSpace n G) * 2 ^ (s₀ + 8) ≤ (holeSpace n G).length`. -/
theorem amo_kdNf_switching_lemma {n r : Nat} (hn : 2 ^ 20 ≤ n) (hr : 2 * n ≤ r)
    (G : SparseWPHPGraph n) (k' s₀ : Nat) (hk1 : 1 ≤ k') (hk_lt : k' < 2 * krD n)
    (F : ResKDNF (relVarCount (2 * n) r n)) (hF : isKDNF k' F = true) :
    krCountTrue (amoSwitchFail (by omega) hr G k' s₀ F) (holeSpace n G) * 2 ^ (s₀ + 8) ≤
      (holeSpace n G).length := by
  have hkd : ∀ t ∈ substDNF (relCollapseSubst hr) F, t.length ≤ k' :=
    isKDNF_eq_true_iff.mp (isKDNF_substDNF (relCollapseSubst hr) hF)
  have hfc := amoBuildNode_fail_count hn G k' s₀ hk1 hk_lt k' 0
    (amoCleanApply n (by omega) G [] (substDNF (relCollapseSubst hr) F)) []
    (fun t ht => mem_amoCleanApply_props (by omega) G [] _ hkd ht)
  have hnone : amoChoicesFixed ([] : List (Fin n × Option (Fin (2 * n)))) = fun _ => none := rfl
  rw [hnone, holeSubSpace_none] at hfc
  have hE0 : amoEDepth n k' s₀ 0 = s₀ + 8 := by dsimp only [amoEDepth]; ring
  rw [hE0] at hfc
  exact hfc

/-- Height bound and active-hole query property of `amoSwitchDT`. -/
theorem amo_kdNf_switching_height_le {n r : Nat} (hn0 : 0 < n) (hr : 2 * n ≤ r)
    (G : SparseWPHPGraph n) (k' s₀ : Nat) (F : ResKDNF (relVarCount (2 * n) r n))
    (hF : isKDNF k' F = true) :
    (amoSwitchDT hn0 hr G k' s₀ F).height ≤ amoHeightBound n k' s₀ ∧
    DTQueriesActiveHole (amoSwitchDT hn0 hr G k' s₀ F) := by
  have hkd : ∀ t ∈ substDNF (relCollapseSubst hr) F, t.length ≤ k' :=
    isKDNF_eq_true_iff.mp (isKDNF_substDNF (relCollapseSubst hr) hF)
  refine ⟨?_, amoLiftDT_queries_active hn0 hr _⟩
  dsimp only [amoSwitchDT, amoSwitchNodeOf, amoHeightBound]
  rw [amoLiftDT_height]
  exact amoBuildNode_height_le n hn0 G k' s₀ k' 0 _ []
    (fun t ht => (mem_amoCleanApply_props hn0 G [] _ hkd ht).2.2.1)

/-- Semantic evaluation of `amoSwitchDT` on every non-failing `u ∈ holeSpace n G` and every
hole-injective assignment `a` on `relVarCount (2 * n) r n`. -/
theorem amo_kdNf_switching_eval {n r : Nat} (hn0 : 0 < n) (hr : 2 * n ≤ r)
    (G : SparseWPHPGraph n) (k' s₀ : Nat) (hk_lt : k' < 2 * krD n)
    (F : ResKDNF (relVarCount (2 * n) r n)) (hF : isKDNF k' F = true)
    {u : List (Option (Fin (2 * n)))} (hu : u ∈ holeSpace n G)
    (hok : amoSwitchFail hn0 hr G k' s₀ F u = false)
    (a : Assignment (relVarCount (2 * n) r n)) (ha : RelHoleInjective n r hn0 hr a) :
    (amoSwitchDT hn0 hr G k' s₀ F).eval (patchAssign (amoHoleRes n r hn0 hr G u) a) =
      (applyResDNF (amoHoleRes n r hn0 hr G u) F).eval a := by
  dsimp only [amoSwitchDT, amoSwitchNodeOf]
  rw [amoLiftDT_eval, projWphpAssign_patchAssign_amoHoleRes, applyResDNF_amoHoleRes_eval]
  let a' := patchAssign (holeRes n hn0 G u) (projWphpAssign hn0 hr a)
  have ha'_inj : HoleInjective n a' := amoPatchAssign_holeRes_inj hn0 G u _ ha
  have huma' := amoUMatchesAssign_patchAssign_mem hn0 G hu (projWphpAssign hn0 hr a)
  have hag' : AMOAgreeChoices hn0 G [] a' := ⟨huma'.1, fun _ h => by cases h⟩
  have hkd : ∀ t ∈ substDNF (relCollapseSubst hr) F, t.length ≤ k' :=
    isKDNF_eq_true_iff.mp (isKDNF_substDNF (relCollapseSubst hr) hF)
  have hFclean : ∀ t ∈ amoCleanApply n hn0 G [] (substDNF (relCollapseSubst hr) F),
      t.Nodup ∧ isNonTautClause t = true ∧ t.length ≤ k' ∧
      amoPosHoleClash n hn0 t = false ∧
      ∀ l ∈ t, G.adj (decodeWphpPigeon hn0 l.var) (decodeWphpHole hn0 l.var) = true := by
    intro t ht
    have hp := mem_amoCleanApply_props hn0 G [] _ hkd ht
    exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, fun l hl => (hp.2.2.2.2 l hl).1⟩
  have hev := amoBuildNode_eval hn0 G k' s₀ hk_lt k' 0 _ [] u a' (Nat.le_refl k')
    hFclean hok ha'_inj hag' huma'
  rw [hev, amoCleanApply_eval hn0 G [] _ ha'_inj hag', applyResDNF_eval]

/-! ## Section 3: AMO `Res(k)`-to-Shallow-Decision-Tree & Narrow-`DAGRes` Simulation -/

/-- **AMO `Res(k)`-to-Shallow-Decision-Tree Simulation (`amo_resK_to_shallow_tree`):**
For every `n ≥ 2 ^ 20`, every `r ≥ 2 * n`, every `G : SparseWPHPGraph n`, every `k` with
`max k 1 < 2 * krD n`, and every `Res(k)` refutation `π : ResKProof k (relWPHPCNF (2 * n) r n)`
with `π.lineCount ≤ 2 ^ s₀`, there exists a single surviving `GoodHoleOutcome G u` restriction
`amoHoleRes n r hn0 hr G u` converting every line `s.dnf` (`s ∈ π.steps`) into a shallow decision
tree `T : ResKDT (relVarCount (2 * n) r n)` of height `≤ amoHeightBound n (max k 1) s₀` querying
only active resting-hole variables. -/
theorem amo_resK_to_shallow_tree {n r k s₀ : Nat} (hn : 2 ^ 20 ≤ n) (hr : 2 * n ≤ r)
    (G : SparseWPHPGraph n) (hk_lt : max k 1 < 2 * krD n)
    (π : ResKProof k (relWPHPCNF (2 * n) r n)) (hlen_le : π.lineCount ≤ 2 ^ s₀) :
    ∃ u ∈ holeSpace n G, GoodHoleOutcome G u ∧
      ∀ s ∈ π.steps, ∃ T : ResKDT (relVarCount (2 * n) r n),
        T.height ≤ amoHeightBound n (max k 1) s₀ ∧
        DTQueriesActiveHole T ∧
        ∀ a : Assignment (relVarCount (2 * n) r n), RelHoleInjective n r (by omega) hr a →
          T.eval (patchAssign (amoHoleRes n r (by omega) hr G u) a) =
            (applyResDNF (amoHoleRes n r (by omega) hr G u) s.dnf).eval a := by
  let k₁ := max k 1
  have hk1 : 1 ≤ k₁ := Nat.le_max_right k 1
  have hn0 : 0 < n := by omega
  let P_extra : List (Option (Fin (2 * n))) → Bool := fun u =>
    π.steps.any fun s => amoSwitchFail hn0 hr G k₁ s₀ s.dnf u
  have h_extra : 8 * krCountTrue P_extra (holeSpace n G) ≤ (krQ0 n) ^ n := by
    have hany := krCountTrue_any_le_sumMap
      (fun s u => amoSwitchFail hn0 hr G k₁ s₀ s.dnf u) π.steps (holeSpace n G)
    have hstep : ∀ s ∈ π.steps,
        krCountTrue (amoSwitchFail hn0 hr G k₁ s₀ s.dnf) (holeSpace n G) * 2 ^ (s₀ + 8) ≤
          (holeSpace n G).length := fun s hs =>
      amo_kdNf_switching_lemma hn hr G k₁ s₀ hk1 hk_lt s.dnf
        (isKDNF_mono (Nat.le_max_left k 1) (π.step_isKDNF hs))
    have hsum_bd : krCountTrue P_extra (holeSpace n G) * 2 ^ (s₀ + 8) ≤
        π.steps.length * (holeSpace n G).length := by
      calc krCountTrue P_extra (holeSpace n G) * 2 ^ (s₀ + 8)
          ≤ krSumMap _ π.steps * 2 ^ (s₀ + 8) := Nat.mul_le_mul_right _ hany
        _ = 2 ^ (s₀ + 8) * krSumMap _ π.steps := Nat.mul_comm _ _
        _ = krSumMap (fun s => 2 ^ (s₀ + 8) * krCountTrue _ _) π.steps := kr_mul_sumMap _ _ _
        _ = krSumMap (fun s => krCountTrue _ _ * 2 ^ (s₀ + 8)) π.steps := by
              congr 1; funext s; ring
        _ ≤ krSumMap (fun _ => (holeSpace n G).length) π.steps := krSumMap_le_sumMap _ hstep
        _ = π.steps.length * (holeSpace n G).length := krSumMap_const _ _
    have h8len : 8 * π.steps.length ≤ 2 ^ (s₀ + 8) := by
      calc 8 * π.steps.length ≤ 8 * 2 ^ s₀ := Nat.mul_le_mul_left 8 hlen_le
        _ = 2 ^ 3 * 2 ^ s₀ := by ring
        _ = 2 ^ (s₀ + 3) := by rw [← Nat.pow_add]; congr 1; omega
        _ ≤ 2 ^ (s₀ + 8) := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
    have hmul : (8 * krCountTrue P_extra (holeSpace n G)) * 2 ^ (s₀ + 8) ≤
        (holeSpace n G).length * 2 ^ (s₀ + 8) := by
      calc (8 * krCountTrue P_extra (holeSpace n G)) * 2 ^ (s₀ + 8)
          = 8 * (krCountTrue P_extra (holeSpace n G) * 2 ^ (s₀ + 8)) := by ring
        _ ≤ 8 * (π.steps.length * (holeSpace n G).length) := Nat.mul_le_mul_left 8 hsum_bd
        _ = (8 * π.steps.length) * (holeSpace n G).length := by ring
        _ ≤ 2 ^ (s₀ + 8) * (holeSpace n G).length := Nat.mul_le_mul_right _ h8len
        _ = (holeSpace n G).length * 2 ^ (s₀ + 8) := by ring
    rw [← holeSpace_length hn G]
    exact Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos Nat.zero_lt_two)
  obtain ⟨u, hu_mem, hGood, hu_ok⟩ := exists_good_hole_and_switch_aux hn G P_extra h_extra
  refine ⟨u, hu_mem, hGood, fun s hs => ?_⟩
  have hkd := isKDNF_mono (Nat.le_max_left k 1) (π.step_isKDNF hs)
  have hfail : amoSwitchFail hn0 hr G k₁ s₀ s.dnf u = false := by
    by_contra hnt
    have ht : amoSwitchFail hn0 hr G k₁ s₀ s.dnf u = true := Bool.eq_true_of_not_eq_false hnt
    have hpt : P_extra u = true := List.any_eq_true.mpr ⟨s, hs, ht⟩
    rw [hpt] at hu_ok; cases hu_ok
  have ⟨hh, hq⟩ := amo_kdNf_switching_height_le hn0 hr G k₁ s₀ s.dnf hkd
  exact ⟨amoSwitchDT hn0 hr G k₁ s₀ s.dnf, hh, hq,
    amo_kdNf_switching_eval hn0 hr G k₁ s₀ hk_lt s.dnf hkd hu_mem hfail⟩

/-- **AMO `Res(k)`-to-Narrow-`DAGRes` Simulation (`amo_resK_to_narrow_dagRes`):**
Any `Res(k)` refutation `π : ResKProof k (relWPHPCNF (2 * n) r n)` (`n ≥ 2 ^ 20`, `2 * n ≤ r`,
`max k 1 < 2 * krD n`) with `π.lineCount ≤ 2 ^ s₀` collapses under a single surviving
`GoodHoleOutcome G u` restriction into a general `DAGResProof` of
`applyResCNF (holeRes n hn0 G u) (wphpSurplusCNF (2 * n) n)` of width at most
`3 * max (2 * krD n) (amoHeightBound n (max k 1) (s₀ + 1))`. -/
theorem amo_resK_to_narrow_dagRes {n r k s₀ : Nat} (hn : 2 ^ 20 ≤ n) (hr : 2 * n ≤ r)
    (G : SparseWPHPGraph n) (hk_lt : max k 1 < 2 * krD n)
    (π : ResKProof k (relWPHPCNF (2 * n) r n)) (hlen_le : π.lineCount ≤ 2 ^ s₀) :
    ∃ u ∈ holeSpace n G, GoodHoleOutcome G u ∧
      ∃ δ : DAGResProof (applyResCNF (holeRes n (by omega) G u) (wphpSurplusCNF (2 * n) n)),
        δ.width ≤ 3 * max (2 * krD n) (amoHeightBound n (max k 1) (s₀ + 1)) := by
  have hn0 : 0 < n := by omega
  let k₁ := max k 1
  have hk1 : 1 ≤ k₁ := Nat.le_max_right k 1
  let colRes := relWPHP_resK_collapse_to_wphp (by omega : 0 < 2 * n) hr π
  let piw := colRes.1
  have hline_w : piw.lineCount = 2 * π.lineCount := colRes.2.1
  let pi1 := resK_embed_le (Nat.le_max_left k 1) piw
  have hline_1 : pi1.steps.length ≤ 2 ^ (s₀ + 1) := by
    have h1 : pi1.steps.length = piw.lineCount := rfl
    rw [h1, hline_w, Nat.pow_succ, Nat.mul_comm (2 ^ s₀) 2]
    exact Nat.mul_le_mul_left 2 hlen_le
  let P_extra : List (Option (Fin (2 * n))) → Bool := fun u =>
    pi1.steps.any fun s =>
      (amoBuildNode n hn0 G k₁ (s₀ + 1) k₁ 0 (amoCleanApply n hn0 G [] s.dnf) []).failPred u
  have h_extra : 8 * krCountTrue P_extra (holeSpace n G) ≤ (krQ0 n) ^ n := by
    have hany := krCountTrue_any_le_sumMap
      (fun s u => (amoBuildNode n hn0 G k₁ (s₀ + 1) k₁ 0 (amoCleanApply n hn0 G [] s.dnf) []).failPred u)
      pi1.steps (holeSpace n G)
    have hstep : ∀ s ∈ pi1.steps,
        krCountTrue (fun u =>
          (amoBuildNode n hn0 G k₁ (s₀ + 1) k₁ 0 (amoCleanApply n hn0 G [] s.dnf) []).failPred u)
          (holeSpace n G) * 2 ^ (s₀ + 1 + 8) ≤ (holeSpace n G).length := by
      intro s hs
      have hkd : ∀ t ∈ s.dnf, t.length ≤ k₁ := isKDNF_eq_true_iff.mp (pi1.step_isKDNF hs)
      have hfc := amoBuildNode_fail_count hn G k₁ (s₀ + 1) hk1 hk_lt k₁ 0
        (amoCleanApply n hn0 G [] s.dnf) []
        (fun t ht => mem_amoCleanApply_props hn0 G [] s.dnf hkd ht)
      have hnone : amoChoicesFixed ([] : List (Fin n × Option (Fin (2 * n)))) = fun _ => none := rfl
      rw [hnone, holeSubSpace_none] at hfc
      have hE0 : amoEDepth n k₁ (s₀ + 1) 0 = s₀ + 1 + 8 := by dsimp only [amoEDepth]; ring
      rw [hE0] at hfc
      exact hfc
    have hsum_bd : krCountTrue P_extra (holeSpace n G) * 2 ^ (s₀ + 1 + 8) ≤
        pi1.steps.length * (holeSpace n G).length := by
      calc krCountTrue P_extra (holeSpace n G) * 2 ^ (s₀ + 1 + 8)
          ≤ krSumMap _ pi1.steps * 2 ^ (s₀ + 1 + 8) := Nat.mul_le_mul_right _ hany
        _ = 2 ^ (s₀ + 1 + 8) * krSumMap _ pi1.steps := Nat.mul_comm _ _
        _ = krSumMap (fun s => 2 ^ (s₀ + 1 + 8) * krCountTrue _ _) pi1.steps := kr_mul_sumMap _ _ _
        _ = krSumMap (fun s => krCountTrue _ _ * 2 ^ (s₀ + 1 + 8)) pi1.steps := by
              congr 1; funext s; ring
        _ ≤ krSumMap (fun _ => (holeSpace n G).length) pi1.steps := krSumMap_le_sumMap _ hstep
        _ = pi1.steps.length * (holeSpace n G).length := krSumMap_const _ _
    have h8len : 8 * pi1.steps.length ≤ 2 ^ (s₀ + 1 + 8) := by
      calc 8 * pi1.steps.length ≤ 8 * 2 ^ (s₀ + 1) := Nat.mul_le_mul_left 8 hline_1
        _ = 2 ^ 3 * 2 ^ (s₀ + 1) := by ring
        _ = 2 ^ (s₀ + 4) := by rw [← Nat.pow_add]; congr 1; omega
        _ ≤ 2 ^ (s₀ + 1 + 8) := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
    have hmul : (8 * krCountTrue P_extra (holeSpace n G)) * 2 ^ (s₀ + 1 + 8) ≤
        (holeSpace n G).length * 2 ^ (s₀ + 1 + 8) := by
      calc (8 * krCountTrue P_extra (holeSpace n G)) * 2 ^ (s₀ + 1 + 8)
          = 8 * (krCountTrue P_extra (holeSpace n G) * 2 ^ (s₀ + 1 + 8)) := by ring
        _ ≤ 8 * (pi1.steps.length * (holeSpace n G).length) := Nat.mul_le_mul_left 8 hsum_bd
        _ = (8 * pi1.steps.length) * (holeSpace n G).length := by ring
        _ ≤ 2 ^ (s₀ + 1 + 8) * (holeSpace n G).length := Nat.mul_le_mul_right _ h8len
        _ = (holeSpace n G).length * 2 ^ (s₀ + 1 + 8) := by ring
    rw [← holeSpace_length hn G]
    exact Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos Nat.zero_lt_two)
  obtain ⟨u, hu_mem, hGood, hu_ok⟩ := exists_good_hole_and_switch_aux hn G P_extra h_extra
  have hDT : ∀ s ∈ pi1.steps, ∃ T : ResKDT (2 * n * n),
      T.height ≤ amoHeightBound n k₁ (s₀ + 1) ∧
      ∀ a : Assignment (2 * n * n), HoleInjective n a →
        T.eval (patchAssign (holeRes n hn0 G u) a) =
          (applyResDNF (holeRes n hn0 G u) s.dnf).eval a := by
    intro s hs
    let F := amoCleanApply n hn0 G [] s.dnf
    let T := (amoBuildNode n hn0 G k₁ (s₀ + 1) k₁ 0 F []).toDT
    have hkd : ∀ t ∈ s.dnf, t.length ≤ k₁ := isKDNF_eq_true_iff.mp (pi1.step_isKDNF hs)
    have hF : ∀ t ∈ F, t.Nodup ∧ isNonTautClause t = true ∧ t.length ≤ k₁ ∧
        amoPosHoleClash n hn0 t = false ∧
        ∀ l ∈ t, G.adj (decodeWphpPigeon hn0 l.var) (decodeWphpHole hn0 l.var) = true := by
      intro t ht
      have hp := mem_amoCleanApply_props hn0 G [] s.dnf hkd ht
      exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, fun l hl => (hp.2.2.2.2 l hl).1⟩
    have hfail : (amoBuildNode n hn0 G k₁ (s₀ + 1) k₁ 0 F []).failPred u = false := by
      by_contra hnt
      have ht : (amoBuildNode n hn0 G k₁ (s₀ + 1) k₁ 0 F []).failPred u = true :=
        Bool.eq_true_of_not_eq_false hnt
      have hpt : P_extra u = true := List.any_eq_true.mpr ⟨s, hs, ht⟩
      rw [hpt] at hu_ok; cases hu_ok
    refine ⟨T, amoBuildNode_height_le n hn0 G k₁ (s₀ + 1) k₁ 0 F [] (fun t ht => (hF t ht).2.2.1),
      fun a ha_inj => ?_⟩
    let a' := patchAssign (holeRes n hn0 G u) a
    have ha'_inj : HoleInjective n a' := amoPatchAssign_holeRes_inj hn0 G u a ha_inj
    have huma' := amoUMatchesAssign_patchAssign_mem hn0 G hu_mem a
    have hag' : AMOAgreeChoices hn0 G [] a' := ⟨huma'.1, fun _ hm => by cases hm⟩
    have hev := amoBuildNode_eval hn0 G k₁ (s₀ + 1) hk_lt k₁ 0 F [] u a' (Nat.le_refl k₁)
      hF hfail ha'_inj hag' huma'
    rw [hev, amoCleanApply_eval hn0 G [] s.dnf ha'_inj hag', applyResDNF_eval]
  obtain ⟨δ, hδ⟩ := wphp_injDt_height_to_dagRes_width hn G hGood.1 pi1
    (amoHeightBound n k₁ (s₀ + 1)) hDT
  exact ⟨u, hu_mem, hGood, δ, hδ⟩

end PNP.AMORelWPHPSwitching
