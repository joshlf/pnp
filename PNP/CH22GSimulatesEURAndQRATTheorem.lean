/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CH22GSimulatesQRATUCore

/-!
# Chew–Heule (`CH '22`) Resolution-Path Independence, `EUR`, and Full `QRAT ≤_p G` (`Thms 3–5`)

This module extends `PNP.CH22GSimulatesQRATUCore` with the Section 5 and Section 6 results of
Leroy Chew and Marijn J. H. Heule, *Relating Existing Powerful Proof Systems for QBF*, SAT 2022,
LIPIcs Vol. 236 (`doi:10.4230/LIPIcs.SAT.2022.10`) and ECCC TR20-159:

1. **`[CH22-E1]` Counterexamples & `Theorem 3` (Resolution-Path Independence in `G`):**
   - Formalizes `th3_line697_counterexample` refuting the published `D' = D^1` identity and
     `th3_unrestricted_prefix_counterexample` showing `S`-compatibility of `P₂` is necessary.
   - Proves `fullG_resPath_independence` (`Π₂ (C(ϕ, χ₁, S)), Π₂ (ϕ \ χ₁) ⊢ Π₂ ϕ` in `FullGProof`)
     using monotone `D^1 ⊢ D'`, symmetric `D^2 ⊢ D'`, and `[D^1, D^2] ⊢ [D']` on `ϕ₁ ∩ ϕ₂`.
2. **`Lemma 17(A, B, C)` & `Theorem 4` (Extended Universal Reduction `EUR` Simulation):**
   - Proves `fullG_lemma17A`, `fullG_lemma17B` (via `[CH22-E7]` `fullG_all_witness_qbf` and
     `[CH22-P2-C1]` double-negation congruence), `fullG_lemma17C`, and `fullG_theorem4_eur`.
3. **Strict `EUR` vs `UR` / `QRATU` Witness & `Theorem 5` (`FullQRAT (+ EUR) ≤_p FullGProof`):**
   - Exhibits a computable 5-variable 6-clause false QBF witness separating `EUR` from `UR` and
     `QRATU`, and establishes `fullG_theorem5_refute`, `fullG_theorem5_true`,
     `extQRAT_p_simulated_by_fullG`, `paddedQRAT_p_simulated_by_fullG`,
     `qrat_p_simulated_by_fullG`, and soundness via `gDagProof_sound`.
-/

set_option autoImplicit false

namespace PNP.CH22QRAT

open PNP.QBFProofComplexityCore
open PNP.QuantifiedRATProofSystemCore
open PNP.QuantifiedFregeG

/-! ## Section 1: `[CH22-E1]` Counterexamples and Resolution-Path Independence (`Theorem 3`) -/

/-- Polarity-aware clause combination formula for variable `x` under literal sets `(L₁, L₂)` and
split free variables `(x₁, x₂)` (`SAT 2022` §5.1). -/
def combVarForm (L₁ L₂ : List QLit) (x x₁ x₂ : Nat) : QForm :=
  if decide (⟨x, true⟩ ∈ L₁) && decide (⟨x, true⟩ ∈ L₂) then
    .or (.fvar x₁) (.fvar x₂)
  else if decide (⟨x, false⟩ ∈ L₁) && decide (⟨x, false⟩ ∈ L₂) then
    .and (.fvar x₁) (.fvar x₂)
  else if decide (⟨x, true⟩ ∈ L₂) || decide (⟨x, false⟩ ∈ L₂) then
    .fvar x₂
  else
    .fvar x₁

/-- **`[CH22-E1]` Computable Counterexample Refuting Published `Thm 3` Claim `D' = D^1`:**
on `ϕ = [[1, 2], [-1, 2]]`, `χ₁ = [[1, 2]]`, `S = {2}`, clause `C₁ = [1, 2]` lies in `ϕ₁ \ ϕ₂` yet
has `⟨2, true⟩ ∈ L₁ ∩ L₂` (`⟨2, false⟩ ∉ L₂`), so `combVarForm` maps `2` to `2¹ ∨ 2² ≠ 2¹`. -/
theorem th3_line697_counterexample :
    let C₁ : QClause := [⟨1, true⟩, ⟨2, true⟩]
    let D₂ : QClause := [⟨1, false⟩, ⟨2, true⟩]
    let ϕ : List QClause := [C₁, D₂]
    let χ₁ : List QClause := [C₁]
    let S : Nat → Bool := fun v => v == 2
    let ϕ₁ := resPathClauses ϕ χ₁ S
    let χ₂ := ϕ.filter fun D => !decide (D ∈ ϕ₁)
    let ϕ₂ := resPathClauses ϕ χ₂ S
    let L₁ := resPathLits ϕ χ₁ S
    let L₂ := resPathLits ϕ χ₂ S
    C₁ ∈ ϕ₁ ∧ C₁ ∉ ϕ₂ ∧ ⟨2, true⟩ ∈ C₁ ∧ ⟨2, true⟩ ∈ L₁ ∧ ⟨2, true⟩ ∈ L₂ ∧
      qlitNeg ⟨2, true⟩ ∉ L₂ ∧
      combVarForm L₁ L₂ 2 12 22 = .or (.fvar 12) (.fvar 22) := by
  decide

/-- **`[CH22-E1]` Unbounded-`P₂` Necessity Counterexample:** when an existential variable `1` in
`P` violates `S 1 = true`, `Π (ϕ₁), Π (ϕ \ χ₁) ⊢ Π ϕ` fails semantically (`SeqValid` is `False`). -/
theorem th3_unrestricted_prefix_counterexample :
    let P : Prefix := [(.exist, 1)]
    let ϕ : List QClause := [[⟨1, true⟩], [⟨1, false⟩]]
    let χ₁ : List QClause := [[⟨1, true⟩]]
    let S : Nat → Bool := fun _ => false
    ¬ SeqValid
        [wrapPrefix P (matrixToQForm (resPathClauses ϕ χ₁ S)),
         wrapPrefix P (matrixToQForm (ϕ.filter fun D => !decide (D ∈ χ₁)))]
        [wrapPrefix P (matrixToQForm ϕ)] := by
  intro P ϕ χ₁ S hval
  have hspec := hval (fun _ => false) fun γ hγ => by
    rcases List.mem_cons.mp hγ with rfl | hγ'
    · decide
    · rw [List.mem_singleton.mp hγ']
      decide
  obtain ⟨δ, hδ, hev⟩ := hspec
  rw [List.mem_singleton.mp hδ] at hev
  have hf : qEval (fun _ => false) (wrapPrefix P (matrixToQForm ϕ)) = false := by decide
  rw [hf] at hev
  cases hev

/-- Simultaneous free-variable substitution on `QForm` replacing every `.fvar v` by `σ v`. -/
def substFVarSim (σ : Nat → QForm) : QForm → QForm
  | .bot => .bot
  | .top => .top
  | .bvar k => .bvar k
  | .fvar v => σ v
  | .neg φ => .neg (substFVarSim σ φ)
  | .and φ ψ => .and (substFVarSim σ φ) (substFVarSim σ ψ)
  | .or φ ψ => .or (substFVarSim σ φ) (substFVarSim σ ψ)
  | .imp φ ψ => .imp (substFVarSim σ φ) (substFVarSim σ ψ)
  | .ex body => .ex (substFVarSim σ body)
  | .all body => .all (substFVarSim σ body)

/-- `substFVarSim` preserves quantifier-freeness when every image `σ v` is quantifier-free. -/
theorem isQFree_substFVarSim {σ : Nat → QForm} (hσ : ∀ v, IsQFree (σ v) = true) :
    ∀ φ : QForm, IsQFree φ = true → IsQFree (substFVarSim σ φ) = true
  | .bot, _ | .top, _ => rfl
  | .bvar _, h => by simp [IsQFree, noQuant, lcQ] at h ⊢
  | .fvar v, _ => hσ v
  | .neg φ, h => by
      simp only [substFVarSim, IsQFree, noQuant, lcQ, Bool.and_eq_true] at h ⊢
      have ih := isQFree_substFVarSim hσ φ ((Bool.and_eq_true _ _).mpr ⟨h.1, h.2⟩)
      simp only [IsQFree, Bool.and_eq_true] at ih
      exact ih
  | .and φ ψ, h | .or φ ψ, h | .imp φ ψ, h => by
      simp only [substFVarSim, IsQFree, noQuant, lcQ, Bool.and_eq_true] at h ⊢
      have ih1 := isQFree_substFVarSim hσ φ ((Bool.and_eq_true _ _).mpr ⟨h.1.1, h.2.1⟩)
      have ih2 := isQFree_substFVarSim hσ ψ ((Bool.and_eq_true _ _).mpr ⟨h.1.2, h.2.2⟩)
      simp only [IsQFree, Bool.and_eq_true] at ih1 ih2
      exact ⟨⟨ih1.1, ih2.1⟩, ⟨ih1.2, ih2.2⟩⟩
  | .ex _, h | .all _, h => by simp [IsQFree, noQuant] at h

/-- `substFVarSim` preserves local closure `lcQ k` when every image `σ v` satisfies `lcQ 0`. -/
theorem lcQ_substFVarSim {σ : Nat → QForm} (hσ : ∀ v, lcQ 0 (σ v) = true) :
    ∀ (k : Nat) (φ : QForm), lcQ k φ = true → lcQ k (substFVarSim σ φ) = true
  | _, .bot, h | _, .top, h | _, .bvar _, h => h
  | k, .fvar v, _ => lcQ_mono (Nat.zero_le k) (σ v) (hσ v)
  | k, .neg φ, h => lcQ_substFVarSim hσ k φ h
  | k, .and φ ψ, h | k, .or φ ψ, h | k, .imp φ ψ, h => by
      simp only [substFVarSim, lcQ, Bool.and_eq_true] at h ⊢
      exact ⟨lcQ_substFVarSim hσ k φ h.1, lcQ_substFVarSim hσ k ψ h.2⟩
  | k, .ex body, h | k, .all body, h => lcQ_substFVarSim hσ (k + 1) body h

/-- Extensionality of `substFVarSim` under pointwise-equal substitutions. -/
theorem substFVarSim_congr {σ₁ σ₂ : Nat → QForm} (h : ∀ v, σ₁ v = σ₂ v) :
    ∀ φ : QForm, substFVarSim σ₁ φ = substFVarSim σ₂ φ
  | .bot | .top | .bvar _ => rfl
  | .fvar v => h v
  | .neg φ => congrArg QForm.neg (substFVarSim_congr h φ)
  | .and φ ψ => congrArg₂ QForm.and (substFVarSim_congr h φ) (substFVarSim_congr h ψ)
  | .or φ ψ => congrArg₂ QForm.or (substFVarSim_congr h φ) (substFVarSim_congr h ψ)
  | .imp φ ψ => congrArg₂ QForm.imp (substFVarSim_congr h φ) (substFVarSim_congr h ψ)
  | .ex body => congrArg QForm.ex (substFVarSim_congr h body)
  | .all body => congrArg QForm.all (substFVarSim_congr h body)

/-- Identity substitution gives `substFVarSim QForm.fvar φ = φ`. -/
theorem substFVarSim_id : ∀ φ : QForm, substFVarSim QForm.fvar φ = φ
  | .bot | .top | .bvar _ | .fvar _ => rfl
  | .neg φ => congrArg QForm.neg (substFVarSim_id φ)
  | .and φ ψ => congrArg₂ QForm.and (substFVarSim_id φ) (substFVarSim_id ψ)
  | .or φ ψ => congrArg₂ QForm.or (substFVarSim_id φ) (substFVarSim_id ψ)
  | .imp φ ψ => congrArg₂ QForm.imp (substFVarSim_id φ) (substFVarSim_id ψ)
  | .ex body => congrArg QForm.ex (substFVarSim_id body)
  | .all body => congrArg QForm.all (substFVarSim_id body)

/-- `substFVarSim` distributes across `qDisj`. -/
theorem substFVarSim_qDisj (σ : Nat → QForm) :
    ∀ fs : List QForm, substFVarSim σ (qDisj fs) = qDisj (fs.map (substFVarSim σ))
  | [] => rfl
  | f :: fs => by simp only [qDisj, List.map_cons, substFVarSim, substFVarSim_qDisj σ fs]

/-- `substFVarSim` distributes across `qConj`. -/
theorem substFVarSim_qConj (σ : Nat → QForm) :
    ∀ fs : List QForm, substFVarSim σ (qConj fs) = qConj (fs.map (substFVarSim σ))
  | [] => rfl
  | f :: fs => by simp only [qConj, List.map_cons, substFVarSim, substFVarSim_qConj σ fs]

/-- `substFVarSim` distributes across `qclauseToQForm`. -/
theorem substFVarSim_qclauseToQForm (σ : Nat → QForm) (c : QClause) :
    substFVarSim σ (qclauseToQForm c) =
      qDisj (c.map fun k => substFVarSim σ (qlitToQForm k)) := by
  rw [qclauseToQForm, substFVarSim_qDisj, List.map_map]; rfl

/-- `substFVarSim` distributes across `matrixToQForm`. -/
theorem substFVarSim_matrixToQForm (σ : Nat → QForm) (M : List QClause) :
    substFVarSim σ (matrixToQForm M) =
      qConj (M.map fun c => substFVarSim σ (qclauseToQForm c)) := by
  rw [matrixToQForm, substFVarSim_qConj, List.map_map]; rfl

/-- Size bound for `substFVarSim σ` when every `σ v` has `qSize (σ v) ≤ K` with `1 ≤ K`. -/
theorem qSize_substFVarSim_le {σ : Nat → QForm} {K : Nat} (hK : ∀ v, qSize (σ v) ≤ K)
    (hK1 : 1 ≤ K) : ∀ φ : QForm, qSize (substFVarSim σ φ) ≤ K * qSize φ
  | .bot | .top | .bvar _ => by simp [substFVarSim, qSize]; exact hK1
  | .fvar v => by simpa [substFVarSim, qSize] using hK v
  | .neg φ | .ex φ | .all φ => by
      have ih := qSize_substFVarSim_le hK hK1 φ
      simp only [substFVarSim, qSize, Nat.mul_add, Nat.mul_one]; omega
  | .and φ ψ | .or φ ψ | .imp φ ψ => by
      have ih1 := qSize_substFVarSim_le hK hK1 φ
      have ih2 := qSize_substFVarSim_le hK hK1 ψ
      simp only [substFVarSim, qSize, Nat.mul_add, Nat.mul_one]; omega

/-- Applying `substOneFVar x W` to `substFVarSim σ φ` updates `σ x` to `W` whenever `σ` never
introduces `x` elsewhere. -/
theorem substOneFVar_substFVarSim {x : Nat} {W : QForm} {σ : Nat → QForm}
    (hx : σ x = .fvar x) (havoid : ∀ v, v ≠ x → usesVarQ x (σ v) = false) :
    ∀ φ : QForm,
      substOneFVar x W (substFVarSim σ φ) =
        substFVarSim (fun v => if v = x then W else σ v) φ
  | .bot | .top | .bvar _ => rfl
  | .fvar v => by
      dsimp only [substFVarSim]
      by_cases hv : v = x
      · subst hv; rw [hx]; simp [substOneFVar, substFVar]
      · simp only [hv, ↓reduceIte]
        exact substOneFVar_eq_self_of_not_usesVarQ (σ v) (havoid v hv)
  | .neg φ => congrArg QForm.neg (substOneFVar_substFVarSim hx havoid φ)
  | .and φ ψ => congrArg₂ QForm.and (substOneFVar_substFVarSim hx havoid φ)
      (substOneFVar_substFVarSim hx havoid ψ)
  | .or φ ψ => congrArg₂ QForm.or (substOneFVar_substFVarSim hx havoid φ)
      (substOneFVar_substFVarSim hx havoid ψ)
  | .imp φ ψ => congrArg₂ QForm.imp (substOneFVar_substFVarSim hx havoid φ)
      (substOneFVar_substFVarSim hx havoid ψ)
  | .ex body => congrArg QForm.ex (substOneFVar_substFVarSim hx havoid body)
  | .all body => congrArg QForm.all (substOneFVar_substFVarSim hx havoid body)

/-- Upper variable index bound for a clause matrix `M`. -/
def maxVarClauses (M : List QClause) : Nat :=
  M.foldr (fun c a => c.foldr (fun k a' => max (k.var + 1) a') a) 0

/-- Upper variable index bound for a prefix `P`. -/
def maxVarPrefix (P : Prefix) : Nat :=
  P.foldr (fun p a => max (p.2 + 1) a) 0

private theorem foldr_clause_le (c : QClause) (b : Nat) :
    b ≤ c.foldr (fun l b' => max (l.var + 1) b') b := by
  induction c with
  | nil => exact Nat.le_refl b
  | cons l ls ih => exact Nat.le_trans ih (Nat.le_max_right _ _)

/-- Every literal variable occurring in a clause `c ∈ M` is strictly less than `maxVarClauses M`. -/
theorem lt_maxVarClauses_of_mem {M : List QClause} {c : QClause} {k : QLit}
    (hc : c ∈ M) (hk : k ∈ c) : k.var < maxVarClauses M := by
  have hk_lt : ∀ (d : QClause) (b : Nat), k ∈ d →
      k.var < d.foldr (fun l b' => max (l.var + 1) b') b := by
    intro d b hkd
    induction d with
    | nil => cases hkd
    | cons l ls ihl =>
        simp only [List.foldr_cons]
        rcases List.mem_cons.mp hkd with rfl | hls
        · omega
        · exact Nat.lt_of_lt_of_le (ihl hls) (Nat.le_max_right _ _)
  have h1 : ∀ (cs : List QClause) (a : Nat), c ∈ cs →
      k.var < cs.foldr (fun d b => d.foldr (fun l b' => max (l.var + 1) b') b) a := by
    intro cs
    induction cs with
    | nil => intro _ hm; cases hm
    | cons d ds ih =>
        intro a hcd
        simp only [List.foldr_cons]
        rcases List.mem_cons.mp hcd with rfl | hds
        · exact hk_lt c _ hk
        · exact Nat.lt_of_lt_of_le (ih a hds) (foldr_clause_le d _)
  exact h1 M 0 hc

/-- Every variable bound in `P` is strictly less than `maxVarPrefix P`. -/
theorem lt_maxVarPrefix_of_mem : ∀ {P : Prefix} {v : Nat},
    v ∈ prefixVars P → v < maxVarPrefix P
  | [], _, h => by cases h
  | (_, w) :: rest, v, h => by
      simp only [prefixVars, List.map_cons, List.mem_cons] at h
      simp only [maxVarPrefix, List.foldr_cons]
      rcases h with rfl | hm
      · omega
      · exact Nat.lt_of_lt_of_le (lt_maxVarPrefix_of_mem hm) (Nat.le_max_right _ _)

private theorem usesVarQ_qDisj_false_local {u : Nat} : ∀ fs : List QForm,
    (∀ f ∈ fs, usesVarQ u f = false) → usesVarQ u (qDisj fs) = false
  | [], _ => rfl
  | f :: fs, h => by
      simp only [qDisj, usesVarQ, Bool.or_eq_false_iff]
      exact ⟨h f List.mem_cons_self, usesVarQ_qDisj_false_local fs fun g hg => h g (List.mem_cons_of_mem _ hg)⟩

/-- Simultaneous substitution avoids free variable `u` in `matrixToQForm M` if every substituted literal image does. -/
theorem usesVarQ_substFVarSim_matrix (M : List QClause) (σ : Nat → QForm) (u : Nat)
    (havoid : ∀ c ∈ M, ∀ k ∈ c, usesVarQ u (σ k.var) = false) :
    usesVarQ u (substFVarSim σ (matrixToQForm M)) = false := by
  rw [substFVarSim_matrixToQForm]
  refine usesVarQ_qConj_false ?_
  intro φ hφ
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hφ
  rw [substFVarSim_qclauseToQForm]
  refine usesVarQ_qDisj_false_local _ ?_
  intro ψ hψ
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hψ
  cases ks : k.sign <;> simp [qlitToQForm, ks, substFVarSim, usesVarQ, havoid c hc k hk]

private theorem usesVarQ_wrapPrefix_false {P : Prefix} {u : Nat} {φ : QForm}
    (huP : u ∉ prefixVars P) (huφ : usesVarQ u φ = false) :
    usesVarQ u (wrapPrefix P φ) = false := by
  rw [usesVarQ_wrapPrefix]
  simp [huP, huφ]

/-- Fresh first split-copy variable `B + 2 * v` assigned deterministically to variable `v`. -/
abbrev resPathVar1 (B v : Nat) : Nat := B + 2 * v

/-- Fresh second split-copy variable `B + 2 * v + 1` assigned deterministically to variable `v`. -/
abbrev resPathVar2 (B v : Nat) : Nat := B + 2 * v + 1

/-- Prefix-indexed substitution `σ₁` sending bound `S`-variables outside `rest` to `resPathVar1 B v`. -/
def resPathSub1 (P₂ : Prefix) (S : Nat → Bool) (B : Nat) (rest : Prefix) (v : Nat) : QForm :=
  if v ∈ prefixVars P₂ ∧ v ∉ prefixVars rest ∧ S v = true then
    .fvar (resPathVar1 B v)
  else .fvar v

/-- Prefix-indexed substitution `σ₂` sending bound `S`-variables outside `rest` to `resPathVar2 B v`. -/
def resPathSub2 (P₂ : Prefix) (S : Nat → Bool) (B : Nat) (rest : Prefix) (v : Nat) : QForm :=
  if v ∈ prefixVars P₂ ∧ v ∉ prefixVars rest ∧ S v = true then
    .fvar (resPathVar2 B v)
  else .fvar v

/-- Prefix-indexed combined substitution sending bound `S`-variables outside `rest` to `combVarForm`. -/
def resPathSubC (L₁ L₂ : List QLit) (P₂ : Prefix) (S : Nat → Bool) (B : Nat) (rest : Prefix)
    (v : Nat) : QForm :=
  if v ∈ prefixVars P₂ ∧ v ∉ prefixVars rest ∧ S v = true then
    combVarForm L₁ L₂ v (resPathVar1 B v) (resPathVar2 B v)
  else .fvar v

private theorem isQFree_combVarForm (L₁ L₂ : List QLit) (x x₁ x₂ : Nat) :
    IsQFree (combVarForm L₁ L₂ x x₁ x₂) = true := by
  unfold combVarForm; split <;> [rfl; split <;> [rfl; split <;> rfl]]

private theorem qSize_combVarForm_le (L₁ L₂ : List QLit) (x x₁ x₂ : Nat) :
    qSize (combVarForm L₁ L₂ x x₁ x₂) ≤ 3 := by
  unfold combVarForm
  split <;> [simp [qSize]; split <;> [simp [qSize]; split <;> simp [qSize]]]

private theorem isQFree_resPathSub1 (P₂ : Prefix) (S : Nat → Bool) (B : Nat) (rest : Prefix) (v : Nat) :
    IsQFree (resPathSub1 P₂ S B rest v) = true := by
  dsimp only [resPathSub1]; split <;> rfl

private theorem isQFree_resPathSub2 (P₂ : Prefix) (S : Nat → Bool) (B : Nat) (rest : Prefix) (v : Nat) :
    IsQFree (resPathSub2 P₂ S B rest v) = true := by
  dsimp only [resPathSub2]; split <;> rfl

private theorem isQFree_resPathSubC (L₁ L₂ : List QLit) (P₂ : Prefix) (S : Nat → Bool)
    (B : Nat) (rest : Prefix) (v : Nat) :
    IsQFree (resPathSubC L₁ L₂ P₂ S B rest v) = true := by
  dsimp only [resPathSubC]; split
  · exact isQFree_combVarForm _ _ _ _ _
  · rfl

private theorem qSize_resPathSub1_le (P₂ : Prefix) (S : Nat → Bool) (B : Nat) (rest : Prefix) (v : Nat) :
    qSize (resPathSub1 P₂ S B rest v) ≤ 3 := by
  dsimp only [resPathSub1]; split <;> simp [qSize]

private theorem qSize_resPathSub2_le (P₂ : Prefix) (S : Nat → Bool) (B : Nat) (rest : Prefix) (v : Nat) :
    qSize (resPathSub2 P₂ S B rest v) ≤ 3 := by
  dsimp only [resPathSub2]; split <;> simp [qSize]

private theorem qSize_resPathSubC_le (L₁ L₂ : List QLit) (P₂ : Prefix) (S : Nat → Bool)
    (B : Nat) (rest : Prefix) (v : Nat) :
    qSize (resPathSubC L₁ L₂ P₂ S B rest v) ≤ 3 := by
  dsimp only [resPathSubC]; split
  · exact qSize_combVarForm_le _ _ _ _ _
  · simp [qSize]

private theorem usesVarQ_combVarForm_eq_false {L₁ L₂ : List QLit} {x x₁ x₂ u : Nat}
    (h1 : u ≠ x₁) (h2 : u ≠ x₂) :
    usesVarQ u (combVarForm L₁ L₂ x x₁ x₂) = false := by
  unfold combVarForm
  split <;> [simp [usesVarQ, h1.symm, h2.symm];
    split <;> [simp [usesVarQ, h1.symm, h2.symm]; split <;> simp [usesVarQ, h1.symm, h2.symm]]]

private theorem usesVarQ_resPathSub1_lt {P₂ : Prefix} {S : Nat → Bool} {B : Nat} (rest : Prefix)
    (hBP : maxVarPrefix P₂ ≤ B) {q : Nat} (hq : q ∈ prefixVars P₂) (v : Nat) (hvq : v ≠ q) :
    usesVarQ q (resPathSub1 P₂ S B rest v) = false := by
  have hlt : q < B := Nat.lt_of_lt_of_le (lt_maxVarPrefix_of_mem hq) hBP
  dsimp only [resPathSub1]; split
  · dsimp only [resPathVar1]; simp only [usesVarQ, decide_eq_false_iff_not]; omega
  · simp only [usesVarQ, decide_eq_false_iff_not]; exact hvq

private theorem usesVarQ_resPathSub2_lt {P₂ : Prefix} {S : Nat → Bool} {B : Nat} (rest : Prefix)
    (hBP : maxVarPrefix P₂ ≤ B) {q : Nat} (hq : q ∈ prefixVars P₂) (v : Nat) (hvq : v ≠ q) :
    usesVarQ q (resPathSub2 P₂ S B rest v) = false := by
  have hlt : q < B := Nat.lt_of_lt_of_le (lt_maxVarPrefix_of_mem hq) hBP
  dsimp only [resPathSub2]; split
  · dsimp only [resPathVar2]; simp only [usesVarQ, decide_eq_false_iff_not]; omega
  · simp only [usesVarQ, decide_eq_false_iff_not]; exact hvq

private theorem usesVarQ_resPathSubC_lt {L₁ L₂ : List QLit} {P₂ : Prefix} {S : Nat → Bool}
    {B : Nat} (rest : Prefix) (hBP : maxVarPrefix P₂ ≤ B) {q : Nat} (hq : q ∈ prefixVars P₂)
    (v : Nat) (hvq : v ≠ q) :
    usesVarQ q (resPathSubC L₁ L₂ P₂ S B rest v) = false := by
  have hlt : q < B := Nat.lt_of_lt_of_le (lt_maxVarPrefix_of_mem hq) hBP
  dsimp only [resPathSubC]; split
  · dsimp only [resPathVar1, resPathVar2]; exact usesVarQ_combVarForm_eq_false (by omega) (by omega)
  · simp only [usesVarQ, decide_eq_false_iff_not]; exact hvq

private theorem substOneFVar_resPath_fresh {P₂ : Prefix} {S : Nat → Bool} {B : Nat}
    (hBP : maxVarPrefix P₂ ≤ B) (L₁ L₂ : List QLit) (x : Nat) (rest' : Prefix)
    (hxP : x ∈ prefixVars P₂) (hxR : x ∉ prefixVars rest') (hxS : S x = true) (φ : QForm) :
    substOneFVar x (.fvar (resPathVar1 B x))
        (substFVarSim (resPathSub1 P₂ S B ((.exist, x) :: rest')) φ) =
      substFVarSim (resPathSub1 P₂ S B rest') φ ∧
    substOneFVar x (.fvar (resPathVar2 B x))
        (substFVarSim (resPathSub2 P₂ S B ((.exist, x) :: rest')) φ) =
      substFVarSim (resPathSub2 P₂ S B rest') φ ∧
    substOneFVar x (combVarForm L₁ L₂ x (resPathVar1 B x) (resPathVar2 B x))
        (substFVarSim (resPathSubC L₁ L₂ P₂ S B ((.exist, x) :: rest')) φ) =
      substFVarSim (resPathSubC L₁ L₂ P₂ S B rest') φ := by
  have hx1 : resPathSub1 P₂ S B ((.exist, x) :: rest') x = .fvar x := by simp [resPathSub1]
  have hx2 : resPathSub2 P₂ S B ((.exist, x) :: rest') x = .fvar x := by simp [resPathSub2]
  have hxC : resPathSubC L₁ L₂ P₂ S B ((.exist, x) :: rest') x = .fvar x := by simp [resPathSubC]
  have hiff : ∀ {v : Nat}, v ≠ x → (v ∉ prefixVars ((.exist, x) :: rest') ↔ v ∉ prefixVars rest') :=
    fun hv => ⟨fun hm hr => hm (List.mem_cons_of_mem _ hr), fun hm he =>
      (List.mem_cons.mp he).elim hv hm⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [substOneFVar_substFVarSim hx1 (usesVarQ_resPathSub1_lt _ hBP hxP)]
    refine substFVarSim_congr (fun v => ?_) φ
    by_cases hv : v = x
    · subst hv; simp [resPathSub1, hxP, hxR, hxS]
    · simp only [hv, ↓reduceIte, resPathSub1]; split <;> split <;> try rfl
      · next h1 h2 => exfalso; exact h2 ⟨h1.1, (hiff hv).mp h1.2.1, h1.2.2⟩
      · next h1 h2 => exfalso; exact h1 ⟨h2.1, (hiff hv).mpr h2.2.1, h2.2.2⟩
  · rw [substOneFVar_substFVarSim hx2 (usesVarQ_resPathSub2_lt _ hBP hxP)]
    refine substFVarSim_congr (fun v => ?_) φ
    by_cases hv : v = x
    · subst hv; simp [resPathSub2, hxP, hxR, hxS]
    · simp only [hv, ↓reduceIte, resPathSub2]; split <;> split <;> try rfl
      · next h1 h2 => exfalso; exact h2 ⟨h1.1, (hiff hv).mp h1.2.1, h1.2.2⟩
      · next h1 h2 => exfalso; exact h1 ⟨h2.1, (hiff hv).mpr h2.2.1, h2.2.2⟩
  · rw [substOneFVar_substFVarSim hxC (usesVarQ_resPathSubC_lt _ hBP hxP)]
    refine substFVarSim_congr (fun v => ?_) φ
    by_cases hv : v = x
    · subst hv; simp [resPathSubC, hxP, hxR, hxS]
    · simp only [hv, ↓reduceIte, resPathSubC]; split <;> split <;> try rfl
      · next h1 h2 => exfalso; exact h2 ⟨h1.1, (hiff hv).mp h1.2.1, h1.2.2⟩
      · next h1 h2 => exfalso; exact h1 ⟨h2.1, (hiff hv).mpr h2.2.1, h2.2.2⟩

private theorem sub_univ_eq {P₂ : Prefix} {S : Nat → Bool} {B : Nat} (L₁ L₂ : List QLit)
    (x : Nat) (rest' : Prefix) (hxS : S x = false) :
    (∀ v, resPathSub1 P₂ S B ((.univ, x) :: rest') v = resPathSub1 P₂ S B rest' v) ∧
    (∀ v, resPathSub2 P₂ S B ((.univ, x) :: rest') v = resPathSub2 P₂ S B rest' v) ∧
    (∀ v, resPathSubC L₁ L₂ P₂ S B ((.univ, x) :: rest') v = resPathSubC L₁ L₂ P₂ S B rest' v) := by
  have hiff : ∀ {v : Nat}, v ≠ x → (v ∉ prefixVars ((.univ, x) :: rest') ↔ v ∉ prefixVars rest') :=
    fun hv => ⟨fun hm hr => hm (List.mem_cons_of_mem _ hr), fun hm he =>
      (List.mem_cons.mp he).elim hv hm⟩
  refine ⟨fun v => ?_, fun v => ?_, fun v => ?_⟩
  · by_cases hv : v = x
    · subst hv; simp [resPathSub1, hxS]
    · dsimp only [resPathSub1]; split <;> split <;> try rfl
      · next h1 h2 => exfalso; exact h2 ⟨h1.1, (hiff hv).mp h1.2.1, h1.2.2⟩
      · next h1 h2 => exfalso; exact h1 ⟨h2.1, (hiff hv).mpr h2.2.1, h2.2.2⟩
  · by_cases hv : v = x
    · subst hv; simp [resPathSub2, hxS]
    · dsimp only [resPathSub2]; split <;> split <;> try rfl
      · next h1 h2 => exfalso; exact h2 ⟨h1.1, (hiff hv).mp h1.2.1, h1.2.2⟩
      · next h1 h2 => exfalso; exact h1 ⟨h2.1, (hiff hv).mpr h2.2.1, h2.2.2⟩
  · by_cases hv : v = x
    · subst hv; simp [resPathSubC, hxS]
    · dsimp only [resPathSubC]; split <;> split <;> try rfl
      · next h1 h2 => exfalso; exact h2 ⟨h1.1, (hiff hv).mp h1.2.1, h1.2.2⟩
      · next h1 h2 => exfalso; exact h1 ⟨h2.1, (hiff hv).mpr h2.2.1, h2.2.2⟩

private theorem combVarForm_pos_both {L₁ L₂ : List QLit} {x x₁ x₂ : Nat}
    (h : (decide (⟨x, true⟩ ∈ L₁) && decide (⟨x, true⟩ ∈ L₂)) = true) :
    combVarForm L₁ L₂ x x₁ x₂ = .or (.fvar x₁) (.fvar x₂) := by
  unfold combVarForm; simp only [h, ↓reduceIte]

private theorem combVarForm_neg_both {L₁ L₂ : List QLit} {x x₁ x₂ : Nat}
    (h1 : (decide (⟨x, true⟩ ∈ L₁) && decide (⟨x, true⟩ ∈ L₂)) = false)
    (h2 : (decide (⟨x, false⟩ ∈ L₁) && decide (⟨x, false⟩ ∈ L₂)) = true) :
    combVarForm L₁ L₂ x x₁ x₂ = .and (.fvar x₁) (.fvar x₂) := by
  unfold combVarForm; simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]

private theorem combVarForm_only_L1 {L₁ L₂ : List QLit} {x x₁ x₂ : Nat}
    (h1 : decide (⟨x, true⟩ ∈ L₂) = false) (h2 : decide (⟨x, false⟩ ∈ L₂) = false) :
    combVarForm L₁ L₂ x x₁ x₂ = .fvar x₁ := by
  unfold combVarForm; simp only [h1, h2, Bool.and_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]

private theorem combVarForm_only_L2 {L₁ L₂ : List QLit} {x x₁ x₂ : Nat}
    (h1 : (decide (⟨x, true⟩ ∈ L₁) && decide (⟨x, true⟩ ∈ L₂)) = false)
    (h2 : (decide (⟨x, false⟩ ∈ L₁) && decide (⟨x, false⟩ ∈ L₂)) = false)
    (h3 : (decide (⟨x, true⟩ ∈ L₂) || decide (⟨x, false⟩ ∈ L₂)) = true) :
    combVarForm L₁ L₂ x x₁ x₂ = .fvar x₂ := by
  unfold combVarForm; simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte]

private theorem lcQ_fvar_thm (v : Nat) : lcQ 0 (.fvar v) = true := rfl

private theorem lcQ_neg_fvar_thm (v : Nat) : lcQ 0 (.neg (.fvar v)) = true := rfl

private def resPath_lit_base_1 (L₁ L₂ : List QLit) (P₂ : Prefix) (S : Nat → Bool) (B : Nat)
    (hdisj : ∀ p ∈ L₁, qlitNeg p ∉ L₂) (hS : ∀ v, S v = true → v ∈ prefixVars P₂)
    (k : QLit) (hk1 : S k.var = true → k ∈ L₁ ∨ qlitNeg k ∈ L₁)
    (hnot : ¬(S k.var = true ∧ qlitNeg k ∈ L₂)) :
    FullGProof
      [substFVarSim (resPathSub1 P₂ S B []) (qlitToQForm k)]
      [substFVarSim (resPathSubC L₁ L₂ P₂ S B []) (qlitToQForm k)] :=
  if hkS : S k.var = true then
    have hmem : k.var ∈ prefixVars P₂ := hS k.var hkS
    have hnotneg : qlitNeg k ∉ L₂ := fun hm => hnot ⟨hkS, hm⟩
    have h1 : substFVarSim (resPathSub1 P₂ S B []) (qlitToQForm k) =
        substWitnessOfLit k (.fvar (resPathVar1 B k.var)) := by
      cases ks : k.sign <;>
        simp [qlitToQForm, substFVarSim, resPathSub1, ks, hmem, hkS, substWitnessOfLit]
    have hC : substFVarSim (resPathSubC L₁ L₂ P₂ S B []) (qlitToQForm k) =
        substWitnessOfLit k (combVarForm L₁ L₂ k.var (resPathVar1 B k.var) (resPathVar2 B k.var)) := by
      cases ks : k.sign <;>
        simp [qlitToQForm, substFVarSim, resPathSubC, ks, hmem, hkS, substWitnessOfLit]
    fullGCastL (congrArg (fun x => [x]) h1.symm)
      (fullGCastR (congrArg (fun x => [x]) hC.symm)
        (if ks : k.sign = false then
          have hkf : k = ⟨k.var, false⟩ := by cases k; simp only at ks; subst ks; rfl
          have hpos_not : ⟨k.var, true⟩ ∉ L₂ := fun hm => hnotneg (by rw [hkf]; exact hm)
          have hpos_f : decide (⟨k.var, true⟩ ∈ L₂) = false := decide_eq_false hpos_not
          let x1 := QForm.fvar (resPathVar1 B k.var)
          let x2 := QForm.fvar (resPathVar2 B k.var)
          if h12 : (decide (⟨k.var, false⟩ ∈ L₁) && decide (⟨k.var, false⟩ ∈ L₂)) = true then
            have hc : combVarForm L₁ L₂ k.var (resPathVar1 B k.var) (resPathVar2 B k.var) =
                .and x1 x2 := combVarForm_neg_both (by simp only [hpos_f, Bool.and_false]) h12
            have hC_eq : [.neg (.and x1 x2)] = [substWitnessOfLit k (combVarForm L₁ L₂ k.var
                (resPathVar1 B k.var) (resPathVar2 B k.var))] := by
              rw [hc]; simp only [substWitnessOfLit, ks, Bool.false_eq_true, ↓reduceIte]
            have hL_eq : [.neg x1] = [substWitnessOfLit k x1] := by simp [substWitnessOfLit, ks]
            fullGCastL hL_eq (fullGCastR hC_eq
              (fullGNegR (.and x1 x2)
                (fullGAndL x1 x2
                  (fullGExchangeL (Γ₁ := []) (Γ₂ := [.neg x1]) x2 x1
                    (fullGWeakenL x2 (lcQ_fvar_thm _)
                      (fullGExchangeL (Γ₁ := []) (Γ₂ := []) (.neg x1) x1
                        (fullGNegL x1 (fullGAx x1 (lcQ_fvar_thm _)))))))))
          else
            have hL2f : decide (⟨k.var, false⟩ ∈ L₂) = false := decide_eq_false fun hm =>
              h12 ((Bool.and_eq_true _ _).mpr ⟨decide_eq_true (by
                rcases hk1 hkS with h | h
                · exact hkf ▸ h
                · exfalso; exact hdisj ⟨k.var, true⟩ (by rw [hkf] at h; exact h) hm),
                decide_eq_true hm⟩)
            have hC_eq : substWitnessOfLit k (combVarForm L₁ L₂ k.var
                (resPathVar1 B k.var) (resPathVar2 B k.var)) = substWitnessOfLit k x1 :=
              congrArg (substWitnessOfLit k) (combVarForm_only_L1 hpos_f hL2f)
            fullGCastR (congrArg (fun x => [x]) hC_eq.symm)
              (fullGAx (substWitnessOfLit k x1) (lcQ_substWitnessOfLit k (lcQ_fvar_thm _)))
        else
          have hkt : k = ⟨k.var, true⟩ := by
            cases k with | mk v s => cases s <;> [exact absurd rfl ks; rfl]
          have kst : k.sign = true := by cases k; simp only at hkt; exact (QLit.mk.inj hkt).2
          have hneg_not : ⟨k.var, false⟩ ∉ L₂ := fun hm => hnotneg (by rw [hkt]; exact hm)
          have hneg_f : decide (⟨k.var, false⟩ ∈ L₂) = false := decide_eq_false hneg_not
          let x1 := QForm.fvar (resPathVar1 B k.var)
          let x2 := QForm.fvar (resPathVar2 B k.var)
          if h12 : (decide (⟨k.var, true⟩ ∈ L₁) && decide (⟨k.var, true⟩ ∈ L₂)) = true then
            have hc : combVarForm L₁ L₂ k.var (resPathVar1 B k.var) (resPathVar2 B k.var) =
                .or x1 x2 := combVarForm_pos_both h12
            have hC_eq : [.or x1 x2] = [substWitnessOfLit k (combVarForm L₁ L₂ k.var
                (resPathVar1 B k.var) (resPathVar2 B k.var))] := by
              rw [hc]; simp only [substWitnessOfLit, kst, ↓reduceIte]
            have hL_eq : [x1] = [substWitnessOfLit k x1] := by simp [substWitnessOfLit, kst]
            fullGCastL hL_eq (fullGCastR hC_eq
              (fullGOrR x1 x2
                (fullGExchangeR (Δ₁ := []) (Δ₂ := []) x2 x1
                  (fullGWeakenR x2 (lcQ_fvar_thm _) (fullGAx x1 (lcQ_fvar_thm _))))))
          else
            have hL2f : decide (⟨k.var, true⟩ ∈ L₂) = false := decide_eq_false fun hm =>
              h12 ((Bool.and_eq_true _ _).mpr ⟨decide_eq_true (by
                rcases hk1 hkS with h | h
                · exact hkt ▸ h
                · exfalso; exact hdisj ⟨k.var, false⟩ (by rw [hkt] at h; exact h) hm),
                decide_eq_true hm⟩)
            have hC_eq : substWitnessOfLit k (combVarForm L₁ L₂ k.var
                (resPathVar1 B k.var) (resPathVar2 B k.var)) = substWitnessOfLit k x1 :=
              congrArg (substWitnessOfLit k) (combVarForm_only_L1 hL2f hneg_f)
            fullGCastR (congrArg (fun x => [x]) hC_eq.symm)
              (fullGAx (substWitnessOfLit k x1) (lcQ_substWitnessOfLit k (lcQ_fvar_thm _)))))
  else
    have h1 : substFVarSim (resPathSub1 P₂ S B []) (qlitToQForm k) = qlitToQForm k := by
      cases ks : k.sign <;> simp [qlitToQForm, substFVarSim, resPathSub1, ks, hkS]
    have hC : substFVarSim (resPathSubC L₁ L₂ P₂ S B []) (qlitToQForm k) = qlitToQForm k := by
      cases ks : k.sign <;> simp [qlitToQForm, substFVarSim, resPathSubC, ks, hkS]
    fullGCastL (congrArg (fun x => [x]) h1.symm)
      (fullGCastR (congrArg (fun x => [x]) hC.symm) (fullGAx (qlitToQForm k) (lcQ_qlitToQForm k)))

private theorem resPath_lit_base_1_size (L₁ L₂ : List QLit) (P₂ : Prefix) (S : Nat → Bool) (B : Nat)
    (hdisj : ∀ p ∈ L₁, qlitNeg p ∉ L₂) (hS : ∀ v, S v = true → v ∈ prefixVars P₂)
    (k : QLit) (hk1 : S k.var = true → k ∈ L₁ ∨ qlitNeg k ∈ L₁)
    (hnot : ¬(S k.var = true ∧ qlitNeg k ∈ L₂)) :
    gDagSize (resPath_lit_base_1 L₁ L₂ P₂ S B hdisj hS k hk1 hnot) ≤ 40 := by
  dsimp only [resPath_lit_base_1]
  by_cases hkS : S k.var = true
  · rw [dite_eq_left_of_eq_true (eq_true hkS), fullGCastL_size, fullGCastR_size]
    by_cases ks : k.sign = false
    · rw [dite_eq_left_of_eq_true (eq_true ks)]
      split
      · simp only [fullGCastL_size, fullGCastR_size, fullGNegR_size, fullGAndL_size,
          fullGExchangeL_size, fullGWeakenL_size, fullGNegL_size, fullGAx_size,
          List.nil_append, seqSize, qListSize, qSize]
        omega
      · rw [fullGCastR_size, fullGAx_size]
        have := qSize_substWitnessOfLit_le k (.fvar (resPathVar1 B k.var))
        simp only [seqSize, qListSize, qSize] at *; omega
    · rw [dite_eq_right_of_eq_false (eq_false ks)]
      split
      · simp only [fullGCastL_size, fullGCastR_size, fullGOrR_size, fullGExchangeR_size,
          fullGWeakenR_size, fullGAx_size, List.nil_append, seqSize, qListSize, qSize]
        omega
      · rw [fullGCastR_size, fullGAx_size]
        have := qSize_substWitnessOfLit_le k (.fvar (resPathVar1 B k.var))
        simp only [seqSize, qListSize, qSize] at *; omega
  · rw [dite_eq_right_of_eq_false (eq_false hkS), fullGCastL_size, fullGCastR_size, fullGAx_size]
    have := qSize_qlitToQForm_le k
    simp only [seqSize, qListSize]; omega

private def resPath_lit_base_2 (L₁ L₂ : List QLit) (P₂ : Prefix) (S : Nat → Bool) (B : Nat)
    (_hdisj : ∀ p ∈ L₁, qlitNeg p ∉ L₂) (hS : ∀ v, S v = true → v ∈ prefixVars P₂)
    (k : QLit) (hk2 : S k.var = true → k ∈ L₂ ∨ qlitNeg k ∈ L₂)
    (hnot : ¬(S k.var = true ∧ qlitNeg k ∈ L₁)) :
    FullGProof
      [substFVarSim (resPathSub2 P₂ S B []) (qlitToQForm k)]
      [substFVarSim (resPathSubC L₁ L₂ P₂ S B []) (qlitToQForm k)] :=
  if hkS : S k.var = true then
    have hmem : k.var ∈ prefixVars P₂ := hS k.var hkS
    have hnotneg : qlitNeg k ∉ L₁ := fun hm => hnot ⟨hkS, hm⟩
    have h2 : substFVarSim (resPathSub2 P₂ S B []) (qlitToQForm k) =
        substWitnessOfLit k (.fvar (resPathVar2 B k.var)) := by
      cases ks : k.sign <;>
        simp [qlitToQForm, substFVarSim, resPathSub2, ks, hmem, hkS, substWitnessOfLit]
    have hC : substFVarSim (resPathSubC L₁ L₂ P₂ S B []) (qlitToQForm k) =
        substWitnessOfLit k (combVarForm L₁ L₂ k.var (resPathVar1 B k.var) (resPathVar2 B k.var)) := by
      cases ks : k.sign <;>
        simp [qlitToQForm, substFVarSim, resPathSubC, ks, hmem, hkS, substWitnessOfLit]
    fullGCastL (congrArg (fun x => [x]) h2.symm)
      (fullGCastR (congrArg (fun x => [x]) hC.symm)
        (if ks : k.sign = false then
          have hkf : k = ⟨k.var, false⟩ := by cases k; simp only at ks; subst ks; rfl
          have hpos_not : ⟨k.var, true⟩ ∉ L₁ := fun hm => hnotneg (by rw [hkf]; exact hm)
          have hpos_f : decide (⟨k.var, true⟩ ∈ L₁) = false := decide_eq_false hpos_not
          let x1 := QForm.fvar (resPathVar1 B k.var)
          let x2 := QForm.fvar (resPathVar2 B k.var)
          if h12 : (decide (⟨k.var, false⟩ ∈ L₁) && decide (⟨k.var, false⟩ ∈ L₂)) = true then
            have hc : combVarForm L₁ L₂ k.var (resPathVar1 B k.var) (resPathVar2 B k.var) =
                .and x1 x2 := combVarForm_neg_both (by simp only [hpos_f, Bool.false_and]) h12
            have hC_eq : [.neg (.and x1 x2)] = [substWitnessOfLit k (combVarForm L₁ L₂ k.var
                (resPathVar1 B k.var) (resPathVar2 B k.var))] := by
              rw [hc]; simp only [substWitnessOfLit, ks, Bool.false_eq_true, ↓reduceIte]
            have hL_eq : [.neg x2] = [substWitnessOfLit k x2] := by simp [substWitnessOfLit, ks]
            fullGCastL hL_eq (fullGCastR hC_eq
              (fullGNegR (.and x1 x2)
                (fullGAndL x1 x2
                  (fullGWeakenL x1 (lcQ_fvar_thm _)
                    (fullGExchangeL (Γ₁ := []) (Γ₂ := []) (.neg x2) x2
                      (fullGNegL x2 (fullGAx x2 (lcQ_fvar_thm _))))))))
          else
            have hL2t : (decide (⟨k.var, true⟩ ∈ L₂) || decide (⟨k.var, false⟩ ∈ L₂)) = true := by
              simp only [Bool.or_eq_true, decide_eq_true_eq]
              rcases hk2 hkS with hm | hm
              · exact Or.inr (hkf ▸ hm)
              · exact Or.inl (by rw [hkf] at hm; exact hm)
            have hc : combVarForm L₁ L₂ k.var (resPathVar1 B k.var) (resPathVar2 B k.var) = x2 :=
              combVarForm_only_L2 (by simp only [hpos_f, Bool.false_and]) (Bool.eq_false_iff.mpr h12) hL2t
            have hC_eq : substWitnessOfLit k (combVarForm L₁ L₂ k.var
                (resPathVar1 B k.var) (resPathVar2 B k.var)) = substWitnessOfLit k x2 :=
              congrArg (substWitnessOfLit k) hc
            fullGCastR (congrArg (fun x => [x]) hC_eq.symm)
              (fullGAx (substWitnessOfLit k x2) (lcQ_substWitnessOfLit k (lcQ_fvar_thm _)))
        else
          have hkt : k = ⟨k.var, true⟩ := by
            cases k with | mk v s => cases s <;> [exact absurd rfl ks; rfl]
          have kst : k.sign = true := by cases k; simp only at hkt; exact (QLit.mk.inj hkt).2
          have hneg_not : ⟨k.var, false⟩ ∉ L₁ := fun hm => hnotneg (by rw [hkt]; exact hm)
          have hneg_f : decide (⟨k.var, false⟩ ∈ L₁) = false := decide_eq_false hneg_not
          let x1 := QForm.fvar (resPathVar1 B k.var)
          let x2 := QForm.fvar (resPathVar2 B k.var)
          if h12 : (decide (⟨k.var, true⟩ ∈ L₁) && decide (⟨k.var, true⟩ ∈ L₂)) = true then
            have hc : combVarForm L₁ L₂ k.var (resPathVar1 B k.var) (resPathVar2 B k.var) =
                .or x1 x2 := combVarForm_pos_both h12
            have hC_eq : [.or x1 x2] = [substWitnessOfLit k (combVarForm L₁ L₂ k.var
                (resPathVar1 B k.var) (resPathVar2 B k.var))] := by
              rw [hc]; simp only [substWitnessOfLit, kst, ↓reduceIte]
            have hL_eq : [x2] = [substWitnessOfLit k x2] := by simp [substWitnessOfLit, kst]
            fullGCastL hL_eq (fullGCastR hC_eq
              (fullGOrR x1 x2 (fullGWeakenR x1 (lcQ_fvar_thm _) (fullGAx x2 (lcQ_fvar_thm _)))))
          else
            have hL2t : (decide (⟨k.var, true⟩ ∈ L₂) || decide (⟨k.var, false⟩ ∈ L₂)) = true := by
              simp only [Bool.or_eq_true, decide_eq_true_eq]
              rcases hk2 hkS with hm | hm
              · exact Or.inl (hkt ▸ hm)
              · exact Or.inr (by rw [hkt] at hm; exact hm)
            have hc : combVarForm L₁ L₂ k.var (resPathVar1 B k.var) (resPathVar2 B k.var) = x2 :=
              combVarForm_only_L2 (Bool.eq_false_iff.mpr h12) (by simp only [hneg_f, Bool.false_and]) hL2t
            have hC_eq : substWitnessOfLit k (combVarForm L₁ L₂ k.var
                (resPathVar1 B k.var) (resPathVar2 B k.var)) = substWitnessOfLit k x2 :=
              congrArg (substWitnessOfLit k) hc
            fullGCastR (congrArg (fun x => [x]) hC_eq.symm)
              (fullGAx (substWitnessOfLit k x2) (lcQ_substWitnessOfLit k (lcQ_fvar_thm _)))))
  else
    have h2 : substFVarSim (resPathSub2 P₂ S B []) (qlitToQForm k) = qlitToQForm k := by
      cases ks : k.sign <;> simp [qlitToQForm, substFVarSim, resPathSub2, ks, hkS]
    have hC : substFVarSim (resPathSubC L₁ L₂ P₂ S B []) (qlitToQForm k) = qlitToQForm k := by
      cases ks : k.sign <;> simp [qlitToQForm, substFVarSim, resPathSubC, ks, hkS]
    fullGCastL (congrArg (fun x => [x]) h2.symm)
      (fullGCastR (congrArg (fun x => [x]) hC.symm) (fullGAx (qlitToQForm k) (lcQ_qlitToQForm k)))

private theorem resPath_lit_base_2_size (L₁ L₂ : List QLit) (P₂ : Prefix) (S : Nat → Bool) (B : Nat)
    (hdisj : ∀ p ∈ L₁, qlitNeg p ∉ L₂) (hS : ∀ v, S v = true → v ∈ prefixVars P₂)
    (k : QLit) (hk2 : S k.var = true → k ∈ L₂ ∨ qlitNeg k ∈ L₂)
    (hnot : ¬(S k.var = true ∧ qlitNeg k ∈ L₁)) :
    gDagSize (resPath_lit_base_2 L₁ L₂ P₂ S B hdisj hS k hk2 hnot) ≤ 40 := by
  dsimp only [resPath_lit_base_2]
  by_cases hkS : S k.var = true
  · rw [dite_eq_left_of_eq_true (eq_true hkS), fullGCastL_size, fullGCastR_size]
    by_cases ks : k.sign = false
    · rw [dite_eq_left_of_eq_true (eq_true ks)]
      split
      · simp only [fullGCastL_size, fullGCastR_size, fullGNegR_size, fullGAndL_size,
          fullGWeakenL_size, fullGExchangeL_size, fullGNegL_size, fullGAx_size,
          List.nil_append, seqSize, qListSize, qSize]
        omega
      · rw [fullGCastR_size, fullGAx_size]
        have := qSize_substWitnessOfLit_le k (.fvar (resPathVar2 B k.var))
        simp only [seqSize, qListSize, qSize] at *; omega
    · rw [dite_eq_right_of_eq_false (eq_false ks)]
      split
      · simp only [fullGCastL_size, fullGCastR_size, fullGOrR_size, fullGWeakenR_size,
          fullGAx_size, seqSize, qListSize, qSize]
        omega
      · rw [fullGCastR_size, fullGAx_size]
        have := qSize_substWitnessOfLit_le k (.fvar (resPathVar2 B k.var))
        simp only [seqSize, qListSize, qSize] at *; omega
  · rw [dite_eq_right_of_eq_false (eq_false hkS), fullGCastL_size, fullGCastR_size, fullGAx_size]
    have := qSize_qlitToQForm_le k
    simp only [seqSize, qListSize]; omega

private def resPath_lit_overlap (L₁ L₂ : List QLit) (P₂ : Prefix) (S : Nat → Bool) (B : Nat)
    (hdisj : ∀ p ∈ L₁, qlitNeg p ∉ L₂) (hS : ∀ v, S v = true → v ∈ prefixVars P₂)
    (z : QLit) (hzS : S z.var = true) (hz1 : qlitNeg z ∈ L₁) (hz2 : qlitNeg z ∈ L₂) :
    FullGProof
      [substFVarSim (resPathSub1 P₂ S B []) (qlitToQForm z),
       substFVarSim (resPathSub2 P₂ S B []) (qlitToQForm z)]
      [substFVarSim (resPathSubC L₁ L₂ P₂ S B []) (qlitToQForm z)] :=
  have hmem : z.var ∈ prefixVars P₂ := hS z.var hzS
  let x1 := QForm.fvar (resPathVar1 B z.var)
  let x2 := QForm.fvar (resPathVar2 B z.var)
  have h1 : substFVarSim (resPathSub1 P₂ S B []) (qlitToQForm z) = substWitnessOfLit z x1 := by
    cases zs : z.sign <;>
      simp [qlitToQForm, substFVarSim, resPathSub1, zs, hmem, hzS, substWitnessOfLit, x1]
  have h2 : substFVarSim (resPathSub2 P₂ S B []) (qlitToQForm z) = substWitnessOfLit z x2 := by
    cases zs : z.sign <;>
      simp [qlitToQForm, substFVarSim, resPathSub2, zs, hmem, hzS, substWitnessOfLit, x2]
  have hC : substFVarSim (resPathSubC L₁ L₂ P₂ S B []) (qlitToQForm z) =
      substWitnessOfLit z (combVarForm L₁ L₂ z.var (resPathVar1 B z.var) (resPathVar2 B z.var)) := by
    cases zs : z.sign <;>
      simp [qlitToQForm, substFVarSim, resPathSubC, zs, hmem, hzS, substWitnessOfLit]
  fullGCastL (congrArg₂ (fun a b => [a, b]) h1.symm h2.symm)
    (fullGCastR (congrArg (fun x => [x]) hC.symm)
      (if zs : z.sign = false then
        have hzf : z = ⟨z.var, false⟩ := by cases z; simp only at zs; subst zs; rfl
        have hp1 : ⟨z.var, true⟩ ∈ L₁ := by rw [hzf] at hz1; exact hz1
        have hp2 : ⟨z.var, true⟩ ∈ L₂ := by rw [hzf] at hz2; exact hz2
        have hc : combVarForm L₁ L₂ z.var (resPathVar1 B z.var) (resPathVar2 B z.var) =
            .or x1 x2 := combVarForm_pos_both (by simp only [hp1, hp2, decide_true, Bool.and_self])
        have hC_eq : [.neg (.or x1 x2)] = [substWitnessOfLit z (combVarForm L₁ L₂ z.var
            (resPathVar1 B z.var) (resPathVar2 B z.var))] := by
          rw [hc]; simp only [substWitnessOfLit, zs, Bool.false_eq_true, ↓reduceIte]
        have hL_eq : [.neg x1, .neg x2] = [substWitnessOfLit z x1, substWitnessOfLit z x2] := by
          simp [substWitnessOfLit, zs]
        fullGCastL hL_eq (fullGCastR hC_eq
          (fullGNegR (.or x1 x2)
            (fullGOrL x1 x2
              (fullGExchangeL (Γ₁ := []) (Γ₂ := [.neg x2]) (.neg x1) x1
                (fullGNegL x1
                  (fullGExchangeL (Γ₁ := []) (Γ₂ := []) (.neg x2) x1
                    (fullGWeakenL (.neg x2) (lcQ_neg_fvar_thm _) (fullGAx x1 (lcQ_fvar_thm _))))))
              (fullGExchangeL (Γ₁ := []) (Γ₂ := [.neg x2]) (.neg x1) x2
                (fullGWeakenL (.neg x1) (lcQ_neg_fvar_thm _)
                  (fullGExchangeL (Γ₁ := []) (Γ₂ := []) (.neg x2) x2
                    (fullGNegL x2 (fullGAx x2 (lcQ_fvar_thm _)))))))))
      else
        have hzt : z = ⟨z.var, true⟩ := by
          cases z with | mk v s => cases s <;> [exact absurd rfl zs; rfl]
        have zst : z.sign = true := by cases z; simp only at hzt; exact (QLit.mk.inj hzt).2
        have hn1 : ⟨z.var, false⟩ ∈ L₁ := by rw [hzt] at hz1; exact hz1
        have hn2 : ⟨z.var, false⟩ ∈ L₂ := by rw [hzt] at hz2; exact hz2
        have hpos_not : ⟨z.var, true⟩ ∉ L₁ := fun hp1 => hdisj ⟨z.var, true⟩ hp1 hn2
        have hpos_f : decide (⟨z.var, true⟩ ∈ L₁) = false := decide_eq_false hpos_not
        have hc : combVarForm L₁ L₂ z.var (resPathVar1 B z.var) (resPathVar2 B z.var) =
            .and x1 x2 := combVarForm_neg_both (by simp only [hpos_f, Bool.false_and])
          (by simp only [hn1, hn2, decide_true, Bool.and_self])
        have hC_eq : [.and x1 x2] = [substWitnessOfLit z (combVarForm L₁ L₂ z.var
            (resPathVar1 B z.var) (resPathVar2 B z.var))] := by
          rw [hc]; simp only [substWitnessOfLit, zst, ↓reduceIte]
        have hL_eq : [x1, x2] = [substWitnessOfLit z x1, substWitnessOfLit z x2] := by
          simp [substWitnessOfLit, zst]
        fullGCastL hL_eq (fullGCastR hC_eq
          (fullGAndR x1 x2
            (fullGExchangeL (Γ₁ := []) (Γ₂ := []) x2 x1
              (fullGWeakenL x2 (lcQ_fvar_thm _) (fullGAx x1 (lcQ_fvar_thm _))))
            (fullGWeakenL x1 (lcQ_fvar_thm _) (fullGAx x2 (lcQ_fvar_thm _)))))))

private theorem resPath_lit_overlap_size (L₁ L₂ : List QLit) (P₂ : Prefix) (S : Nat → Bool) (B : Nat)
    (hdisj : ∀ p ∈ L₁, qlitNeg p ∉ L₂) (hS : ∀ v, S v = true → v ∈ prefixVars P₂)
    (z : QLit) (hzS : S z.var = true) (hz1 : qlitNeg z ∈ L₁) (hz2 : qlitNeg z ∈ L₂) :
    gDagSize (resPath_lit_overlap L₁ L₂ P₂ S B hdisj hS z hzS hz1 hz2) ≤ 70 := by
  dsimp only [resPath_lit_overlap]
  rw [fullGCastL_size, fullGCastR_size]
  by_cases zs : z.sign = false
  · rw [dite_eq_left_of_eq_true (eq_true zs)]
    simp only [fullGCastL_size, fullGCastR_size, fullGNegR_size, fullGOrL_size,
      fullGExchangeL_size, fullGNegL_size, fullGWeakenL_size, fullGAx_size,
      List.nil_append, seqSize, qListSize, qSize]
    omega
  · rw [dite_eq_right_of_eq_false (eq_false zs)]
    simp only [fullGCastL_size, fullGCastR_size, fullGAndR_size,
      fullGExchangeL_size, fullGWeakenL_size, fullGAx_size, List.nil_append,
      seqSize, qListSize, qSize]
    omega

private def injLitToClauseSim (σ : Nat → QForm) (hσ : ∀ v, lcQ 0 (σ v) = true)
    (D : QClause) {k : QLit} (hk : k ∈ D) :
    FullGProof [substFVarSim σ (qlitToQForm k)] [substFVarSim σ (qclauseToQForm D)] :=
  fullGCastR (congrArg (fun x => [x]) (substFVarSim_qclauseToQForm σ D).symm)
    (fullGDisjInjMem (D.map fun m => substFVarSim σ (qlitToQForm m))
      (List.mem_map_of_mem hk) fun φ hφ => by
        obtain ⟨m, _, rfl⟩ := List.mem_map.mp hφ
        exact lcQ_substFVarSim hσ 0 (qlitToQForm m) (lcQ_qlitToQForm m))

private theorem qListSize_map_substFVarSim_qlit (σ : Nat → QForm) (hK : ∀ v, qSize (σ v) ≤ 3) :
    ∀ D : QClause, qListSize (D.map fun m => substFVarSim σ (qlitToQForm m)) ≤ 6 * D.length
  | [] => by simp [qListSize]
  | m :: ms => by
      have hm1 := qSize_substFVarSim_le hK (by omega : 1 ≤ 3) (qlitToQForm m)
      have hm2 := qSize_qlitToQForm_le m
      have ih := qListSize_map_substFVarSim_qlit σ hK ms
      simp only [List.map_cons, qListSize, List.length_cons]
      omega

private theorem injLitToClauseSim_size (σ : Nat → QForm) (hσ : ∀ v, lcQ 0 (σ v) = true)
    (hK : ∀ v, qSize (σ v) ≤ 3) (D : QClause) {k : QLit} (hk : k ∈ D) :
    gDagSize (injLitToClauseSim σ hσ D hk) ≤ 36 * (D.length + 2) ^ 2 := by
  dsimp only [injLitToClauseSim]
  rw [fullGCastR_size]
  have hi := fullGDisjInjMem_size (D.map fun m => substFVarSim σ (qlitToQForm m))
    (List.mem_map_of_mem hk) fun φ hφ => by
      obtain ⟨m, _, rfl⟩ := List.mem_map.mp hφ
      exact lcQ_substFVarSim hσ 0 (qlitToQForm m) (lcQ_qlitToQForm m)
  rw [List.length_map] at hi
  have hql := qListSize_map_substFVarSim_qlit σ hK D
  have h4 : 4 * (D.length + 1) ≤ 4 * (D.length + 2) := by omega
  have h9 : qListSize (D.map fun m => substFVarSim σ (qlitToQForm m)) + D.length + 4 ≤
      9 * (D.length + 2) := by omega
  refine Nat.le_trans hi (Nat.le_trans (Nat.mul_le_mul h4 h9) ?_)
  rw [Nat.pow_two]
  have hrew : 4 * (D.length + 2) * (9 * (D.length + 2)) =
      36 * ((D.length + 2) * (D.length + 2)) := by
    rw [Nat.mul_assoc 4, Nat.mul_left_comm (D.length + 2) 9, ← Nat.mul_assoc 4 9]
  exact Nat.le_of_eq hrew

private def resPathClause1 (L₁ L₂ : List QLit) (P₂ : Prefix) (S : Nat → Bool) (B : Nat)
    (hdisj : ∀ p ∈ L₁, qlitNeg p ∉ L₂) (hS : ∀ v, S v = true → v ∈ prefixVars P₂)
    (D : QClause) (hD1 : ∀ k ∈ D, S k.var = true → k ∈ L₁ ∨ qlitNeg k ∈ L₁)
    (hnot : ∀ k ∈ D, S k.var = true → qlitNeg k ∉ L₂) :
    FullGProof
      [substFVarSim (resPathSub1 P₂ S B []) (qclauseToQForm D)]
      [substFVarSim (resPathSubC L₁ L₂ P₂ S B []) (qclauseToQForm D)] :=
  let σ₁ := resPathSub1 P₂ S B []
  let σC := resPathSubC L₁ L₂ P₂ S B []
  have hσ₁ : ∀ v, lcQ 0 (σ₁ v) = true := fun v => lcQ_of_isQFree (isQFree_resPathSub1 _ _ _ _ _)
  have hσC : ∀ v, lcQ 0 (σC v) = true := fun v => lcQ_of_isQFree (isQFree_resPathSubC _ _ _ _ _ _ _)
  fullGCastL (congrArg (fun x => [x]) (substFVarSim_qclauseToQForm σ₁ D).symm)
    (fullGDisjLMap (fun k => substFVarSim σ₁ (qlitToQForm k))
      (fun _ h => by cases h)
      (fun δ h => (List.mem_singleton.mp h) ▸ lcQ_substFVarSim hσC 0 (qclauseToQForm D) (lcQ_qclauseToQForm D))
      D fun k hk =>
        fullGCutUnary (lcQ_substFVarSim hσC 0 (qlitToQForm k) (lcQ_qlitToQForm k))
          (resPath_lit_base_1 L₁ L₂ P₂ S B hdisj hS k (hD1 k hk) fun hn => hnot k hk hn.1 hn.2)
          (injLitToClauseSim σC hσC D hk))

private theorem resPathClause1_size (L₁ L₂ : List QLit) (P₂ : Prefix) (S : Nat → Bool) (B : Nat)
    (hdisj : ∀ p ∈ L₁, qlitNeg p ∉ L₂) (hS : ∀ v, S v = true → v ∈ prefixVars P₂)
    (D : QClause) (hD1 : ∀ k ∈ D, S k.var = true → k ∈ L₁ ∨ qlitNeg k ∈ L₁)
    (hnot : ∀ k ∈ D, S k.var = true → qlitNeg k ∉ L₂) :
    gDagSize (resPathClause1 L₁ L₂ P₂ S B hdisj hS D hD1 hnot) ≤ 100 * (D.length + 2) ^ 3 := by
  let σ₁ := resPathSub1 P₂ S B []
  let σC := resPathSubC L₁ L₂ P₂ S B []
  have hσC : ∀ v, lcQ 0 (σC v) = true := fun v => lcQ_of_isQFree (isQFree_resPathSubC _ _ _ _ _ _ _)
  have hDC : qSize (substFVarSim σC (qclauseToQForm D)) ≤ 9 * D.length + 3 :=
    Nat.le_trans (qSize_substFVarSim_le (qSize_resPathSubC_le L₁ L₂ P₂ S B []) (by omega) _)
      (by have := qSize_qclauseToQForm_le D; omega)
  have hD_pow1 : D.length + 2 ≤ (D.length + 2) ^ 2 := by
    rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
  dsimp only [resPathClause1]; rw [fullGCastL_size]
  have hdisj_s := fullGDisjLMap_size (fun k => substFVarSim σ₁ (qlitToQForm k))
    (Γ := []) (Δ := [substFVarSim σC (qclauseToQForm D)])
    (fun _ h => by cases h)
    (fun δ h => (List.mem_singleton.mp h) ▸ lcQ_substFVarSim hσC 0 (qclauseToQForm D) (lcQ_qclauseToQForm D))
    D (70 * (D.length + 2) ^ 2)
      (fun k hk =>
        fullGCutUnary (lcQ_substFVarSim hσC 0 (qlitToQForm k) (lcQ_qlitToQForm k))
          (resPath_lit_base_1 L₁ L₂ P₂ S B hdisj hS k (hD1 k hk) fun hn => hnot k hk hn.1 hn.2)
          (injLitToClauseSim σC hσC D hk))
      fun k hk => by
      have hcu := fullGCutUnary_size (lcQ_substFVarSim hσC 0 (qlitToQForm k) (lcQ_qlitToQForm k))
        (resPath_lit_base_1 L₁ L₂ P₂ S B hdisj hS k (hD1 k hk) fun hn => hnot k hk hn.1 hn.2)
        (injLitToClauseSim σC hσC D hk)
      have hl := resPath_lit_base_1_size L₁ L₂ P₂ S B hdisj hS k (hD1 k hk) fun hn => hnot k hk hn.1 hn.2
      have hi := injLitToClauseSim_size σC hσC (qSize_resPathSubC_le L₁ L₂ P₂ S B []) D hk
      have hk1 : qSize (substFVarSim σ₁ (qlitToQForm k)) ≤ 6 :=
        Nat.le_trans (qSize_substFVarSim_le (qSize_resPathSub1_le P₂ S B []) (by omega) _)
          (by have := qSize_qlitToQForm_le k; omega)
      have hkC : qSize (substFVarSim σC (qlitToQForm k)) ≤ 6 :=
        Nat.le_trans (qSize_substFVarSim_le (qSize_resPathSubC_le L₁ L₂ P₂ S B []) (by omega) _)
          (by have := qSize_qlitToQForm_le k; omega)
      have h4 : 4 ≤ (D.length + 2) ^ 2 := Nat.le_trans (by decide : 4 ≤ 2 ^ 2)
        (Nat.pow_le_pow_left (by omega : 2 ≤ D.length + 2) 2)
      have h10 : 5 * (qSize (substFVarSim σ₁ (qlitToQForm k)) + qSize (substFVarSim σC (qlitToQForm k)) +
          qSize (substFVarSim σC (qclauseToQForm D)) + 1) ≤ 24 * (D.length + 2) ^ 2 := by
        have h9' : qSize (substFVarSim σC (qclauseToQForm D)) ≤ 9 * D.length + 3 := hDC
        have : (D.length + 2) ^ 2 = (D.length + 2) * (D.length + 2) := Nat.pow_two _
        nlinarith
      dsimp only [σ₁, σC] at *
      omega
  have hql1 := qListSize_map_substFVarSim_qlit σ₁ (qSize_resPathSub1_le P₂ S B []) D
  have hin : 70 * (D.length + 2) ^ 2 + 2 * qListSize (D.map fun k => substFVarSim σ₁ (qlitToQForm k)) +
      seqSize [] [substFVarSim σC (qclauseToQForm D)] + 4 ≤ 100 * (D.length + 2) ^ 2 := by
    simp only [seqSize, qListSize]; omega
  calc _
      ≤ (D.length + 1) * (100 * (D.length + 2) ^ 2) := Nat.le_trans hdisj_s (Nat.mul_le_mul_left _ hin)
    _ ≤ (D.length + 2) * (100 * (D.length + 2) ^ 2) := Nat.mul_le_mul_right _ (by omega)
    _ = 100 * ((D.length + 2) ^ 2 * (D.length + 2)) := by
        rw [Nat.mul_left_comm, Nat.mul_comm (D.length + 2) ((D.length + 2) ^ 2)]
    _ = 100 * (D.length + 2) ^ 3 := rfl

private def resPathClause2 (L₁ L₂ : List QLit) (P₂ : Prefix) (S : Nat → Bool) (B : Nat)
    (hdisj : ∀ p ∈ L₁, qlitNeg p ∉ L₂) (hS : ∀ v, S v = true → v ∈ prefixVars P₂)
    (D : QClause) (hD2 : ∀ k ∈ D, S k.var = true → k ∈ L₂ ∨ qlitNeg k ∈ L₂)
    (hnot : ∀ k ∈ D, S k.var = true → qlitNeg k ∉ L₁) :
    FullGProof
      [substFVarSim (resPathSub2 P₂ S B []) (qclauseToQForm D)]
      [substFVarSim (resPathSubC L₁ L₂ P₂ S B []) (qclauseToQForm D)] :=
  let σ₂ := resPathSub2 P₂ S B []
  let σC := resPathSubC L₁ L₂ P₂ S B []
  have hσC : ∀ v, lcQ 0 (σC v) = true := fun v => lcQ_of_isQFree (isQFree_resPathSubC _ _ _ _ _ _ _)
  fullGCastL (congrArg (fun x => [x]) (substFVarSim_qclauseToQForm σ₂ D).symm)
    (fullGDisjLMap (fun k => substFVarSim σ₂ (qlitToQForm k))
      (fun _ h => by cases h)
      (fun δ h => (List.mem_singleton.mp h) ▸ lcQ_substFVarSim hσC 0 (qclauseToQForm D) (lcQ_qclauseToQForm D))
      D fun k hk =>
        fullGCutUnary (lcQ_substFVarSim hσC 0 (qlitToQForm k) (lcQ_qlitToQForm k))
          (resPath_lit_base_2 L₁ L₂ P₂ S B hdisj hS k (hD2 k hk) fun hn => hnot k hk hn.1 hn.2)
          (injLitToClauseSim σC hσC D hk))

private theorem resPathClause2_size (L₁ L₂ : List QLit) (P₂ : Prefix) (S : Nat → Bool) (B : Nat)
    (hdisj : ∀ p ∈ L₁, qlitNeg p ∉ L₂) (hS : ∀ v, S v = true → v ∈ prefixVars P₂)
    (D : QClause) (hD2 : ∀ k ∈ D, S k.var = true → k ∈ L₂ ∨ qlitNeg k ∈ L₂)
    (hnot : ∀ k ∈ D, S k.var = true → qlitNeg k ∉ L₁) :
    gDagSize (resPathClause2 L₁ L₂ P₂ S B hdisj hS D hD2 hnot) ≤ 100 * (D.length + 2) ^ 3 := by
  let σ₂ := resPathSub2 P₂ S B []
  let σC := resPathSubC L₁ L₂ P₂ S B []
  have hσC : ∀ v, lcQ 0 (σC v) = true := fun v => lcQ_of_isQFree (isQFree_resPathSubC _ _ _ _ _ _ _)
  have hDC : qSize (substFVarSim σC (qclauseToQForm D)) ≤ 9 * D.length + 3 :=
    Nat.le_trans (qSize_substFVarSim_le (qSize_resPathSubC_le L₁ L₂ P₂ S B []) (by omega) _)
      (by have := qSize_qclauseToQForm_le D; omega)
  have hD_pow1 : D.length + 2 ≤ (D.length + 2) ^ 2 := by
    rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
  dsimp only [resPathClause2]; rw [fullGCastL_size]
  have hdisj_s := fullGDisjLMap_size (fun k => substFVarSim σ₂ (qlitToQForm k))
    (Γ := []) (Δ := [substFVarSim σC (qclauseToQForm D)])
    (fun _ h => by cases h)
    (fun δ h => (List.mem_singleton.mp h) ▸ lcQ_substFVarSim hσC 0 (qclauseToQForm D) (lcQ_qclauseToQForm D))
    D (70 * (D.length + 2) ^ 2)
      (fun k hk =>
        fullGCutUnary (lcQ_substFVarSim hσC 0 (qlitToQForm k) (lcQ_qlitToQForm k))
          (resPath_lit_base_2 L₁ L₂ P₂ S B hdisj hS k (hD2 k hk) fun hn => hnot k hk hn.1 hn.2)
          (injLitToClauseSim σC hσC D hk))
      fun k hk => by
      have hcu := fullGCutUnary_size (lcQ_substFVarSim hσC 0 (qlitToQForm k) (lcQ_qlitToQForm k))
        (resPath_lit_base_2 L₁ L₂ P₂ S B hdisj hS k (hD2 k hk) fun hn => hnot k hk hn.1 hn.2)
        (injLitToClauseSim σC hσC D hk)
      have hl := resPath_lit_base_2_size L₁ L₂ P₂ S B hdisj hS k (hD2 k hk) fun hn => hnot k hk hn.1 hn.2
      have hi := injLitToClauseSim_size σC hσC (qSize_resPathSubC_le L₁ L₂ P₂ S B []) D hk
      have hk2 : qSize (substFVarSim σ₂ (qlitToQForm k)) ≤ 6 :=
        Nat.le_trans (qSize_substFVarSim_le (qSize_resPathSub2_le P₂ S B []) (by omega) _)
          (by have := qSize_qlitToQForm_le k; omega)
      have hkC : qSize (substFVarSim σC (qlitToQForm k)) ≤ 6 :=
        Nat.le_trans (qSize_substFVarSim_le (qSize_resPathSubC_le L₁ L₂ P₂ S B []) (by omega) _)
          (by have := qSize_qlitToQForm_le k; omega)
      have h4 : 4 ≤ (D.length + 2) ^ 2 := Nat.le_trans (by decide : 4 ≤ 2 ^ 2)
        (Nat.pow_le_pow_left (by omega : 2 ≤ D.length + 2) 2)
      have h10 : 5 * (qSize (substFVarSim σ₂ (qlitToQForm k)) + qSize (substFVarSim σC (qlitToQForm k)) +
          qSize (substFVarSim σC (qclauseToQForm D)) + 1) ≤ 24 * (D.length + 2) ^ 2 := by
        have h9' : qSize (substFVarSim σC (qclauseToQForm D)) ≤ 9 * D.length + 3 := hDC
        have : (D.length + 2) ^ 2 = (D.length + 2) * (D.length + 2) := Nat.pow_two _
        nlinarith
      dsimp only [σ₂, σC] at *
      omega
  have hql2 := qListSize_map_substFVarSim_qlit σ₂ (qSize_resPathSub2_le P₂ S B []) D
  have hin : 70 * (D.length + 2) ^ 2 + 2 * qListSize (D.map fun k => substFVarSim σ₂ (qlitToQForm k)) +
      seqSize [] [substFVarSim σC (qclauseToQForm D)] + 4 ≤ 100 * (D.length + 2) ^ 2 := by
    simp only [seqSize, qListSize]; omega
  calc _
      ≤ (D.length + 1) * (100 * (D.length + 2) ^ 2) := Nat.le_trans hdisj_s (Nat.mul_le_mul_left _ hin)
    _ ≤ (D.length + 2) * (100 * (D.length + 2) ^ 2) := Nat.mul_le_mul_right _ (by omega)
    _ = 100 * ((D.length + 2) ^ 2 * (D.length + 2)) := by
        rw [Nat.mul_left_comm, Nat.mul_comm (D.length + 2) ((D.length + 2) ^ 2)]
    _ = 100 * (D.length + 2) ^ 3 := rfl

private def resPathClauseOverlap (L₁ L₂ : List QLit) (P₂ : Prefix) (S : Nat → Bool) (B : Nat)
    (hdisj : ∀ p ∈ L₁, qlitNeg p ∉ L₂) (hS : ∀ v, S v = true → v ∈ prefixVars P₂)
    (D : QClause) (z : QLit) (_hzD : z ∈ D) (hzS : S z.var = true)
    (hz1 : qlitNeg z ∈ L₁) (hz2 : qlitNeg z ∈ L₂)
    (hrest : ∀ k ∈ D, S k.var = true → k ≠ z → k ∈ L₁ ∧ k ∈ L₂) :
    FullGProof
      [substFVarSim (resPathSub1 P₂ S B []) (qclauseToQForm D),
       substFVarSim (resPathSub2 P₂ S B []) (qclauseToQForm D)]
      [substFVarSim (resPathSubC L₁ L₂ P₂ S B []) (qclauseToQForm D)] :=
  let σ₁ := resPathSub1 P₂ S B []
  let σ₂ := resPathSub2 P₂ S B []
  let σC := resPathSubC L₁ L₂ P₂ S B []
  have hσ₁ : ∀ v, lcQ 0 (σ₁ v) = true := fun v => lcQ_of_isQFree (isQFree_resPathSub1 _ _ _ _ _)
  have hσ₂ : ∀ v, lcQ 0 (σ₂ v) = true := fun v => lcQ_of_isQFree (isQFree_resPathSub2 _ _ _ _ _)
  have hσC : ∀ v, lcQ 0 (σC v) = true := fun v => lcQ_of_isQFree (isQFree_resPathSubC _ _ _ _ _ _ _)
  let DC := substFVarSim σC (qclauseToQForm D)
  have hDC : lcQ 0 DC = true := lcQ_substFVarSim hσC 0 (qclauseToQForm D) (lcQ_qclauseToQForm D)
  let D2 := substFVarSim σ₂ (qclauseToQForm D)
  have hD2 : lcQ 0 D2 = true := lcQ_substFVarSim hσ₂ 0 (qclauseToQForm D) (lcQ_qclauseToQForm D)
  let innerZ : FullGProof [D2, substFVarSim σ₁ (qlitToQForm z)] [DC] :=
    fullGCastL (congrArg (fun x => [x, substFVarSim σ₁ (qlitToQForm z)]) (substFVarSim_qclauseToQForm σ₂ D).symm)
      (fullGDisjLMap (fun m => substFVarSim σ₂ (qlitToQForm m))
        (fun γ h => (List.mem_singleton.mp h) ▸ lcQ_substFVarSim hσ₁ 0 (qlitToQForm z) (lcQ_qlitToQForm z))
        (fun δ h => (List.mem_singleton.mp h) ▸ hDC)
        D fun m hm =>
          if hmz : m = z then
            have hm1 : substFVarSim σ₁ (qlitToQForm z) = substFVarSim σ₁ (qlitToQForm m) :=
              congrArg (fun x => substFVarSim σ₁ (qlitToQForm x)) hmz.symm
            fullGCastL (congrArg (fun x => [substFVarSim σ₂ (qlitToQForm m), x]) hm1.symm)
              (fullGExchangeL (Γ₁ := []) (Γ₂ := []) (substFVarSim σ₁ (qlitToQForm m))
                (substFVarSim σ₂ (qlitToQForm m))
                (fullGCastL (congrArg (fun x =>
                    [substFVarSim σ₁ (qlitToQForm x), substFVarSim σ₂ (qlitToQForm x)]) hmz.symm)
                  (fullGCut (substFVarSim σC (qlitToQForm z))
                    (lcQ_substFVarSim hσC 0 (qlitToQForm z) (lcQ_qlitToQForm z))
                    (fullGExchangeR (Δ₁ := []) (Δ₂ := []) DC (substFVarSim σC (qlitToQForm z))
                      (fullGWeakenR DC hDC (resPath_lit_overlap L₁ L₂ P₂ S B hdisj hS z hzS hz1 hz2)))
                    (fullGExchangeL (Γ₁ := []) (Γ₂ := [substFVarSim σ₂ (qlitToQForm z)])
                      (substFVarSim σ₁ (qlitToQForm z)) (substFVarSim σC (qlitToQForm z))
                      (fullGExchangeL (Γ₁ := [substFVarSim σ₁ (qlitToQForm z)]) (Γ₂ := [])
                        (substFVarSim σ₂ (qlitToQForm z)) (substFVarSim σC (qlitToQForm z))
                        (fullGWeakenL (substFVarSim σ₁ (qlitToQForm z))
                          (lcQ_substFVarSim hσ₁ 0 (qlitToQForm z) (lcQ_qlitToQForm z))
                          (fullGWeakenL (substFVarSim σ₂ (qlitToQForm z))
                            (lcQ_substFVarSim hσ₂ 0 (qlitToQForm z) (lcQ_qlitToQForm z))
                            (injLitToClauseSim σC hσC D _hzD))))))))
          else
            have hmk2 : S m.var = true → m ∈ L₂ ∨ qlitNeg m ∈ L₂ := fun hmS =>
              Or.inl (hrest m hm hmS hmz).2
            have hm_not1 : ¬(S m.var = true ∧ qlitNeg m ∈ L₁) := fun ⟨hmS, hnm1⟩ =>
              hdisj (qlitNeg m) hnm1 (by simpa [qlitNeg_qlitNeg] using (hrest m hm hmS hmz).2)
            fullGExchangeL (Γ₁ := []) (Γ₂ := []) (substFVarSim σ₁ (qlitToQForm z))
              (substFVarSim σ₂ (qlitToQForm m))
              (fullGWeakenL (substFVarSim σ₁ (qlitToQForm z))
                (lcQ_substFVarSim hσ₁ 0 (qlitToQForm z) (lcQ_qlitToQForm z))
                (fullGCutUnary (lcQ_substFVarSim hσC 0 (qlitToQForm m) (lcQ_qlitToQForm m))
                  (resPath_lit_base_2 L₁ L₂ P₂ S B hdisj hS m hmk2 hm_not1)
                  (injLitToClauseSim σC hσC D hm))))
  fullGCastL (congrArg (fun x => [x, D2]) (substFVarSim_qclauseToQForm σ₁ D).symm)
    (fullGDisjLMap (fun k => substFVarSim σ₁ (qlitToQForm k))
      (fun γ h => (List.mem_singleton.mp h) ▸ hD2) (fun δ h => (List.mem_singleton.mp h) ▸ hDC)
      D fun k hk =>
        if hkz : k = z then
          fullGExchangeL (Γ₁ := []) (Γ₂ := []) D2 (substFVarSim σ₁ (qlitToQForm k))
            (fullGCastL (congrArg (fun x => [D2, substFVarSim σ₁ (qlitToQForm x)]) hkz.symm) innerZ)
        else
          have hk1 : S k.var = true → k ∈ L₁ ∨ qlitNeg k ∈ L₁ := fun hkS =>
            Or.inl (hrest k hk hkS hkz).1
          have hnot2 : ¬(S k.var = true ∧ qlitNeg k ∈ L₂) := fun ⟨hkS, hnk2⟩ =>
            hdisj k (hrest k hk hkS hkz).1 hnk2
          fullGExchangeL (Γ₁ := []) (Γ₂ := []) D2 (substFVarSim σ₁ (qlitToQForm k))
            (fullGWeakenL D2 hD2
              (fullGCutUnary (lcQ_substFVarSim hσC 0 (qlitToQForm k) (lcQ_qlitToQForm k))
                (resPath_lit_base_1 L₁ L₂ P₂ S B hdisj hS k hk1 hnot2)
                (injLitToClauseSim σC hσC D hk))))

private theorem resPathClauseOverlap_size (L₁ L₂ : List QLit) (P₂ : Prefix) (S : Nat → Bool)
    (B : Nat) (hdisj : ∀ p ∈ L₁, qlitNeg p ∉ L₂) (hS : ∀ v, S v = true → v ∈ prefixVars P₂)
    (D : QClause) (z : QLit) (hzD : z ∈ D) (hzS : S z.var = true)
    (hz1 : qlitNeg z ∈ L₁) (hz2 : qlitNeg z ∈ L₂)
    (hrest : ∀ k ∈ D, S k.var = true → k ≠ z → k ∈ L₁ ∧ k ∈ L₂) :
    gDagSize (resPathClauseOverlap L₁ L₂ P₂ S B hdisj hS D z hzD hzS hz1 hz2 hrest) ≤
      300 * (D.length + 2) ^ 4 := by
  let σ₁ := resPathSub1 P₂ S B []; let σ₂ := resPathSub2 P₂ S B []
  let σC := resPathSubC L₁ L₂ P₂ S B []
  have hσ₁ : ∀ v, lcQ 0 (σ₁ v) = true := fun v => lcQ_of_isQFree (isQFree_resPathSub1 _ _ _ _ _)
  have hσ₂ : ∀ v, lcQ 0 (σ₂ v) = true := fun v => lcQ_of_isQFree (isQFree_resPathSub2 _ _ _ _ _)
  have hσC : ∀ v, lcQ 0 (σC v) = true := fun v => lcQ_of_isQFree (isQFree_resPathSubC _ _ _ _ _ _ _)
  let DC := substFVarSim σC (qclauseToQForm D); let D2 := substFVarSim σ₂ (qclauseToQForm D)
  have hD2_sz' : qSize D2 = qSize (substFVarSim σ₂ (qclauseToQForm D)) := rfl
  have hDC_sz' : qSize DC = qSize (substFVarSim σC (qclauseToQForm D)) := rfl
  have hDC_sz : qSize DC = qSize (substFVarSim (resPathSubC L₁ L₂ P₂ S B []) (qclauseToQForm D)) := rfl
  have hσ₂_sz : ∀ x, qSize (substFVarSim σ₂ x) = qSize (substFVarSim (resPathSub2 P₂ S B []) x) := fun _ => rfl
  have hσC_sz : ∀ x, qSize (substFVarSim σC x) = qSize (substFVarSim (resPathSubC L₁ L₂ P₂ S B []) x) := fun _ => rfl
  have hDC : qSize DC ≤ 9 * D.length + 3 :=
    Nat.le_trans (qSize_substFVarSim_le (qSize_resPathSubC_le L₁ L₂ P₂ S B []) (by omega) _)
      (by have := qSize_qclauseToQForm_le D; omega)
  have hD2 : qSize D2 ≤ 9 * D.length + 3 :=
    Nat.le_trans (qSize_substFVarSim_le (qSize_resPathSub2_le P₂ S B []) (by omega) _)
      (by have := qSize_qclauseToQForm_le D; omega)
  have hD12 : D.length + 2 ≤ (D.length + 2) ^ 2 := by
    rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
  have hD23 : (D.length + 2) ^ 2 ≤ (D.length + 2) ^ 3 := by
    have : 1 ≤ D.length + 2 := by omega
    exact Nat.pow_le_pow_right this (by decide : 2 ≤ 3)
  have hD13 : D.length + 2 ≤ (D.length + 2) ^ 3 := Nat.le_trans hD12 hD23
  have h4 : 4 ≤ (D.length + 2) ^ 2 := Nat.le_trans (by decide : 4 ≤ 2 ^ 2)
    (Nat.pow_le_pow_left (by omega : 2 ≤ D.length + 2) 2)
  have h4_3 : 4 ≤ (D.length + 2) ^ 3 := Nat.le_trans h4 hD23
  have hql1 := qListSize_map_substFVarSim_qlit σ₁ (qSize_resPathSub1_le P₂ S B []) D
  have hql2 := qListSize_map_substFVarSim_qlit σ₂ (qSize_resPathSub2_le P₂ S B []) D
  have hz1_s : qSize (substFVarSim σ₁ (qlitToQForm z)) ≤ 6 :=
    Nat.le_trans (qSize_substFVarSim_le (qSize_resPathSub1_le P₂ S B []) (by omega) _)
      (by have := qSize_qlitToQForm_le z; omega)
  have hz2_s : qSize (substFVarSim σ₂ (qlitToQForm z)) ≤ 6 :=
    Nat.le_trans (qSize_substFVarSim_le (qSize_resPathSub2_le P₂ S B []) (by omega) _)
      (by have := qSize_qlitToQForm_le z; omega)
  have hzC_s : qSize (substFVarSim σC (qlitToQForm z)) ≤ 6 :=
    Nat.le_trans (qSize_substFVarSim_le (qSize_resPathSubC_le L₁ L₂ P₂ S B []) (by omega) _)
      (by have := qSize_qlitToQForm_le z; omega)
  have hinner_b : gDagSize (fullGCastL (congrArg (fun x => [x, substFVarSim σ₁ (qlitToQForm z)])
      (substFVarSim_qclauseToQForm σ₂ D).symm)
      (fullGDisjLMap (fun m => substFVarSim σ₂ (qlitToQForm m))
        (fun γ h => (List.mem_singleton.mp h) ▸ lcQ_substFVarSim hσ₁ 0 (qlitToQForm z) (lcQ_qlitToQForm z))
        (fun δ h => (List.mem_singleton.mp h) ▸ lcQ_substFVarSim hσC 0 (qclauseToQForm D) (lcQ_qclauseToQForm D))
        D fun m hm =>
          if hmz : m = z then
            fullGCastL (congrArg (fun x =>
                [substFVarSim σ₂ (qlitToQForm m), substFVarSim σ₁ (qlitToQForm x)]) hmz)
              (fullGExchangeL (Γ₁ := []) (Γ₂ := []) (substFVarSim σ₁ (qlitToQForm m))
                (substFVarSim σ₂ (qlitToQForm m))
                (fullGCastL (congrArg (fun x =>
                    [substFVarSim σ₁ (qlitToQForm x), substFVarSim σ₂ (qlitToQForm x)]) hmz.symm)
                  (fullGCut (substFVarSim σC (qlitToQForm z))
                (lcQ_substFVarSim hσC 0 (qlitToQForm z) (lcQ_qlitToQForm z))
                (fullGExchangeR (Δ₁ := []) (Δ₂ := []) DC (substFVarSim σC (qlitToQForm z))
                  (fullGWeakenR DC (lcQ_substFVarSim hσC 0 (qclauseToQForm D) (lcQ_qclauseToQForm D))
                    (resPath_lit_overlap L₁ L₂ P₂ S B hdisj hS z hzS hz1 hz2)))
                (fullGExchangeL (Γ₁ := []) (Γ₂ := [substFVarSim σ₂ (qlitToQForm z)])
                  (substFVarSim σ₁ (qlitToQForm z)) (substFVarSim σC (qlitToQForm z))
                  (fullGExchangeL (Γ₁ := [substFVarSim σ₁ (qlitToQForm z)]) (Γ₂ := [])
                    (substFVarSim σ₂ (qlitToQForm z)) (substFVarSim σC (qlitToQForm z))
                    (fullGWeakenL (substFVarSim σ₁ (qlitToQForm z))
                      (lcQ_substFVarSim hσ₁ 0 (qlitToQForm z) (lcQ_qlitToQForm z))
                      (fullGWeakenL (substFVarSim σ₂ (qlitToQForm z))
                        (lcQ_substFVarSim hσ₂ 0 (qlitToQForm z) (lcQ_qlitToQForm z))
                        (injLitToClauseSim σC hσC D hzD))))))))
          else
            fullGExchangeL (Γ₁ := []) (Γ₂ := []) (substFVarSim σ₁ (qlitToQForm z))
              (substFVarSim σ₂ (qlitToQForm m))
              (fullGWeakenL (substFVarSim σ₁ (qlitToQForm z))
                (lcQ_substFVarSim hσ₁ 0 (qlitToQForm z) (lcQ_qlitToQForm z))
                (fullGCutUnary (lcQ_substFVarSim hσC 0 (qlitToQForm m) (lcQ_qlitToQForm m))
                  (resPath_lit_base_2 L₁ L₂ P₂ S B hdisj hS m (fun hmS => Or.inl (hrest m hm hmS hmz).2)
                    fun ⟨hmS, hnm1⟩ => hdisj _ hnm1 (by simpa [qlitNeg_qlitNeg] using (hrest m hm hmS hmz).2))
                  (injLitToClauseSim σC hσC D hm))))) ≤ 200 * (D.length + 2) ^ 3 := by
    rw [fullGCastL_size]
    have hdm := fullGDisjLMap_size (fun m => substFVarSim σ₂ (qlitToQForm m))
      (Γ := [substFVarSim σ₁ (qlitToQForm z)]) (Δ := [DC])
      (fun γ h => (List.mem_singleton.mp h) ▸ lcQ_substFVarSim hσ₁ 0 (qlitToQForm z) (lcQ_qlitToQForm z))
      (fun δ h => (List.mem_singleton.mp h) ▸ lcQ_substFVarSim hσC 0 (qclauseToQForm D) (lcQ_qclauseToQForm D))
      D (120 * (D.length + 2) ^ 2)
        (fun m hm =>
          if hmz : m = z then
            fullGCastL (congrArg (fun x =>
                [substFVarSim σ₂ (qlitToQForm m), substFVarSim σ₁ (qlitToQForm x)]) hmz)
              (fullGExchangeL (Γ₁ := []) (Γ₂ := []) (substFVarSim σ₁ (qlitToQForm m))
                (substFVarSim σ₂ (qlitToQForm m))
                (fullGCastL (congrArg (fun x =>
                    [substFVarSim σ₁ (qlitToQForm x), substFVarSim σ₂ (qlitToQForm x)]) hmz.symm)
                  (fullGCut (substFVarSim σC (qlitToQForm z))
                (lcQ_substFVarSim hσC 0 (qlitToQForm z) (lcQ_qlitToQForm z))
                (fullGExchangeR (Δ₁ := []) (Δ₂ := []) DC (substFVarSim σC (qlitToQForm z))
                  (fullGWeakenR DC (lcQ_substFVarSim hσC 0 (qclauseToQForm D) (lcQ_qclauseToQForm D))
                    (resPath_lit_overlap L₁ L₂ P₂ S B hdisj hS z hzS hz1 hz2)))
                (fullGExchangeL (Γ₁ := []) (Γ₂ := [substFVarSim σ₂ (qlitToQForm z)])
                  (substFVarSim σ₁ (qlitToQForm z)) (substFVarSim σC (qlitToQForm z))
                  (fullGExchangeL (Γ₁ := [substFVarSim σ₁ (qlitToQForm z)]) (Γ₂ := [])
                    (substFVarSim σ₂ (qlitToQForm z)) (substFVarSim σC (qlitToQForm z))
                    (fullGWeakenL (substFVarSim σ₁ (qlitToQForm z))
                      (lcQ_substFVarSim hσ₁ 0 (qlitToQForm z) (lcQ_qlitToQForm z))
                      (fullGWeakenL (substFVarSim σ₂ (qlitToQForm z))
                        (lcQ_substFVarSim hσ₂ 0 (qlitToQForm z) (lcQ_qlitToQForm z))
                        (injLitToClauseSim σC hσC D hzD))))))))
          else
            fullGExchangeL (Γ₁ := []) (Γ₂ := []) (substFVarSim σ₁ (qlitToQForm z))
              (substFVarSim σ₂ (qlitToQForm m))
              (fullGWeakenL (substFVarSim σ₁ (qlitToQForm z))
                (lcQ_substFVarSim hσ₁ 0 (qlitToQForm z) (lcQ_qlitToQForm z))
                (fullGCutUnary (lcQ_substFVarSim hσC 0 (qlitToQForm m) (lcQ_qlitToQForm m))
                  (resPath_lit_base_2 L₁ L₂ P₂ S B hdisj hS m (fun hmS => Or.inl (hrest m hm hmS hmz).2)
                    fun ⟨hmS, hnm1⟩ => hdisj _ hnm1 (by simpa [qlitNeg_qlitNeg] using (hrest m hm hmS hmz).2))
                  (injLitToClauseSim σC hσC D hm))))
        fun m hm => by
        by_cases hmz : m = z
        · simp only [hmz, ↓reduceDIte, fullGCastL_size, fullGExchangeL_size, fullGCut_size,
            fullGExchangeR_size, fullGWeakenR_size, fullGWeakenL_size]
          have hov := resPath_lit_overlap_size L₁ L₂ P₂ S B hdisj hS z hzS hz1 hz2
          have hi := injLitToClauseSim_size σC hσC (qSize_resPathSubC_le L₁ L₂ P₂ S B []) D hzD
          have hm1 : qSize (substFVarSim σ₁ (qlitToQForm z)) ≤ 6 := hz1_s
          have hm2 : qSize (substFVarSim σ₂ (qlitToQForm z)) ≤ 6 := hz2_s
          simp only [List.nil_append, List.cons_append, List.append, seqSize, qListSize] at *
          dsimp only [DC] at hDC ⊢
          have h10 : 7 * (6 + 6 + 6 + qSize (substFVarSim σC (qclauseToQForm D)) + 4) ≤
              45 * (D.length + 2) ^ 2 := by
            have hD9 : qSize (substFVarSim σC (qclauseToQForm D)) ≤ 9 * D.length + 3 := hDC
            have : (D.length + 2) ^ 2 = (D.length + 2) * (D.length + 2) := Nat.pow_two _
            nlinarith
          omega
        · simp only [hmz, ↓reduceDIte, fullGExchangeL_size, fullGWeakenL_size]
          have hcu := fullGCutUnary_size (lcQ_substFVarSim hσC 0 (qlitToQForm m) (lcQ_qlitToQForm m))
            (resPath_lit_base_2 L₁ L₂ P₂ S B hdisj hS m (fun hmS => Or.inl (hrest m hm hmS hmz).2)
              fun ⟨hmS, hnm1⟩ => hdisj _ hnm1 (by simpa [qlitNeg_qlitNeg] using (hrest m hm hmS hmz).2))
            (injLitToClauseSim σC hσC D hm)
          have hl := resPath_lit_base_2_size L₁ L₂ P₂ S B hdisj hS m (fun hmS => Or.inl (hrest m hm hmS hmz).2)
            fun ⟨hmS, hnm1⟩ => hdisj _ hnm1 (by simpa [qlitNeg_qlitNeg] using (hrest m hm hmS hmz).2)
          have hi := injLitToClauseSim_size σC hσC (qSize_resPathSubC_le L₁ L₂ P₂ S B []) D hm
          have hm2 : qSize (substFVarSim (resPathSub2 P₂ S B []) (qlitToQForm m)) ≤ 6 :=
            Nat.le_trans (qSize_substFVarSim_le (qSize_resPathSub2_le P₂ S B []) (by omega) _)
              (by have := qSize_qlitToQForm_le m; omega)
          have hmC : qSize (substFVarSim σC (qlitToQForm m)) ≤ 6 :=
            Nat.le_trans (qSize_substFVarSim_le (qSize_resPathSubC_le L₁ L₂ P₂ S B []) (by omega) _)
              (by have := qSize_qlitToQForm_le m; omega)
          simp only [List.nil_append, seqSize, qListSize] at hcu ⊢
          simp only [hDC_sz] at hDC ⊢
          simp only [hσ₂_sz] at ⊢
          simp only [hσC_sz] at hcu hmC ⊢
          omega
    have hin : 120 * (D.length + 2) ^ 2 + 2 * qListSize (D.map fun m => substFVarSim σ₂ (qlitToQForm m)) +
        seqSize [substFVarSim σ₁ (qlitToQForm z)] [DC] + 4 ≤ 200 * (D.length + 2) ^ 2 := by
      simp only [seqSize, qListSize]; omega
    have hq_le : (D.length + 1) * (200 * (D.length + 2) ^ 2) ≤ 200 * (D.length + 2) ^ 3 := by
      calc (D.length + 1) * (200 * (D.length + 2) ^ 2)
          ≤ (D.length + 2) * (200 * (D.length + 2) ^ 2) := Nat.mul_le_mul_right _ (by omega)
        _ = 200 * ((D.length + 2) ^ 2 * (D.length + 2)) := by
            rw [Nat.mul_left_comm, Nat.mul_comm (D.length + 2) ((D.length + 2) ^ 2)]
        _ = 200 * (D.length + 2) ^ 3 := rfl
    exact Nat.le_trans hdm (Nat.le_trans (Nat.mul_le_mul_left _ hin) hq_le)
  dsimp only [resPathClauseOverlap]; rw [fullGCastL_size]
  have houter := fullGDisjLMap_size (fun k => substFVarSim σ₁ (qlitToQForm k))
    (Γ := [D2]) (Δ := [DC])
    (fun γ h => (List.mem_singleton.mp h) ▸ lcQ_substFVarSim hσ₂ 0 (qclauseToQForm D) (lcQ_qclauseToQForm D))
    (fun δ h => (List.mem_singleton.mp h) ▸ lcQ_substFVarSim hσC 0 (qclauseToQForm D) (lcQ_qclauseToQForm D))
    D (240 * (D.length + 2) ^ 3)
      (fun k hk =>
        if hkz : k = z then
          fullGExchangeL (Γ₁ := []) (Γ₂ := []) D2 (substFVarSim σ₁ (qlitToQForm k))
            (fullGCastL (congrArg (fun x => [D2, substFVarSim σ₁ (qlitToQForm x)]) hkz.symm)
              (fullGCastL (congrArg (fun x => [x, substFVarSim σ₁ (qlitToQForm z)])
                  (substFVarSim_qclauseToQForm σ₂ D).symm)
                (fullGDisjLMap (fun m => substFVarSim σ₂ (qlitToQForm m))
                  (fun γ h => (List.mem_singleton.mp h) ▸
                    lcQ_substFVarSim hσ₁ 0 (qlitToQForm z) (lcQ_qlitToQForm z))
                  (fun δ h => (List.mem_singleton.mp h) ▸
                    lcQ_substFVarSim hσC 0 (qclauseToQForm D) (lcQ_qclauseToQForm D))
                  D fun m hm =>
                    if hmz : m = z then
                      fullGCastL (congrArg (fun x =>
                          [substFVarSim σ₂ (qlitToQForm m), substFVarSim σ₁ (qlitToQForm x)]) hmz)
                        (fullGExchangeL (Γ₁ := []) (Γ₂ := []) (substFVarSim σ₁ (qlitToQForm m))
                          (substFVarSim σ₂ (qlitToQForm m))
                          (fullGCastL (congrArg (fun x =>
                              [substFVarSim σ₁ (qlitToQForm x), substFVarSim σ₂ (qlitToQForm x)]) hmz.symm)
                            (fullGCut (substFVarSim σC (qlitToQForm z))
                              (lcQ_substFVarSim hσC 0 (qlitToQForm z) (lcQ_qlitToQForm z))
                              (fullGExchangeR (Δ₁ := []) (Δ₂ := []) DC (substFVarSim σC (qlitToQForm z))
                                (fullGWeakenR DC
                                  (lcQ_substFVarSim hσC 0 (qclauseToQForm D) (lcQ_qclauseToQForm D))
                                  (resPath_lit_overlap L₁ L₂ P₂ S B hdisj hS z hzS hz1 hz2)))
                              (fullGExchangeL (Γ₁ := []) (Γ₂ := [substFVarSim σ₂ (qlitToQForm z)])
                                (substFVarSim σ₁ (qlitToQForm z)) (substFVarSim σC (qlitToQForm z))
                                (fullGExchangeL (Γ₁ := [substFVarSim σ₁ (qlitToQForm z)]) (Γ₂ := [])
                                  (substFVarSim σ₂ (qlitToQForm z)) (substFVarSim σC (qlitToQForm z))
                                  (fullGWeakenL (substFVarSim σ₁ (qlitToQForm z))
                                    (lcQ_substFVarSim hσ₁ 0 (qlitToQForm z) (lcQ_qlitToQForm z))
                                    (fullGWeakenL (substFVarSim σ₂ (qlitToQForm z))
                                      (lcQ_substFVarSim hσ₂ 0 (qlitToQForm z) (lcQ_qlitToQForm z))
                                      (injLitToClauseSim σC hσC D hzD))))))))
                    else
                      fullGExchangeL (Γ₁ := []) (Γ₂ := []) (substFVarSim σ₁ (qlitToQForm z))
                        (substFVarSim σ₂ (qlitToQForm m))
                        (fullGWeakenL (substFVarSim σ₁ (qlitToQForm z))
                          (lcQ_substFVarSim hσ₁ 0 (qlitToQForm z) (lcQ_qlitToQForm z))
                          (fullGCutUnary (lcQ_substFVarSim hσC 0 (qlitToQForm m) (lcQ_qlitToQForm m))
                            (resPath_lit_base_2 L₁ L₂ P₂ S B hdisj hS m
                              (fun hmS => Or.inl (hrest m hm hmS hmz).2)
                              fun ⟨hmS, hnm1⟩ => hdisj _ hnm1
                                (by simpa [qlitNeg_qlitNeg] using (hrest m hm hmS hmz).2))
                            (injLitToClauseSim σC hσC D hm))))))
        else
          fullGExchangeL (Γ₁ := []) (Γ₂ := []) D2 (substFVarSim σ₁ (qlitToQForm k))
            (fullGWeakenL D2 (lcQ_substFVarSim hσ₂ 0 (qclauseToQForm D) (lcQ_qclauseToQForm D))
              (fullGCutUnary (lcQ_substFVarSim hσC 0 (qlitToQForm k) (lcQ_qlitToQForm k))
                (resPath_lit_base_1 L₁ L₂ P₂ S B hdisj hS k (fun hkS => Or.inl (hrest k hk hkS hkz).1)
                  fun ⟨hkS, hnk2⟩ => hdisj k (hrest k hk hkS hkz).1 hnk2)
                (injLitToClauseSim σC hσC D hk))))
      fun k hk => by
      by_cases hkz : k = z
      · simp only [hkz, ↓reduceDIte, fullGExchangeL_size, fullGCastL_size]
        rw [fullGCastL_size] at hinner_b
        simp only [List.nil_append, List.append, seqSize, qListSize] at hinner_b ⊢
        simp only [hD2_sz'] at hD2 ⊢
        simp only [hDC_sz'] at hDC ⊢
        have hlin : qSize (substFVarSim σ₁ (qlitToQForm z)) +
            qSize (substFVarSim σ₂ (qclauseToQForm D)) +
            qSize (substFVarSim σC (qclauseToQForm D)) + 2 ≤ 40 * (D.length + 2) ^ 3 := by omega
        have : 200 * (D.length + 2) ^ 3 + 40 * (D.length + 2) ^ 3 ≤ 240 * (D.length + 2) ^ 3 := by omega
        omega
      · simp only [hkz, ↓reduceDIte, fullGExchangeL_size, fullGWeakenL_size]
        have hcu := fullGCutUnary_size (lcQ_substFVarSim hσC 0 (qlitToQForm k) (lcQ_qlitToQForm k))
          (resPath_lit_base_1 L₁ L₂ P₂ S B hdisj hS k (fun hkS => Or.inl (hrest k hk hkS hkz).1)
            fun ⟨hkS, hnk2⟩ => hdisj k (hrest k hk hkS hkz).1 hnk2)
          (injLitToClauseSim σC hσC D hk)
        have hl := resPath_lit_base_1_size L₁ L₂ P₂ S B hdisj hS k (fun hkS => Or.inl (hrest k hk hkS hkz).1)
          fun ⟨hkS, hnk2⟩ => hdisj k (hrest k hk hkS hkz).1 hnk2
        have hi := injLitToClauseSim_size σC hσC (qSize_resPathSubC_le L₁ L₂ P₂ S B []) D hk
        have hk1 : qSize (substFVarSim σ₁ (qlitToQForm k)) ≤ 6 :=
          Nat.le_trans (qSize_substFVarSim_le (qSize_resPathSub1_le P₂ S B []) (by omega) _)
            (by have := qSize_qlitToQForm_le k; omega)
        have hkC : qSize (substFVarSim σC (qlitToQForm k)) ≤ 6 :=
          Nat.le_trans (qSize_substFVarSim_le (qSize_resPathSubC_le L₁ L₂ P₂ S B []) (by omega) _)
            (by have := qSize_qlitToQForm_le k; omega)
        simp only [List.nil_append, seqSize, qListSize] at hcu ⊢
        dsimp only [σ₁, σ₂, σC, D2, DC] at *
        omega
  have hin2 : 240 * (D.length + 2) ^ 3 + 2 * qListSize (D.map fun k => substFVarSim σ₁ (qlitToQForm k)) +
      seqSize [D2] [DC] + 4 ≤ 300 * (D.length + 2) ^ 3 := by
    simp only [seqSize, qListSize]; omega
  calc _
      ≤ (D.length + 1) * (300 * (D.length + 2) ^ 3) := Nat.le_trans houter (Nat.mul_le_mul_left _ hin2)
    _ ≤ (D.length + 2) * (300 * (D.length + 2) ^ 3) := Nat.mul_le_mul_right _ (by omega)
    _ = 300 * ((D.length + 2) ^ 3 * (D.length + 2)) := by
        rw [Nat.mul_left_comm, Nat.mul_comm (D.length + 2) ((D.length + 2) ^ 3)]
    _ = 300 * (D.length + 2) ^ 4 := rfl

private theorem resPath_overlap_notin_chi1 {ϕ χ₁ : List QClause} {S : Nat → Bool} {D : QClause}
    (hD1 : D ∈ resPathClauses ϕ χ₁ S)
    (hD2 : D ∈ resPathClauses ϕ (ϕ.filter fun E => !decide (E ∈ resPathClauses ϕ χ₁ S)) S) :
    D ∉ χ₁ := by
  intro hc
  have hdisj := resPath_lits_disjoint_neg ϕ χ₁ S
  rcases resPathClauses_iff.mp hD2 with h2 | ⟨_, p₂, hp2, hp2D⟩
  · rw [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at h2
    exact h2.2 hD1
  · have hS2 : S (qlitNeg p₂).var = true := by
      simpa only [qlitNeg_var] using mem_resPathLits_S hp2
    have h1 : qlitNeg p₂ ∈ resPathLits ϕ χ₁ S := mem_resPathLits_of_init hc hp2D hS2
    exact hdisj (qlitNeg p₂) h1 (by simpa only [qlitNeg_qlitNeg] using hp2)

private def fullGCut2to1Thm3 {A B M D : QForm}
    (hA : lcQ 0 A = true) (hB : lcQ 0 B = true) (hM : lcQ 0 M = true) (hD : lcQ 0 D = true)
    (d1 : FullGProof [A, B] [M]) (d2 : FullGProof [M] [D]) : FullGProof [A, B] [D] :=
  fullGCut M hM
    (fullGExchangeR (Δ₁ := []) (Δ₂ := []) D M (fullGWeakenR D hD d1))
    (fullGExchangeL (Γ₁ := []) (Γ₂ := [B]) A M
      (fullGExchangeL (Γ₁ := [A]) (Γ₂ := []) B M
        (fullGWeakenL A hA (fullGWeakenL B hB d2))))

private theorem fullGCut2to1Thm3_size {A B M D : QForm}
    (hA : lcQ 0 A = true) (hB : lcQ 0 B = true) (hM : lcQ 0 M = true) (hD : lcQ 0 D = true)
    (d1 : FullGProof [A, B] [M]) (d2 : FullGProof [M] [D]) :
    gDagSize (fullGCut2to1Thm3 hA hB hM hD d1 d2) ≤
      gDagSize d1 + gDagSize d2 + 12 * (qSize A + qSize B + qSize M + qSize D + 2) := by
  dsimp only [fullGCut2to1Thm3]
  rw [fullGCut_size, fullGExchangeR_size, fullGWeakenR_size,
    fullGExchangeL_size, fullGExchangeL_size, fullGWeakenL_size, fullGWeakenL_size]
  simp only [List.nil_append, List.cons_append, List.append, seqSize, qListSize]
  omega

private def findOverlapLit (L₁ L₂ : List QLit) (S : Nat → Bool) (D : QClause)
    (hdisj : ∀ p ∈ L₁, qlitNeg p ∉ L₂)
    (hov : ∃ z, z ∈ D ∧ S z.var = true ∧ qlitNeg z ∈ L₁ ∧ qlitNeg z ∈ L₂ ∧
      ∀ k ∈ D, S k.var = true → k ≠ z → k ∈ L₁ ∧ k ∈ L₂) :
    { z : QLit // z ∈ D ∧ S z.var = true ∧ qlitNeg z ∈ L₁ ∧ qlitNeg z ∈ L₂ ∧
      ∀ k ∈ D, S k.var = true → k ≠ z → k ∈ L₁ ∧ k ∈ L₂ } :=
  let pred : QLit → Bool := fun k => S k.var && decide (qlitNeg k ∈ L₁) && decide (qlitNeg k ∈ L₂)
  match hfz : D.find? pred with
  | none =>
      False.elim (by
        obtain ⟨z₀, hz0D, hz0S, hz01, hz02, _⟩ := hov
        have hf := List.find?_eq_none.mp hfz z₀ hz0D
        simp [pred, hz0S, hz01, hz02] at hf)
  | some z =>
      have hzD : z ∈ D := List.mem_of_find?_eq_some hfz
      have hpred : pred z = true := List.find?_some hfz
      have hzS : S z.var = true :=
        ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hpred).1).1
      have hz1 : qlitNeg z ∈ L₁ :=
        of_decide_eq_true ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hpred).1).2
      have hz2 : qlitNeg z ∈ L₂ := of_decide_eq_true ((Bool.and_eq_true _ _).mp hpred).2
      have hrest : ∀ k ∈ D, S k.var = true → k ≠ z → k ∈ L₁ ∧ k ∈ L₂ := by
        obtain ⟨z₀, _, _, _, _, hz0_rest⟩ := hov
        have hz_eq : z = z₀ := by
          by_contra hne
          exact hdisj z (hz0_rest z hzD hzS hne).1 hz2
        subst hz_eq; exact hz0_rest
      ⟨z, hzD, hzS, hz1, hz2, hrest⟩

private def resPathBaseClause (ϕ χ₁ : List QClause) (S : Nat → Bool) (P₂ : Prefix) (B : Nat)
    (hsub : ∀ c ∈ χ₁, c ∈ ϕ) (hS : ∀ v, S v = true → v ∈ prefixVars P₂)
    (D : QClause) (hD : D ∈ ϕ) :
    let ϕ₁ := resPathClauses ϕ χ₁ S
    let ϕ₂' := ϕ.filter fun D => !decide (D ∈ χ₁)
    let L₁ := resPathLits ϕ χ₁ S
    let L₂ := resPathLits ϕ (ϕ.filter fun D => !decide (D ∈ ϕ₁)) S
    FullGProof
      [substFVarSim (resPathSub1 P₂ S B []) (matrixToQForm ϕ₁),
       substFVarSim (resPathSub2 P₂ S B []) (matrixToQForm ϕ₂')]
      [substFVarSim (resPathSubC L₁ L₂ P₂ S B []) (qclauseToQForm D)] :=
  let ϕ₁ := resPathClauses ϕ χ₁ S
  let χ₂ := ϕ.filter fun D => !decide (D ∈ ϕ₁)
  let ϕ₂ := resPathClauses ϕ χ₂ S
  let ϕ₂' := ϕ.filter fun D => !decide (D ∈ χ₁)
  let L₁ := resPathLits ϕ χ₁ S
  let L₂ := resPathLits ϕ χ₂ S
  let σ₁ := resPathSub1 P₂ S B []; let σ₂ := resPathSub2 P₂ S B []
  let σC := resPathSubC L₁ L₂ P₂ S B []
  have hσ₁ : ∀ v, lcQ 0 (σ₁ v) = true := fun v => lcQ_of_isQFree (isQFree_resPathSub1 _ _ _ _ _)
  have hσ₂ : ∀ v, lcQ 0 (σ₂ v) = true := fun v => lcQ_of_isQFree (isQFree_resPathSub2 _ _ _ _ _)
  have hσC : ∀ v, lcQ 0 (σC v) = true := fun v => lcQ_of_isQFree (isQFree_resPathSubC _ _ _ _ _ _ _)
  have hdisj : ∀ p ∈ L₁, qlitNeg p ∉ L₂ := resPath_lits_disjoint_neg ϕ χ₁ S
  have hM1 : lcQ 0 (substFVarSim σ₁ (matrixToQForm ϕ₁)) = true :=
    lcQ_substFVarSim hσ₁ 0 _ (lcQ_matrixToQForm _)
  have hM2 : lcQ 0 (substFVarSim σ₂ (matrixToQForm ϕ₂')) = true :=
    lcQ_substFVarSim hσ₂ 0 _ (lcQ_matrixToQForm _)
  have hDC : lcQ 0 (substFVarSim σC (qclauseToQForm D)) = true :=
    lcQ_substFVarSim hσC 0 _ (lcQ_qclauseToQForm _)
  have hD1_lc : lcQ 0 (substFVarSim σ₁ (qclauseToQForm D)) = true :=
    lcQ_substFVarSim hσ₁ 0 _ (lcQ_qclauseToQForm _)
  have hD2_lc : lcQ 0 (substFVarSim σ₂ (qclauseToQForm D)) = true :=
    lcQ_substFVarSim hσ₂ 0 _ (lcQ_qclauseToQForm _)
  if h1 : D ∈ ϕ₁ then
    have hp1 : FullGProof [substFVarSim σ₁ (matrixToQForm ϕ₁)] [substFVarSim σ₁ (qclauseToQForm D)] :=
      fullGCastL (congrArg (fun x => [x]) (substFVarSim_matrixToQForm σ₁ ϕ₁).symm)
        (fullGConjProjMem (ϕ₁.map fun c => substFVarSim σ₁ (qclauseToQForm c))
          (List.mem_map_of_mem h1) fun φ hφ => by
            obtain ⟨c, _, rfl⟩ := List.mem_map.mp hφ
            exact lcQ_substFVarSim hσ₁ 0 _ (lcQ_qclauseToQForm c))
    if h2 : D ∈ ϕ₂ then
      have hD_p2' : D ∈ ϕ₂' := List.mem_filter.mpr ⟨hD, by
        simp only [Bool.not_eq_true', decide_eq_false_iff_not]
        exact resPath_overlap_notin_chi1 h1 h2⟩
      have hp2 : FullGProof [substFVarSim σ₂ (matrixToQForm ϕ₂')] [substFVarSim σ₂ (qclauseToQForm D)] :=
        fullGCastL (congrArg (fun x => [x]) (substFVarSim_matrixToQForm σ₂ ϕ₂').symm)
          (fullGConjProjMem (ϕ₂'.map fun c => substFVarSim σ₂ (qclauseToQForm c))
            (List.mem_map_of_mem hD_p2') fun φ hφ => by
              obtain ⟨c, _, rfl⟩ := List.mem_map.mp hφ
              exact lcQ_substFVarSim hσ₂ 0 _ (lcQ_qclauseToQForm c))
      let oz := findOverlapLit L₁ L₂ S D hdisj (resPath_overlap_entry_lit ϕ χ₁ S D h1 h2)
      let z := oz.1; have hzs := oz.2
      let d_ov := resPathClauseOverlap L₁ L₂ P₂ S B hdisj hS D z hzs.1 hzs.2.1 hzs.2.2.1 hzs.2.2.2.1
        hzs.2.2.2.2
      let d_sub1 : FullGProof [substFVarSim σ₁ (matrixToQForm ϕ₁), substFVarSim σ₂ (qclauseToQForm D)]
          [substFVarSim σC (qclauseToQForm D)] :=
        fullGCut (substFVarSim σ₁ (qclauseToQForm D)) hD1_lc
          (fullGExchangeR (Δ₁ := []) (Δ₂ := []) (substFVarSim σC (qclauseToQForm D))
            (substFVarSim σ₁ (qclauseToQForm D))
            (fullGWeakenR (substFVarSim σC (qclauseToQForm D)) hDC
              (fullGExchangeL (Γ₁ := []) (Γ₂ := []) (substFVarSim σ₂ (qclauseToQForm D))
                (substFVarSim σ₁ (matrixToQForm ϕ₁))
                (fullGWeakenL (substFVarSim σ₂ (qclauseToQForm D)) hD2_lc hp1))))
          (fullGExchangeL (Γ₁ := []) (Γ₂ := [substFVarSim σ₂ (qclauseToQForm D)])
            (substFVarSim σ₁ (matrixToQForm ϕ₁)) (substFVarSim σ₁ (qclauseToQForm D))
            (fullGWeakenL (substFVarSim σ₁ (matrixToQForm ϕ₁)) hM1 d_ov))
      fullGCut (substFVarSim σ₂ (qclauseToQForm D)) hD2_lc
        (fullGExchangeR (Δ₁ := []) (Δ₂ := []) (substFVarSim σC (qclauseToQForm D))
          (substFVarSim σ₂ (qclauseToQForm D))
          (fullGWeakenR (substFVarSim σC (qclauseToQForm D)) hDC
            (fullGWeakenL (substFVarSim σ₁ (matrixToQForm ϕ₁)) hM1 hp2)))
        (fullGExchangeL (Γ₁ := [substFVarSim σ₂ (qclauseToQForm D)]) (Γ₂ := [])
          (substFVarSim σ₂ (matrixToQForm ϕ₂')) (substFVarSim σ₁ (matrixToQForm ϕ₁))
          (fullGExchangeL (Γ₁ := []) (Γ₂ := [substFVarSim σ₁ (matrixToQForm ϕ₁)])
            (substFVarSim σ₂ (matrixToQForm ϕ₂')) (substFVarSim σ₂ (qclauseToQForm D))
            (fullGWeakenL (substFVarSim σ₂ (matrixToQForm ϕ₂')) hM2
              (fullGExchangeL (Γ₁ := []) (Γ₂ := []) (substFVarSim σ₁ (matrixToQForm ϕ₁))
                (substFVarSim σ₂ (qclauseToQForm D)) d_sub1))))
    else
      have d_c1 := resPathClause1 L₁ L₂ P₂ S B hdisj hS D
        (fun k hk hkS => resPath_phi1_clause_lits ϕ χ₁ S h1 hk hkS)
        (fun k hk hkS => resPath_phi1_diff_phi2_not_neg_l2 ϕ χ₁ S hsub D h1 h2 k hk hkS)
      fullGExchangeL (Γ₁ := []) (Γ₂ := []) (substFVarSim σ₂ (matrixToQForm ϕ₂'))
        (substFVarSim σ₁ (matrixToQForm ϕ₁))
        (fullGWeakenL (substFVarSim σ₂ (matrixToQForm ϕ₂')) hM2
          (fullGCutUnary hD1_lc hp1 d_c1))
  else
    have hD_chi2 : D ∈ χ₂ := List.mem_filter.mpr ⟨hD, by simp [h1]⟩
    have hD_p2 : D ∈ ϕ₂ := mem_resPathClauses_of_mem_chi hD_chi2
    have hD_p2' : D ∈ ϕ₂' := List.mem_filter.mpr ⟨hD, by
      simp only [Bool.not_eq_true', decide_eq_false_iff_not]
      exact fun hc => h1 (mem_resPathClauses_of_mem_chi hc)⟩
    have hp2 : FullGProof [substFVarSim σ₂ (matrixToQForm ϕ₂')] [substFVarSim σ₂ (qclauseToQForm D)] :=
      fullGCastL (congrArg (fun x => [x]) (substFVarSim_matrixToQForm σ₂ ϕ₂').symm)
        (fullGConjProjMem (ϕ₂'.map fun c => substFVarSim σ₂ (qclauseToQForm c))
          (List.mem_map_of_mem hD_p2') fun φ hφ => by
            obtain ⟨c, _, rfl⟩ := List.mem_map.mp hφ
            exact lcQ_substFVarSim hσ₂ 0 _ (lcQ_qclauseToQForm c))
    have d_c2 := resPathClause2 L₁ L₂ P₂ S B hdisj hS D
      (fun k hk hkS => resPath_phi1_clause_lits ϕ χ₂ S hD_p2 hk hkS)
      (fun k hk hkS => resPath_phi2_diff_phi1_not_neg_l1 ϕ χ₁ S D hD_p2 h1 k hk hkS)
    fullGWeakenL (substFVarSim σ₁ (matrixToQForm ϕ₁)) hM1
      (fullGCutUnary hD2_lc hp2 d_c2)

private theorem nodup_subset_len_le {α : Type} [DecidableEq α] :
    ∀ {l₁ l₂ : List α}, l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, l₂, hnd, hsub => by
      obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
      have hx2 : x ∈ l₂ := hsub x List.mem_cons_self
      have hsub2 : ∀ y ∈ xs, y ∈ l₂.erase x := fun y hy =>
        (List.mem_erase_of_ne (fun heq => hx (by subst heq; exact hy))).mpr
          (hsub y (List.mem_cons_of_mem _ hy))
      have ih := nodup_subset_len_le hxs hsub2
      have hlen : (l₂.erase x).length + 1 = l₂.length := by
        rw [List.length_erase_of_mem hx2]
        have hp : 0 < l₂.length := List.length_pos_of_mem hx2
        omega
      simp only [List.length_cons]
      omega

private theorem resPathClauses_length_le (ϕ χ₁ : List QClause) (S : Nat → Bool)
    (hsub : ∀ c ∈ χ₁, c ∈ ϕ) : (resPathClauses ϕ χ₁ S).length ≤ ϕ.length :=
  nodup_subset_len_le (nodup_qratDedup _) fun _ hc => mem_phi_of_mem_resPathClauses hsub hc

private theorem qSize_matrixToQForm_filter_le (p : QClause → Bool) (ϕ : List QClause) :
    qSize (matrixToQForm (ϕ.filter p)) ≤ qSize (matrixToQForm ϕ) := by
  have hfm := qListSize_filter_le qclauseToQForm p ϕ
  have hfl := List.length_filter_le p ϕ
  simp only [matrixToQForm, qSize_qConj, List.length_map] at hfm ⊢
  omega

private theorem qSize_resPathClauses_le (ϕ χ₁ : List QClause) (S : Nat → Bool)
    (hsub : ∀ c ∈ χ₁, c ∈ ϕ) (σ : Nat → QForm) (hK : ∀ v, qSize (σ v) ≤ 3) :
    let ϕ₁ := resPathClauses ϕ χ₁ S
    qListSize (ϕ₁.map fun c => substFVarSim σ (qclauseToQForm c)) ≤
      10 * ϕ.length * (qSize (matrixToQForm ϕ) + 1) := by
  intro ϕ₁
  have hsub1 : ∀ c ∈ ϕ₁, c ∈ ϕ := fun c hc => mem_phi_of_mem_resPathClauses hsub hc
  have hlen := resPathClauses_length_le ϕ χ₁ S hsub
  have hql : ∀ xs : List QClause, (∀ c ∈ xs, c ∈ ϕ) →
      qListSize (xs.map fun c => substFVarSim σ (qclauseToQForm c)) ≤
        xs.length * (10 * (qSize (matrixToQForm ϕ) + 1)) := by
    intro xs hxs
    induction xs with
    | nil => simp [qListSize]
    | cons c cs ih =>
        have hcM := max_clause_len_of_mem (hxs c List.mem_cons_self)
        have hc_s : qSize (substFVarSim σ (qclauseToQForm c)) ≤
            10 * (qSize (matrixToQForm ϕ) + 1) := by
          have h1 := qSize_substFVarSim_le hK (by omega : 1 ≤ 3) (qclauseToQForm c)
          have h2 := qSize_qclauseToQForm_le c
          omega
        have ih' := ih fun d hd => hxs d (List.mem_cons_of_mem _ hd)
        simp only [List.map_cons, qListSize, List.length_cons]
        rw [Nat.add_mul, Nat.one_mul]
        omega
  refine Nat.le_trans (hql ϕ₁ hsub1) ?_
  rw [← Nat.mul_assoc, Nat.mul_comm ϕ₁.length 10]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 10 hlen)

private theorem resPathBaseClause_size (ϕ χ₁ : List QClause) (S : Nat → Bool) (P₂ : Prefix)
    (B : Nat) (hsub : ∀ c ∈ χ₁, c ∈ ϕ) (hS : ∀ v, S v = true → v ∈ prefixVars P₂)
    (D : QClause) (hD : D ∈ ϕ) (Q : Nat) (hQle : qSize (matrixToQForm ϕ) + P₂.length + 2 ≤ Q) :
    gDagSize (resPathBaseClause ϕ χ₁ S P₂ B hsub hS D hD) ≤ 650 * Q ^ 4 := by
  let ϕ₁ := resPathClauses ϕ χ₁ S
  let χ₂ := ϕ.filter fun D => !decide (D ∈ ϕ₁)
  let ϕ₂ := resPathClauses ϕ χ₂ S
  let ϕ₂' := ϕ.filter fun D => !decide (D ∈ χ₁)
  let L₁ := resPathLits ϕ χ₁ S; let L₂ := resPathLits ϕ χ₂ S
  let σ₁ := resPathSub1 P₂ S B []; let σ₂ := resPathSub2 P₂ S B []
  let σC := resPathSubC L₁ L₂ P₂ S B []
  have hdisj : ∀ p ∈ L₁, qlitNeg p ∉ L₂ := resPath_lits_disjoint_neg ϕ χ₁ S
  have hϕ_len := matrix_length_le_qSize ϕ
  have hQ2 : 2 ≤ Q := by have := qSize_pos (matrixToQForm ϕ); omega
  have hQ1 : 1 ≤ Q := Nat.le_trans (by decide : 1 ≤ 2) hQ2
  have hQ2_4 : Q ^ 2 ≤ Q ^ 4 := Nat.pow_le_pow_right hQ1 (by decide : 2 ≤ 4)
  have hQ3_4 : Q ^ 3 ≤ Q ^ 4 := Nat.pow_le_pow_right hQ1 (by decide : 3 ≤ 4)
  have hQ1_4 : Q ≤ Q ^ 4 :=
    Nat.le_trans (by simpa only [Nat.pow_one] using Nat.pow_le_pow_right hQ1 (by decide : 1 ≤ 2)) hQ2_4
  have hDl := max_clause_len_of_mem hD
  have hD_s1 : qSize (substFVarSim σ₁ (qclauseToQForm D)) ≤ 10 * Q :=
    Nat.le_trans (qSize_substFVarSim_le (qSize_resPathSub1_le P₂ S B []) (by omega) _)
      (by have := qSize_qclauseToQForm_le D; omega)
  have hD_s2 : qSize (substFVarSim σ₂ (qclauseToQForm D)) ≤ 10 * Q :=
    Nat.le_trans (qSize_substFVarSim_le (qSize_resPathSub2_le P₂ S B []) (by omega) _)
      (by have := qSize_qclauseToQForm_le D; omega)
  have hD_sC : qSize (substFVarSim σC (qclauseToQForm D)) ≤ 10 * Q :=
    Nat.le_trans (qSize_substFVarSim_le (qSize_resPathSubC_le L₁ L₂ P₂ S B []) (by omega) _)
      (by have := qSize_qclauseToQForm_le D; omega)
  have hM1_len : ϕ₁.length ≤ ϕ.length := resPathClauses_length_le ϕ χ₁ S hsub
  have hqlM1 : qListSize (ϕ₁.map fun c => substFVarSim σ₁ (qclauseToQForm c)) ≤ 10 * Q ^ 2 :=
    Nat.le_trans (qSize_resPathClauses_le ϕ χ₁ S hsub σ₁ (qSize_resPathSub1_le P₂ S B []))
      (mul_lin_lin (by omega : 10 * ϕ.length ≤ 10 * Q) (by omega : qSize (matrixToQForm ϕ) + 1 ≤ 1 * Q))
  have hM1_s : qSize (substFVarSim σ₁ (matrixToQForm ϕ₁)) ≤ 12 * Q ^ 2 := by
    have heq : qSize (substFVarSim σ₁ (matrixToQForm ϕ₁)) =
        qListSize (ϕ₁.map fun c => substFVarSim σ₁ (qclauseToQForm c)) + ϕ₁.length + 1 := by
      rw [substFVarSim_matrixToQForm, qSize_qConj, List.length_map]
    have hfl : ϕ₁.length + 1 ≤ 2 * Q ^ 2 :=
      Nat.le_trans (by omega : ϕ₁.length + 1 ≤ 2 * Q)
        (Nat.mul_le_mul_left 2
          (by simpa only [Nat.pow_one] using Nat.pow_le_pow_right hQ1 (by decide : 1 ≤ 2)))
    omega
  have hM2_len : ϕ₂'.length ≤ ϕ.length := List.length_filter_le _ ϕ
  have hM2_s : qSize (substFVarSim σ₂ (matrixToQForm ϕ₂')) ≤ 3 * Q := by
    have h1 := qSize_substFVarSim_le (qSize_resPathSub2_le P₂ S B []) (by omega) (matrixToQForm ϕ₂')
    have h2 : qSize (matrixToQForm ϕ₂') ≤ qSize (matrixToQForm ϕ) :=
      qSize_matrixToQForm_filter_le (fun D => !decide (D ∈ χ₁)) ϕ
    dsimp only [σ₂] at h1 ⊢
    omega
  have hqlM2 : qListSize (ϕ₂'.map fun c => substFVarSim σ₂ (qclauseToQForm c)) ≤ 3 * Q := by
    have heq : qSize (substFVarSim σ₂ (matrixToQForm ϕ₂')) =
        qListSize (ϕ₂'.map fun c => substFVarSim σ₂ (qclauseToQForm c)) + ϕ₂'.length + 1 := by
      rw [substFVarSim_matrixToQForm, qSize_qConj, List.length_map]
    omega
  have hproj1_le : ∀ (h1 : D ∈ ϕ₁) (hσ₁ : _),
      gDagSize (fullGCastL (congrArg (fun x => [x]) (substFVarSim_matrixToQForm σ₁ ϕ₁).symm)
        (fullGConjProjMem (ϕ₁.map fun c => substFVarSim σ₁ (qclauseToQForm c))
          (List.mem_map_of_mem h1) hσ₁)) ≤ 60 * Q ^ 4 := by
    intro h1 hσ₁
    rw [fullGCastL_size]
    have hp := fullGConjProjMem_size (ϕ₁.map fun c => substFVarSim σ₁ (qclauseToQForm c))
      (List.mem_map_of_mem h1) hσ₁
    rw [List.length_map] at hp
    have hin : qListSize (ϕ₁.map fun c => substFVarSim σ₁ (qclauseToQForm c)) + ϕ₁.length + 4 ≤
        15 * Q ^ 2 := by
      have hfl4 : ϕ₁.length + 4 ≤ 5 * Q ^ 2 :=
        Nat.le_trans (by omega : ϕ₁.length + 4 ≤ 5 * Q)
          (Nat.mul_le_mul_left 5
            (by simpa only [Nat.pow_one] using Nat.pow_le_pow_right hQ1 (by decide : 1 ≤ 2)))
      omega
    exact Nat.le_trans (Nat.le_trans hp (mul_lin_pow (by omega : 4 * (ϕ₁.length + 1) ≤ 4 * Q) hin))
      (Nat.mul_le_mul_left 60 (Nat.pow_le_pow_right hQ1 (by decide : 3 ≤ 4)))
  have hproj2_le : ∀ (h2' : D ∈ ϕ₂') (hσ₂ : _),
      gDagSize (fullGCastL (congrArg (fun x => [x]) (substFVarSim_matrixToQForm σ₂ ϕ₂').symm)
        (fullGConjProjMem (ϕ₂'.map fun c => substFVarSim σ₂ (qclauseToQForm c))
          (List.mem_map_of_mem h2') hσ₂)) ≤ 20 * Q ^ 4 := by
    intro h2' hσ₂
    rw [fullGCastL_size]
    have hp := fullGConjProjMem_size (ϕ₂'.map fun c => substFVarSim σ₂ (qclauseToQForm c))
      (List.mem_map_of_mem h2') hσ₂
    rw [List.length_map] at hp
    exact Nat.le_trans (Nat.le_trans hp (mul_lin_lin (by omega : 4 * (ϕ₂'.length + 1) ≤ 4 * Q)
      (by omega : qListSize (ϕ₂'.map fun c => substFVarSim σ₂ (qclauseToQForm c)) + ϕ₂'.length + 4 ≤ 5 * Q)))
      (Nat.mul_le_mul_left 20 hQ2_4)
  dsimp only [resPathBaseClause]
  dsimp only [ϕ₁, ϕ₂] at *
  by_cases h1 : D ∈ resPathClauses ϕ χ₁ S
  · simp only [h1, ↓reduceDIte]
    by_cases h2 : D ∈ resPathClauses ϕ (ϕ.filter fun D => !decide (D ∈ resPathClauses ϕ χ₁ S)) S
    · simp only [h2, ↓reduceDIte, fullGCut_size, fullGExchangeR_size, fullGWeakenR_size,
        fullGExchangeL_size, fullGWeakenL_size]
      have hp1 := hproj1_le h1 fun φ hφ => by
        obtain ⟨c, _, rfl⟩ := List.mem_map.mp hφ
        exact lcQ_substFVarSim (fun v => lcQ_of_isQFree (isQFree_resPathSub1 P₂ S B [] v)) 0 _
          (lcQ_qclauseToQForm c)
      have hD_p2' : D ∈ ϕ₂' := List.mem_filter.mpr ⟨hD, by
        simp only [Bool.not_eq_true', decide_eq_false_iff_not]
        exact resPath_overlap_notin_chi1 h1 h2⟩
      have hp2 := hproj2_le hD_p2' fun φ hφ => by
        obtain ⟨c, _, rfl⟩ := List.mem_map.mp hφ
        exact lcQ_substFVarSim (fun v => lcQ_of_isQFree (isQFree_resPathSub2 P₂ S B [] v)) 0 _
          (lcQ_qclauseToQForm c)
      have hov_s := resPathClauseOverlap_size L₁ L₂ P₂ S B hdisj hS D
        (findOverlapLit L₁ L₂ S D hdisj (resPath_overlap_entry_lit ϕ χ₁ S D h1 h2)).1
        (findOverlapLit L₁ L₂ S D hdisj (resPath_overlap_entry_lit ϕ χ₁ S D h1 h2)).2.1
        (findOverlapLit L₁ L₂ S D hdisj (resPath_overlap_entry_lit ϕ χ₁ S D h1 h2)).2.2.1
        (findOverlapLit L₁ L₂ S D hdisj (resPath_overlap_entry_lit ϕ χ₁ S D h1 h2)).2.2.2.1
        (findOverlapLit L₁ L₂ S D hdisj (resPath_overlap_entry_lit ϕ χ₁ S D h1 h2)).2.2.2.2.1
        (findOverlapLit L₁ L₂ S D hdisj (resPath_overlap_entry_lit ϕ χ₁ S D h1 h2)).2.2.2.2.2
      have hov_4 : 300 * (D.length + 2) ^ 4 ≤ 300 * Q ^ 4 :=
        Nat.mul_le_mul_left 300 (Nat.pow_le_pow_left (by omega : D.length + 2 ≤ Q) 4)
      simp only [List.nil_append, List.cons_append, seqSize, qListSize]
      dsimp only [σ₁, σ₂, σC, ϕ₁, χ₂, ϕ₂', L₁, L₂] at *
      have hQ42 : 4 * Q ^ 2 ≤ Q ^ 4 := by
        have h4q : 4 ≤ Q ^ 2 := by rw [Nat.pow_two]; nlinarith
        have hq : Q ^ 4 = Q ^ 2 * Q ^ 2 := by rw [← Nat.pow_add]
        rw [hq]; exact Nat.mul_le_mul_right _ h4q
      have hQ8 : 8 * Q ≤ Q ^ 4 := by
        have h8q : 8 ≤ Q ^ 3 := by
          have : (2 : Nat) ^ 3 ≤ Q ^ 3 := Nat.pow_le_pow_left hQ2 3
          exact Nat.le_trans (by decide) this
        have hq : Q ^ 4 = Q ^ 3 * Q := by rw [← Nat.pow_succ]
        rw [hq]; exact Nat.mul_le_mul_right _ h8q
      have hM1_lin : 15 * qSize (substFVarSim (resPathSub1 P₂ S B []) (matrixToQForm (resPathClauses ϕ χ₁ S))) ≤
          45 * Q ^ 4 := by omega
      have hrest_lin : 7 * qSize (substFVarSim (resPathSub2 P₂ S B [])
            (matrixToQForm (ϕ.filter fun D => !decide (D ∈ χ₁)))) +
          6 * qSize (substFVarSim (resPathSub1 P₂ S B []) (qclauseToQForm D)) +
          14 * qSize (substFVarSim (resPathSub2 P₂ S B []) (qclauseToQForm D)) +
          12 * qSize (substFVarSim (resPathSubC (resPathLits ϕ χ₁ S)
            (resPathLits ϕ (ϕ.filter fun D => !decide (D ∈ resPathClauses ϕ χ₁ S)) S) P₂ S B [])
            (qclauseToQForm D)) + 14 ≤ 44 * Q ^ 4 := by omega
      omega
    · simp only [h2, ↓reduceDIte, fullGExchangeL_size, fullGWeakenL_size]
      let hp1_prf : FullGProof [substFVarSim σ₁ (matrixToQForm ϕ₁)] [substFVarSim σ₁ (qclauseToQForm D)] :=
        fullGCastL (congrArg (fun x => [x]) (substFVarSim_matrixToQForm σ₁ ϕ₁).symm)
          (fullGConjProjMem (ϕ₁.map fun c => substFVarSim σ₁ (qclauseToQForm c))
            (List.mem_map_of_mem h1) fun φ hφ => by
              obtain ⟨c, _, rfl⟩ := List.mem_map.mp hφ
              exact lcQ_substFVarSim (fun v => lcQ_of_isQFree (isQFree_resPathSub1 P₂ S B [] v)) 0 _
                (lcQ_qclauseToQForm c))
      let dc1_prf := resPathClause1 L₁ L₂ P₂ S B hdisj hS D
        (fun k hk hkS => resPath_phi1_clause_lits ϕ χ₁ S h1 hk hkS)
        (fun k hk hkS => resPath_phi1_diff_phi2_not_neg_l2 ϕ χ₁ S hsub D h1 h2 k hk hkS)
      have hcu := fullGCutUnary_size (lcQ_substFVarSim (fun v => lcQ_of_isQFree
        (isQFree_resPathSub1 P₂ S B [] v)) 0 _ (lcQ_qclauseToQForm D)) hp1_prf dc1_prf
      have hp1 := hproj1_le h1 fun φ hφ => by
        obtain ⟨c, _, rfl⟩ := List.mem_map.mp hφ
        exact lcQ_substFVarSim (fun v => lcQ_of_isQFree (isQFree_resPathSub1 P₂ S B [] v)) 0 _
          (lcQ_qclauseToQForm c)
      have hc1 := Nat.le_trans (resPathClause1_size L₁ L₂ P₂ S B hdisj hS D
        (fun k hk hkS => resPath_phi1_clause_lits ϕ χ₁ S h1 hk hkS)
        (fun k hk hkS => resPath_phi1_diff_phi2_not_neg_l2 ϕ χ₁ S hsub D h1 h2 k hk hkS))
        (Nat.mul_le_mul_left 100 (Nat.pow_le_pow_left (by omega : D.length + 2 ≤ Q) 3))
      have hc1_4 := Nat.le_trans hc1 (Nat.mul_le_mul_left 100 hQ3_4)
      simp only [List.nil_append, seqSize, qListSize] at hcu ⊢
      have hM1_4 : qSize (substFVarSim σ₁ (matrixToQForm ϕ₁)) ≤ 12 * Q ^ 4 :=
        Nat.le_trans hM1_s (Nat.mul_le_mul_left 12 hQ2_4)
      dsimp only [hp1_prf, dc1_prf, σ₁, σ₂, σC, ϕ₁, χ₂, ϕ₂', L₁, L₂] at *
      omega
  · simp only [h1, ↓reduceDIte, fullGWeakenL_size]
    have hD_p2 : D ∈ ϕ₂ := mem_resPathClauses_of_mem_chi (List.mem_filter.mpr ⟨hD, by
      simp only [Bool.not_eq_true', decide_eq_false_iff_not]; exact h1⟩)
    have hD_p2' : D ∈ ϕ₂' := List.mem_filter.mpr ⟨hD, by
      simp only [Bool.not_eq_true', decide_eq_false_iff_not]
      exact fun hc => h1 (mem_resPathClauses_of_mem_chi hc)⟩
    let hp2_prf : FullGProof [substFVarSim σ₂ (matrixToQForm ϕ₂')] [substFVarSim σ₂ (qclauseToQForm D)] :=
      fullGCastL (congrArg (fun x => [x]) (substFVarSim_matrixToQForm σ₂ ϕ₂').symm)
        (fullGConjProjMem (ϕ₂'.map fun c => substFVarSim σ₂ (qclauseToQForm c))
          (List.mem_map_of_mem hD_p2') fun φ hφ => by
            obtain ⟨c, _, rfl⟩ := List.mem_map.mp hφ
            exact lcQ_substFVarSim (fun v => lcQ_of_isQFree (isQFree_resPathSub2 P₂ S B [] v)) 0 _
              (lcQ_qclauseToQForm c))
    let dc2_prf := resPathClause2 L₁ L₂ P₂ S B hdisj hS D
      (fun k hk hkS => resPath_phi1_clause_lits ϕ χ₂ S hD_p2 hk hkS)
      (fun k hk hkS => resPath_phi2_diff_phi1_not_neg_l1 ϕ χ₁ S D hD_p2 h1 k hk hkS)
    have hcu := fullGCutUnary_size (lcQ_substFVarSim (fun v => lcQ_of_isQFree
      (isQFree_resPathSub2 P₂ S B [] v)) 0 _ (lcQ_qclauseToQForm D)) hp2_prf dc2_prf
    have hp2 := hproj2_le hD_p2' fun φ hφ => by
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp hφ
      exact lcQ_substFVarSim (fun v => lcQ_of_isQFree (isQFree_resPathSub2 P₂ S B [] v)) 0 _
        (lcQ_qclauseToQForm c)
    have hc2 := Nat.le_trans (resPathClause2_size L₁ L₂ P₂ S B hdisj hS D
      (fun k hk hkS => resPath_phi1_clause_lits ϕ χ₂ S hD_p2 hk hkS)
      (fun k hk hkS => resPath_phi2_diff_phi1_not_neg_l1 ϕ χ₁ S D hD_p2 h1 k hk hkS))
      (Nat.mul_le_mul_left 100 (Nat.pow_le_pow_left (by omega : D.length + 2 ≤ Q) 3))
    have hc2_4 := Nat.le_trans hc2 (Nat.mul_le_mul_left 100 hQ3_4)
    simp only [seqSize, qListSize] at hcu ⊢
    have hM1_4 : qSize (substFVarSim σ₁ (matrixToQForm ϕ₁)) ≤ 12 * Q ^ 4 :=
      Nat.le_trans hM1_s (Nat.mul_le_mul_left 12 hQ2_4)
    dsimp only [hp2_prf, dc2_prf, σ₁, σ₂, σC, ϕ₁, χ₂, ϕ₂, ϕ₂', L₁, L₂] at *
    omega

private def resPathBase (ϕ χ₁ : List QClause) (S : Nat → Bool) (P₂ : Prefix) (B : Nat)
    (hsub : ∀ c ∈ χ₁, c ∈ ϕ) (hS : ∀ v, S v = true → v ∈ prefixVars P₂) :
    let ϕ₁ := resPathClauses ϕ χ₁ S
    let ϕ₂' := ϕ.filter fun D => !decide (D ∈ χ₁)
    let L₁ := resPathLits ϕ χ₁ S
    let L₂ := resPathLits ϕ (ϕ.filter fun D => !decide (D ∈ ϕ₁)) S
    FullGProof
      [substFVarSim (resPathSub1 P₂ S B []) (matrixToQForm ϕ₁),
       substFVarSim (resPathSub2 P₂ S B []) (matrixToQForm ϕ₂')]
      [substFVarSim (resPathSubC L₁ L₂ P₂ S B []) (matrixToQForm ϕ)] :=
  let ϕ₁ := resPathClauses ϕ χ₁ S
  let χ₂ := ϕ.filter fun D => !decide (D ∈ ϕ₁)
  let ϕ₂' := ϕ.filter fun D => !decide (D ∈ χ₁)
  let L₁ := resPathLits ϕ χ₁ S; let L₂ := resPathLits ϕ χ₂ S
  let σ₁ := resPathSub1 P₂ S B []; let σ₂ := resPathSub2 P₂ S B []
  let σC := resPathSubC L₁ L₂ P₂ S B []
  have hσ₁ : ∀ v, lcQ 0 (σ₁ v) = true := fun v => lcQ_of_isQFree (isQFree_resPathSub1 _ _ _ _ _)
  have hσ₂ : ∀ v, lcQ 0 (σ₂ v) = true := fun v => lcQ_of_isQFree (isQFree_resPathSub2 _ _ _ _ _)
  have hM1 : lcQ 0 (substFVarSim σ₁ (matrixToQForm ϕ₁)) = true :=
    lcQ_substFVarSim hσ₁ 0 _ (lcQ_matrixToQForm _)
  have hM2 : lcQ 0 (substFVarSim σ₂ (matrixToQForm ϕ₂')) = true :=
    lcQ_substFVarSim hσ₂ 0 _ (lcQ_matrixToQForm _)
  fullGCastR (congrArg (fun x => [x]) (substFVarSim_matrixToQForm σC ϕ).symm)
    (fullGConjRMap (fun D => substFVarSim σC (qclauseToQForm D))
      (fun γ h => (List.mem_cons.mp h).elim (· ▸ hM1) fun hm => (List.mem_singleton.mp hm) ▸ hM2)
      (fun _ h => by cases h)
      ϕ fun D hD => resPathBaseClause ϕ χ₁ S P₂ B hsub hS D hD)

private theorem resPathBase_size (ϕ χ₁ : List QClause) (S : Nat → Bool) (P₂ : Prefix) (B : Nat)
    (hsub : ∀ c ∈ χ₁, c ∈ ϕ) (hS : ∀ v, S v = true → v ∈ prefixVars P₂)
    (Q : Nat) (hQle : qSize (matrixToQForm ϕ) + P₂.length + 2 ≤ Q) :
    gDagSize (resPathBase ϕ χ₁ S P₂ B hsub hS) ≤ 750 * Q ^ 5 := by
  let ϕ₁ := resPathClauses ϕ χ₁ S
  let χ₂ := ϕ.filter fun D => !decide (D ∈ ϕ₁)
  let ϕ₂' := ϕ.filter fun D => !decide (D ∈ χ₁)
  let L₁ := resPathLits ϕ χ₁ S; let L₂ := resPathLits ϕ χ₂ S
  let σ₁ := resPathSub1 P₂ S B []; let σ₂ := resPathSub2 P₂ S B []
  let σC := resPathSubC L₁ L₂ P₂ S B []
  have hϕ_len := matrix_length_le_qSize ϕ
  have hQ2 : 2 ≤ Q := by have := qSize_pos (matrixToQForm ϕ); omega
  have hQ1 : 1 ≤ Q := Nat.le_trans (by decide : 1 ≤ 2) hQ2
  have hQ2_4 : Q ^ 2 ≤ Q ^ 4 := Nat.pow_le_pow_right hQ1 (by decide : 2 ≤ 4)
  have hQ1_4 : Q ≤ Q ^ 4 :=
    Nat.le_trans (by simpa only [Nat.pow_one] using Nat.pow_le_pow_right hQ1 (by decide : 1 ≤ 2)) hQ2_4
  dsimp only [resPathBase]; rw [fullGCastR_size]
  have hconj := fullGConjRMap_size (fun D => substFVarSim σC (qclauseToQForm D))
    (Γ := [substFVarSim σ₁ (matrixToQForm ϕ₁), substFVarSim σ₂ (matrixToQForm ϕ₂')]) (Δ := [])
    (fun γ h => (List.mem_cons.mp h).elim
      (· ▸ lcQ_substFVarSim (fun v => lcQ_of_isQFree (isQFree_resPathSub1 P₂ S B [] v)) 0 _
        (lcQ_matrixToQForm _))
      fun hm => (List.mem_singleton.mp hm) ▸ lcQ_substFVarSim
        (fun v => lcQ_of_isQFree (isQFree_resPathSub2 P₂ S B [] v)) 0 _ (lcQ_matrixToQForm _))
    (fun _ h => by cases h) ϕ (650 * Q ^ 4) _ fun D hD =>
      resPathBaseClause_size ϕ χ₁ S P₂ B hsub hS D hD Q hQle
  have hqlC : qListSize (ϕ.map fun D => substFVarSim σC (qclauseToQForm D)) ≤ 3 * Q := by
    have heq : qSize (substFVarSim σC (matrixToQForm ϕ)) =
        qListSize (ϕ.map fun D => substFVarSim σC (qclauseToQForm D)) + ϕ.length + 1 := by
      rw [substFVarSim_matrixToQForm, qSize_qConj, List.length_map]
    have h1 := qSize_substFVarSim_le (qSize_resPathSubC_le L₁ L₂ P₂ S B []) (by omega) (matrixToQForm ϕ)
    dsimp only [σC] at heq h1 ⊢
    omega
  have hM1_len : ϕ₁.length ≤ ϕ.length := resPathClauses_length_le ϕ χ₁ S hsub
  have hqlM1 : qListSize (ϕ₁.map fun c => substFVarSim σ₁ (qclauseToQForm c)) ≤ 10 * Q ^ 2 :=
    Nat.le_trans (qSize_resPathClauses_le ϕ χ₁ S hsub σ₁ (qSize_resPathSub1_le P₂ S B []))
      (mul_lin_lin (by omega : 10 * ϕ.length ≤ 10 * Q) (by omega : qSize (matrixToQForm ϕ) + 1 ≤ 1 * Q))
  have hM1_s : qSize (substFVarSim σ₁ (matrixToQForm ϕ₁)) ≤ 12 * Q ^ 2 := by
    have heq : qSize (substFVarSim σ₁ (matrixToQForm ϕ₁)) =
        qListSize (ϕ₁.map fun c => substFVarSim σ₁ (qclauseToQForm c)) + ϕ₁.length + 1 := by
      rw [substFVarSim_matrixToQForm, qSize_qConj, List.length_map]
    have hfl : ϕ₁.length + 1 ≤ 2 * Q ^ 2 :=
      Nat.le_trans (by omega : ϕ₁.length + 1 ≤ 2 * Q)
        (Nat.mul_le_mul_left 2
          (by simpa only [Nat.pow_one] using Nat.pow_le_pow_right hQ1 (by decide : 1 ≤ 2)))
    omega
  have hM2_s : qSize (substFVarSim σ₂ (matrixToQForm ϕ₂')) ≤ 3 * Q := by
    have h1 := qSize_substFVarSim_le (qSize_resPathSub2_le P₂ S B []) (by omega) (matrixToQForm ϕ₂')
    have h2 : qSize (matrixToQForm ϕ₂') ≤ qSize (matrixToQForm ϕ) :=
      qSize_matrixToQForm_filter_le (fun D => !decide (D ∈ χ₁)) ϕ
    dsimp only [σ₂] at h1 ⊢
    omega
  have hin : 650 * Q ^ 4 + 2 * qListSize (ϕ.map fun D => substFVarSim σC (qclauseToQForm D)) +
      seqSize [substFVarSim σ₁ (matrixToQForm ϕ₁), substFVarSim σ₂ (matrixToQForm ϕ₂')] [] + 4 ≤
      750 * Q ^ 4 := by
    simp only [seqSize, qListSize]
    have h12 : qSize (substFVarSim σ₁ (matrixToQForm ϕ₁)) ≤ 12 * Q ^ 4 :=
      Nat.le_trans hM1_s (Nat.mul_le_mul_left 12 hQ2_4)
    dsimp only [σ₁, σ₂, σC] at hqlC hqlM1 hM1_s hM2_s ⊢
    omega
  exact Nat.le_trans hconj (mul_lin_pow (by omega : ϕ.length + 1 ≤ 1 * Q) hin)

private theorem usesVarQ_bindQuant_of_false {u : Nat} (q : Quant) (x : Nat) {φ : QForm}
    (h : usesVarQ u φ = false) : usesVarQ u (bindQuant q x φ) = false := by
  cases q <;> simp [bindQuant, usesVarQ, usesVarQ_closeOne, h]

private theorem maxVarClauses_mono {M₁ M₂ : List QClause} (h : ∀ c ∈ M₁, c ∈ M₂) :
    maxVarClauses M₁ ≤ maxVarClauses M₂ := by
  induction M₁ with
  | nil => exact Nat.zero_le _
  | cons c cs ih =>
      have hcs : maxVarClauses cs ≤ maxVarClauses M₂ :=
        ih fun d hd => h d (List.mem_cons_of_mem _ hd)
      have hc_mem : c ∈ M₂ := h c List.mem_cons_self
      have hc : ∀ ls : List QLit, (∀ l ∈ ls, l ∈ c) → ∀ a, a ≤ maxVarClauses M₂ →
          ls.foldr (fun k a' => max (k.var + 1) a') a ≤ maxVarClauses M₂ := by
        intro ls hls a ha
        induction ls with
        | nil => exact ha
        | cons l ls ihl =>
            simp only [List.foldr_cons]
            exact max_le (lt_maxVarClauses_of_mem hc_mem (hls l List.mem_cons_self))
              (ihl fun m hm => hls m (List.mem_cons_of_mem _ hm))
      simpa only [maxVarClauses, List.foldr_cons] using hc c (fun _ hl => hl) _ hcs

private theorem usesVarQ_resPathSub1_copy1 {P₂ : Prefix} {S : Nat → Bool} {B : Nat} (x : Nat)
    (M : List QClause) (hBM : maxVarClauses M ≤ B) (q : Quant) (r : Prefix) :
    usesVarQ (resPathVar1 B x) (substFVarSim (resPathSub1 P₂ S B ((q, x) :: r)) (matrixToQForm M)) =
      false := by
  refine usesVarQ_substFVarSim_matrix M _ _ fun c hc k hk => ?_
  have hlt : k.var < B := Nat.lt_of_lt_of_le (lt_maxVarClauses_of_mem hc hk) hBM
  dsimp only [resPathSub1]
  split
  · next h =>
      have hne : k.var ≠ x := fun heq => h.2.1 (heq ▸ List.mem_cons_self)
      dsimp only [resPathVar1]; simp [usesVarQ]; omega
  · dsimp only [resPathVar1]; simp [usesVarQ]; omega

private theorem usesVarQ_resPathSub2_copy1 {P₂ : Prefix} {S : Nat → Bool} {B : Nat} (x : Nat)
    (M : List QClause) (hBM : maxVarClauses M ≤ B) (r : Prefix) :
    usesVarQ (resPathVar1 B x) (substFVarSim (resPathSub2 P₂ S B r) (matrixToQForm M)) = false := by
  refine usesVarQ_substFVarSim_matrix M _ _ fun c hc k hk => ?_
  have hlt : k.var < B := Nat.lt_of_lt_of_le (lt_maxVarClauses_of_mem hc hk) hBM
  dsimp only [resPathSub2]
  split <;> [dsimp only [resPathVar1, resPathVar2]; dsimp only [resPathVar1]] <;>
    simp [usesVarQ] <;> omega

private theorem usesVarQ_resPathSubC_copy1 {L₁ L₂ : List QLit} {P₂ : Prefix} {S : Nat → Bool}
    {B : Nat} (x : Nat) (M : List QClause) (hBM : maxVarClauses M ≤ B) (q : Quant) (r : Prefix) :
    usesVarQ (resPathVar1 B x)
        (substFVarSim (resPathSubC L₁ L₂ P₂ S B ((q, x) :: r)) (matrixToQForm M)) = false := by
  refine usesVarQ_substFVarSim_matrix M _ _ fun c hc k hk => ?_
  have hlt : k.var < B := Nat.lt_of_lt_of_le (lt_maxVarClauses_of_mem hc hk) hBM
  dsimp only [resPathSubC]
  split
  · next h =>
      have hne : k.var ≠ x := fun heq => h.2.1 (heq ▸ List.mem_cons_self)
      dsimp only [resPathVar1, resPathVar2]
      exact usesVarQ_combVarForm_eq_false (by omega) (by omega)
  · dsimp only [resPathVar1]; simp [usesVarQ]; omega

private theorem usesVarQ_resPathSub1_copy2 {P₂ : Prefix} {S : Nat → Bool} {B : Nat} (x : Nat)
    (M : List QClause) (hBM : maxVarClauses M ≤ B) (r : Prefix) :
    usesVarQ (resPathVar2 B x) (substFVarSim (resPathSub1 P₂ S B r) (matrixToQForm M)) = false := by
  refine usesVarQ_substFVarSim_matrix M _ _ fun c hc k hk => ?_
  have hlt : k.var < B := Nat.lt_of_lt_of_le (lt_maxVarClauses_of_mem hc hk) hBM
  dsimp only [resPathSub1]
  split <;> [dsimp only [resPathVar1, resPathVar2]; dsimp only [resPathVar2]] <;>
    simp [usesVarQ] <;> omega

private theorem usesVarQ_resPathSub2_copy2 {P₂ : Prefix} {S : Nat → Bool} {B : Nat} (x : Nat)
    (M : List QClause) (hBM : maxVarClauses M ≤ B) (q : Quant) (r : Prefix) :
    usesVarQ (resPathVar2 B x) (substFVarSim (resPathSub2 P₂ S B ((q, x) :: r)) (matrixToQForm M)) =
      false := by
  refine usesVarQ_substFVarSim_matrix M _ _ fun c hc k hk => ?_
  have hlt : k.var < B := Nat.lt_of_lt_of_le (lt_maxVarClauses_of_mem hc hk) hBM
  dsimp only [resPathSub2]
  split
  · next h =>
      have hne : k.var ≠ x := fun heq => h.2.1 (heq ▸ List.mem_cons_self)
      dsimp only [resPathVar2]; simp [usesVarQ]; omega
  · dsimp only [resPathVar2]; simp [usesVarQ]; omega

private theorem usesVarQ_resPathSubC_copy2 {L₁ L₂ : List QLit} {P₂ : Prefix} {S : Nat → Bool}
    {B : Nat} (x : Nat) (M : List QClause) (hBM : maxVarClauses M ≤ B) (q : Quant) (r : Prefix) :
    usesVarQ (resPathVar2 B x)
        (substFVarSim (resPathSubC L₁ L₂ P₂ S B ((q, x) :: r)) (matrixToQForm M)) = false := by
  refine usesVarQ_substFVarSim_matrix M _ _ fun c hc k hk => ?_
  have hlt : k.var < B := Nat.lt_of_lt_of_le (lt_maxVarClauses_of_mem hc hk) hBM
  dsimp only [resPathSubC]
  split
  · next h =>
      have hne : k.var ≠ x := fun heq => h.2.1 (heq ▸ List.mem_cons_self)
      dsimp only [resPathVar1, resPathVar2]
      exact usesVarQ_combVarForm_eq_false (by omega) (by omega)
  · dsimp only [resPathVar2]; simp [usesVarQ]; omega

private theorem copy_not_mem_prefixVars {P₂ : Prefix} {B : Nat} (hBP : maxVarPrefix P₂ ≤ B)
    (x : Nat) {rest : Prefix} (hsub_pref : ∀ p ∈ rest, p ∈ P₂) :
    resPathVar1 B x ∉ prefixVars rest ∧ resPathVar2 B x ∉ prefixVars rest := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨p, hp, hpe⟩ := List.mem_map.mp h
    have hpP : p.2 ∈ prefixVars P₂ := List.mem_map.mpr ⟨p, hsub_pref p hp, rfl⟩
    have hlt := Nat.lt_of_lt_of_le (lt_maxVarPrefix_of_mem hpP) hBP
    dsimp only [resPathVar1] at hpe; omega
  · obtain ⟨p, hp, hpe⟩ := List.mem_map.mp h
    have hpP : p.2 ∈ prefixVars P₂ := List.mem_map.mpr ⟨p, hsub_pref p hp, rfl⟩
    have hlt := Nat.lt_of_lt_of_le (lt_maxVarPrefix_of_mem hpP) hBP
    dsimp only [resPathVar2] at hpe; omega

private theorem eq_bind_ex_single_local (x : Nat) (φ : QForm) :
    [.ex (closeOne 0 x φ)] = [bindQuant .exist x φ] := rfl

private theorem eq_bind_ex_pair_local (x : Nat) (φ ψ : QForm) :
    [.ex (closeOne 0 x φ), ψ] = [bindQuant .exist x φ, ψ] := rfl

private theorem eq_bind_all_pair_local (x : Nat) (φ ψ : QForm) :
    [.all (closeOne 0 x φ), ψ] = [bindQuant .univ x φ, ψ] := rfl

private theorem eq_bind_univ_single_local (x : Nat) (φ : QForm) :
    [.all (closeOne 0 x φ)] = [bindQuant .univ x φ] := rfl

private theorem isQFree_fvar_thm (v : Nat) : IsQFree (.fvar v) = true := rfl

private theorem eq_wrap_cons_pair_local (q : Quant) (x : Nat) (P : Prefix) (φ ψ : QForm) :
    [bindQuant q x (wrapPrefix P φ), bindQuant q x (wrapPrefix P ψ)] =
      [wrapPrefix ((q, x) :: P) φ, wrapPrefix ((q, x) :: P) ψ] := rfl

private theorem eq_wrap_cons_single_local (q : Quant) (x : Nat) (P : Prefix) (φ : QForm) :
    [bindQuant q x (wrapPrefix P φ)] = [wrapPrefix ((q, x) :: P) φ] := rfl

private def resPathPrefSim (ϕ χ₁ : List QClause) (S : Nat → Bool) (P₂ : Prefix) (B : Nat)
    (hBP : maxVarPrefix P₂ ≤ B) (hBM : maxVarClauses ϕ ≤ B)
    (hsub : ∀ c ∈ χ₁, c ∈ ϕ) (hS₁ : ∀ p ∈ P₂, p.1 = .exist → S p.2 = true)
    (hS₂ : ∀ p ∈ P₂, p.1 = .univ → S p.2 = false) (hS₃ : ∀ v, S v = true → v ∈ prefixVars P₂) :
    (rest : Prefix) → (prefixVars rest).Nodup → (∀ p ∈ rest, p ∈ P₂) →
    FullGProof
      [wrapPrefix rest (substFVarSim (resPathSub1 P₂ S B rest) (matrixToQForm (resPathClauses ϕ χ₁ S))),
       wrapPrefix rest (substFVarSim (resPathSub2 P₂ S B rest)
         (matrixToQForm (ϕ.filter fun D => !decide (D ∈ χ₁))))]
      [wrapPrefix rest (substFVarSim (resPathSubC (resPathLits ϕ χ₁ S)
        (resPathLits ϕ (ϕ.filter fun D => !decide (D ∈ resPathClauses ϕ χ₁ S)) S) P₂ S B rest)
        (matrixToQForm ϕ))]
  | [], _, _ => resPathBase ϕ χ₁ S P₂ B hsub hS₃
  | (.exist, x) :: rest', hnd, hpref =>
      let ϕ₁ := resPathClauses ϕ χ₁ S
      let χ₂ := ϕ.filter fun D => !decide (D ∈ ϕ₁)
      let ϕ₂' := ϕ.filter fun D => !decide (D ∈ χ₁)
      let L₁ := resPathLits ϕ χ₁ S; let L₂ := resPathLits ϕ χ₂ S
      have hnd' : (prefixVars rest').Nodup := (List.nodup_cons.mp hnd).2
      have hxR : x ∉ prefixVars rest' := (List.nodup_cons.mp hnd).1
      have hpref' : ∀ p ∈ rest', p ∈ P₂ := fun p hp => hpref p (List.mem_cons_of_mem _ hp)
      have hx_in_P2 : (.exist, x) ∈ P₂ := hpref (.exist, x) List.mem_cons_self
      have hxP : x ∈ prefixVars P₂ := List.mem_map.mpr ⟨(.exist, x), hx_in_P2, rfl⟩
      have hxS : S x = true := hS₁ (.exist, x) hx_in_P2 rfl
      let x₁ := resPathVar1 B x; let x₂ := resPathVar2 B x
      let W := combVarForm L₁ L₂ x x₁ x₂
      let M1 := substFVarSim (resPathSub1 P₂ S B ((.exist, x) :: rest')) (matrixToQForm ϕ₁)
      let M2 := substFVarSim (resPathSub2 P₂ S B ((.exist, x) :: rest')) (matrixToQForm ϕ₂')
      let MC := substFVarSim (resPathSubC L₁ L₂ P₂ S B ((.exist, x) :: rest')) (matrixToQForm ϕ)
      let M1' := substFVarSim (resPathSub1 P₂ S B rest') (matrixToQForm ϕ₁)
      let M2' := substFVarSim (resPathSub2 P₂ S B rest') (matrixToQForm ϕ₂')
      let MC' := substFVarSim (resPathSubC L₁ L₂ P₂ S B rest') (matrixToQForm ϕ)
      have hσ₁ : ∀ v, lcQ 0 (resPathSub1 P₂ S B ((.exist, x) :: rest') v) = true :=
        fun v => lcQ_of_isQFree (isQFree_resPathSub1 _ _ _ _ _)
      have hσ₂ : ∀ v, lcQ 0 (resPathSub2 P₂ S B ((.exist, x) :: rest') v) = true :=
        fun v => lcQ_of_isQFree (isQFree_resPathSub2 _ _ _ _ _)
      have hσC : ∀ v, lcQ 0 (resPathSubC L₁ L₂ P₂ S B ((.exist, x) :: rest') v) = true :=
        fun v => lcQ_of_isQFree (isQFree_resPathSubC _ _ _ _ _ _ _)
      have hrM1 : lcQ 0 (wrapPrefix rest' M1) = true :=
        lcQ_wrapPrefix rest' (lcQ_substFVarSim hσ₁ 0 _ (lcQ_matrixToQForm _))
      have hrM2 : lcQ 0 (wrapPrefix rest' M2) = true :=
        lcQ_wrapPrefix rest' (lcQ_substFVarSim hσ₂ 0 _ (lcQ_matrixToQForm _))
      have hrMC : lcQ 0 (wrapPrefix rest' MC) = true :=
        lcQ_wrapPrefix rest' (lcQ_substFVarSim hσC 0 _ (lcQ_matrixToQForm _))
      have hBM1 : maxVarClauses ϕ₁ ≤ B :=
        Nat.le_trans (maxVarClauses_mono fun c hc => mem_phi_of_mem_resPathClauses hsub hc) hBM
      have hBM2 : maxVarClauses ϕ₂' ≤ B :=
        Nat.le_trans (maxVarClauses_mono fun c hc => (List.mem_filter.mp hc).1) hBM
      have hcop := copy_not_mem_prefixVars hBP x hpref'
      have hW_comm : ∀ v ∈ prefixVars rest', usesVarQ v W = false := fun v hv => by
        have hvP : v ∈ prefixVars P₂ := List.mem_map.mpr
          (let ⟨p, hp, hpe⟩ := List.mem_map.mp hv; ⟨p, hpref' p hp, hpe⟩)
        have hlt := Nat.lt_of_lt_of_le (lt_maxVarPrefix_of_mem hvP) hBP
        dsimp only [W, x₁, x₂, resPathVar1, resPathVar2]
        exact usesVarQ_combVarForm_eq_false (by omega) (by omega)
      have hcomm1 : ∀ v ∈ prefixVars rest', usesVarQ v (.fvar x₁) = false := fun v hv => by
        simp only [usesVarQ, decide_eq_false_iff_not]; intro h; dsimp only [x₁] at h; exact hcop.1 (h ▸ hv)
      have hcomm2 : ∀ v ∈ prefixVars rest', usesVarQ v (.fvar x₂) = false := fun v hv => by
        simp only [usesVarQ, decide_eq_false_iff_not]; intro h; dsimp only [x₂] at h; exact hcop.2 (h ▸ hv)
      have heq1 : openQ 0 (.fvar x₁) (closeOne 0 x (wrapPrefix rest' M1)) = wrapPrefix rest' M1' := by
        rw [openQ_closeOne_eq_substOneFVar _ _ _ _ hrM1, ← substOneFVar_wrapPrefix_comm hxR hcomm1 M1]
        exact congrArg (wrapPrefix rest')
          (substOneFVar_resPath_fresh hBP L₁ L₂ x rest' hxP hxR hxS (matrixToQForm ϕ₁)).1
      have heq2 : openQ 0 (.fvar x₂) (closeOne 0 x (wrapPrefix rest' M2)) = wrapPrefix rest' M2' := by
        rw [openQ_closeOne_eq_substOneFVar _ _ _ _ hrM2, ← substOneFVar_wrapPrefix_comm hxR hcomm2 M2]
        exact congrArg (wrapPrefix rest')
          (substOneFVar_resPath_fresh hBP L₁ L₂ x rest' hxP hxR hxS (matrixToQForm ϕ₂')).2.1
      have heqC : openQ 0 W (closeOne 0 x (wrapPrefix rest' MC)) = wrapPrefix rest' MC' := by
        rw [openQ_closeOne_eq_substOneFVar _ _ _ _ hrMC, ← substOneFVar_wrapPrefix_comm hxR hW_comm MC]
        exact congrArg (wrapPrefix rest')
          (substOneFVar_resPath_fresh hBP L₁ L₂ x rest' hxP hxR hxS (matrixToQForm ϕ)).2.2
      let ih := resPathPrefSim ϕ χ₁ S P₂ B hBP hBM hsub hS₁ hS₂ hS₃ rest' hnd' hpref'
      let d1 : FullGProof [wrapPrefix rest' M1', wrapPrefix rest' M2']
          [bindQuant .exist x (wrapPrefix rest' MC)] :=
        fullGCastR (eq_bind_ex_single_local x (wrapPrefix rest' MC))
          (fullGExR (closeOne 0 x (wrapPrefix rest' MC)) W (isQFree_combVarForm _ _ _ _ _)
            (lcQ_closeOne x 0 _ hrMC) (fullGCastR (congrArg (fun t => [t]) heqC.symm) ih))
      have hx1_M1 : usesVarQ x₁ (wrapPrefix rest' M1) = false :=
        usesVarQ_wrapPrefix_false hcop.1 (usesVarQ_resPathSub1_copy1 x ϕ₁ hBM1 .exist rest')
      have hx1_M2' : usesVarQ x₁ (wrapPrefix rest' M2') = false :=
        usesVarQ_wrapPrefix_false hcop.1 (usesVarQ_resPathSub2_copy1 x ϕ₂' hBM2 rest')
      have hx1_MC : usesVarQ x₁ (wrapPrefix rest' MC) = false :=
        usesVarQ_wrapPrefix_false hcop.1 (usesVarQ_resPathSubC_copy1 x ϕ hBM .exist rest')
      have hFr1 : freshForSeq x₁ [wrapPrefix rest' M2'] [bindQuant .exist x (wrapPrefix rest' MC)]
          (closeOne 0 x (wrapPrefix rest' M1)) = true := by
        have h1 : usesVarQ x₁ (bindQuant .exist x (wrapPrefix rest' MC)) = false :=
          usesVarQ_bindQuant_of_false .exist x hx1_MC
        have h2 : usesVarQ x₁ (closeOne 0 x (wrapPrefix rest' M1)) = false := by
          simp [usesVarQ_closeOne, hx1_M1]
        simp [freshForSeq, hx1_M2', h1, h2]
      let d2 : FullGProof [bindQuant .exist x (wrapPrefix rest' M1), wrapPrefix rest' M2']
          [bindQuant .exist x (wrapPrefix rest' MC)] :=
        fullGCastL (eq_bind_ex_pair_local x (wrapPrefix rest' M1) (wrapPrefix rest' M2'))
          (fullGExL (closeOne 0 x (wrapPrefix rest' M1)) x₁ hFr1 (lcQ_closeOne x 0 _ hrM1)
            (fullGCastL (congrArg (fun t => [t, wrapPrefix rest' M2']) heq1.symm) d1))
      have hx2_M1 : usesVarQ x₂ (wrapPrefix rest' M1) = false :=
        usesVarQ_wrapPrefix_false hcop.2 (usesVarQ_resPathSub1_copy2 x ϕ₁ hBM1 ((.exist, x) :: rest'))
      have hx2_M2 : usesVarQ x₂ (wrapPrefix rest' M2) = false :=
        usesVarQ_wrapPrefix_false hcop.2 (usesVarQ_resPathSub2_copy2 x ϕ₂' hBM2 .exist rest')
      have hx2_MC : usesVarQ x₂ (wrapPrefix rest' MC) = false :=
        usesVarQ_wrapPrefix_false hcop.2 (usesVarQ_resPathSubC_copy2 x ϕ hBM .exist rest')
      have hFr2 : freshForSeq x₂ [bindQuant .exist x (wrapPrefix rest' M1)]
          [bindQuant .exist x (wrapPrefix rest' MC)] (closeOne 0 x (wrapPrefix rest' M2)) = true := by
        have h1 : usesVarQ x₂ (bindQuant .exist x (wrapPrefix rest' M1)) = false :=
          usesVarQ_bindQuant_of_false .exist x hx2_M1
        have h2 : usesVarQ x₂ (bindQuant .exist x (wrapPrefix rest' MC)) = false :=
          usesVarQ_bindQuant_of_false .exist x hx2_MC
        have h3 : usesVarQ x₂ (closeOne 0 x (wrapPrefix rest' M2)) = false := by
          simp [usesVarQ_closeOne, hx2_M2]
        simp [freshForSeq, h1, h2, h3]
      let d3 : FullGProof [bindQuant .exist x (wrapPrefix rest' M2), bindQuant .exist x (wrapPrefix rest' M1)]
          [bindQuant .exist x (wrapPrefix rest' MC)] :=
        fullGCastL (eq_bind_ex_pair_local x (wrapPrefix rest' M2) (bindQuant .exist x (wrapPrefix rest' M1)))
          (fullGExL (closeOne 0 x (wrapPrefix rest' M2)) x₂ hFr2 (lcQ_closeOne x 0 _ hrM2)
            (fullGCastL (congrArg (fun t => [t, bindQuant .exist x (wrapPrefix rest' M1)]) heq2.symm)
              (fullGExchangeL (Γ₁ := []) (Γ₂ := []) (bindQuant .exist x (wrapPrefix rest' M1))
                (wrapPrefix rest' M2') d2)))
      fullGCastL (eq_wrap_cons_pair_local .exist x rest' M1 M2)
        (fullGCastR (eq_wrap_cons_single_local .exist x rest' MC)
          (fullGExchangeL (Γ₁ := []) (Γ₂ := []) (bindQuant .exist x (wrapPrefix rest' M2))
            (bindQuant .exist x (wrapPrefix rest' M1)) d3))
  | (.univ, x) :: rest', hnd, hpref =>
      let ϕ₁ := resPathClauses ϕ χ₁ S
      let χ₂ := ϕ.filter fun D => !decide (D ∈ ϕ₁)
      let ϕ₂' := ϕ.filter fun D => !decide (D ∈ χ₁)
      let L₁ := resPathLits ϕ χ₁ S; let L₂ := resPathLits ϕ χ₂ S
      have hnd' : (prefixVars rest').Nodup := (List.nodup_cons.mp hnd).2
      have hpref' : ∀ p ∈ rest', p ∈ P₂ := fun p hp => hpref p (List.mem_cons_of_mem _ hp)
      have hx_in_P2 : (.univ, x) ∈ P₂ := hpref (.univ, x) List.mem_cons_self
      have hxS : S x = false := hS₂ (.univ, x) hx_in_P2 rfl
      have hsubeq := sub_univ_eq (P₂ := P₂) (B := B) L₁ L₂ x rest' hxS
      let M1 := substFVarSim (resPathSub1 P₂ S B ((.univ, x) :: rest')) (matrixToQForm ϕ₁)
      let M2 := substFVarSim (resPathSub2 P₂ S B ((.univ, x) :: rest')) (matrixToQForm ϕ₂')
      let MC := substFVarSim (resPathSubC L₁ L₂ P₂ S B ((.univ, x) :: rest')) (matrixToQForm ϕ)
      let M1' := substFVarSim (resPathSub1 P₂ S B rest') (matrixToQForm ϕ₁)
      let M2' := substFVarSim (resPathSub2 P₂ S B rest') (matrixToQForm ϕ₂')
      let MC' := substFVarSim (resPathSubC L₁ L₂ P₂ S B rest') (matrixToQForm ϕ)
      have heq1 : M1 = M1' := substFVarSim_congr hsubeq.1 (matrixToQForm ϕ₁)
      have heq2 : M2 = M2' := substFVarSim_congr hsubeq.2.1 (matrixToQForm ϕ₂')
      have heqC : MC = MC' := substFVarSim_congr hsubeq.2.2 (matrixToQForm ϕ)
      have hrM1 : lcQ 0 (wrapPrefix rest' M1') = true := lcQ_wrapPrefix rest'
        (lcQ_substFVarSim (fun v => lcQ_of_isQFree (isQFree_resPathSub1 _ _ _ _ _)) 0 _ (lcQ_matrixToQForm _))
      have hrM2 : lcQ 0 (wrapPrefix rest' M2') = true := lcQ_wrapPrefix rest'
        (lcQ_substFVarSim (fun v => lcQ_of_isQFree (isQFree_resPathSub2 _ _ _ _ _)) 0 _ (lcQ_matrixToQForm _))
      have hrMC : lcQ 0 (wrapPrefix rest' MC') = true := lcQ_wrapPrefix rest'
        (lcQ_substFVarSim (fun v => lcQ_of_isQFree (isQFree_resPathSubC _ _ _ _ _ _ _)) 0 _ (lcQ_matrixToQForm _))
      let ih := resPathPrefSim ϕ χ₁ S P₂ B hBP hBM hsub hS₁ hS₂ hS₃ rest' hnd' hpref'
      let d1 : FullGProof [bindQuant .univ x (wrapPrefix rest' M1'), wrapPrefix rest' M2']
          [wrapPrefix rest' MC'] :=
        fullGCastL (eq_bind_all_pair_local x (wrapPrefix rest' M1') (wrapPrefix rest' M2'))
          (fullGAllL (closeOne 0 x (wrapPrefix rest' M1')) (.fvar x) (isQFree_fvar_thm x)
            (lcQ_closeOne x 0 _ hrM1)
            (fullGCastL (congrArg (fun t => [t, wrapPrefix rest' M2'])
              (openQ_closeOne x 0 _ hrM1).symm) ih))
      let d2 : FullGProof [bindQuant .univ x (wrapPrefix rest' M2'),
          bindQuant .univ x (wrapPrefix rest' M1')] [wrapPrefix rest' MC'] :=
        fullGCastL (eq_bind_all_pair_local x (wrapPrefix rest' M2') (bindQuant .univ x (wrapPrefix rest' M1')))
          (fullGAllL (closeOne 0 x (wrapPrefix rest' M2')) (.fvar x) (isQFree_fvar_thm x)
            (lcQ_closeOne x 0 _ hrM2)
            (fullGCastL (congrArg (fun t => [t, bindQuant .univ x (wrapPrefix rest' M1')])
              (openQ_closeOne x 0 _ hrM2).symm)
              (fullGExchangeL (Γ₁ := []) (Γ₂ := []) (bindQuant .univ x (wrapPrefix rest' M1'))
                (wrapPrefix rest' M2') d1)))
      let d3 : FullGProof [bindQuant .univ x (wrapPrefix rest' M1'),
          bindQuant .univ x (wrapPrefix rest' M2')] [wrapPrefix rest' MC'] :=
        fullGExchangeL (Γ₁ := []) (Γ₂ := []) (bindQuant .univ x (wrapPrefix rest' M2'))
          (bindQuant .univ x (wrapPrefix rest' M1')) d2
      have hFr : freshForSeq x [bindQuant .univ x (wrapPrefix rest' M1'),
          bindQuant .univ x (wrapPrefix rest' M2')] [] (closeOne 0 x (wrapPrefix rest' MC')) = true := by
        have h1 : usesVarQ x (bindQuant .univ x (wrapPrefix rest' M1')) = false := by
          simp [bindQuant, usesVarQ, usesVarQ_closeOne]
        have h2 : usesVarQ x (bindQuant .univ x (wrapPrefix rest' M2')) = false := by
          simp [bindQuant, usesVarQ, usesVarQ_closeOne]
        have h3 : usesVarQ x (closeOne 0 x (wrapPrefix rest' MC')) = false := by
          simp [usesVarQ_closeOne]
        simp [freshForSeq, h1, h2, h3]
      let d4 : FullGProof [bindQuant .univ x (wrapPrefix rest' M1'),
          bindQuant .univ x (wrapPrefix rest' M2')] [bindQuant .univ x (wrapPrefix rest' MC')] :=
        fullGCastR (eq_bind_univ_single_local x (wrapPrefix rest' MC'))
          (fullGAllR (closeOne 0 x (wrapPrefix rest' MC')) x hFr (lcQ_closeOne x 0 _ hrMC)
            (fullGCastR (congrArg (fun t => [t]) (openQ_closeOne x 0 _ hrMC).symm) d3))
      fullGCastL (eq_wrap_cons_pair_local .univ x rest' M1 M2)
        (fullGCastR (eq_wrap_cons_single_local .univ x rest' MC)
          (fullGCastL (congrArg₂ (fun a b =>
              [bindQuant .univ x (wrapPrefix rest' a), bindQuant .univ x (wrapPrefix rest' b)])
              heq1.symm heq2.symm)
            (fullGCastR (congrArg (fun p => [bindQuant .univ x (wrapPrefix rest' p)]) heqC.symm) d4)))

private theorem resPathPrefSim_size (ϕ χ₁ : List QClause) (S : Nat → Bool) (P₂ : Prefix) (B : Nat)
    (hBP : maxVarPrefix P₂ ≤ B) (hBM : maxVarClauses ϕ ≤ B)
    (hsub : ∀ c ∈ χ₁, c ∈ ϕ) (hS₁ : ∀ p ∈ P₂, p.1 = .exist → S p.2 = true)
    (hS₂ : ∀ p ∈ P₂, p.1 = .univ → S p.2 = false) (hS₃ : ∀ v, S v = true → v ∈ prefixVars P₂)
    (Q : Nat) (hQle : qSize (matrixToQForm ϕ) + P₂.length + 2 ≤ Q) :
    (rest : Prefix) → (hnd : (prefixVars rest).Nodup) → (hpref : ∀ p ∈ rest, p ∈ P₂) →
    rest.length ≤ P₂.length →
    gDagSize (resPathPrefSim ϕ χ₁ S P₂ B hBP hBM hsub hS₁ hS₂ hS₃ rest hnd hpref) ≤
      750 * Q ^ 5 + 200 * rest.length * Q ^ 4
  | [], _, _, _ => by
      dsimp only [resPathPrefSim]
      exact Nat.le_trans (resPathBase_size ϕ χ₁ S P₂ B hsub hS₃ Q hQle) (Nat.le_add_right _ _)
  | (q, x) :: rest', hnd, hpref, hlen => by
      have hϕ_len := matrix_length_le_qSize ϕ
      have hqϕ_pos := qSize_pos (matrixToQForm ϕ)
      have hQ2 : 2 ≤ Q := by omega
      have hQ1 : 1 ≤ Q := Nat.le_trans (by decide : 1 ≤ 2) hQ2
      have hQ2_4 : Q ^ 2 ≤ Q ^ 4 := Nat.pow_le_pow_right hQ1 (by decide : 2 ≤ 4)
      have hQ1_4 : Q ≤ Q ^ 4 :=
        Nat.le_trans (by simpa only [Nat.pow_one] using Nat.pow_le_pow_right hQ1 (by decide : 1 ≤ 2)) hQ2_4
      let ϕ₁ := resPathClauses ϕ χ₁ S
      let χ₂ := ϕ.filter fun D => !decide (D ∈ ϕ₁)
      let ϕ₂' := ϕ.filter fun D => !decide (D ∈ χ₁)
      let L₁ := resPathLits ϕ χ₁ S; let L₂ := resPathLits ϕ χ₂ S
      have hM1_len : ϕ₁.length ≤ ϕ.length := resPathClauses_length_le ϕ χ₁ S hsub
      have hM2_s : ∀ r, qSize (substFVarSim (resPathSub2 P₂ S B r) (matrixToQForm ϕ₂')) ≤ 3 * Q := fun r => by
        have h1 := qSize_substFVarSim_le (qSize_resPathSub2_le P₂ S B r) (by omega) (matrixToQForm ϕ₂')
        have h2 : qSize (matrixToQForm ϕ₂') ≤ qSize (matrixToQForm ϕ) :=
          qSize_matrixToQForm_filter_le (fun D => !decide (D ∈ χ₁)) ϕ
        omega
      have hM1_s : ∀ r, qSize (substFVarSim (resPathSub1 P₂ S B r) (matrixToQForm ϕ₁)) ≤ 12 * Q ^ 2 := fun r => by
        have hql := Nat.le_trans (qSize_resPathClauses_le ϕ χ₁ S hsub _ (qSize_resPathSub1_le P₂ S B r))
          (mul_lin_lin (by omega : 10 * ϕ.length ≤ 10 * Q) (by omega : qSize (matrixToQForm ϕ) + 1 ≤ 1 * Q))
        have heq : qSize (substFVarSim (resPathSub1 P₂ S B r) (matrixToQForm ϕ₁)) =
            qListSize (ϕ₁.map fun c => substFVarSim (resPathSub1 P₂ S B r) (qclauseToQForm c)) + ϕ₁.length + 1 := by
          rw [substFVarSim_matrixToQForm, qSize_qConj, List.length_map]
        have hfl : ϕ₁.length + 1 ≤ 2 * Q ^ 2 := Nat.le_trans (by omega : ϕ₁.length + 1 ≤ 2 * Q)
          (Nat.mul_le_mul_left 2 (by simpa only [Nat.pow_one] using Nat.pow_le_pow_right hQ1 (by decide : 1 ≤ 2)))
        dsimp only [ϕ₁] at heq hfl ⊢
        omega
      have hMC_s : ∀ r, qSize (substFVarSim (resPathSubC L₁ L₂ P₂ S B r) (matrixToQForm ϕ)) ≤ 3 * Q := fun r =>
        Nat.le_trans (qSize_substFVarSim_le (qSize_resPathSubC_le L₁ L₂ P₂ S B r) (by omega) _) (by omega)
      have hlen' : rest'.length ≤ P₂.length := by simp only [List.length_cons] at hlen; omega
      have ih := resPathPrefSim_size ϕ χ₁ S P₂ B hBP hBM hsub hS₁ hS₂ hS₃ Q hQle rest'
        (List.nodup_cons.mp hnd).2 (fun p hp => hpref p (List.mem_cons_of_mem _ hp)) hlen'
      have hrl : rest'.length ≤ Q := by omega
      cases q with
      | exist =>
          dsimp only [resPathPrefSim]
          rw [fullGCastL_size, fullGCastR_size, fullGExchangeL_size, fullGCastL_size, fullGExL_size,
            fullGCastL_size, fullGExchangeL_size, fullGCastL_size, fullGExL_size, fullGCastL_size,
            fullGCastR_size, fullGExR_size, fullGCastR_size]
          have hs1 := hM1_s ((.exist, x) :: rest'); have hs1' := hM1_s rest'
          have hs2 := hM2_s ((.exist, x) :: rest'); have hs2' := hM2_s rest'
          have hsC := hMC_s ((.exist, x) :: rest'); have hsC' := hMC_s rest'
          simp only [List.nil_append, seqSize, qListSize, bindQuant, qSize, qSize_closeOne,
            qSize_wrapPrefix, List.length_cons] at hs1 hs1' hs2 hs2' hsC hsC' ⊢
          dsimp only [ϕ₁, χ₂, ϕ₂', L₁, L₂] at hs1 hs1' hs2 hs2' hsC hsC' ⊢
          have h12 : 12 * Q ^ 2 ≤ 12 * Q ^ 4 := Nat.mul_le_mul_left 12 hQ2_4
          have h5_12 : 5 * (12 * Q ^ 2) ≤ 60 * Q ^ 4 := by omega
          have h50Q : 50 * Q ≤ 50 * Q ^ 4 := Nat.mul_le_mul_left 50 hQ1_4
          have h105 : 60 * Q ^ 4 + 50 * Q ^ 4 ≤ 200 * Q ^ 4 := by omega
          have hmul : 200 * (rest'.length + 1) * Q ^ 4 =
              200 * rest'.length * Q ^ 4 + 200 * Q ^ 4 := by
            rw [Nat.mul_add, Nat.add_mul, Nat.mul_one]
          omega
      | univ =>
          dsimp only [resPathPrefSim]
          rw [fullGCastL_size, fullGCastR_size, fullGCastL_size, fullGCastR_size,
            fullGCastR_size, fullGAllR_size, fullGCastR_size, fullGExchangeL_size,
            fullGCastL_size, fullGAllL_size, fullGCastL_size, fullGExchangeL_size,
            fullGCastL_size, fullGAllL_size, fullGCastL_size]
          have hs1' := hM1_s rest'; have hs2' := hM2_s rest'; have hsC' := hMC_s rest'
          simp only [List.nil_append, seqSize, qListSize, bindQuant, qSize, qSize_closeOne,
            qSize_wrapPrefix, List.length_cons] at hs1' hs2' hsC' ⊢
          dsimp only [ϕ₁, χ₂, ϕ₂', L₁, L₂] at hs1' hs2' hsC' ⊢
          have h12 : 12 * Q ^ 2 ≤ 12 * Q ^ 4 := Nat.mul_le_mul_left 12 hQ2_4
          have h6_12 : 6 * (12 * Q ^ 2) ≤ 72 * Q ^ 4 := by omega
          have h60Q : 60 * Q ≤ 60 * Q ^ 4 := Nat.mul_le_mul_left 60 hQ1_4
          have h132 : 72 * Q ^ 4 + 60 * Q ^ 4 ≤ 200 * Q ^ 4 := by omega
          have hmul : 200 * (rest'.length + 1) * Q ^ 4 =
              200 * rest'.length * Q ^ 4 + 200 * Q ^ 4 := by
            rw [Nat.mul_add, Nat.add_mul, Nat.mul_one]
          omega

private theorem resPathSub_full_id (ϕ χ₁ : List QClause) (S : Nat → Bool) (P₂ : Prefix) (B : Nat) :
    let L₁ := resPathLits ϕ χ₁ S
    let L₂ := resPathLits ϕ (ϕ.filter fun D => !decide (D ∈ resPathClauses ϕ χ₁ S)) S
    substFVarSim (resPathSub1 P₂ S B P₂) (matrixToQForm (resPathClauses ϕ χ₁ S)) =
      matrixToQForm (resPathClauses ϕ χ₁ S) ∧
    substFVarSim (resPathSub2 P₂ S B P₂) (matrixToQForm (ϕ.filter fun D => !decide (D ∈ χ₁))) =
      matrixToQForm (ϕ.filter fun D => !decide (D ∈ χ₁)) ∧
    substFVarSim (resPathSubC L₁ L₂ P₂ S B P₂) (matrixToQForm ϕ) = matrixToQForm ϕ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [substFVarSim_congr (σ₂ := QForm.fvar) (fun v => by
      dsimp only [resPathSub1]; split_ifs with h <;> [exact False.elim (h.2.1 h.1); rfl]), substFVarSim_id]
  · rw [substFVarSim_congr (σ₂ := QForm.fvar) (fun v => by
      dsimp only [resPathSub2]; split_ifs with h <;> [exact False.elim (h.2.1 h.1); rfl]), substFVarSim_id]
  · rw [substFVarSim_congr (σ₂ := QForm.fvar) (fun v => by
      dsimp only [resPathSubC]; split_ifs with h <;> [exact False.elim (h.2.1 h.1); rfl]), substFVarSim_id]

/-- **Chew–Heule `Theorem 3` (`SAT 2022` §5.1, Resolution-Path Independence inside `G`):**
given any duplicate-free prefix `P₂` whose existentials lie in `S` and whose universals avoid `S`
(with every `S`-variable bound in `P₂`), and any seed subset `χ₁ ⊆ ϕ`, `FullGProof` derives
`[Π₂ C(ϕ, χ₁, S), Π₂ (ϕ \ χ₁)] ⊢ [Π₂ ϕ]` in polynomial size using monotone `∨`-weakening
(`D¹ ⊢ D'`) on `[CH22-E1]`. -/
def fullG_resPath_independence (P₂ : Prefix) (hnd : (prefixVars P₂).Nodup)
    (ϕ χ₁ : List QClause) (S : Nat → Bool)
    (hsub : ∀ c ∈ χ₁, c ∈ ϕ) (hS₁ : ∀ p ∈ P₂, p.1 = .exist → S p.2 = true)
    (hS₂ : ∀ p ∈ P₂, p.1 = .univ → S p.2 = false) (hS₃ : ∀ v, S v = true → v ∈ prefixVars P₂) :
    FullGProof
      [wrapPrefix P₂ (matrixToQForm (resPathClauses ϕ χ₁ S)),
       wrapPrefix P₂ (matrixToQForm (ϕ.filter fun D => !decide (D ∈ χ₁)))]
      [wrapPrefix P₂ (matrixToQForm ϕ)] :=
  let B := max (maxVarPrefix P₂) (maxVarClauses ϕ)
  have heq := resPathSub_full_id ϕ χ₁ S P₂ B
  fullGCastL (congrArg₂ (fun a b => [wrapPrefix P₂ a, wrapPrefix P₂ b]) heq.1 heq.2.1)
    (fullGCastR (congrArg (fun c => [wrapPrefix P₂ c]) heq.2.2)
      (resPathPrefSim ϕ χ₁ S P₂ B (Nat.le_max_left _ _) (Nat.le_max_right _ _)
        hsub hS₁ hS₂ hS₃ P₂ hnd fun _ hp => hp))

/-- Explicit degree-5 polynomial DAG size bound for `fullG_resPath_independence`. -/
theorem fullG_resPath_independence_size (P₂ : Prefix) (hnd : (prefixVars P₂).Nodup)
    (ϕ χ₁ : List QClause) (S : Nat → Bool)
    (hsub : ∀ c ∈ χ₁, c ∈ ϕ) (hS₁ : ∀ p ∈ P₂, p.1 = .exist → S p.2 = true)
    (hS₂ : ∀ p ∈ P₂, p.1 = .univ → S p.2 = false) (hS₃ : ∀ v, S v = true → v ∈ prefixVars P₂) :
    gDagSize (fullG_resPath_independence P₂ hnd ϕ χ₁ S hsub hS₁ hS₂ hS₃) ≤
      10 ^ 3 * (qSize (matrixToQForm ϕ) + P₂.length + 2) ^ 5 := by
  set Q := qSize (matrixToQForm ϕ) + P₂.length + 2
  have hqϕ_pos := qSize_pos (matrixToQForm ϕ)
  have hQ2 : 2 ≤ Q := by omega
  have hQ1 : 1 ≤ Q := Nat.le_trans (by decide : 1 ≤ 2) hQ2
  dsimp only [fullG_resPath_independence]
  rw [fullGCastL_size, fullGCastR_size]
  have hp := resPathPrefSim_size ϕ χ₁ S P₂ (max (maxVarPrefix P₂) (maxVarClauses ϕ))
    (Nat.le_max_left _ _) (Nat.le_max_right _ _)
    hsub hS₁ hS₂ hS₃ Q (Nat.le_refl _) P₂ hnd (fun _ hp => hp) (Nat.le_refl _)
  have h200 : 200 * P₂.length * Q ^ 4 ≤ 200 * Q ^ 5 := by
    have hP : 200 * P₂.length ≤ 200 * Q := by omega
    calc 200 * P₂.length * Q ^ 4
        ≤ 200 * Q * Q ^ 4 := Nat.mul_le_mul_right _ hP
      _ = 200 * (Q * Q ^ 4) := Nat.mul_assoc 200 Q (Q ^ 4)
      _ = 200 * Q ^ 5 := by rw [← Nat.pow_succ']
  omega


/-! ## Section 2: `Lemma 17(A, B, C)` and `Theorem 4` (`EUR` Simulation in `FullGProof`) -/

/-- Unpack `eurCheck P F C₀ l = true` into its constituent invariants. -/
theorem eurCheck_elim {P : Prefix} {F : List QClause} {C₀ : QClause} {l : QLit}
    (h : eurCheck P F C₀ l = true) :
    C₀ ∈ F ∧ quantOf P l.var = some .univ ∧ qlitNeg l ∉ C₀ ∧
      ∀ D ∈ resPathClauses (F.erase C₀ ++ [reduceLit C₀ l]) [reduceLit C₀ l]
          (innerExistVars P l.var),
        qlitNeg l ∉ D := by
  unfold eurCheck isUnivVar at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, List.all_eq_true] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, fun D hD => h.2 D hD⟩

private theorem quantOf_mem_of_nodup :
    ∀ {R : Prefix}, (prefixVars R).Nodup → ∀ {p : Quant × Nat}, p ∈ R → quantOf R p.2 = some p.1
  | [], _, _, h => False.elim (List.not_mem_nil h)
  | (_, w) :: ts, hr, p, hp => by
      obtain ⟨hw_nin, hts⟩ := List.nodup_cons.mp hr
      rcases List.mem_cons.mp hp with rfl | hpm
      · simp [quantOf]
      · have hne : p.2 ≠ w := fun h => hw_nin (h ▸ List.mem_map.mpr ⟨p, hpm, rfl⟩)
        simp only [quantOf, hne, ↓reduceIte]
        exact quantOf_mem_of_nodup hts hpm

private theorem eurPrefixProps (P : Prefix) (hnd : (prefixVars P).Nodup) {u : Nat}
    (hu : quantOf P u = some .univ) :
    let P₁ := (splitPrefixAt P u).1
    let P₂ := (splitPrefixAt P u).2.2
    let S := innerExistVars P u
    P = P₁ ++ (.univ, u) :: P₂ ∧ (prefixVars P₂).Nodup ∧ u ∉ prefixVars P₂ ∧
      S u = false ∧
      (∀ p ∈ P₂, p.1 = .exist → S p.2 = true) ∧
      (∀ p ∈ P₂, p.1 = .univ → S p.2 = false) ∧
      (∀ v, S v = true → v ∈ prefixVars P₂) := by
  intro P₁ P₂ S
  have hsp := splitPrefixAt_spec P hu
  have hP : P = P₁ ++ (.univ, u) :: P₂ := hsp.2.1
  have hu1 : u ∉ prefixVars P₁ := hsp.2.2
  have hndP : (prefixVars (P₁ ++ (.univ, u) :: P₂)).Nodup := hP ▸ hnd
  have hndApp : (prefixVars P₁ ++ u :: prefixVars P₂).Nodup := by
    rwa [prefixVars, List.map_append, List.map_cons] at hndP
  have hcons : (u :: prefixVars P₂).Nodup := (List.nodup_append.mp hndApp).2.1
  have hdisj : ∀ a ∈ prefixVars P₁, ∀ b ∈ u :: prefixVars P₂, a ≠ b :=
    (List.nodup_append.mp hndApp).2.2
  have hu2 : u ∉ prefixVars P₂ := (List.nodup_cons.mp hcons).1
  have hnd2 : (prefixVars P₂).Nodup := (List.nodup_cons.mp hcons).2
  have hSu : S u = false := by simp [S, innerExistVars]
  have hinner : ∀ p ∈ P₂, quantOf P p.2 = some p.1 ∧ levelOf P u < levelOf P p.2 := by
    intro p hp
    have hp2 : p.2 ∈ prefixVars P₂ := List.mem_map.mpr ⟨p, hp, rfl⟩
    have hp1 : p.2 ∉ prefixVars P₁ := fun hm => hdisj p.2 hm p.2 (List.mem_cons_of_mem _ hp2) rfl
    have hpu : p.2 ≠ u := fun heq => hu2 (heq ▸ hp2)
    have hq : quantOf P p.2 = some p.1 := by
      rw [hP, quantOf_append_right hp1]
      simp only [quantOf, hpu, ↓reduceIte]
      exact quantOf_mem_of_nodup hnd2 hp
    have hlu : levelOf P u = P₁.length := by
      rw [hP, levelOf_append_right hu1]; simp [levelOf]
    have hlv : levelOf P p.2 = P₁.length + (1 + levelOf P₂ p.2) := by
      rw [hP, levelOf_append_right hp1]; simp [levelOf, hpu]
    exact ⟨hq, by omega⟩
  have hS1 : ∀ p ∈ P₂, p.1 = .exist → S p.2 = true := by
    intro p hp hpe
    obtain ⟨hq, hlv⟩ := hinner p hp
    simp only [S, innerExistVars, isExistVar, hq, hpe, beq_self_eq_true, Bool.true_and,
      decide_eq_true_eq]
    exact hlv
  have hS2 : ∀ p ∈ P₂, p.1 = .univ → S p.2 = false := by
    intro p hp hpu
    obtain ⟨hq, _⟩ := hinner p hp
    simp [S, innerExistVars, isExistVar, hq, hpu]
  have hS3 : ∀ v, S v = true → v ∈ prefixVars P₂ := by
    intro v hv
    simp only [S, innerExistVars, isExistVar, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
    have hmem : v ∈ prefixVars (P₁ ++ (.univ, u) :: P₂) := by
      rw [← hP]; exact mem_vars_of_quantOf_eq_some hv.1
    rw [prefixVars, List.map_append, List.map_cons, List.mem_append, List.mem_cons] at hmem
    rcases hmem with hv1 | rfl | hv2
    · have hlu : levelOf P u = P₁.length := by
        rw [hP, levelOf_append_right hu1]; simp [levelOf]
      have hlv : levelOf P v < P₁.length := by
        rw [hP, levelOf_append_left P₁ ((.univ, u) :: P₂) hv1]
        exact levelOf_lt_length_iff_mem_vars.mpr hv1
      omega
    · omega
    · exact hv2
  exact ⟨hP, hnd2, hu2, hSu, hS1, hS2, hS3⟩

/-- Derive `[Δ] ⊢ [wrapPrefix P Δ]` whenever no variable bound in `P` occurs free in `Δ`. -/
def fullG_intro_vacant_prefix : (P : Prefix) → (Δ : QForm) → lcQ 0 Δ = true →
    (∀ p ∈ P, usesVarQ p.2 Δ = false) → FullGProof [Δ] [wrapPrefix P Δ]
  | [], Δ, hΔ, _ => fullGAx Δ hΔ
  | (q, v) :: rest, Δ, hΔ, hU =>
      have ih := fullG_intro_vacant_prefix rest Δ hΔ fun p hp => hU p (List.mem_cons_of_mem _ hp)
      have hv : usesVarQ v (wrapPrefix rest Δ) = false := by
        rw [usesVarQ_wrapPrefix]
        split
        · rfl
        · exact hU (q, v) List.mem_cons_self
      have hr : lcQ 0 (wrapPrefix rest Δ) = true := lcQ_wrapPrefix rest hΔ
      let dStep : FullGProof [wrapPrefix rest Δ] [bindQuant q v (wrapPrefix rest Δ)] :=
        match q with
        | .exist => fullG_lemma15_vacant_quant [] v (wrapPrefix rest Δ) hr hv .plain .ex
        | .univ => fullG_lemma15_vacant_quant [] v (wrapPrefix rest Δ) hr hv .plain .all
      fullGCutUnary hr ih dStep

/-- Quadratic size bound for `fullG_intro_vacant_prefix`. -/
theorem fullG_intro_vacant_prefix_size : (P : Prefix) → (Δ : QForm) → (hΔ : lcQ 0 Δ = true) →
    (hU : ∀ p ∈ P, usesVarQ p.2 Δ = false) →
    gDagSize (fullG_intro_vacant_prefix P Δ hΔ hU) ≤
      25 * (P.length + 1) * (qSize Δ + P.length + 1)
  | [], Δ, hΔ, _ => by
      change gDagSize (fullGAx Δ hΔ) ≤ _
      rw [fullGAx_size]; simp only [seqSize, qListSize, List.length_nil]; omega
  | (q, v) :: rest, Δ, hΔ, hU => by
      have ih := fullG_intro_vacant_prefix_size rest Δ hΔ fun p hp =>
        hU p (List.mem_cons_of_mem _ hp)
      have hv : usesVarQ v (wrapPrefix rest Δ) = false := by
        rw [usesVarQ_wrapPrefix]; split <;> [rfl; exact hU (q, v) List.mem_cons_self]
      have hr : lcQ 0 (wrapPrefix rest Δ) = true := lcQ_wrapPrefix rest hΔ
      set S := qSize Δ + (rest.length + 1) + 1
      have hS_step : 25 * (rest.length + 1) * (qSize Δ + rest.length + 1) ≤
          25 * (rest.length + 1) * S := Nat.mul_le_mul_left _ (by dsimp only [S]; omega)
      have ih' := Nat.le_trans ih hS_step
      have hmul : 25 * (((q, v) :: rest).length + 1) * (qSize Δ + ((q, v) :: rest).length + 1) =
          25 * (rest.length + 1) * S + 25 * S := by
        rw [List.length_cons, show rest.length + 1 + 1 = (rest.length + 1) + 1 from rfl,
          Nat.mul_add 25 (rest.length + 1) 1, Nat.mul_one, Nat.add_mul,
          show qSize Δ + (rest.length + 1) + 1 = S from rfl]
      have h25S : 25 * S = 25 * qSize Δ + 25 * rest.length + 50 := by dsimp only [S]; omega
      rw [hmul, h25S]
      cases q
      · dsimp only [fullG_intro_vacant_prefix]
        have hcu := fullGCutUnary_size hr
          (fullG_intro_vacant_prefix rest Δ hΔ fun p hp => hU p (List.mem_cons_of_mem _ hp))
          (fullG_lemma15_vacant_quant [] v (wrapPrefix rest Δ) hr hv .plain .ex)
        have h15 := fullG_lemma15_vacant_quant_size [] v (wrapPrefix rest Δ) hr hv .plain .ex
        simp only [List.length_nil, Nat.mul_zero, Nat.add_zero, qSize_wrapPrefix, qSize_bindQuant] at hcu h15
        exact Nat.le_trans hcu (Nat.le_trans (Nat.add_le_add (Nat.add_le_add ih' h15) (Nat.le_refl _))
          (by omega))
      · dsimp only [fullG_intro_vacant_prefix]
        have hcu := fullGCutUnary_size hr
          (fullG_intro_vacant_prefix rest Δ hΔ fun p hp => hU p (List.mem_cons_of_mem _ hp))
          (fullG_lemma15_vacant_quant [] v (wrapPrefix rest Δ) hr hv .plain .all)
        have h15 := fullG_lemma15_vacant_quant_size [] v (wrapPrefix rest Δ) hr hv .plain .all
        simp only [List.length_nil, Nat.mul_zero, Nat.add_zero, qSize_wrapPrefix, qSize_bindQuant] at hcu h15
        exact Nat.le_trans hcu (Nat.le_trans (Nat.add_le_add (Nat.add_le_add ih' h15) (Nat.le_refl _))
          (by omega))

private theorem splitPrefixAt_snd_len_le : ∀ (P : Prefix) (x : Nat),
    (splitPrefixAt P x).2.2.length ≤ P.length
  | [], _ => Nat.le_refl 0
  | (_, w) :: rest, x => by
      dsimp only [splitPrefixAt]; split
      · simp only [List.length_cons]; omega
      · exact Nat.le_trans (splitPrefixAt_snd_len_le rest x) (Nat.le_succ _)

private theorem mem_phi0_of_mem_rest (F₀ : List QClause) (C₀ C : QClause)
    {D : QClause} (hD : D ∈ (F₀ ++ [C]).filter fun D => !decide (D ∈ [C])) :
    D ∈ F₀ ++ [C₀] := by
  rw [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not, List.mem_singleton] at hD
  rcases List.mem_append.mp hD.1 with hDF | hDC
  · exact List.mem_append_left [C₀] hDF
  · exact absurd (List.mem_singleton.mp hDC) hD.2

private theorem qSize_qclause_mem_matrix_le {c : QClause} :
    ∀ {M : List QClause}, c ∈ M → qSize (qclauseToQForm c) ≤ qSize (matrixToQForm M)
  | [], h => False.elim (List.not_mem_nil h)
  | x :: xs, h => by
      rcases List.mem_cons.mp h with rfl | hm
      · simp only [matrixToQForm, List.map_cons, qConj, qSize]; omega
      · have ih := qSize_qclause_mem_matrix_le hm
        simp only [matrixToQForm, List.map_cons, qConj, qSize] at ih ⊢; omega

private theorem qSize_qclause_reduceLit_le (C₀ : QClause) (l : QLit) :
    qSize (qclauseToQForm (reduceLit C₀ l)) ≤ qSize (qclauseToQForm C₀) := by
  have h1 := qListSize_filter_le qlitToQForm (fun k => decide (k ≠ l)) C₀
  have hfl := List.length_filter_le (fun k => decide (k ≠ l)) C₀
  simp only [qclauseToQForm, reduceLit, qSize_qDisj, List.length_map] at h1 ⊢
  omega

private theorem lcQ_neg_eur {φ : QForm} (h : lcQ 0 φ = true) : lcQ 0 (.neg φ) = true := h

private theorem q_pow_chain_eur {Q : Nat} (hQ1 : 1 ≤ Q) :
    Q ≤ Q ^ 2 ∧ Q ^ 2 ≤ Q ^ 3 ∧ Q ^ 3 ≤ Q ^ 4 ∧ Q ^ 4 ≤ Q ^ 5 ∧
      Q ^ 2 ≤ Q ^ 4 ∧ Q ^ 3 ≤ Q ^ 5 ∧ Q ^ 2 ≤ Q ^ 5 ∧ Q ≤ Q ^ 3 ∧ Q ≤ Q ^ 4 ∧ Q ≤ Q ^ 5 := by
  have h12 : Q ≤ Q ^ 2 := by simpa only [Nat.pow_one] using Nat.pow_le_pow_right hQ1 (by decide : 1 ≤ 2)
  have h23 : Q ^ 2 ≤ Q ^ 3 := Nat.pow_le_pow_right hQ1 (by decide : 2 ≤ 3)
  have h34 : Q ^ 3 ≤ Q ^ 4 := Nat.pow_le_pow_right hQ1 (by decide : 3 ≤ 4)
  have h45 : Q ^ 4 ≤ Q ^ 5 := Nat.pow_le_pow_right hQ1 (by decide : 4 ≤ 5)
  have h24 := Nat.le_trans h23 h34; have h35 := Nat.le_trans h34 h45; have h25 := Nat.le_trans h24 h45
  exact ⟨h12, h23, h34, h45, h24, h35, h25, Nat.le_trans h12 h23, Nat.le_trans h12 h24, Nat.le_trans h12 h25⟩

private theorem qSize_matrix_append_qclause_le (M : List QClause) (C : QClause) :
    qSize (matrixToQForm (M ++ [C])) ≤ qSize (matrixToQForm M) + qSize (qclauseToQForm C) + 1 := by
  simp only [matrixToQForm, List.map_append, List.map_singleton, qSize_qConj, List.length_map,
    qListSize_append, qListSize, List.length_append, List.length_singleton]
  omega

private theorem qSize_matrix_erase_append_le (F : List QClause) (C₀ : QClause) (l : QLit)
    (hC0 : C₀ ∈ F) :
    qSize (matrixToQForm (F.erase C₀ ++ [C₀])) ≤ 2 * qSize (matrixToQForm F) + 1 ∧
      qSize (matrixToQForm (F.erase C₀ ++ [reduceLit C₀ l])) ≤ 2 * qSize (matrixToQForm F) + 1 := by
  have h1 := qSize_matrix_append_qclause_le (F.erase C₀) C₀
  have h2 := qSize_matrix_append_qclause_le (F.erase C₀) (reduceLit C₀ l)
  have h3 := qSize_matrix_erase_le F C₀
  have h4 := qSize_qclause_mem_matrix_le hC0
  have h5 := qSize_qclause_reduceLit_le C₀ l
  omega

/-- **Chew–Heule `Lemma 17A` (`EUR` Side Derivation of Non-`C₂` Remainder):**
for `ϕ₀ := F.erase C₀ ++ [C₀]` and `Rest := (F.erase C₀ ++ [reduceLit C₀ l]) \ [reduceLit C₀ l]`,
derives `[∀u, Π₂ ϕ₀] ⊢ [Π₂ Rest]` in `O((|F| + |P|)³)` DAG size. -/
def fullG_lemma17A (P : Prefix) (F : List QClause) (C₀ : QClause) (l : QLit) :
    FullGProof
      [bindQuant .univ l.var (wrapPrefix (splitPrefixAt P l.var).2.2
        (matrixToQForm (F.erase C₀ ++ [C₀])))]
      [wrapPrefix (splitPrefixAt P l.var).2.2
        (matrixToQForm ((F.erase C₀ ++ [reduceLit C₀ l]).filter fun D =>
          !decide (D ∈ [reduceLit C₀ l])))] :=
  let P₂ := (splitPrefixAt P l.var).2.2
  let ϕ₀ := F.erase C₀ ++ [C₀]
  let C := reduceLit C₀ l
  let Rest := (F.erase C₀ ++ [C]).filter fun D => !decide (D ∈ [C])
  let uϕ₀ := wrapPrefix P₂ (matrixToQForm ϕ₀)
  have huϕ₀ : lcQ 0 uϕ₀ = true := lcQ_wrapPrefix P₂ (lcQ_matrixToQForm ϕ₀)
  let dInst : FullGProof [bindQuant .univ l.var uϕ₀] [uϕ₀] :=
    fullGCastL (show [.all (closeOne 0 l.var uϕ₀)] = [bindQuant .univ l.var uϕ₀] from rfl)
      (fullGAllL (closeOne 0 l.var uϕ₀) (.fvar l.var) (isQFree_fvar_thm l.var)
        (lcQ_closeOne l.var 0 uϕ₀ huϕ₀)
        (fullGCastL (congrArg (fun x => [x]) (openQ_closeOne l.var 0 uϕ₀ huϕ₀).symm)
          (fullGAx uϕ₀ huϕ₀)))
  let dDel : FullGProof [uϕ₀] [wrapPrefix P₂ (matrixToQForm Rest)] :=
    fullG_theorem1_delete P₂ ϕ₀ Rest fun _ hD => mem_phi0_of_mem_rest (F.erase C₀) C₀ C hD
  fullGCutUnary huϕ₀ dInst dDel

/-- Explicit cubic DAG size bound for `fullG_lemma17A`. -/
theorem fullG_lemma17A_size (P : Prefix) (F : List QClause) (C₀ : QClause) (l : QLit)
    (hCF : C₀ ∈ F) :
    gDagSize (fullG_lemma17A P F C₀ l) ≤
      15000 * (qSize (matrixToQForm F) + P.length + 2) ^ 3 := by
  set Q := qSize (matrixToQForm F) + P.length + 2
  have hqF : 1 ≤ qSize (matrixToQForm F) := qSize_pos _
  have hQ3 : 3 ≤ Q := by omega
  have hQ1 : 1 ≤ Q := Nat.le_trans (by decide : 1 ≤ 3) hQ3
  have hQ1_3 : Q ≤ Q ^ 3 :=
    Nat.le_trans (by simpa only [Nat.pow_one] using Nat.pow_le_pow_right hQ1 (by decide : 1 ≤ 2))
      (Nat.pow_le_pow_right hQ1 (by decide : 2 ≤ 3))
  have hPlen : (splitPrefixAt P l.var).2.2.length ≤ P.length := splitPrefixAt_snd_len_le P l.var
  have ⟨hϕ₀, hϕ⟩ := qSize_matrix_erase_append_le F C₀ l hCF
  have hRest : qSize (matrixToQForm ((F.erase C₀ ++ [reduceLit C₀ l]).filter fun D =>
      !decide (D ∈ [reduceLit C₀ l]))) ≤ 2 * Q :=
    Nat.le_trans (qSize_matrixToQForm_filter_le _ _) (by omega)
  let P₂ := (splitPrefixAt P l.var).2.2
  let ϕ₀ := F.erase C₀ ++ [C₀]
  let C := reduceLit C₀ l
  let Rest := (F.erase C₀ ++ [C]).filter fun D => !decide (D ∈ [C])
  let uϕ₀ := wrapPrefix P₂ (matrixToQForm ϕ₀)
  have huϕ₀ : lcQ 0 uϕ₀ = true := lcQ_wrapPrefix P₂ (lcQ_matrixToQForm ϕ₀)
  let dInst : FullGProof [bindQuant .univ l.var uϕ₀] [uϕ₀] :=
    fullGCastL (show [.all (closeOne 0 l.var uϕ₀)] = [bindQuant .univ l.var uϕ₀] from rfl)
      (fullGAllL (closeOne 0 l.var uϕ₀) (.fvar l.var) (isQFree_fvar_thm l.var)
        (lcQ_closeOne l.var 0 uϕ₀ huϕ₀)
        (fullGCastL (congrArg (fun x => [x]) (openQ_closeOne l.var 0 uϕ₀ huϕ₀).symm)
          (fullGAx uϕ₀ huϕ₀)))
  let dDel : FullGProof [uϕ₀] [wrapPrefix P₂ (matrixToQForm Rest)] :=
    fullG_theorem1_delete P₂ ϕ₀ Rest fun _ hD => mem_phi0_of_mem_rest (F.erase C₀) C₀ C hD
  have hcu := fullGCutUnary_size huϕ₀ dInst dDel
  have hInst : gDagSize dInst ≤ 20 * Q ^ 3 := by
    dsimp only [dInst]
    rw [fullGCastL_size, fullGAllL_size, fullGCastL_size, fullGAx_size]
    simp only [seqSize, qListSize, qSize, qSize_closeOne, uϕ₀, qSize_wrapPrefix, ϕ₀, P₂]
    exact Nat.le_trans (by omega : _ ≤ 20 * Q) (Nat.mul_le_mul_left 20 hQ1_3)
  have hDel : gDagSize dDel ≤ 12500 * Q ^ 3 := by
    have hd := fullG_theorem1_delete_size P₂ ϕ₀ Rest
      (fun _ hD => mem_phi0_of_mem_rest (F.erase C₀) C₀ C hD)
    have hsum5 : qSize (matrixToQForm ϕ₀) + qSize (matrixToQForm Rest) + P₂.length + 2 ≤ 5 * Q := by
      dsimp only [ϕ₀, Rest, C, P₂] at *; omega
    have hm := Nat.le_trans hd (Nat.mul_le_mul_left 100 (Nat.pow_le_pow_left hsum5 3))
    rw [Nat.mul_pow, show (5 : Nat) ^ 3 = 125 from rfl, ← Nat.mul_assoc] at hm
    exact hm
  simp only [uϕ₀, qSize_bindQuant, qSize_wrapPrefix, ϕ₀, Rest, C, P₂] at hcu
  exact Nat.le_trans hcu (Nat.le_trans (by
    have h1 : 5 * (qSize (matrixToQForm (F.erase C₀ ++ [C₀])) + (splitPrefixAt P l.var).2.2.length + 1 +
        (qSize (matrixToQForm (F.erase C₀ ++ [C₀])) + (splitPrefixAt P l.var).2.2.length) +
        (qSize (matrixToQForm ((F.erase C₀ ++ [reduceLit C₀ l]).filter fun D =>
          !decide (D ∈ [reduceLit C₀ l]))) + (splitPrefixAt P l.var).2.2.length) + 1) ≤ 100 * Q ^ 3 :=
      Nat.le_trans (by omega : _ ≤ 100 * Q) (Nat.mul_le_mul_left 100 hQ1_3)
    omega) (Nat.le_refl _))

private theorem eur17B_clause_source {F₀ : List QClause} {C₀ : QClause} {l : QLit} {S : Nat → Bool}
    (hlS : S l.var = false) (hnl : qlitNeg l ∉ C₀)
    (hall : ∀ D ∈ resPathClauses (F₀ ++ [reduceLit C₀ l]) [reduceLit C₀ l] S, qlitNeg l ∉ D)
    {D : QClause} (hD : D ∈ resPathClauses (F₀ ++ [reduceLit C₀ l]) [reduceLit C₀ l] S) :
    (if D = reduceLit C₀ l then C₀ else D) ∈ F₀ ++ [C₀] ∧
      qlitNeg l ∉ (if D = reduceLit C₀ l then C₀ else D) ∧
      ∀ k ∈ (if D = reduceLit C₀ l then C₀ else D), k ≠ l → k ∈ D := by
  have hbij := eur_resPathClauses_bijection F₀ C₀ l S hlS
  by_cases hDC : D = reduceLit C₀ l
  · simp only [hDC, ↓reduceIte]
    refine ⟨List.mem_append_right _ List.mem_cons_self, hnl, fun k hk hne => ?_⟩
    exact mem_reduceLit.mpr ⟨hk, hne⟩
  · simp only [hDC, ↓reduceIte]
    have hDC₁ : D ∈ resPathClauses (F₀ ++ [C₀]) [C₀] S := hbij.2.1 D hD hDC
    have hDϕ₀ : D ∈ F₀ ++ [C₀] :=
      mem_phi_of_mem_resPathClauses (fun _ h => List.mem_append_right _ h) hDC₁
    exact ⟨hDϕ₀, hall D hD, fun _ hk _ => hk⟩

private theorem qSize_resPathClauses_C2_le (F : List QClause) (C₀ : QClause) (l : QLit)
    (S : Nat → Bool) (hCF : C₀ ∈ F) (Q : Nat) (hFQ : qSize (matrixToQForm F) ≤ Q)
    (hQ2 : 2 ≤ Q) :
    let C := reduceLit C₀ l
    let C₂ := resPathClauses (F.erase C₀ ++ [C]) [C] S
    C₂.length ≤ Q ∧ qSize (matrixToQForm C₂) ≤ 2 * Q ^ 2 := by
  intro C C₂
  have hQ1 : 1 ≤ Q := Nat.le_trans (by decide : 1 ≤ 2) hQ2
  have hFl := matrix_length_le_qSize F
  have hϕ_len : (F.erase C₀ ++ [C]).length ≤ Q := by
    rw [List.length_append, List.length_cons, List.length_nil, List.length_erase_of_mem hCF]
    have hp := List.length_pos_of_mem hCF; omega
  have hC2_len : C₂.length ≤ Q :=
    Nat.le_trans (resPathClauses_length_le _ _ _ fun _ h => List.mem_append_right _ h) hϕ_len
  have hC0m := qSize_qclause_mem_matrix_le hCF
  have hCm := qSize_qclause_reduceLit_le C₀ l
  have hmem_le : ∀ D ∈ C₂, qSize (qclauseToQForm D) ≤ Q := by
    intro D hD
    have hDϕ : D ∈ F.erase C₀ ++ [C] :=
      mem_phi_of_mem_resPathClauses (fun _ h => List.mem_append_right _ h) hD
    rcases List.mem_append.mp hDϕ with hDF | hDC
    · exact Nat.le_trans (qSize_qclause_mem_matrix_le (List.mem_of_mem_erase hDF)) hFQ
    · rw [List.mem_singleton.mp hDC]; dsimp only [C]; omega
  have hql : ∀ xs : List QClause, (∀ D ∈ xs, qSize (qclauseToQForm D) ≤ Q) →
      qListSize (xs.map qclauseToQForm) ≤ xs.length * Q := by
    intro xs hxs; induction xs with
    | nil => simp [qListSize]
    | cons d ds ih =>
        have hd := hxs d List.mem_cons_self
        have ih' := ih fun e he => hxs e (List.mem_cons_of_mem _ he)
        simp only [List.map_cons, qListSize, List.length_cons, Nat.add_mul, Nat.one_mul]
        omega
  have hqC2 : qListSize (C₂.map qclauseToQForm) ≤ Q ^ 2 :=
    Nat.le_trans (hql C₂ hmem_le) (by rw [Nat.pow_two]; exact Nat.mul_le_mul_right Q hC2_len)
  have hQ12 : Q + 1 ≤ Q ^ 2 := by rw [Nat.pow_two]; nlinarith
  have hsz : qSize (matrixToQForm C₂) = qListSize (C₂.map qclauseToQForm) + C₂.length + 1 := by
    simp [matrixToQForm, qSize_qConj, List.length_map]
  refine ⟨hC2_len, by omega⟩

private def eur17BLit (l : QLit) (uC₂ : QForm) (huC₂ : lcQ 0 uC₂ = true) (D : QClause) (k : QLit)
    (hnot : k ≠ qlitNeg l) (hk : k ≠ l → k ∈ D) :
    FullGProof [substOneFVar l.var (substWitnessOfLit l uC₂) (qlitToQForm k), .neg uC₂]
      [qclauseToQForm D] :=
  let W := substWitnessOfLit l uC₂
  if hkl : k = l then
    have hnegL : FullGProof [uC₂, .neg uC₂] [qclauseToQForm D] :=
      fullGExchangeL (Γ₁ := []) (Γ₂ := []) (.neg uC₂) uC₂
        (fullGWeakenR (qclauseToQForm D) (lcQ_qclauseToQForm D)
          (fullGNegL uC₂ (fullGAx uC₂ huC₂)))
    have hsub : FullGProof [substOneFVar l.var W (qlitToQForm k)] [uC₂] :=
      fullGCastL (congrArg (fun x => [substOneFVar l.var W (qlitToQForm x)]) hkl.symm)
        (substLitFromForm l uC₂ huC₂)
    have hWk : lcQ 0 (substOneFVar l.var W (qlitToQForm k)) = true :=
      lcQ_substOneFVar0 l.var (lcQ_substWitnessOfLit l huC₂) (lcQ_qlitToQForm k)
    fullGCut uC₂ huC₂
      (fullGExchangeR (Δ₁ := []) (Δ₂ := []) (qclauseToQForm D) uC₂
        (fullGWeakenR (qclauseToQForm D) (lcQ_qclauseToQForm D)
          (fullGExchangeL (Γ₁ := []) (Γ₂ := []) (.neg uC₂) (substOneFVar l.var W (qlitToQForm k))
            (fullGWeakenL (.neg uC₂) (lcQ_neg_eur huC₂) hsub))))
      (fullGExchangeL (Γ₁ := []) (Γ₂ := [.neg uC₂])
        (substOneFVar l.var W (qlitToQForm k)) uC₂
        (fullGWeakenL (substOneFVar l.var W (qlitToQForm k)) hWk hnegL))
  else
    have hvar : k.var ≠ l.var := fun heq =>
      (eq_or_eq_qlitNeg_of_var_eq heq).elim hkl hnot
    have heq : substOneFVar l.var W (qlitToQForm k) = qlitToQForm k :=
      substOneFVar_qlit_ne W hvar
    fullGCastL (congrArg (fun x => [x, .neg uC₂]) heq.symm)
      (fullGExchangeL (Γ₁ := []) (Γ₂ := []) (.neg uC₂) (qlitToQForm k)
        (fullGWeakenL (.neg uC₂) (lcQ_neg_eur huC₂) (injLitToClause D (hk hkl))))

private theorem eur17BLit_size (l : QLit) (uC₂ : QForm) (huC₂ : lcQ 0 uC₂ = true) (D : QClause)
    (k : QLit) (hnot : k ≠ qlitNeg l) (hk : k ≠ l → k ∈ D) :
    gDagSize (eur17BLit l uC₂ huC₂ D k hnot hk) ≤
      15 * (D.length + 2) ^ 2 + 45 * qSize uC₂ + 90 := by
  have hDs := qSize_qclauseToQForm_le D
  have hks := qSize_qlitToQForm_le k
  have hW_le := qSize_substWitnessOfLit_le l uC₂
  have hWk : qSize (substOneFVar l.var (substWitnessOfLit l uC₂) (qlitToQForm k)) ≤
      2 * qSize uC₂ + 2 :=
    Nat.le_trans (qSize_substOneFVar_le l.var _ _)
      (Nat.le_trans (Nat.mul_le_mul hks hW_le) (by omega))
  have hD12 : 2 * (D.length + 2) ≤ (D.length + 2) ^ 2 := by
    rw [Nat.pow_two]; exact Nat.mul_le_mul_right _ (by omega)
  dsimp only [eur17BLit]
  by_cases hkl : k = l
  · rw [dite_eq_left_of_eq_true (eq_true hkl)]
    rw [fullGCut_size, fullGExchangeR_size, fullGWeakenR_size, fullGExchangeL_size, fullGWeakenL_size,
      fullGExchangeL_size, fullGWeakenL_size, fullGExchangeL_size,
      fullGWeakenR_size, fullGNegL_size, fullGAx_size, fullGCastL_size]
    have hsl := substLitFromForm_size l uC₂ huC₂
    simp only [List.nil_append, seqSize, qListSize, qSize] at *
    omega
  · rw [dite_eq_right_of_eq_false (eq_false hkl), fullGCastL_size, fullGExchangeL_size,
      fullGWeakenL_size]
    have hi := injLitToClause_size D (hk hkl)
    rw [Nat.mul_assoc, ← Nat.pow_two] at hi
    simp only [List.nil_append, seqSize, qListSize, qSize] at *
    omega

private def eur17BClause (l : QLit) (uC₂ : QForm) (huC₂ : lcQ 0 uC₂ = true) (D E : QClause)
    (hnl : qlitNeg l ∉ E) (hsub : ∀ k ∈ E, k ≠ l → k ∈ D) :
    FullGProof [substOneFVar l.var (substWitnessOfLit l uC₂) (qclauseToQForm E), .neg uC₂]
      [qclauseToQForm D] :=
  let W := substWitnessOfLit l uC₂
  fullGCastL (congrArg (fun x => [x, .neg uC₂]) (substOneFVar_qclauseToQForm l.var W E).symm)
    (fullGDisjLMap (fun k => substOneFVar l.var W (qlitToQForm k))
      (fun _ h => (List.mem_singleton.mp h) ▸ lcQ_neg_eur huC₂)
      (fun _ h => (List.mem_singleton.mp h) ▸ lcQ_qclauseToQForm D)
      E fun k hk =>
        eur17BLit l uC₂ huC₂ D k (fun heq => hnl (heq ▸ hk)) (hsub k hk))

private theorem eur17BClause_size (l : QLit) (uC₂ : QForm) (huC₂ : lcQ 0 uC₂ = true) (D E : QClause)
    (hnl : qlitNeg l ∉ E) (hsub : ∀ k ∈ E, k ≠ l → k ∈ D) (Q : Nat) (hQ3 : 3 ≤ Q)
    (hDl : D.length ≤ Q) (hEl : E.length ≤ Q) (hMu : qSize uC₂ ≤ 3 * Q ^ 2) :
    gDagSize (eur17BClause l uC₂ huC₂ D E hnl hsub) ≤ 250 * Q ^ 4 := by
  have ⟨hQ1_2, hQ2_3, _, _, _, _, _, hQ1_3, _, _⟩ :=
    q_pow_chain_eur (Nat.le_trans (by decide : 1 ≤ 3) hQ3)
  have hDs := qSize_qclauseToQForm_le D
  let W := substWitnessOfLit l uC₂
  have hW_s : qSize W ≤ 4 * Q ^ 2 := by
    have := qSize_substWitnessOfLit_le l uC₂; dsimp only [W]; omega
  have hWE_s : qSize (substOneFVar l.var W (qclauseToQForm E)) ≤ 16 * Q ^ 3 :=
    Nat.le_trans (qSize_substOneFVar_le l.var W _)
      (mul_lin_pow (by have := qSize_qclauseToQForm_le E; omega : qSize (qclauseToQForm E) ≤ 4 * Q) hW_s)
  have hql : qListSize (E.map fun k => substOneFVar l.var W (qlitToQForm k)) ≤ 16 * Q ^ 3 := by
    have heq : qSize (substOneFVar l.var W (qclauseToQForm E)) =
        qListSize (E.map fun k => substOneFVar l.var W (qlitToQForm k)) + E.length + 1 := by
      rw [substOneFVar_qclauseToQForm, qSize_qDisj, List.length_map]
    omega
  dsimp only [eur17BClause]; rw [fullGCastL_size]
  let branchFn : ∀ k ∈ E, FullGProof [substOneFVar l.var W (qlitToQForm k), .neg uC₂] [qclauseToQForm D] :=
    fun k hk => eur17BLit l uC₂ huC₂ D k (fun heq => hnl (heq ▸ hk)) (hsub k hk)
  have hdisj := fullGDisjLMap_size (fun k => substOneFVar l.var W (qlitToQForm k))
    (Γ := [.neg uC₂]) (Δ := [qclauseToQForm D])
    (fun _ h => (List.mem_singleton.mp h) ▸ lcQ_neg_eur huC₂)
    (fun _ h => (List.mem_singleton.mp h) ▸ lcQ_qclauseToQForm D)
    E (80 * Q ^ 3) branchFn fun k hk => by
      have hl := eur17BLit_size l uC₂ huC₂ D k (fun heq => hnl (heq ▸ hk)) (hsub k hk)
      have hD2 : (D.length + 2) ^ 2 ≤ 4 * Q ^ 2 := by
        have h1 : D.length + 2 ≤ 2 * Q := by omega
        have hm := Nat.pow_le_pow_left h1 2
        rw [Nat.mul_pow, show (2 : Nat) ^ 2 = 4 from rfl] at hm; exact hm
      have h3q : 3 * Q ^ 2 ≤ Q ^ 3 := calc
        3 * Q ^ 2 ≤ Q * Q ^ 2 := Nat.mul_le_mul_right (Q ^ 2) hQ3
        _ = Q ^ 2 * Q := Nat.mul_comm _ _
        _ = Q ^ 3 := (Nat.pow_succ Q 2).symm
      have h90 : 90 ≤ 4 * Q ^ 3 := by
        have : (4 : Nat) * 3 ^ 3 ≤ 4 * Q ^ 3 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hQ3 3)
        omega
      dsimp only [branchFn, W] at *; omega
  have hin : 80 * Q ^ 3 + 2 * qListSize (E.map fun k => substOneFVar l.var W (qlitToQForm k)) +
      seqSize [.neg uC₂] [qclauseToQForm D] + 4 ≤ 125 * Q ^ 3 := by
    simp only [seqSize, qListSize, qSize]
    have h4 : 4 ≤ Q ^ 3 := by
      have : 3 ^ 3 ≤ Q ^ 3 := Nat.pow_le_pow_left hQ3 3; omega
    omega
  exact Nat.le_trans (Nat.le_trans hdisj (mul_lin_pow (by omega : E.length + 1 ≤ 2 * Q) hin))
    (Nat.mul_le_mul_right (Q ^ 4) (by decide : 2 * 125 ≤ 250))

private def eur17BProject (F₀ : List QClause) (C₀ : QClause) (l : QLit)
    (uC₂ : QForm) (huC₂ : lcQ 0 uC₂ = true) (S : Nat → Bool) (hlS : S l.var = false)
    (hnl : qlitNeg l ∉ C₀)
    (hall : ∀ D ∈ resPathClauses (F₀ ++ [reduceLit C₀ l]) [reduceLit C₀ l] S, qlitNeg l ∉ D)
    (D : QClause) (hD : D ∈ resPathClauses (F₀ ++ [reduceLit C₀ l]) [reduceLit C₀ l] S) :
    FullGProof [substOneFVar l.var (substWitnessOfLit l uC₂) (matrixToQForm (F₀ ++ [C₀])), .neg uC₂]
      [qclauseToQForm D] :=
  let W := substWitnessOfLit l uC₂
  have hW : lcQ 0 W = true := lcQ_substWitnessOfLit l huC₂
  let E := if D = reduceLit C₀ l then C₀ else D
  have hE := eur17B_clause_source hlS hnl hall hD
  have hProj : FullGProof [substOneFVar l.var W (matrixToQForm (F₀ ++ [C₀]))]
      [substOneFVar l.var W (qclauseToQForm E)] :=
    fullGCastL (congrArg (fun x => [x]) (substOneFVar_matrixToQForm l.var W (F₀ ++ [C₀])).symm)
      (fullGConjProjMem ((F₀ ++ [C₀]).map fun c => substOneFVar l.var W (qclauseToQForm c))
        (List.mem_map_of_mem hE.1) fun φ hφ => by
          obtain ⟨c, _, rfl⟩ := List.mem_map.mp hφ
          exact lcQ_substOneFVar0 l.var hW (lcQ_qclauseToQForm c))
  fullGCut (substOneFVar l.var W (qclauseToQForm E)) (lcQ_substOneFVar0 l.var hW (lcQ_qclauseToQForm E))
    (fullGExchangeR (Δ₁ := []) (Δ₂ := []) (qclauseToQForm D) (substOneFVar l.var W (qclauseToQForm E))
      (fullGWeakenR (qclauseToQForm D) (lcQ_qclauseToQForm D)
        (fullGExchangeL (Γ₁ := []) (Γ₂ := []) (.neg uC₂)
          (substOneFVar l.var W (matrixToQForm (F₀ ++ [C₀])))
          (fullGWeakenL (.neg uC₂) (lcQ_neg_eur huC₂) hProj))))
    (fullGExchangeL (Γ₁ := []) (Γ₂ := [.neg uC₂])
      (substOneFVar l.var W (matrixToQForm (F₀ ++ [C₀]))) (substOneFVar l.var W (qclauseToQForm E))
      (fullGWeakenL (substOneFVar l.var W (matrixToQForm (F₀ ++ [C₀])))
        (lcQ_substOneFVar0 l.var hW (lcQ_matrixToQForm (F₀ ++ [C₀])))
        (eur17BClause l uC₂ huC₂ D E hE.2.1 hE.2.2)))

private theorem eur17BProject_size (F : List QClause) (C₀ : QClause) (l : QLit)
    (uC₂ : QForm) (huC₂ : lcQ 0 uC₂ = true) (S : Nat → Bool) (hlS : S l.var = false)
    (hnl : qlitNeg l ∉ C₀)
    (hall : ∀ D ∈ resPathClauses (F.erase C₀ ++ [reduceLit C₀ l]) [reduceLit C₀ l] S, qlitNeg l ∉ D)
    (D : QClause)
    (hD : D ∈ resPathClauses (F.erase C₀ ++ [reduceLit C₀ l]) [reduceLit C₀ l] S)
    (Q : Nat) (hQ3 : 3 ≤ Q) (hC0 : C₀ ∈ F)
    (hQF : qSize (matrixToQForm F) ≤ Q) (hMu : qSize uC₂ ≤ 3 * Q ^ 2) :
    gDagSize (eur17BProject (F.erase C₀) C₀ l uC₂ huC₂ S hlS hnl hall D hD) ≤ 600 * Q ^ 4 := by
  have ⟨_, _, hQ3_4, _, hQ2_4, _, _, _, hQ1_4, _⟩ :=
    q_pow_chain_eur (Nat.le_trans (by decide : 1 ≤ 3) hQ3)
  have hFl := matrix_length_le_qSize F
  have hϕ₀_len : (F.erase C₀ ++ [C₀]).length ≤ Q := by
    rw [List.length_append, List.length_cons, List.length_nil, List.length_erase_of_mem hC0]
    have hp := List.length_pos_of_mem hC0; omega
  let W := substWitnessOfLit l uC₂
  have hW : lcQ 0 W = true := lcQ_substWitnessOfLit l huC₂
  have hW_s : qSize W ≤ 4 * Q ^ 2 := by
    have := qSize_substWitnessOfLit_le l uC₂; dsimp only [W]; omega
  let E := if D = reduceLit C₀ l then C₀ else D
  have hE := eur17B_clause_source hlS hnl hall hD
  have hD_ϕ : D ∈ F.erase C₀ ++ [reduceLit C₀ l] :=
    mem_phi_of_mem_resPathClauses (fun _ h => List.mem_append_right _ h) hD
  have hDl : D.length ≤ Q := by
    rcases List.mem_append.mp hD_ϕ with hDF | hDC
    · exact Nat.le_trans (max_clause_len_of_mem (List.mem_of_mem_erase hDF)) hQF
    · rw [List.mem_singleton.mp hDC]
      exact Nat.le_trans (List.length_filter_le _ C₀) (Nat.le_trans (max_clause_len_of_mem hC0) hQF)
  have hEl : E.length ≤ Q := by
    rcases List.mem_append.mp hE.1 with hEF | hEC
    · exact Nat.le_trans (max_clause_len_of_mem (List.mem_of_mem_erase hEF)) hQF
    · dsimp only [E] at hEC ⊢; rw [List.mem_singleton.mp hEC]
      exact Nat.le_trans (max_clause_len_of_mem hC0) hQF
  have hDs : qSize (qclauseToQForm D) ≤ 4 * Q := Nat.le_trans (qSize_qclauseToQForm_le D) (by omega)
  have hEs : qSize (qclauseToQForm E) ≤ 4 * Q := Nat.le_trans (qSize_qclauseToQForm_le E) (by omega)
  have hWE_s : qSize (substOneFVar l.var W (qclauseToQForm E)) ≤ 16 * Q ^ 3 :=
    Nat.le_trans (qSize_substOneFVar_le l.var W _) (mul_lin_pow (by omega : qSize (qclauseToQForm E) ≤ 4 * Q) hW_s)
  have hM0_s := (qSize_matrix_erase_append_le F C₀ l hC0).1
  have hWM0_s : qSize (substOneFVar l.var W (matrixToQForm (F.erase C₀ ++ [C₀]))) ≤ 12 * Q ^ 3 :=
    Nat.le_trans (qSize_substOneFVar_le l.var W _)
      (mul_lin_pow (by omega : qSize (matrixToQForm (F.erase C₀ ++ [C₀])) ≤ 3 * Q) hW_s)
  have hqlM0 : qListSize ((F.erase C₀ ++ [C₀]).map fun c => substOneFVar l.var W (qclauseToQForm c)) ≤
      12 * Q ^ 3 := by
    have heq : qSize (substOneFVar l.var W (matrixToQForm (F.erase C₀ ++ [C₀]))) =
        qListSize ((F.erase C₀ ++ [C₀]).map fun c => substOneFVar l.var W (qclauseToQForm c)) +
          (F.erase C₀ ++ [C₀]).length + 1 := by
      rw [substOneFVar_matrixToQForm, qSize_qConj, List.length_map]
    omega
  dsimp only [eur17BProject]
  rw [fullGCut_size, fullGExchangeR_size, fullGWeakenR_size, fullGExchangeL_size, fullGWeakenL_size,
    fullGExchangeL_size, fullGWeakenL_size, fullGCastL_size]
  have hpj := fullGConjProjMem_size ((F.erase C₀ ++ [C₀]).map fun c => substOneFVar l.var W (qclauseToQForm c))
    (List.mem_map_of_mem hE.1) fun φ hφ => by
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp hφ
      exact lcQ_substOneFVar0 l.var hW (lcQ_qclauseToQForm c)
  rw [List.length_map] at hpj
  have hpj_b : gDagSize (fullGConjProjMem _ _ _) ≤ 120 * Q ^ 4 :=
    Nat.le_trans (Nat.le_trans hpj (mul_lin_pow (by omega : 4 * ((F.erase C₀ ++ [C₀]).length + 1) ≤ 8 * Q)
      (by omega : qListSize ((F.erase C₀ ++ [C₀]).map fun c => substOneFVar l.var W (qclauseToQForm c)) +
        (F.erase C₀ ++ [C₀]).length + 4 ≤ 15 * Q ^ 3))) (Nat.le_refl _)
  have hcl_b := eur17BClause_size l uC₂ huC₂ D E hE.2.1 hE.2.2 Q hQ3 hDl hEl hMu
  simp only [List.nil_append, seqSize, qListSize, qSize] at *
  dsimp only [W, E] at *
  omega

private def eur17BConj (P : Prefix) (hnd : (prefixVars P).Nodup) (F : List QClause)
    (C₀ : QClause) (l : QLit) (heur : eurCheck P F C₀ l = true) :
    let P₂ := (splitPrefixAt P l.var).2.2
    let S := innerExistVars P l.var
    let ϕ₀ := F.erase C₀ ++ [C₀]
    let C₂ := resPathClauses (F.erase C₀ ++ [reduceLit C₀ l]) [reduceLit C₀ l] S
    let uC₂ := wrapPrefix P₂ (matrixToQForm C₂)
    let W := substWitnessOfLit l uC₂
    FullGProof [substOneFVar l.var W (matrixToQForm ϕ₀), .neg uC₂] [matrixToQForm C₂] :=
  let helim := eurCheck_elim heur
  let hprops := eurPrefixProps P hnd helim.2.1
  let P₂ := (splitPrefixAt P l.var).2.2
  let S := innerExistVars P l.var
  let F₀ := F.erase C₀
  let C := reduceLit C₀ l
  let ϕ₀ := F₀ ++ [C₀]
  let C₂ := resPathClauses (F₀ ++ [C]) [C] S
  let uC₂ := wrapPrefix P₂ (matrixToQForm C₂)
  have huC₂ : lcQ 0 uC₂ = true := lcQ_wrapPrefix P₂ (lcQ_matrixToQForm C₂)
  let W := substWitnessOfLit l uC₂
  have hW : lcQ 0 W = true := lcQ_substWitnessOfLit l huC₂
  have hW0 : lcQ 0 (substOneFVar l.var W (matrixToQForm ϕ₀)) = true :=
    lcQ_substOneFVar0 l.var hW (lcQ_matrixToQForm ϕ₀)
  fullGConjRMap qclauseToQForm
    (fun _ h => (List.mem_cons.mp h).elim (· ▸ hW0)
      (fun h' => by rw [List.mem_singleton.mp h']; exact lcQ_neg_eur huC₂))
    (fun _ h => by cases h)
    C₂ fun D hD =>
      eur17BProject F₀ C₀ l uC₂ huC₂ S hprops.2.2.2.1 helim.2.2.1 helim.2.2.2 D hD

private theorem eur17BConj_size (P : Prefix) (hnd : (prefixVars P).Nodup) (F : List QClause)
    (C₀ : QClause) (l : QLit) (heur : eurCheck P F C₀ l = true) (Q : Nat) (hQ3 : 3 ≤ Q)
    (hFQ : qSize (matrixToQForm F) ≤ Q)
    (hMu : qSize (wrapPrefix (splitPrefixAt P l.var).2.2 (matrixToQForm (resPathClauses
      (F.erase C₀ ++ [reduceLit C₀ l]) [reduceLit C₀ l] (innerExistVars P l.var)))) ≤ 3 * Q ^ 2) :
    gDagSize (eur17BConj P hnd F C₀ l heur) ≤ 1300 * Q ^ 5 := by
  have helim := eurCheck_elim heur
  have hprops := eurPrefixProps P hnd helim.2.1
  have ⟨_, hQ2_3, hQ3_4, _, _, _, _, hQ1_3, _, _⟩ :=
    q_pow_chain_eur (Nat.le_trans (by decide : 1 ≤ 3) hQ3)
  have ⟨hC2_len, hC2_s⟩ := qSize_resPathClauses_C2_le F C₀ l (innerExistVars P l.var) helim.1 Q hFQ
    (Nat.le_trans (by decide : 2 ≤ 3) hQ3)
  let P₂ := (splitPrefixAt P l.var).2.2
  let S := innerExistVars P l.var
  let F₀ := F.erase C₀
  let C := reduceLit C₀ l
  let ϕ₀ := F₀ ++ [C₀]
  let C₂ := resPathClauses (F₀ ++ [C]) [C] S
  let uC₂ := wrapPrefix P₂ (matrixToQForm C₂)
  have huC₂ : lcQ 0 uC₂ = true := lcQ_wrapPrefix P₂ (lcQ_matrixToQForm C₂)
  let W := substWitnessOfLit l uC₂
  have hW : lcQ 0 W = true := lcQ_substWitnessOfLit l huC₂
  have hW0 : lcQ 0 (substOneFVar l.var W (matrixToQForm ϕ₀)) = true :=
    lcQ_substOneFVar0 l.var hW (lcQ_matrixToQForm ϕ₀)
  have hW_s : qSize W ≤ 4 * Q ^ 2 := by
    have := qSize_substWitnessOfLit_le l uC₂; dsimp only [W, uC₂, P₂, C₂, S, F₀, C] at *; omega
  have hM0_s : qSize (matrixToQForm ϕ₀) ≤ 3 * Q := by
    have := (qSize_matrix_erase_append_le F C₀ l helim.1).1
    dsimp only [ϕ₀, F₀]; omega
  have hWM0_s : qSize (substOneFVar l.var W (matrixToQForm ϕ₀)) ≤ 12 * Q ^ 3 :=
    Nat.le_trans (qSize_substOneFVar_le l.var W _) (mul_lin_pow hM0_s hW_s)
  have hqlC2 : qListSize (C₂.map qclauseToQForm) ≤ 2 * Q ^ 2 := by
    have heq : qSize (matrixToQForm C₂) = qListSize (C₂.map qclauseToQForm) + C₂.length + 1 := by
      simp [matrixToQForm, qSize_qConj, List.length_map]
    dsimp only [C₂, S, F₀, C] at heq ⊢; omega
  dsimp only [eur17BConj]
  let projFn : ∀ D ∈ C₂, FullGProof [substOneFVar l.var W (matrixToQForm ϕ₀), .neg uC₂] [qclauseToQForm D] :=
    fun D hD => eur17BProject F₀ C₀ l uC₂ huC₂ S hprops.2.2.2.1 helim.2.2.1 helim.2.2.2 D hD
  have hConj := fullGConjRMap_size qclauseToQForm
    (Γ := [substOneFVar l.var W (matrixToQForm ϕ₀), .neg uC₂]) (Δ := [])
    (fun _ h => (List.mem_cons.mp h).elim (· ▸ hW0)
      (fun h' => by rw [List.mem_singleton.mp h']; exact lcQ_neg_eur huC₂))
    (fun _ h => by cases h) C₂ (600 * Q ^ 4) projFn fun D hD =>
      eur17BProject_size F C₀ l uC₂ huC₂ S hprops.2.2.2.1 helim.2.2.1 helim.2.2.2 D hD Q hQ3
        helim.1 hFQ (by dsimp only [uC₂, P₂, C₂, S, F₀, C] at hMu ⊢; exact hMu)
  have hin : 600 * Q ^ 4 + 2 * qListSize (C₂.map qclauseToQForm) +
      seqSize [substOneFVar l.var W (matrixToQForm ϕ₀), .neg uC₂] [] + 4 ≤ 650 * Q ^ 4 := by
    simp only [seqSize, qListSize, qSize]
    have h4 : 4 ≤ Q ^ 4 := by have := Nat.pow_le_pow_left hQ3 4; omega
    dsimp only [uC₂, P₂, C₂, S, F₀, C] at hMu hQ2_3 hQ3_4 hQ1_3 hqlC2 ⊢; omega
  exact Nat.le_trans hConj (mul_lin_pow (by dsimp only [C₂, S, F₀, C]; omega : C₂.length + 1 ≤ 2 * Q) hin)

private def eur17BPush (P₂ : Prefix) (A B : QForm) (hA : lcQ 0 A = true) (hB : lcQ 0 B = true)
    (hU : ∀ p ∈ P₂, usesVarQ p.2 B = false) :
    FullGProof [wrapPrefix P₂ A, wrapPrefix P₂ B] [wrapPrefix P₂ (A.and B)] :=
  wrapPrefix_push_conj_unused P₂ A B hA hB fun p hp _ => hU p hp

private def eur17BVac (P₂ : Prefix) (B : QForm) (hB : lcQ 0 B = true)
    (hU : ∀ p ∈ P₂, usesVarQ p.2 B = false) :
    FullGProof [B] [wrapPrefix P₂ B] :=
  fullG_intro_vacant_prefix P₂ B hB hU

private def eur17BSubst (P : Prefix) (hnd : (prefixVars P).Nodup) (F : List QClause)
    (C₀ : QClause) (l : QLit) (heur : eurCheck P F C₀ l = true) :
    let P₂ := (splitPrefixAt P l.var).2.2
    let S := innerExistVars P l.var
    let ϕ₀ := F.erase C₀ ++ [C₀]
    let C₂ := resPathClauses (F.erase C₀ ++ [reduceLit C₀ l]) [reduceLit C₀ l] S
    let uϕ₀ := wrapPrefix P₂ (matrixToQForm ϕ₀)
    let uC₂ := wrapPrefix P₂ (matrixToQForm C₂)
    let W := substWitnessOfLit l uC₂
    FullGProof [substOneFVar l.var W uϕ₀] [uC₂] :=
  have helim := eurCheck_elim heur; have hprops := eurPrefixProps P hnd helim.2.1
  let P₂ := (splitPrefixAt P l.var).2.2; let S := innerExistVars P l.var
  let F₀ := F.erase C₀; let C := reduceLit C₀ l; let ϕ₀ := F₀ ++ [C₀]
  let C₂ := resPathClauses (F₀ ++ [C]) [C] S; let uC₂ := wrapPrefix P₂ (matrixToQForm C₂)
  have huC₂ : lcQ 0 uC₂ = true := lcQ_wrapPrefix P₂ (lcQ_matrixToQForm C₂)
  let W := substWitnessOfLit l uC₂; have hW : lcQ 0 W = true := lcQ_substWitnessOfLit l huC₂
  have hW0 : lcQ 0 (substOneFVar l.var W (matrixToQForm ϕ₀)) = true :=
    lcQ_substOneFVar0 l.var hW (lcQ_matrixToQForm ϕ₀)
  have hWand : lcQ 0 ((substOneFVar l.var W (matrixToQForm ϕ₀)).and (.neg uC₂)) = true := by
    change (lcQ 0 (substOneFVar l.var W (matrixToQForm ϕ₀)) && lcQ 0 uC₂) = true; rw [hW0, huC₂]; rfl
  let dPack : FullGProof [(substOneFVar l.var W (matrixToQForm ϕ₀)).and (.neg uC₂)] [matrixToQForm C₂] :=
    fullGAndL _ (.neg uC₂) (eur17BConj P hnd F C₀ l heur)
  let dWrap := fullG_lemma12_prefix_mono P₂ dPack
  have hnu_free : ∀ p ∈ P₂, usesVarQ p.2 (.neg uC₂) = false := fun p hp => by
    have hm : p.2 ∈ prefixVars P₂ := List.mem_map.mpr ⟨p, hp, rfl⟩
    simp [uC₂, usesVarQ, usesVarQ_wrapPrefix, hm]
  let dPush := eur17BPush P₂ (substOneFVar l.var W (matrixToQForm ϕ₀)) (.neg uC₂) hW0 (lcQ_neg_eur huC₂) hnu_free
  let dVac := eur17BVac P₂ (.neg uC₂) (lcQ_neg_eur huC₂) hnu_free
  let dPushVac := fullGCut (wrapPrefix P₂ (.neg uC₂)) (lcQ_wrapPrefix P₂ (lcQ_neg_eur huC₂))
    (fullGExchangeR (Δ₁ := []) (Δ₂ := []) _ (wrapPrefix P₂ (.neg uC₂))
      (fullGWeakenR _ (lcQ_wrapPrefix P₂ hWand)
        (fullGWeakenL (wrapPrefix P₂ (substOneFVar l.var W (matrixToQForm ϕ₀)))
          (lcQ_wrapPrefix P₂ hW0) dVac)))
    (fullGExchangeL (Γ₁ := []) (Γ₂ := [.neg uC₂])
      (wrapPrefix P₂ (substOneFVar l.var W (matrixToQForm ϕ₀))) (wrapPrefix P₂ (.neg uC₂))
      (fullGExchangeL (Γ₁ := [wrapPrefix P₂ (substOneFVar l.var W (matrixToQForm ϕ₀))]) (Γ₂ := [])
        (.neg uC₂) (wrapPrefix P₂ (.neg uC₂))
        (fullGExchangeL (Γ₁ := []) (Γ₂ := [wrapPrefix P₂ (.neg uC₂)])
          (.neg uC₂) (wrapPrefix P₂ (substOneFVar l.var W (matrixToQForm ϕ₀)))
          (fullGWeakenL (.neg uC₂) (lcQ_neg_eur huC₂) dPush))))
  let dWithNeg := fullGCut (wrapPrefix P₂ ((substOneFVar l.var W (matrixToQForm ϕ₀)).and (.neg uC₂)))
    (lcQ_wrapPrefix P₂ hWand)
    (fullGExchangeR (Δ₁ := []) (Δ₂ := []) uC₂ _ (fullGWeakenR uC₂ huC₂ dPushVac))
    (fullGExchangeL (Γ₁ := []) (Γ₂ := [.neg uC₂]) _ _
      (fullGExchangeL (Γ₁ := [_]) (Γ₂ := []) (.neg uC₂) _
        (fullGWeakenL _ (lcQ_wrapPrefix P₂ hW0) (fullGWeakenL (.neg uC₂) (lcQ_neg_eur huC₂) dWrap))))
  let dRhs := fullGWeakenL (wrapPrefix P₂ (substOneFVar l.var W (matrixToQForm ϕ₀)))
    (lcQ_wrapPrefix P₂ hW0) (fullGNegR uC₂ (fullGAx uC₂ huC₂))
  let dElim := fullGCut (.neg uC₂) (lcQ_neg_eur huC₂) dRhs
    (fullGExchangeL (Γ₁ := []) (Γ₂ := []) (wrapPrefix P₂ (substOneFVar l.var W (matrixToQForm ϕ₀)))
      (.neg uC₂) dWithNeg)
  have hW_comm : ∀ v ∈ prefixVars P₂, usesVarQ v W = false := fun v hv => by
    rw [usesVarQ_substWitnessOfLit]; simp [uC₂, usesVarQ_wrapPrefix, hv]
  fullGCastL (congrArg (fun x => [x]) (substOneFVar_wrapPrefix_comm hprops.2.2.1 hW_comm (matrixToQForm ϕ₀))) dElim

private theorem eur17B_mul4_pow4 (x : Nat) : 520 * (4 * x) * (4 * x) * (4 * x ^ 2) ≤ 35000 * x ^ 4 := by
  have hx4 : x * (x * x ^ 2) = x ^ 4 := by
    calc x * (x * x ^ 2) = (x * x) * x ^ 2 := (Nat.mul_assoc _ _ _).symm
      _ = x ^ 2 * x ^ 2 := by rw [← Nat.pow_two]
      _ = x ^ (2 + 2) := (Nat.pow_add x 2 2).symm
      _ = x ^ 4 := rfl
  have heq : 520 * (4 * x) * (4 * x) * (4 * x ^ 2) = 33280 * x ^ 4 := by
    calc 520 * (4 * x) * (4 * x) * (4 * x ^ 2)
        = (520 * 4 * 4 * 4) * (x * (x * x ^ 2)) := by simp only [Nat.mul_assoc, Nat.mul_left_comm]
      _ = 33280 * x ^ 4 := by rw [hx4]
  rw [heq]; exact Nat.mul_le_mul_right _ (by decide)

private theorem eur17B_mul16_pow3 (x : Nat) : (4 * x) * (4 * x ^ 2) = 16 * x ^ 3 := by
  calc (4 * x) * (4 * x ^ 2) = (4 * 4) * (x * x ^ 2) := Nat.mul_mul_mul_comm 4 x 4 (x ^ 2)
    _ = 16 * (x ^ 2 * x) := by rw [Nat.mul_comm x (x ^ 2)]
    _ = 16 * x ^ 3 := by rw [← Nat.pow_succ]

private theorem eur17BSubst_size (P : Prefix) (hnd : (prefixVars P).Nodup) (F : List QClause)
    (C₀ : QClause) (l : QLit) (heur : eurCheck P F C₀ l = true) :
    gDagSize (eur17BSubst P hnd F C₀ l heur) ≤ 25000 * (qSize (matrixToQForm F) + P.length + 2) ^ 5 := by
  have helim := eurCheck_elim heur; set Q := qSize (matrixToQForm F) + P.length + 2
  have hqF : 1 ≤ qSize (matrixToQForm F) := qSize_pos _; have hFQ : qSize (matrixToQForm F) ≤ Q := by omega
  have hQ3 : 3 ≤ Q := by omega
  have ⟨_, hQ2_3, _, hQ4_5, _, hQ3_5, hQ2_5, hQ1_3, _, hQ1_5⟩ :=
    q_pow_chain_eur (Nat.le_trans (by decide : 1 ≤ 3) hQ3)
  have h27 : 27 ≤ Q ^ 3 := Nat.pow_le_pow_left hQ3 3
  have hPlen : (splitPrefixAt P l.var).2.2.length ≤ P.length := splitPrefixAt_snd_len_le P l.var
  have ⟨_, hC2_s⟩ := qSize_resPathClauses_C2_le F C₀ l (innerExistVars P l.var) helim.1 Q hFQ (by omega)
  let P₂ := (splitPrefixAt P l.var).2.2; let S := innerExistVars P l.var; let ϕ₀ := F.erase C₀ ++ [C₀]
  let C := reduceLit C₀ l; let C₂ := resPathClauses (F.erase C₀ ++ [C]) [C] S
  let uC₂ := wrapPrefix P₂ (matrixToQForm C₂); let W := substWitnessOfLit l uC₂
  have huC₂ : lcQ 0 uC₂ = true := lcQ_wrapPrefix P₂ (lcQ_matrixToQForm C₂)
  have hW : lcQ 0 W = true := lcQ_substWitnessOfLit l huC₂
  have hW0 : lcQ 0 (substOneFVar l.var W (matrixToQForm ϕ₀)) = true :=
    lcQ_substOneFVar0 l.var hW (lcQ_matrixToQForm ϕ₀)
  have hMu : qSize uC₂ ≤ 3 * Q ^ 2 := by
    simp only [uC₂, qSize_wrapPrefix]; dsimp only [P₂, C₂, S, C]; omega
  have hW_s : qSize W ≤ 4 * Q ^ 2 := by have := qSize_substWitnessOfLit_le l uC₂; dsimp only [W]; omega
  have hM0_s : qSize (matrixToQForm ϕ₀) ≤ 3 * Q := by
    have := (qSize_matrix_erase_append_le F C₀ l helim.1).1; dsimp only [ϕ₀]; omega
  have hWM0_s : qSize (substOneFVar l.var W (matrixToQForm ϕ₀)) ≤ 12 * Q ^ 3 :=
    Nat.le_trans (qSize_substOneFVar_le l.var W _) (mul_lin_pow hM0_s hW_s)
  have hnu_free : ∀ p ∈ P₂, usesVarQ p.2 (.neg uC₂) = false := fun p hp => by
    have hm : p.2 ∈ prefixVars P₂ := List.mem_map.mpr ⟨p, hp, rfl⟩
    simp [uC₂, usesVarQ, usesVarQ_wrapPrefix, hm]
  dsimp only [eur17BSubst]
  rw [fullGCastL_size, fullGCut_size, fullGExchangeL_size, fullGWeakenL_size,
    fullGNegR_size, fullGAx_size, fullGCut_size, fullGExchangeR_size, fullGWeakenR_size,
    fullGExchangeL_size, fullGExchangeL_size, fullGWeakenL_size, fullGWeakenL_size,
    fullGCut_size, fullGExchangeR_size, fullGWeakenR_size, fullGWeakenL_size,
    fullGExchangeL_size, fullGExchangeL_size, fullGExchangeL_size, fullGWeakenL_size]
  have hmono := fullG_lemma12_prefix_mono_size P₂ (fullGAndL _ (.neg uC₂) (eur17BConj P hnd F C₀ l heur))
  rw [fullGAndL_size] at hmono
  have hConj_b := eur17BConj_size P hnd F C₀ l heur Q hQ3 hFQ hMu
  have hPush := wrapPrefix_push_conj_unused_size P₂ (substOneFVar l.var W (matrixToQForm ϕ₀))
    (.neg uC₂) hW0 (lcQ_neg_eur huC₂) fun p hp _ => hnu_free p hp
  have hPush_b : gDagSize (eur17BPush P₂ (substOneFVar l.var W (matrixToQForm ϕ₀))
      (.neg uC₂) hW0 (lcQ_neg_eur huC₂) hnu_free) ≤ 600 * Q ^ 5 := by
    have hm := mul_lin_pow (by dsimp only [P₂]; omega : 12 * P₂.length + 5 ≤ 15 * Q)
      (by dsimp only [P₂] at *; omega :
        2 * qSize (substOneFVar l.var W (matrixToQForm ϕ₀)) + 2 * (qSize uC₂ + 1) +
          4 * P₂.length + 8 ≤ 40 * Q ^ 3)
    exact Nat.le_trans hPush (Nat.le_trans hm (Nat.mul_le_mul_left 600 hQ4_5))
  have hVac := fullG_intro_vacant_prefix_size P₂ (.neg uC₂) (lcQ_neg_eur huC₂) hnu_free
  have hVac_b : gDagSize (eur17BVac P₂ (.neg uC₂) (lcQ_neg_eur huC₂) hnu_free) ≤ 400 * Q ^ 5 := by
    have hm := mul_lin_pow (by dsimp only [P₂]; omega : 25 * (P₂.length + 1) ≤ 50 * Q)
      (by dsimp only [P₂] at *; omega : qSize uC₂ + 1 + P₂.length + 1 ≤ 8 * Q ^ 2)
    exact Nat.le_trans hVac (Nat.le_trans hm (Nat.mul_le_mul_left 400 hQ3_5))
  have hnil_app : ∀ xs : List QForm, [].append xs = xs := fun _ => rfl
  dsimp only [W, uC₂, P₂, C₂, S, ϕ₀, C] at hmono hMu hW_s hM0_s hWM0_s hConj_b hPush_b hVac_b ⊢
  simp only [List.nil_append, List.cons_append, hnil_app,
    seqSize, qListSize, qSize, qSize_wrapPrefix] at hmono ⊢
  have hWrap_tail : 2 * (splitPrefixAt P l.var).2.2.length *
      (qSize (substOneFVar l.var (substWitnessOfLit l (wrapPrefix (splitPrefixAt P l.var).2.2
        (matrixToQForm (resPathClauses (F.erase C₀ ++ [reduceLit C₀ l]) [reduceLit C₀ l]
          (innerExistVars P l.var))))) (matrixToQForm (F.erase C₀ ++ [C₀]))) +
        (qSize (matrixToQForm (resPathClauses (F.erase C₀ ++ [reduceLit C₀ l]) [reduceLit C₀ l]
          (innerExistVars P l.var))) + (splitPrefixAt P l.var).2.2.length + 1) + 1 +
        qSize (matrixToQForm (resPathClauses (F.erase C₀ ++ [reduceLit C₀ l]) [reduceLit C₀ l]
          (innerExistVars P l.var))) + 2 * (splitPrefixAt P l.var).2.2.length + 1) ≤ 60 * Q ^ 5 := by
    have h2 : 2 * (splitPrefixAt P l.var).2.2.length ≤ 2 * Q := by omega
    have h3 : qSize (substOneFVar l.var (substWitnessOfLit l (wrapPrefix (splitPrefixAt P l.var).2.2
        (matrixToQForm (resPathClauses (F.erase C₀ ++ [reduceLit C₀ l]) [reduceLit C₀ l]
          (innerExistVars P l.var))))) (matrixToQForm (F.erase C₀ ++ [C₀]))) +
        (qSize (matrixToQForm (resPathClauses (F.erase C₀ ++ [reduceLit C₀ l]) [reduceLit C₀ l]
          (innerExistVars P l.var))) + (splitPrefixAt P l.var).2.2.length + 1) + 1 +
        qSize (matrixToQForm (resPathClauses (F.erase C₀ ++ [reduceLit C₀ l]) [reduceLit C₀ l]
          (innerExistVars P l.var))) + 2 * (splitPrefixAt P l.var).2.2.length + 1 ≤ 30 * Q ^ 3 := by
      omega
    exact Nat.le_trans (mul_lin_pow h2 h3) (Nat.mul_le_mul_left 60 hQ4_5)
  have hlin_Q5 : 500 * (qSize (substOneFVar l.var (substWitnessOfLit l (wrapPrefix
      (splitPrefixAt P l.var).2.2 (matrixToQForm (resPathClauses (F.erase C₀ ++ [reduceLit C₀ l])
        [reduceLit C₀ l] (innerExistVars P l.var))))) (matrixToQForm (F.erase C₀ ++ [C₀]))) +
      (qSize (matrixToQForm (resPathClauses (F.erase C₀ ++ [reduceLit C₀ l]) [reduceLit C₀ l]
        (innerExistVars P l.var))) + (splitPrefixAt P l.var).2.2.length + 1) +
      qSize (matrixToQForm (resPathClauses (F.erase C₀ ++ [reduceLit C₀ l]) [reduceLit C₀ l]
        (innerExistVars P l.var))) + (splitPrefixAt P l.var).2.2.length + 4) ≤ 15000 * Q ^ 5 :=
    Nat.le_trans (by omega : _ ≤ 15000 * Q ^ 3) (Nat.mul_le_mul_left 15000 hQ3_5)
  omega

/-- **Chew–Heule `Lemma 17B` (`EUR` Resolution-Path Component):**
over a duplicate-free prefix `P` with `eurCheck P F C₀ l = true`, derives
`[∀u, Π₂ ϕ₀] ⊢ [Π₂ C₂]` in `O((|F| + |P|)⁵)` DAG size using `[CH22-E7]` `fullGAllLQBF`. -/
def fullG_lemma17B (P : Prefix) (hnd : (prefixVars P).Nodup) (F : List QClause) (C₀ : QClause)
    (l : QLit) (heur : eurCheck P F C₀ l = true) :
    FullGProof
      [bindQuant .univ l.var (wrapPrefix (splitPrefixAt P l.var).2.2
        (matrixToQForm (F.erase C₀ ++ [C₀])))]
      [wrapPrefix (splitPrefixAt P l.var).2.2
        (matrixToQForm (resPathClauses (F.erase C₀ ++ [reduceLit C₀ l]) [reduceLit C₀ l]
          (innerExistVars P l.var)))] :=
  let P₂ := (splitPrefixAt P l.var).2.2
  let S := innerExistVars P l.var
  let ϕ₀ := F.erase C₀ ++ [C₀]
  let C := reduceLit C₀ l
  let C₂ := resPathClauses (F.erase C₀ ++ [C]) [C] S
  let uϕ₀ := wrapPrefix P₂ (matrixToQForm ϕ₀)
  let uC₂ := wrapPrefix P₂ (matrixToQForm C₂)
  have huϕ₀ : lcQ 0 uϕ₀ = true := lcQ_wrapPrefix P₂ (lcQ_matrixToQForm ϕ₀)
  have huC₂ : lcQ 0 uC₂ = true := lcQ_wrapPrefix P₂ (lcQ_matrixToQForm C₂)
  let W := substWitnessOfLit l uC₂
  have hW : lcQ 0 W = true := lcQ_substWitnessOfLit l huC₂
  fullGCastL (show [.all (closeOne 0 l.var uϕ₀)] = [bindQuant .univ l.var uϕ₀] from rfl)
    (fullGAllLQBF (closeOne 0 l.var uϕ₀) W hW (lcQ_closeOne l.var 0 uϕ₀ huϕ₀)
      (fullGCastL (congrArg (fun x => [x]) (openQ_closeOne_eq_substOneFVar l.var W 0 uϕ₀ huϕ₀).symm)
        (eur17BSubst P hnd F C₀ l heur)))

/-- Explicit degree-5 polynomial DAG size bound for `fullG_lemma17B`. -/
theorem fullG_lemma17B_size (P : Prefix) (hnd : (prefixVars P).Nodup) (F : List QClause)
    (C₀ : QClause) (l : QLit) (heur : eurCheck P F C₀ l = true) :
    gDagSize (fullG_lemma17B P hnd F C₀ l heur) ≤
      10 ^ 5 * (qSize (matrixToQForm F) + P.length + 2) ^ 5 := by
  have helim := eurCheck_elim heur
  set Q := qSize (matrixToQForm F) + P.length + 2
  have hqF : 1 ≤ qSize (matrixToQForm F) := qSize_pos _
  have hFQ : qSize (matrixToQForm F) ≤ Q := by omega
  have hQ3 : 3 ≤ Q := by omega
  have ⟨_, hQ2_3, _, hQ4_5, _, hQ3_5, _, hQ1_3, _, hQ1_5⟩ :=
    q_pow_chain_eur (Nat.le_trans (by decide : 1 ≤ 3) hQ3)
  have h27 : 27 ≤ Q ^ 3 := Nat.pow_le_pow_left hQ3 3
  have hPlen : (splitPrefixAt P l.var).2.2.length ≤ P.length := splitPrefixAt_snd_len_le P l.var
  have ⟨_, hC2_s⟩ := qSize_resPathClauses_C2_le F C₀ l (innerExistVars P l.var) helim.1 Q hFQ (by omega)
  let P₂ := (splitPrefixAt P l.var).2.2
  let S := innerExistVars P l.var
  let ϕ₀ := F.erase C₀ ++ [C₀]
  let C := reduceLit C₀ l
  let C₂ := resPathClauses (F.erase C₀ ++ [C]) [C] S
  let uϕ₀ := wrapPrefix P₂ (matrixToQForm ϕ₀)
  let uC₂ := wrapPrefix P₂ (matrixToQForm C₂)
  let W := substWitnessOfLit l uC₂
  have huC₂ : lcQ 0 uC₂ = true := lcQ_wrapPrefix P₂ (lcQ_matrixToQForm C₂)
  have hW : lcQ 0 W = true := lcQ_substWitnessOfLit l huC₂
  have hMu : qSize uC₂ ≤ 3 * Q ^ 2 := by
    simp only [uC₂, qSize_wrapPrefix]; dsimp only [P₂, C₂, S, C]; omega
  have hW_s : qSize W ≤ 4 * Q ^ 2 := by
    have := qSize_substWitnessOfLit_le l uC₂; dsimp only [W]; omega
  have hM0_s : qSize (matrixToQForm ϕ₀) ≤ 3 * Q := by
    have := (qSize_matrix_erase_append_le F C₀ l helim.1).1; dsimp only [ϕ₀]; omega
  dsimp only [fullG_lemma17B]
  rw [fullGCastL_size]
  have hAll := fullGAllLQBF_size (closeOne 0 l.var uϕ₀) W hW
    (lcQ_closeOne l.var 0 _ (lcQ_wrapPrefix P₂ (lcQ_matrixToQForm ϕ₀)))
    (fullGCastL (congrArg (fun x => [x]) (openQ_closeOne_eq_substOneFVar l.var W 0
      uϕ₀ (lcQ_wrapPrefix P₂ (lcQ_matrixToQForm ϕ₀))).symm)
      (eur17BSubst P hnd F C₀ l heur))
  rw [fullGCastL_size] at hAll
  have hSubst := eur17BSubst_size P hnd F C₀ l heur
  change gDagSize (eur17BSubst P hnd F C₀ l heur) ≤ 25000 * Q ^ 5 at hSubst
  have hq_all : qSize (closeOne 0 l.var uϕ₀) ≤ 4 * Q := by
    rw [qSize_closeOne]; simp only [uϕ₀, qSize_wrapPrefix]; dsimp only [P₂] at *; omega
  have hAll_sub : 520 * qSize (closeOne 0 l.var uϕ₀) *
      qSize (closeOne 0 l.var uϕ₀) * qSize W ≤ 35000 * Q ^ 4 :=
    Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 520 hq_all) hq_all) hW_s)
      (eur17B_mul4_pow4 Q)
  have hS_W : qSize (closeOne 0 l.var uϕ₀) * qSize W ≤ 16 * Q ^ 3 :=
    Nat.le_trans (Nat.mul_le_mul hq_all hW_s) (Nat.le_of_eq (eur17B_mul16_pow3 Q))
  have hS_extra : 8 * (0 + [uC₂].length + 5) *
      (qSize (closeOne 0 l.var uϕ₀) * qSize W +
        qSize (closeOne 0 l.var uϕ₀) + seqSize [] [uC₂] + 0 + [uC₂].length + 6) +
      3 * (qSize (closeOne 0 l.var uϕ₀) * qSize W +
        qSize (closeOne 0 l.var uϕ₀) + seqSize [] [uC₂] + 2) ≤ 2000 * Q ^ 3 := by
    simp only [List.length_nil, List.length_cons, seqSize, qListSize]
    omega
  dsimp only [P₂, S, ϕ₀, C, C₂, uC₂, uϕ₀, W] at hAll hAll_sub hS_extra hM0_s hMu hW_s hSubst ⊢
  simp only [List.length_nil, seqSize, qListSize, qSize_closeOne,
    qSize_wrapPrefix] at hAll hAll_sub hS_extra ⊢
  omega

/-- **Chew–Heule `Lemma 17C` (`EUR` Combination with Resolution-Path Independence):**
derives `[∀u, Π₂ ϕ₀] ⊢ [Π₂ (F.erase C₀ ++ [reduceLit C₀ l])]` in `FullGProof`. -/
def fullG_lemma17C (P : Prefix) (hnd : (prefixVars P).Nodup) (F : List QClause) (C₀ : QClause)
    (l : QLit) (heur : eurCheck P F C₀ l = true) :
    FullGProof
      [bindQuant .univ l.var (wrapPrefix (splitPrefixAt P l.var).2.2
        (matrixToQForm (F.erase C₀ ++ [C₀])))]
      [wrapPrefix (splitPrefixAt P l.var).2.2
        (matrixToQForm (F.erase C₀ ++ [reduceLit C₀ l]))] :=
  have helim := eurCheck_elim heur
  have hprops := eurPrefixProps P hnd helim.2.1
  let P₂ := (splitPrefixAt P l.var).2.2
  let S := innerExistVars P l.var
  let F₀ := F.erase C₀
  let C := reduceLit C₀ l
  let ϕ₀ := F₀ ++ [C₀]
  let ϕ := F₀ ++ [C]
  let C₂ := resPathClauses ϕ [C] S
  let Rest := ϕ.filter fun D => !decide (D ∈ [C])
  let uϕ₀ := wrapPrefix P₂ (matrixToQForm ϕ₀)
  let uC₂ := wrapPrefix P₂ (matrixToQForm C₂)
  let uRest := wrapPrefix P₂ (matrixToQForm Rest)
  let uϕ := wrapPrefix P₂ (matrixToQForm ϕ)
  have huϕ₀ : lcQ 0 uϕ₀ = true := lcQ_wrapPrefix P₂ (lcQ_matrixToQForm ϕ₀)
  have huC₂ : lcQ 0 uC₂ = true := lcQ_wrapPrefix P₂ (lcQ_matrixToQForm C₂)
  have huRest : lcQ 0 uRest = true := lcQ_wrapPrefix P₂ (lcQ_matrixToQForm Rest)
  have huϕ : lcQ 0 uϕ = true := lcQ_wrapPrefix P₂ (lcQ_matrixToQForm ϕ)
  let dThm3 : FullGProof [uC₂, uRest] [uϕ] :=
    fullG_resPath_independence P₂ hprops.2.1 ϕ [C] S
      (fun _ h => List.mem_append_right _ h)
      hprops.2.2.2.2.1 hprops.2.2.2.2.2.1 hprops.2.2.2.2.2.2
  let dA : FullGProof [bindQuant .univ l.var uϕ₀] [uRest] := fullG_lemma17A P F C₀ l
  let dB : FullGProof [bindQuant .univ l.var uϕ₀] [uC₂] := fullG_lemma17B P hnd F C₀ l heur
  let dPair : FullGProof [bindQuant .univ l.var uϕ₀, bindQuant .univ l.var uϕ₀] [uϕ] :=
    fullGCut uRest huRest
      (fullGExchangeR (Δ₁ := []) (Δ₂ := []) uϕ uRest
        (fullGWeakenR uϕ huϕ (fullGWeakenL (bindQuant .univ l.var uϕ₀) (lcQ_bindQuant .univ l.var huϕ₀) dA)))
      (fullGExchangeL (Γ₁ := []) (Γ₂ := [bindQuant .univ l.var uϕ₀])
        (bindQuant .univ l.var uϕ₀) uRest
        (fullGExchangeL (Γ₁ := [bindQuant .univ l.var uϕ₀]) (Γ₂ := [])
          (bindQuant .univ l.var uϕ₀) uRest
      (fullGCut uC₂ huC₂
        (fullGExchangeR (Δ₁ := []) (Δ₂ := []) uϕ uC₂
          (fullGWeakenR uϕ huϕ
            (fullGExchangeL (Γ₁ := [bindQuant .univ l.var uϕ₀]) (Γ₂ := [])
              uRest (bindQuant .univ l.var uϕ₀)
              (fullGExchangeL (Γ₁ := []) (Γ₂ := [bindQuant .univ l.var uϕ₀])
                uRest (bindQuant .univ l.var uϕ₀)
                (fullGWeakenL uRest huRest
                  (fullGWeakenL (bindQuant .univ l.var uϕ₀) (lcQ_bindQuant .univ l.var huϕ₀) dB))))))
        (fullGExchangeL (Γ₁ := []) (Γ₂ := [bindQuant .univ l.var uϕ₀, uRest])
          (bindQuant .univ l.var uϕ₀) uC₂
          (fullGExchangeL (Γ₁ := [bindQuant .univ l.var uϕ₀]) (Γ₂ := [uRest])
            (bindQuant .univ l.var uϕ₀) uC₂
            (fullGWeakenL (bindQuant .univ l.var uϕ₀) (lcQ_bindQuant .univ l.var huϕ₀)
              (fullGWeakenL (bindQuant .univ l.var uϕ₀) (lcQ_bindQuant .univ l.var huϕ₀) dThm3)))))))
  fullGContractL (bindQuant .univ l.var uϕ₀) dPair

/-- Explicit degree-5 polynomial DAG size bound for `fullG_lemma17C`. -/
theorem fullG_lemma17C_size (P : Prefix) (hnd : (prefixVars P).Nodup) (F : List QClause)
    (C₀ : QClause) (l : QLit) (heur : eurCheck P F C₀ l = true) :
    gDagSize (fullG_lemma17C P hnd F C₀ l heur) ≤
      5 * 10 ^ 5 * (qSize (matrixToQForm F) + P.length + 2) ^ 5 := by
  have helim := eurCheck_elim heur
  have hprops := eurPrefixProps P hnd helim.2.1
  set Q := qSize (matrixToQForm F) + P.length + 2
  have hqF : 1 ≤ qSize (matrixToQForm F) := qSize_pos _
  have hFQ : qSize (matrixToQForm F) ≤ Q := by omega
  have hQ3 : 3 ≤ Q := by omega
  have hQ1 : 1 ≤ Q := Nat.le_trans (by decide : 1 ≤ 3) hQ3
  have ⟨_, _, _, _, _, hQ3_5, hQ2_5, _, _, hQ1_5⟩ := q_pow_chain_eur hQ1
  have hPlen : (splitPrefixAt P l.var).2.2.length ≤ P.length := splitPrefixAt_snd_len_le P l.var
  have ⟨hϕ₀, hϕ⟩ := qSize_matrix_erase_append_le F C₀ l helim.1
  have ⟨_, hC2_s⟩ := qSize_resPathClauses_C2_le F C₀ l (innerExistVars P l.var) helim.1 Q hFQ
    (by omega)
  have hRest_s : qSize (matrixToQForm ((F.erase C₀ ++ [reduceLit C₀ l]).filter fun D =>
      !decide (D ∈ [reduceLit C₀ l]))) ≤ 2 * Q + 1 :=
    Nat.le_trans (qSize_matrixToQForm_filter_le _ _) (by omega)
  dsimp only [fullG_lemma17C]
  rw [fullGContractL_size, fullGCut_size, fullGExchangeR_size, fullGWeakenR_size, fullGWeakenL_size,
    fullGExchangeL_size, fullGExchangeL_size, fullGCut_size, fullGExchangeR_size, fullGWeakenR_size,
    fullGExchangeL_size, fullGExchangeL_size, fullGWeakenL_size, fullGWeakenL_size,
    fullGExchangeL_size, fullGExchangeL_size, fullGWeakenL_size, fullGWeakenL_size]
  have hA := Nat.le_trans (fullG_lemma17A_size P F C₀ l helim.1) (Nat.mul_le_mul_left 15000 hQ3_5)
  have hB := fullG_lemma17B_size P hnd F C₀ l heur
  change gDagSize (fullG_lemma17B P hnd F C₀ l heur) ≤ 10 ^ 5 * Q ^ 5 at hB
  have hT3 := fullG_resPath_independence_size (splitPrefixAt P l.var).2.2 hprops.2.1
    (F.erase C₀ ++ [reduceLit C₀ l]) [reduceLit C₀ l] (innerExistVars P l.var)
    (fun _ h => List.mem_append_right _ h) hprops.2.2.2.2.1 hprops.2.2.2.2.2.1 hprops.2.2.2.2.2.2
  have hm_t3 : 10 ^ 3 * (qSize (matrixToQForm (F.erase C₀ ++ [reduceLit C₀ l])) +
      (splitPrefixAt P l.var).2.2.length + 2) ^ 5 ≤ 243000 * Q ^ 5 := by
    have hq3 : qSize (matrixToQForm (F.erase C₀ ++ [reduceLit C₀ l])) +
        (splitPrefixAt P l.var).2.2.length + 2 ≤ 3 * Q := by omega
    have hm := Nat.mul_le_mul_left (10 ^ 3) (Nat.pow_le_pow_left hq3 5)
    rw [Nat.mul_pow, show (3 : Nat) ^ 5 = 243 from rfl, ← Nat.mul_assoc] at hm
    exact hm
  have hT3_5 := Nat.le_trans hT3 hm_t3
  have hnil_app : ∀ xs : List QForm, [].append xs = xs := fun _ => rfl
  simp only [List.nil_append, List.cons_append, hnil_app, seqSize, qListSize,
    qSize_bindQuant, qSize_wrapPrefix]
  omega

/-- **Chew–Heule `Theorem 4` (`SAT 2022` §5.2, `EUR` p-Simulated by `FullGProof`):**
for every duplicate-free prefix `P`, matrix `F`, clause `C₀`, and universal literal `l` passing
`eurCheck P F C₀ l = true`, `FullGProof` derives
`[wrapPrefix P (matrixToQForm F)] ⊢ [wrapPrefix P (matrixToQForm (F.erase C₀ ++ [reduceLit C₀ l]))]`
with explicit degree-5 polynomial DAG size. -/
def fullG_theorem4_eur (P : Prefix) (hnd : (prefixVars P).Nodup) (F : List QClause)
    (C₀ : QClause) (l : QLit) (heur : eurCheck P F C₀ l = true) :
    FullGProof [wrapPrefix P (matrixToQForm F)]
      [wrapPrefix P (matrixToQForm (F.erase C₀ ++ [reduceLit C₀ l]))] :=
  have helim := eurCheck_elim heur
  have hprops := eurPrefixProps P hnd helim.2.1
  let P₁ := (splitPrefixAt P l.var).1
  let P₂ := (splitPrefixAt P l.var).2.2
  let ϕ₀ := F.erase C₀ ++ [C₀]
  let ϕ := F.erase C₀ ++ [reduceLit C₀ l]
  let uϕ₀ := wrapPrefix P₂ (matrixToQForm ϕ₀)
  let uϕ := wrapPrefix P₂ (matrixToQForm ϕ)
  have huϕ : lcQ 0 uϕ = true := lcQ_wrapPrefix P₂ (lcQ_matrixToQForm ϕ)
  have hFr : freshForSeq l.var [bindQuant .univ l.var uϕ₀] [] (closeOne 0 l.var uϕ) = true := by
    have ha : usesVarQ l.var (bindQuant .univ l.var uϕ₀) = false := by
      simp [bindQuant, usesVarQ, usesVarQ_closeOne]
    have hb : usesVarQ l.var (closeOne 0 l.var uϕ) = false := by simp [usesVarQ_closeOne]
    simp [freshForSeq, ha, hb]
  let d17C : FullGProof [bindQuant .univ l.var uϕ₀] [bindQuant .univ l.var uϕ] :=
    fullGCastR (show [.all (closeOne 0 l.var uϕ)] = [bindQuant .univ l.var uϕ] from rfl)
      (fullGAllR (closeOne 0 l.var uϕ) l.var hFr (lcQ_closeOne l.var 0 uϕ huϕ)
        (fullGCastR (congrArg (fun x => [x]) (openQ_closeOne l.var 0 uϕ huϕ).symm)
          (fullG_lemma17C P hnd F C₀ l heur)))
  have hEqL : [wrapPrefix P₁ (bindQuant .univ l.var uϕ₀)] = [wrapPrefix P (matrixToQForm ϕ₀)] := by
    rw [hprops.1, wrapPrefix_append]; rfl
  have hEqR : [wrapPrefix P₁ (bindQuant .univ l.var uϕ)] = [wrapPrefix P (matrixToQForm ϕ)] := by
    rw [hprops.1, wrapPrefix_append]; rfl
  let dMid : FullGProof [wrapPrefix P (matrixToQForm ϕ₀)] [wrapPrefix P (matrixToQForm ϕ)] :=
    fullGCastL hEqL (fullGCastR hEqR (fullG_lemma12_prefix_mono P₁ d17C))
  let dInit : FullGProof [wrapPrefix P (matrixToQForm F)] [wrapPrefix P (matrixToQForm ϕ₀)] :=
    fullG_theorem1_delete P F ϕ₀ fun D hD => by
      rcases List.mem_append.mp hD with hDF | hDC
      · exact List.mem_of_mem_erase hDF
      · rw [List.mem_singleton.mp hDC]; exact helim.1
  fullGCutUnary (lcQ_wrapPrefix P (lcQ_matrixToQForm ϕ₀)) dInit dMid

/-- Explicit degree-5 polynomial DAG size bound for `fullG_theorem4_eur`. -/
theorem fullG_theorem4_eur_size (P : Prefix) (hnd : (prefixVars P).Nodup) (F : List QClause)
    (C₀ : QClause) (l : QLit) (heur : eurCheck P F C₀ l = true) :
    gDagSize (fullG_theorem4_eur P hnd F C₀ l heur) ≤
      10 ^ 6 * (qSize (matrixToQForm F) + P.length + 2) ^ 5 := by
  have helim := eurCheck_elim heur
  have hprops := eurPrefixProps P hnd helim.2.1
  set Q := qSize (matrixToQForm F) + P.length + 2
  have hqF : 1 ≤ qSize (matrixToQForm F) := qSize_pos _
  have hQ3 : 3 ≤ Q := by omega
  have hQ1 : 1 ≤ Q := Nat.le_trans (by decide : 1 ≤ 3) hQ3
  have ⟨_, _, _, _, _, hQ3_5, hQ2_5, _, _, hQ1_5⟩ := q_pow_chain_eur hQ1
  have hPlen : (splitPrefixAt P l.var).1.length + (splitPrefixAt P l.var).2.2.length + 1 =
      P.length := by
    have := congrArg List.length hprops.1
    simp only [List.length_append, List.length_cons] at this; omega
  have hC0l : C₀.length ≤ qSize (matrixToQForm F) := max_clause_len_of_mem helim.1
  have hCl : (reduceLit C₀ l).length ≤ C₀.length := List.length_filter_le _ C₀
  have ⟨hϕ₀, hϕ⟩ := qSize_matrix_erase_append_le F C₀ l helim.1
  let P₁ := (splitPrefixAt P l.var).1
  let P₂ := (splitPrefixAt P l.var).2.2
  let ϕ₀ := F.erase C₀ ++ [C₀]
  let ϕ := F.erase C₀ ++ [reduceLit C₀ l]
  let uϕ₀ := wrapPrefix P₂ (matrixToQForm ϕ₀)
  let uϕ := wrapPrefix P₂ (matrixToQForm ϕ)
  have huϕ : lcQ 0 uϕ = true := lcQ_wrapPrefix P₂ (lcQ_matrixToQForm ϕ)
  have hFr : freshForSeq l.var [bindQuant .univ l.var uϕ₀] [] (closeOne 0 l.var uϕ) = true := by
    have ha : usesVarQ l.var (bindQuant .univ l.var uϕ₀) = false := by
      simp [bindQuant, usesVarQ, usesVarQ_closeOne]
    have hb : usesVarQ l.var (closeOne 0 l.var uϕ) = false := by simp [usesVarQ_closeOne]
    simp [freshForSeq, ha, hb]
  let d17C : FullGProof [bindQuant .univ l.var uϕ₀] [bindQuant .univ l.var uϕ] :=
    fullGCastR (show [.all (closeOne 0 l.var uϕ)] = [bindQuant .univ l.var uϕ] from rfl)
      (fullGAllR (closeOne 0 l.var uϕ) l.var hFr (lcQ_closeOne l.var 0 uϕ huϕ)
        (fullGCastR (congrArg (fun x => [x]) (openQ_closeOne l.var 0 uϕ huϕ).symm)
          (fullG_lemma17C P hnd F C₀ l heur)))
  have hEqL : [wrapPrefix P₁ (bindQuant .univ l.var uϕ₀)] = [wrapPrefix P (matrixToQForm ϕ₀)] := by
    rw [hprops.1, wrapPrefix_append]; rfl
  have hEqR : [wrapPrefix P₁ (bindQuant .univ l.var uϕ)] = [wrapPrefix P (matrixToQForm ϕ)] := by
    rw [hprops.1, wrapPrefix_append]; rfl
  let dMid : FullGProof [wrapPrefix P (matrixToQForm ϕ₀)] [wrapPrefix P (matrixToQForm ϕ)] :=
    fullGCastL hEqL (fullGCastR hEqR (fullG_lemma12_prefix_mono P₁ d17C))
  let dInit : FullGProof [wrapPrefix P (matrixToQForm F)] [wrapPrefix P (matrixToQForm ϕ₀)] :=
    fullG_theorem1_delete P F ϕ₀ fun D hD => by
      rcases List.mem_append.mp hD with hDF | hDC
      · exact List.mem_of_mem_erase hDF
      · rw [List.mem_singleton.mp hDC]; exact helim.1
  have hcu := fullGCutUnary_size (lcQ_wrapPrefix P (lcQ_matrixToQForm ϕ₀)) dInit dMid
  have hInit : gDagSize dInit ≤ 27000 * Q ^ 3 := by
    have hd := fullG_theorem1_delete_size P F ϕ₀ fun D hD => by
      rcases List.mem_append.mp hD with hDF | hDC
      · exact List.mem_of_mem_erase hDF
      · rw [List.mem_singleton.mp hDC]; exact helim.1
    have hsum6 : qSize (matrixToQForm F) + qSize (matrixToQForm ϕ₀) + P.length + 2 ≤ 6 * Q := by
      dsimp only [ϕ₀]; omega
    have hm := Nat.le_trans hd (Nat.mul_le_mul_left 100 (Nat.pow_le_pow_left hsum6 3))
    rw [Nat.mul_pow, show (6 : Nat) ^ 3 = 216 from rfl, ← Nat.mul_assoc] at hm
    exact Nat.le_trans hm (Nat.mul_le_mul_right (Q ^ 3) (by decide : 100 * 216 ≤ 27000))
  have hInit_5 := Nat.le_trans hInit (Nat.mul_le_mul_left 27000 hQ3_5)
  have hmono := fullG_lemma12_prefix_mono_size P₁ d17C
  have hd17 : gDagSize d17C ≤ 5 * 10 ^ 5 * Q ^ 5 +
      (seqSize [bindQuant .univ l.var uϕ₀] [bindQuant .univ l.var uϕ] + 10) := by
    dsimp only [d17C]
    rw [fullGCastR_size, fullGAllR_size, fullGCastR_size]
    have h17C := fullG_lemma17C_size P hnd F C₀ l heur
    change gDagSize (fullG_lemma17C P hnd F C₀ l heur) ≤ 5 * 10 ^ 5 * Q ^ 5 at h17C
    simp only [seqSize, qListSize, qSize, qSize_closeOne, qSize_bindQuant, qSize_wrapPrefix,
      uϕ₀, uϕ, ϕ₀, ϕ, P₂] at *
    omega
  have hdMid_s : gDagSize dMid ≤ 5 * 10 ^ 5 * Q ^ 5 + 200 * Q ^ 5 := by
    dsimp only [dMid]; rw [fullGCastL_size, fullGCastR_size]
    simp only [seqSize, qListSize, qSize_bindQuant, qSize_wrapPrefix, uϕ₀, uϕ, ϕ₀, ϕ, P₁, P₂]
      at hd17 hmono ⊢
    have hb1 : 5 * (qSize (matrixToQForm (F.erase C₀ ++ [C₀])) + (splitPrefixAt P l.var).2.2.length + 1 +
        (qSize (matrixToQForm (F.erase C₀ ++ [reduceLit C₀ l])) +
          (splitPrefixAt P l.var).2.2.length + 1) + 10) ≤ 100 * Q ^ 5 :=
      Nat.le_trans (by omega : _ ≤ 100 * Q) (Nat.mul_le_mul_left 100 hQ1_5)
    have hb2 : 2 * (splitPrefixAt P l.var).1.length *
        (qSize (matrixToQForm (F.erase C₀ ++ [C₀])) + (splitPrefixAt P l.var).2.2.length + 1 +
          (qSize (matrixToQForm (F.erase C₀ ++ [reduceLit C₀ l])) +
            (splitPrefixAt P l.var).2.2.length + 1) +
          2 * (splitPrefixAt P l.var).1.length + 1) ≤ 100 * Q ^ 5 := by
      have hm := mul_lin_lin (by omega : 2 * (splitPrefixAt P l.var).1.length ≤ 5 * Q)
        (by omega : qSize (matrixToQForm (F.erase C₀ ++ [C₀])) + (splitPrefixAt P l.var).2.2.length + 1 +
          (qSize (matrixToQForm (F.erase C₀ ++ [reduceLit C₀ l])) +
            (splitPrefixAt P l.var).2.2.length + 1) +
          2 * (splitPrefixAt P l.var).1.length + 1 ≤ 20 * Q)
      rw [show (5 : Nat) * 20 = 100 from rfl] at hm
      exact Nat.le_trans hm (Nat.mul_le_mul_left 100 hQ2_5)
    omega
  simp only [qSize_wrapPrefix, ϕ₀, ϕ] at hcu
  have hcut_b : 5 * (qSize (matrixToQForm F) + P.length + (qSize (matrixToQForm (F.erase C₀ ++ [C₀])) +
      P.length) + (qSize (matrixToQForm (F.erase C₀ ++ [reduceLit C₀ l])) + P.length) + 1) ≤
      100 * Q ^ 5 :=
    Nat.le_trans (by omega : _ ≤ 100 * Q) (Nat.mul_le_mul_left 100 hQ1_5)
  exact Nat.le_trans hcu (by dsimp only [dInit, dMid, ϕ₀, ϕ] at *; omega)

end PNP.CH22QRAT
