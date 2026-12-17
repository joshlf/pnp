/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CepekGK14AutarkyAndReductionsCore

/-!
# Prime, Irredundant, and Clause-Minimum Matched CNF Theorem (`Čepek–Gurský–Kučera 2014`)

Zero-Mathlib (`ml = 0`) core module building on `PNP.CepekGK14AutarkyAndReductionsCore` for
Sections 4 and 5 of Ondřej Čepek, Štefan Gurský, and Petr Kučera, *"On Minimum Representations
of Matched Formulas"* (*JAIR* **51**, pp. 707–723, 2014, `doi:10.1613/jair.4517`).

## Main Components

1. **Prime and Irredundant Matched Representations (`Section 1`, §4):**
   - `observation4_1_shared_leaf_avoids_pivot`: shared leaves of a regular tree-like resolution
     node cannot contain the pivot variable.
   - `lemma4_2_matching_exchange_partial` and `lemma4_2_matching_exchange`: bipartite matching
     variable-exchange lemma over regular tree-like derivations with explicit untouched-clause
     frame preservation.
   - `lemma4_3_replace_partial`, `lemma4_3_replace_clause_matching`, and
     `lemma4_3_replace_cnf_matching`: replacing an active leaf clause by its derived implicate
     preserves matchedness and the exact set of matched variables.
   - `theorem4_4_redundancy_trap_witness` and repaired `theorem4_4_prime_irredundant_matched`:
     every matched CNF possesses a logically equivalent prime, irredundant, well-formed matched CNF
     via interleaved redundancy elimination (`nonPrimeCount f ψ + ψ.length` induction).
2. **Clause-Minimum Matched Formula Theorem (`Section 2`, §5):**
   - `exists_max_hall_violator`: maximal Hall violator on an unmatched CNF yields a variable-disjoint
     autarky `t` over `Y = V \ X`.
   - `theorem5_1_clause_minimum_matched`: every clause-minimum CNF representation of a matched
     Boolean function is matched (proved unconditionally without `Corollary 2.6` via repaired
     `Lemma 2.10`).
   - `theorem5_1_cor26_non_If_witness`: concrete `3`-variable clause-minimum matched CNF outside
     `I(f)`.
   - `exhaustive_3var_matched_min_check`: exhaustive kernel verification across all `256` Boolean
     functions on `3` variables (`245` matched + `1` unsatisfiable + `10` with `min_size = 4`).
-/

set_option autoImplicit false

namespace PNP.CepekGK14

open PNP.MakinoOno12
open PNP.BussK14

/-! ## Section 1: Prime and Irredundant Matched Representations (`§4`) -/

/-- Pointwise update `f[a₀ := b]` at index `a₀`. -/
def idxUpdate {α β : Type _} [DecidableEq α] (f : α → β) (a₀ : α) (b : β) : α → β :=
  fun a => if a = a₀ then b else f a

/-- `idxUpdate f a₀ b` evaluates to `b` at `a₀`. -/
theorem idxUpdate_self {α β : Type _} [DecidableEq α] (f : α → β) (a₀ : α) (b : β) :
    idxUpdate f a₀ b a₀ = b := by
  simp [idxUpdate]

/-- `idxUpdate f a₀ b` preserves `f` away from `a₀`. -/
theorem idxUpdate_ne {α β : Type _} [DecidableEq α] (f : α → β) {a₀ a : α} (b : β)
    (hne : a ≠ a₀) : idxUpdate f a₀ b a = f a := by
  simp [idxUpdate, hne]

private theorem idxResTree_leaf_literal_to_root {m n : Nat} {φ : Fin m → HClause n} :
    ∀ (t : IdxResTree m n) (banned : List (Fin n)),
      t.Valid φ → t.IsRegularFrom banned → ∀ {z : Fin n}, z ∈ banned →
      ∀ {idx : Fin m}, idx ∈ t.leafIndices →
        (z ∈ (φ idx).pos → z ∈ (t.root φ).pos) ∧ (z ∈ (φ idx).neg → z ∈ (t.root φ).neg)
  | .leaf _, _, _, _, _, _, _, hmem => by
    simp only [IdxResTree.leafIndices, List.mem_singleton] at hmem; subst hmem; exact ⟨id, id⟩
  | .node piv c l r, banned, hv, hreg, z, hzb, _, hmem => by
    obtain ⟨hlv, hrv, _, hstep⟩ := hv
    obtain ⟨hpiv, hreg_l, hreg_r⟩ := hreg
    have hzpiv : z ≠ piv := fun heq => hpiv (heq ▸ hzb)
    have propagate : ∀ {c₁ c₂ : HClause n}, clauseEqv c (resolveClause piv c₁ c₂) →
        ((z ∈ c₁.pos ∨ z ∈ c₂.pos) → z ∈ c.pos) ∧ ((z ∈ c₁.neg ∨ z ∈ c₂.neg) → z ∈ c.neg) := fun heqv =>
      ⟨fun h => (heqv.1 z).mpr (mem_resolveClause_pos_iff.mpr ⟨h, hzpiv⟩),
       fun h => (heqv.2 z).mpr (mem_resolveClause_neg_iff.mpr ⟨h, hzpiv⟩)⟩
    rcases List.mem_append.mp (by simpa [IdxResTree.leafIndices] using hmem) with hl | hr
    · obtain ⟨hp, hn⟩ := idxResTree_leaf_literal_to_root l (piv :: banned) hlv hreg_l (List.mem_cons_of_mem _ hzb) hl
      rcases hstep with ⟨_, heqv⟩ | ⟨_, heqv⟩ <;> obtain ⟨pp, pn⟩ := propagate heqv
      · exact ⟨fun h => pp (Or.inl (hp h)), fun h => pn (Or.inl (hn h))⟩
      · exact ⟨fun h => pp (Or.inr (hp h)), fun h => pn (Or.inr (hn h))⟩
    · obtain ⟨hp, hn⟩ := idxResTree_leaf_literal_to_root r (piv :: banned) hrv hreg_r (List.mem_cons_of_mem _ hzb) hr
      rcases hstep with ⟨_, heqv⟩ | ⟨_, heqv⟩ <;> obtain ⟨pp, pn⟩ := propagate heqv
      · exact ⟨fun h => pp (Or.inr (hp h)), fun h => pn (Or.inr (hn h))⟩
      · exact ⟨fun h => pp (Or.inl (hp h)), fun h => pn (Or.inl (hn h))⟩

/-- **Observation 4.1 (Shared Leaves Avoid the Root Pivot):** if clause `φ idx` appears as a leaf
in both subtrees `l` and `r` of a valid regular tree-like resolution node `.node z D l r`, then
`φ idx` contains neither `+z` nor `-z`, so no matching for `φ` can match `idx` to `z`. -/
theorem observation4_1_shared_leaf_avoids_pivot {m n : Nat} {φ : Fin m → HClause n}
    {z : Fin n} {D : HClause n} {l r : IdxResTree m n} {banned : List (Fin n)}
    (hv : (IdxResTree.node z D l r).Valid φ) (hreg : (IdxResTree.node z D l r).IsRegularFrom banned)
    {idx : Fin m} (hl : idx ∈ l.leafIndices) (hr : idx ∈ r.leafIndices) :
    clauseHasVar (φ idx) z = false := by
  obtain ⟨hlv, hrv, _, hstep⟩ := hv; obtain ⟨_, hreg_l, hreg_r⟩ := hreg
  obtain ⟨hlp, hln⟩ := idxResTree_leaf_literal_to_root l (z :: banned) hlv hreg_l (List.mem_cons_self ..) hl
  obtain ⟨hrp, hrn⟩ := idxResTree_leaf_literal_to_root r (z :: banned) hrv hreg_r (List.mem_cons_self ..) hr
  apply clauseHasVar_eq_false_iff.mpr
  rcases hstep with ⟨hres, _⟩ | ⟨hres, _⟩
  · exact ⟨fun hzp => hres.2.1.2.2 z (hrp hzp) hres.2.2.2.1, fun hzn => hres.1.2.2 z hres.2.2.1 (hln hzn)⟩
  · exact ⟨fun hzp => hres.2.1.2.2 z (hlp hzp) hres.2.2.2.1, fun hzn => hres.1.2.2 z hres.2.2.1 (hrn hzn)⟩

private theorem obs4_1_not_matched_both_sides {m n : Nat} {φ : Fin m → HClause n}
    {active : Fin m → Bool} {M : Fin m → Fin n} {z : Fin n} {D : HClause n}
    {l r : IdxResTree m n} {banned : List (Fin n)}
    (hv : (IdxResTree.node z D l r).Valid φ) (hreg : (IdxResTree.node z D l r).IsRegularFrom banned)
    (hact1 : ∀ i ∈ l.leafIndices, active i = true) (hact2 : ∀ i ∈ r.leafIndices, active i = true)
    (hM : IsPartialBipMatching (icnfAdj φ) active M) :
    (∀ i ∈ l.leafIndices, M i ≠ z) ∨ (∀ i ∈ r.leafIndices, M i ≠ z) := by
  by_cases h1 : ∀ i ∈ l.leafIndices, M i ≠ z
  · exact Or.inl h1
  · right; intro i2 hi2 hM2; apply h1; intro i1 hi1 hM1
    have heq := hM.2 i1 i2 (hact1 i1 hi1) (hact2 i2 hi2) (hM1.trans hM2.symm)
    have hadj : clauseHasVar (φ i1) z = true := hM1 ▸ hM.1 i1 (hact1 i1 hi1)
    rw [observation4_1_shared_leaf_avoids_pivot hv hreg hi1 (heq ▸ hi2)] at hadj; cases hadj

private theorem lift_swap_pred {m n : Nat} (P : Fin m → Prop)
    {s : List (Fin m)} {M M' : Fin m → Fin n} {x y : Fin n}
    (hact : ∀ i ∈ s, P i)
    (hM_inj : ∀ i₁ i₂ : Fin m, P i₁ → P i₂ → M i₁ = M i₂ → i₁ = i₂)
    (hfr : ∀ i : Fin m, i ∉ s → M' i = M i)
    (hyM : ∃ i₀ ∈ s, M i₀ = y)
    (hsw : ∀ v : Fin n, (∃ i ∈ s, M' i = v) ↔ ((∃ i ∈ s, M i = v) ∧ v ≠ y) ∨ v = x) :
    ∀ v : Fin n, (∃ i : Fin m, P i ∧ M' i = v) ↔
      ((∃ i : Fin m, P i ∧ M i = v) ∧ v ≠ y) ∨ v = x := fun v => by
  obtain ⟨i₀, hi₀s, hi₀M⟩ := hyM
  constructor
  · rintro ⟨i, hiP, hiM'⟩
    by_cases his : i ∈ s
    · rcases (hsw v).mp ⟨i, his, hiM'⟩ with ⟨⟨j, hjs, hjM⟩, hvy⟩ | rfl
      · exact Or.inl ⟨⟨j, hact j hjs, hjM⟩, hvy⟩
      · exact Or.inr rfl
    · have hiM := (hfr i his).symm.trans hiM'
      exact Or.inl ⟨⟨i, hiP, hiM⟩, fun hvy =>
        his ((hM_inj i i₀ hiP (hact i₀ hi₀s) (hiM.trans (hvy.trans hi₀M.symm))) ▸ hi₀s)⟩
  · rintro (⟨⟨i, hiP, hiM⟩, hvy⟩ | hvx)
    · by_cases his : i ∈ s
      · obtain ⟨j, hjs, hjM'⟩ := (hsw v).mpr (Or.inl ⟨⟨i, his, hiM⟩, hvy⟩)
        exact ⟨j, hact j hjs, hjM'⟩
      · exact ⟨i, hiP, (hfr i his).trans hiM⟩
    · obtain ⟨j, hjs, hjM'⟩ := (hsw v).mpr (Or.inr hvx)
      exact ⟨j, hact j hjs, hjM'⟩

private theorem free_of_swap_pred {m n : Nat} {active : Fin m → Bool}
    {s : List (Fin m)} {M M' : Fin m → Fin n} {x y : Fin n}
    (hact : ∀ i ∈ s, active i = true)
    (hxFree : ∀ i : Fin m, active i = true → M i ≠ x)
    (hyM : ∃ i₀ ∈ s, M i₀ = y)
    (hsw_act : ∀ v : Fin n, (∃ i : Fin m, active i = true ∧ M' i = v) ↔
      ((∃ i : Fin m, active i = true ∧ M i = v) ∧ v ≠ y) ∨ v = x) :
    ∀ i : Fin m, active i = true → M' i ≠ y := fun i hi_act hiM' => by
  obtain ⟨i₀, hi₀s, hi₀M⟩ := hyM
  rcases (hsw_act y).mp ⟨i, hi_act, hiM'⟩ with ⟨_, hne⟩ | hyx'
  · exact hne rfl
  · exact hxFree i₀ (hact i₀ hi₀s) (hi₀M.trans hyx')

private theorem lemma4_2_node_helper {m n : Nat} {φ : Fin m → HClause n}
    {active : Fin m → Bool} {z : Fin n} {D : HClause n} {s₁ s₂ : IdxResTree m n}
    {L_T : List (Fin m)} (hLT : ∀ i : Fin m, i ∈ L_T ↔ i ∈ s₁.leafIndices ∨ i ∈ s₂.leafIndices)
    (hD_has : ∀ v : Fin n, v ≠ z →
      (clauseHasVar (s₁.root φ) v = true ∨ clauseHasVar (s₂.root φ) v = true) →
      clauseHasVar D v = true)
    (hz2 : clauseHasVar (s₂.root φ) z = true)
    (hact1 : ∀ i ∈ s₁.leafIndices, active i = true)
    (hact2 : ∀ i ∈ s₂.leafIndices, active i = true)
    (ih₁ : ∀ (M : Fin m → Fin n) (x : Fin n), IsPartialBipMatching (icnfAdj φ) active M →
      clauseHasVar (s₁.root φ) x = true → (∀ i : Fin m, active i = true → M i ≠ x) →
      ∃ (y : Fin n) (M' : Fin m → Fin n), clauseHasVar (s₁.root φ) y = true ∧
        IsPartialBipMatching (icnfAdj φ) active M' ∧
        (∀ i : Fin m, i ∉ s₁.leafIndices → M' i = M i) ∧ (∃ i ∈ s₁.leafIndices, M i = y) ∧
        (∀ v : Fin n, (∃ i ∈ s₁.leafIndices, M' i = v) ↔
          ((∃ i ∈ s₁.leafIndices, M i = v) ∧ v ≠ y) ∨ v = x))
    (ih₂ : ∀ (M : Fin m → Fin n) (x : Fin n), IsPartialBipMatching (icnfAdj φ) active M →
      clauseHasVar (s₂.root φ) x = true → (∀ i : Fin m, active i = true → M i ≠ x) →
      ∃ (y : Fin n) (M' : Fin m → Fin n), clauseHasVar (s₂.root φ) y = true ∧
        IsPartialBipMatching (icnfAdj φ) active M' ∧
        (∀ i : Fin m, i ∉ s₂.leafIndices → M' i = M i) ∧ (∃ i ∈ s₂.leafIndices, M i = y) ∧
        (∀ v : Fin n, (∃ i ∈ s₂.leafIndices, M' i = v) ↔
          ((∃ i ∈ s₂.leafIndices, M i = v) ∧ v ≠ y) ∨ v = x))
    {M : Fin m → Fin n} {x : Fin n} (hM : IsPartialBipMatching (icnfAdj φ) active M)
    (hx1 : clauseHasVar (s₁.root φ) x = true) (hxFree : ∀ i : Fin m, active i = true → M i ≠ x)
    (hcond : clauseHasVar (s₂.root φ) x = false ∨ ∀ i ∈ s₁.leafIndices, M i ≠ z) :
    ∃ (y : Fin n) (M' : Fin m → Fin n), clauseHasVar D y = true ∧
      IsPartialBipMatching (icnfAdj φ) active M' ∧
      (∀ i : Fin m, i ∉ L_T → M' i = M i) ∧ (∃ i ∈ L_T, M i = y) ∧
      (∀ v : Fin n, (∃ i ∈ L_T, M' i = v) ↔ ((∃ i ∈ L_T, M i = v) ∧ v ≠ y) ∨ v = x) := by
  obtain ⟨y₁, M₁, hy1_s1, hM1, hfr1, ⟨i₁, hi1_mem, hi1_M⟩, hsw1⟩ := ih₁ M x hM hx1 hxFree
  have hactL : ∀ i ∈ L_T, active i = true := fun i hi => ((hLT i).mp hi).elim (hact1 i) (hact2 i)
  have hLT_sw1 := lift_swap_pred (fun i => i ∈ L_T) (fun i hi => (hLT i).mpr (Or.inl hi))
    (fun i₁ i₂ h1 h2 => hM.2 i₁ i₂ (hactL i₁ h1) (hactL i₂ h2)) hfr1 ⟨i₁, hi1_mem, hi1_M⟩ hsw1
  by_cases hy1z : y₁ = z
  · have hx_not_s2 : clauseHasVar (s₂.root φ) x = false :=
      hcond.elim id fun hnz => absurd (hy1z ▸ hi1_M) (hnz i₁ hi1_mem)
    have hz_free_M1 : ∀ i : Fin m, active i = true → M₁ i ≠ z :=
      hy1z ▸ free_of_swap_pred hact1 hxFree ⟨i₁, hi1_mem, hi1_M⟩
        (lift_swap_pred _ hact1 hM.2 hfr1 ⟨i₁, hi1_mem, hi1_M⟩ hsw1)
    obtain ⟨y, M₂, hy_s2, hM2, hfr2, ⟨i₂, hi2_mem, hi2_M1⟩, hsw2⟩ := ih₂ M₁ z hM1 hz2 hz_free_M1
    have hLT_sw2 := lift_swap_pred (fun i => i ∈ L_T) (fun i hi => (hLT i).mpr (Or.inr hi))
      (fun i₁ i₂ h1 h2 => hM1.2 i₁ i₂ (hactL i₁ h1) (hactL i₂ h2)) hfr2 ⟨i₂, hi2_mem, hi2_M1⟩ hsw2
    have hyz : y ≠ z := fun heq => hz_free_M1 i₂ (hact2 i₂ hi2_mem) (hi2_M1.trans heq)
    have hyx : y ≠ x := fun heq => by have ht := hy_s2; rw [heq, hx_not_s2] at ht; cases ht
    have hyM : ∃ i ∈ L_T, M i = y :=
      ((hLT_sw1 y).mp ⟨i₂, (hLT i₂).mpr (Or.inr hi2_mem), hi2_M1⟩).elim
        (fun ⟨j, _⟩ => j) (fun h => absurd h hyx)
    refine ⟨y, M₂, hD_has y hyz (Or.inr hy_s2), hM2,
      fun i hi => (hfr2 i (fun h2 => hi ((hLT i).mpr (Or.inr h2)))).trans
        (hfr1 i (fun h1 => hi ((hLT i).mpr (Or.inl h1)))), hyM, fun v => ⟨?_, ?_⟩⟩
    · rintro ⟨i, hiL, hiM2⟩
      rcases (hLT_sw2 v).mp ⟨i, hiL, hiM2⟩ with ⟨⟨j, hjL, hjM1⟩, hvy⟩ | hvz
      · exact ((hLT_sw1 v).mp ⟨j, hjL, hjM1⟩).elim (fun ⟨k, _⟩ => Or.inl ⟨k, hvy⟩) Or.inr
      · exact Or.inl ⟨⟨i₁, (hLT i₁).mpr (Or.inl hi1_mem), hi1_M.trans (hy1z.trans hvz.symm)⟩,
          fun h => hyz (h.symm.trans hvz)⟩
    · rintro (⟨⟨i, hiL, hiM⟩, hvy⟩ | hvx)
      · by_cases hvz : v = z
        · exact (hLT_sw2 v).mpr (Or.inr hvz)
        · obtain ⟨j, hjL, hjM1⟩ := (hLT_sw1 v).mpr (Or.inl ⟨⟨i, hiL, hiM⟩, fun h => hvz (h.trans hy1z)⟩)
          exact (hLT_sw2 v).mpr (Or.inl ⟨⟨j, hjL, hjM1⟩, hvy⟩)
      · obtain ⟨j, hjL, hjM1⟩ := (hLT_sw1 v).mpr (Or.inr hvx)
        exact (hLT_sw2 v).mpr (Or.inl ⟨⟨j, hjL, hjM1⟩, fun h => hyx (hvx.symm.trans h).symm⟩)
  · exact ⟨y₁, M₁, hD_has y₁ hy1z (Or.inl hy1_s1), hM1,
      fun i hi => hfr1 i (fun h1 => hi ((hLT i).mpr (Or.inl h1))),
      ⟨i₁, (hLT i₁).mpr (Or.inl hi1_mem), hi1_M⟩, hLT_sw1⟩

private theorem node_res_basics {m n : Nat} {φ : Fin m → HClause n}
    {piv : Fin n} {c : HClause n} {l r : IdxResTree m n}
    (hv : (IdxResTree.node piv c l r).Valid φ) :
    clauseEqv c (resolveClause piv (l.root φ) (r.root φ)) ∧
    clauseHasVar (l.root φ) piv = true ∧ clauseHasVar (r.root φ) piv = true ∧
    (∀ v : Fin n, v ≠ piv → (clauseHasVar (l.root φ) v = true ∨ clauseHasVar (r.root φ) v = true) →
      clauseHasVar c v = true) ∧
    (∀ v : Fin n, v ≠ piv → (clauseHasVar (r.root φ) v = true ∨ clauseHasVar (l.root φ) v = true) →
      clauseHasVar c v = true) := by
  obtain ⟨_, _, _, hstep⟩ := hv
  have heqv_res : clauseEqv c (resolveClause piv (l.root φ) (r.root φ)) := by
    rcases hstep with ⟨_, heqv⟩ | ⟨_, heqv⟩
    · exact heqv
    · exact ⟨fun i => (heqv.1 i).trans (by rw [mem_resolveClause_pos_iff, mem_resolveClause_pos_iff, or_comm]),
        fun i => (heqv.2 i).trans (by rw [mem_resolveClause_neg_iff, mem_resolveClause_neg_iff, or_comm])⟩
  have hD_has : ∀ v : Fin n, v ≠ piv →
      (clauseHasVar (l.root φ) v = true ∨ clauseHasVar (r.root φ) v = true) →
      clauseHasVar c v = true := fun v hvp hv12 =>
    (clauseHasVar_of_eqv heqv_res v).trans (resolveClause_hasVar_iff.mpr ⟨hv12, hvp⟩)
  rcases hstep with ⟨hres, _⟩ | ⟨hres, _⟩
  · exact ⟨heqv_res, clauseHasVar_eq_true_iff.mpr (Or.inl hres.2.2.1),
      clauseHasVar_eq_true_iff.mpr (Or.inr hres.2.2.2.1), hD_has, fun v hvp hv21 => hD_has v hvp hv21.symm⟩
  · exact ⟨heqv_res, clauseHasVar_eq_true_iff.mpr (Or.inr hres.2.2.2.1),
      clauseHasVar_eq_true_iff.mpr (Or.inl hres.2.2.1), hD_has, fun v hvp hv21 => hD_has v hvp hv21.symm⟩

/-- **Repaired Lemma 4.2 (Partial Matching Exchange):** given a partial matching `M` on `active`
covering all leaves of a valid regular `IdxResTree` `T` and a free variable `x` occurring in
`T.root φ`, there exists a matched variable `y` occurring in `T.root φ` and a partial matching `M'`
on `active` agreeing with `M` on every clause outside `T.leafIndices` such that the matched-variable
set of `M'` is `(X \ {y}) ∪ {x}` (both on `T.leafIndices` and globally on `active`). -/
theorem lemma4_2_matching_exchange_partial {m n : Nat} (φ : Fin m → HClause n)
    (T : IdxResTree m n) (banned : List (Fin n)) (active : Fin m → Bool)
    (hv : T.Valid φ) (hreg : T.IsRegularFrom banned)
    (hact : ∀ i ∈ T.leafIndices, active i = true)
    (M : Fin m → Fin n) (hM : IsPartialBipMatching (icnfAdj φ) active M)
    (x : Fin n) (hxD : clauseHasVar (T.root φ) x = true)
    (hxFree : ∀ i : Fin m, active i = true → M i ≠ x) :
    ∃ (y : Fin n) (M' : Fin m → Fin n), clauseHasVar (T.root φ) y = true ∧
      IsPartialBipMatching (icnfAdj φ) active M' ∧
      (∀ i : Fin m, i ∉ T.leafIndices → M' i = M i) ∧ (∃ i ∈ T.leafIndices, M i = y) ∧
      (∀ i : Fin m, active i = true → M' i ≠ y) ∧
      (∀ v : Fin n, (∃ i ∈ T.leafIndices, M' i = v) ↔
        ((∃ i ∈ T.leafIndices, M i = v) ∧ v ≠ y) ∨ v = x) ∧
      (∀ v : Fin n, (∃ i : Fin m, active i = true ∧ M' i = v) ↔
        ((∃ i : Fin m, active i = true ∧ M i = v) ∧ v ≠ y) ∨ v = x) := by
  suffices h : ∀ (S : IdxResTree m n) (b : List (Fin n)), S.Valid φ → S.IsRegularFrom b →
      (∀ i ∈ S.leafIndices, active i = true) → ∀ (M₀ : Fin m → Fin n) (x₀ : Fin n),
      IsPartialBipMatching (icnfAdj φ) active M₀ → clauseHasVar (S.root φ) x₀ = true →
      (∀ i : Fin m, active i = true → M₀ i ≠ x₀) →
      ∃ (y : Fin n) (M' : Fin m → Fin n), clauseHasVar (S.root φ) y = true ∧
        IsPartialBipMatching (icnfAdj φ) active M' ∧
        (∀ i : Fin m, i ∉ S.leafIndices → M' i = M₀ i) ∧ (∃ i ∈ S.leafIndices, M₀ i = y) ∧
        (∀ v : Fin n, (∃ i ∈ S.leafIndices, M' i = v) ↔
          ((∃ i ∈ S.leafIndices, M₀ i = v) ∧ v ≠ y) ∨ v = x₀) by
    obtain ⟨y, M', hyD, hM', hfr, hyM, hsw⟩ := h T banned hv hreg hact M x hM hxD hxFree
    have hsw_act := lift_swap_pred _ hact hM.2 hfr hyM hsw
    exact ⟨y, M', hyD, hM', hfr, hyM, free_of_swap_pred hact hxFree hyM hsw_act, hsw, hsw_act⟩
  intro S
  induction S with
  | leaf idx =>
    intro _ _ _ hactS M₀ x₀ hM₀ hx0 hxFree0
    dsimp only [IdxResTree.root] at hx0
    let M' := idxUpdate M₀ idx x₀
    have hM' : IsPartialBipMatching (icnfAdj φ) active M' := ⟨fun i hi => by
      by_cases hi_idx : i = idx
      · subst hi_idx; simpa [M', idxUpdate, icnfAdj] using hx0
      · dsimp only [M']; rw [idxUpdate_ne M₀ x₀ hi_idx]; exact hM₀.1 i hi,
      fun i₁ i₂ h1 h2 heq => by
        by_cases h1i : i₁ = idx <;> by_cases h2i : i₂ = idx
        · exact h1i.trans h2i.symm
        · simp only [M', h1i, idxUpdate_self, idxUpdate_ne _ _ h2i] at heq
          exact absurd heq.symm (hxFree0 i₂ h2)
        · simp only [M', idxUpdate_ne _ _ h1i, h2i, idxUpdate_self] at heq
          exact absurd heq (hxFree0 i₁ h1)
        · simp only [M', idxUpdate_ne _ _ h1i, idxUpdate_ne _ _ h2i] at heq
          exact hM₀.2 i₁ i₂ h1 h2 heq⟩
    refine ⟨M₀ idx, M', hM₀.1 idx (hactS idx (by simp [IdxResTree.leafIndices])), hM',
      fun i hi => idxUpdate_ne M₀ x₀ (fun h => hi (by simp [IdxResTree.leafIndices, h])),
      ⟨idx, by simp [IdxResTree.leafIndices], rfl⟩, fun v => ?_⟩
    simp only [IdxResTree.leafIndices, List.mem_singleton]
    exact ⟨fun ⟨_, rfl, hMi⟩ => Or.inr ((idxUpdate_self M₀ idx x₀).symm.trans hMi).symm,
      fun h => h.elim (fun ⟨⟨_, rfl, hMi⟩, hvy⟩ => absurd hMi.symm hvy)
        fun hvx => ⟨idx, rfl, (idxUpdate_self M₀ idx x₀).trans hvx.symm⟩⟩
  | node piv c l r ihl ihr =>
    intro b hvS hregS hactS M₀ x₀ hM₀ hx0 hxFree0
    obtain ⟨heqv_res, hzpiv_l, hzpiv_r, hD_has, hD_rev⟩ := node_res_basics hvS
    obtain ⟨hlv, hrv, hcwf, hstep⟩ := hvS
    obtain ⟨hreg_p, hreg_l, hreg_r⟩ := hregS
    have hact_l : ∀ i ∈ l.leafIndices, active i = true := fun i hi =>
      hactS i (by simp [IdxResTree.leafIndices, hi])
    have hact_r : ∀ i ∈ r.leafIndices, active i = true := fun i hi =>
      hactS i (by simp [IdxResTree.leafIndices, hi])
    have hx_res := resolveClause_hasVar_iff.mp ((clauseHasVar_of_eqv heqv_res x₀).symm.trans hx0)
    have hLT_lr : ∀ i, i ∈ (IdxResTree.node piv c l r).leafIndices ↔ i ∈ l.leafIndices ∨ i ∈ r.leafIndices :=
      fun i => by simp [IdxResTree.leafIndices]
    have hLT_rl : ∀ i, i ∈ (IdxResTree.node piv c l r).leafIndices ↔ i ∈ r.leafIndices ∨ i ∈ l.leafIndices :=
      fun i => by simp [IdxResTree.leafIndices, or_comm]
    have ihl' := fun M₁ x₁ => ihl (piv :: b) hlv hreg_l hact_l M₁ x₁
    have ihr' := fun M₁ x₁ => ihr (piv :: b) hrv hreg_r hact_r M₁ x₁
    cases hxl : clauseHasVar (l.root φ) x₀
    · exact lemma4_2_node_helper hLT_rl hD_rev hzpiv_l hact_r hact_l ihr' ihl' hM₀
        (hx_res.1.elim (fun h => by rw [hxl] at h; cases h) id) hxFree0 (Or.inl hxl)
    · cases hxr : clauseHasVar (r.root φ) x₀
      · exact lemma4_2_node_helper hLT_lr hD_has hzpiv_r hact_l hact_r ihl' ihr' hM₀ hxl hxFree0 (Or.inl hxr)
      · rcases obs4_1_not_matched_both_sides ⟨hlv, hrv, hcwf, hstep⟩ ⟨hreg_p, hreg_l, hreg_r⟩
            hact_l hact_r hM₀ with hnz_l | hnz_r
        · exact lemma4_2_node_helper hLT_lr hD_has hzpiv_r hact_l hact_r ihl' ihr' hM₀
            hxl hxFree0 (Or.inr hnz_l)
        · exact lemma4_2_node_helper hLT_rl hD_rev hzpiv_l hact_r hact_l ihr' ihl' hM₀
            hxr hxFree0 (Or.inr hnz_r)

/-- **Lemma 4.2 (Full Matching Exchange):** specialization of `lemma4_2_matching_exchange_partial`
to a full matching `IsICNFMatching φ M` (`active = allOnes`). -/
theorem lemma4_2_matching_exchange {m n : Nat} (φ : Fin m → HClause n)
    (T : IdxResTree m n) (banned : List (Fin n))
    (hv : T.Valid φ) (hreg : T.IsRegularFrom banned)
    (M : Fin m → Fin n) (hM : IsICNFMatching φ M)
    (x : Fin n) (hxD : clauseHasVar (T.root φ) x = true)
    (hxFree : ∀ i : Fin m, M i ≠ x) :
    ∃ (y : Fin n) (M' : Fin m → Fin n), clauseHasVar (T.root φ) y = true ∧
      IsICNFMatching φ M' ∧ (∀ i : Fin m, i ∉ T.leafIndices → M' i = M i) ∧
      (∀ i : Fin m, M' i ≠ y) ∧
      (∀ v : Fin n, (∃ i : Fin m, M' i = v) ↔ ((∃ i : Fin m, M i = v) ∧ v ≠ y) ∨ v = x) := by
  obtain ⟨y, M', hyD, hM', hfr, _, hfree, _, hsw⟩ :=
    lemma4_2_matching_exchange_partial φ T banned (fun _ => true) hv hreg
      (fun _ _ => rfl) M ((isBipMatching_iff_partial (icnfAdj φ) M).mp hM) x hxD (fun i _ => hxFree i)
  exact ⟨y, M', hyD, (isBipMatching_iff_partial (icnfAdj φ) M').mpr hM', hfr, fun i => hfree i rfl,
    fun v => by simpa using hsw v⟩

private theorem lift_eq_pred {m n : Nat} (P : Fin m → Prop)
    {s : List (Fin m)} {M M' : Fin m → Fin n}
    (hact : ∀ i ∈ s, P i) (hfr : ∀ i : Fin m, i ∉ s → M' i = M i)
    (hleaf : ∀ v : Fin n, (∃ i ∈ s, M' i = v) ↔ (∃ i ∈ s, M i = v)) :
    ∀ v : Fin n, (∃ i : Fin m, P i ∧ M' i = v) ↔ (∃ i : Fin m, P i ∧ M i = v) := fun v => by
  constructor
  · rintro ⟨i, hiP, hiM'⟩
    by_cases his : i ∈ s
    · obtain ⟨j, hjs, hjM⟩ := (hleaf v).mp ⟨i, his, hiM'⟩
      exact ⟨j, hact j hjs, hjM⟩
    · exact ⟨i, hiP, (hfr i his).symm.trans hiM'⟩
  · rintro ⟨i, hiP, hiM⟩
    by_cases his : i ∈ s
    · obtain ⟨j, hjs, hjM'⟩ := (hleaf v).mpr ⟨i, his, hiM⟩
      exact ⟨j, hact j hjs, hjM'⟩
    · exact ⟨i, hiP, (hfr i his).trans hiM⟩

private theorem lemma4_3_node_helper {m n : Nat} {φ : Fin m → HClause n}
    {active : Fin m → Bool} {piv : Fin n} {c : HClause n} {s₁ s₂ : IdxResTree m n}
    {L_T : List (Fin m)} {banned2 : List (Fin n)} {idx₀ : Fin m}
    (hLT : ∀ i : Fin m, i ∈ L_T ↔ i ∈ s₁.leafIndices ∨ i ∈ s₂.leafIndices)
    (hD_has : ∀ v : Fin n, v ≠ piv →
      (clauseHasVar (s₁.root φ) v = true ∨ clauseHasVar (s₂.root φ) v = true) →
      clauseHasVar c v = true)
    (hs2_v : s₂.Valid φ) (hs2_reg : s₂.IsRegularFrom banned2)
    (hz2 : clauseHasVar (s₂.root φ) piv = true)
    (hact1 : ∀ i ∈ s₁.leafIndices, active i = true)
    (hact2 : ∀ i ∈ s₂.leafIndices, active i = true) (hidx1 : idx₀ ∈ s₁.leafIndices)
    (ih₁ : ∀ M : Fin m → Fin n, IsPartialBipMatching (icnfAdj φ) active M →
      ∃ M' : Fin m → Fin n, IsPartialBipMatching (icnfAdj (idxUpdate φ idx₀ (s₁.root φ))) active M' ∧
        (∀ i : Fin m, i ∉ s₁.leafIndices → M' i = M i) ∧
        (∀ v : Fin n, (∃ i ∈ s₁.leafIndices, M' i = v) ↔ (∃ i ∈ s₁.leafIndices, M i = v)))
    {M : Fin m → Fin n} (hM : IsPartialBipMatching (icnfAdj φ) active M)
    (hcond : idx₀ ∈ s₂.leafIndices → ∀ i ∈ s₁.leafIndices, M i ≠ piv) :
    ∃ M' : Fin m → Fin n, IsPartialBipMatching (icnfAdj (idxUpdate φ idx₀ c)) active M' ∧
      (∀ i : Fin m, i ∉ L_T → M' i = M i) ∧
      (∀ v : Fin n, (∃ i ∈ L_T, M' i = v) ↔ (∃ i ∈ L_T, M i = v)) := by
  obtain ⟨M₁, hM1, hfr1, hleaf1⟩ := ih₁ M hM
  have hact_idx : active idx₀ = true := hact1 idx₀ hidx1
  have hx_has : clauseHasVar (s₁.root φ) (M₁ idx₀) = true := by
    simpa [icnfAdj, idxUpdate_self] using hM1.1 idx₀ hact_idx
  have hLT_M1 := lift_eq_pred (fun i => i ∈ L_T) (fun i hi => (hLT i).mpr (Or.inl hi)) hfr1 hleaf1
  by_cases hxp : M₁ idx₀ = piv
  · have hidx_not_s2 : idx₀ ∉ s₂.leafIndices := fun h2 => by
      obtain ⟨j, hj1, hjM⟩ := (hleaf1 piv).mp ⟨idx₀, hidx1, hxp⟩
      exact hcond h2 j hj1 hjM
    let active₂ : Fin m → Bool := fun i => active i && decide (i ≠ idx₀)
    have hact2' : ∀ i ∈ s₂.leafIndices, active₂ i = true := fun i hi => by
      simp [active₂, hact2 i hi, show i ≠ idx₀ from fun he => hidx_not_s2 (he ▸ hi)]
    have hM1_act2 : IsPartialBipMatching (icnfAdj φ) active₂ M₁ := ⟨fun i hi => by
      simp only [active₂, Bool.and_eq_true, decide_eq_true_eq] at hi
      simpa [icnfAdj, idxUpdate_ne _ _ hi.2] using hM1.1 i hi.1,
      fun i₁ i₂ h1 h2 => hM1.2 i₁ i₂ ((Bool.and_eq_true _ _).mp h1).1 ((Bool.and_eq_true _ _).mp h2).1⟩
    have hpiv_free : ∀ i : Fin m, active₂ i = true → M₁ i ≠ piv := fun i hi hMpiv => by
      simp only [active₂, Bool.and_eq_true, decide_eq_true_eq] at hi
      exact hi.2 (hM1.2 i idx₀ hi.1 hact_idx (hMpiv.trans hxp.symm))
    obtain ⟨y, M₂, hy_s2, hM2, hfr2, ⟨i₂, hi2_mem, hi2_M1⟩, hfree2, hsw2, _⟩ :=
      lemma4_2_matching_exchange_partial φ s₂ banned2 active₂ hs2_v hs2_reg hact2'
        M₁ hM1_act2 piv hz2 hpiv_free
    have hyp : y ≠ piv := fun heq => hpiv_free i₂ (hact2' i₂ hi2_mem) (hi2_M1.trans heq)
    let M' : Fin m → Fin n := idxUpdate M₂ idx₀ y
    have hM' : IsPartialBipMatching (icnfAdj (idxUpdate φ idx₀ c)) active M' := ⟨fun i hi => by
      by_cases hi_idx : i = idx₀
      · subst hi_idx; simpa [M', icnfAdj, idxUpdate_self] using hD_has y hyp (Or.inr hy_s2)
      · simpa [M', icnfAdj, idxUpdate_ne _ _ hi_idx] using hM2.1 i (by simp [active₂, hi, hi_idx]),
      fun i₁ i₂ h1 h2 heq => by
        by_cases h1i : i₁ = idx₀ <;> by_cases h2i : i₂ = idx₀
        · exact h1i.trans h2i.symm
        · simp only [M', h1i, idxUpdate_self, idxUpdate_ne _ _ h2i] at heq
          exact absurd heq.symm (hfree2 i₂ (by simp [active₂, h2, h2i]))
        · simp only [M', idxUpdate_ne _ _ h1i, h2i, idxUpdate_self] at heq
          exact absurd heq (hfree2 i₁ (by simp [active₂, h1, h1i]))
        · simp only [M', idxUpdate_ne _ _ h1i, idxUpdate_ne _ _ h2i] at heq
          exact hM2.2 i₁ i₂ (by simp [active₂, h1, h1i]) (by simp [active₂, h2, h2i]) heq⟩
    refine ⟨M', hM', fun i hi => ?_, fun v => (?_ : _ ↔ _).trans (hLT_M1 v)⟩
    · have hi1 : i ∉ s₁.leafIndices := fun h1 => hi ((hLT i).mpr (Or.inl h1))
      have hi2 : i ∉ s₂.leafIndices := fun h2 => hi ((hLT i).mpr (Or.inr h2))
      dsimp only [M']
      rw [idxUpdate_ne _ _ (fun heq => by subst heq; exact hi1 hidx1), hfr2 i hi2, hfr1 i hi1]
    · constructor
      · rintro ⟨i, hiL, hiM'⟩
        by_cases hi_idx : i = idx₀
        · subst hi_idx; simp only [M', idxUpdate_self] at hiM'
          exact ⟨i₂, (hLT i₂).mpr (Or.inr hi2_mem), hi2_M1.trans hiM'⟩
        · have hiM2 : M₂ i = v := by simpa [M', idxUpdate_ne _ _ hi_idx] using hiM'
          by_cases hi2 : i ∈ s₂.leafIndices
          · exact ((hsw2 v).mp ⟨i, hi2, hiM2⟩).elim (fun ⟨⟨j, hj2, hjM1⟩, _⟩ =>
              ⟨j, (hLT j).mpr (Or.inr hj2), hjM1⟩) fun hvp =>
              ⟨idx₀, (hLT idx₀).mpr (Or.inl hidx1), hxp.trans hvp.symm⟩
          · exact ⟨i, hiL, (hfr2 i hi2).symm.trans hiM2⟩
      · rintro ⟨i, hiL, hiM1⟩
        have lift2 : ∀ {j}, j ∈ s₂.leafIndices → M₂ j = v → ∃ k ∈ L_T, M' k = v :=
          fun {j} hj2 hjM2 => ⟨j, (hLT j).mpr (Or.inr hj2),
            (idxUpdate_ne M₂ y (fun heq => by subst heq; exact hidx_not_s2 hj2)).trans hjM2⟩
        by_cases hvy : v = y
        · exact ⟨idx₀, (hLT idx₀).mpr (Or.inl hidx1), (idxUpdate_self M₂ idx₀ y).trans hvy.symm⟩
        · by_cases hi2 : i ∈ s₂.leafIndices
          · obtain ⟨j, hj2, hjM2⟩ := (hsw2 v).mpr (Or.inl ⟨⟨i, hi2, hiM1⟩, hvy⟩)
            exact lift2 hj2 hjM2
          · by_cases hi_idx : i = idx₀
            · obtain ⟨j, hj2, hjM2⟩ := (hsw2 v).mpr (Or.inr ((hi_idx ▸ hiM1).symm.trans hxp))
              exact lift2 hj2 hjM2
            · exact ⟨i, hiL, (idxUpdate_ne M₂ y hi_idx).trans ((hfr2 i hi2).trans hiM1)⟩
  · refine ⟨M₁, ⟨fun i hi => ?_, hM1.2⟩,
      fun i hi => hfr1 i (fun h1 => hi ((hLT i).mpr (Or.inl h1))), hLT_M1⟩
    by_cases hi_idx : i = idx₀
    · rw [hi_idx]; simpa [icnfAdj, idxUpdate_self] using hD_has (M₁ idx₀) hxp (Or.inl hx_has)
    · simpa [icnfAdj, idxUpdate_ne _ _ hi_idx] using hM1.1 i hi

/-- **Repaired Lemma 4.3 (Partial Clause Replacement Preserves Matching):** if `idx₀` is a leaf
of a valid regular `IdxResTree` `T` from `φ` and `M` is a partial matching on `active` covering
`T.leafIndices`, then replacing `φ idx₀` by `T.root φ` yields a partial matching `M'` on `active`
agreeing with `M` outside `T.leafIndices` and matching the exact same set of variables. -/
theorem lemma4_3_replace_partial {m n : Nat} (φ : Fin m → HClause n)
    (T : IdxResTree m n) (banned : List (Fin n)) (active : Fin m → Bool)
    (hv : T.Valid φ) (hreg : T.IsRegularFrom banned)
    {idx₀ : Fin m} (hused : idx₀ ∈ T.leafIndices)
    (hact : ∀ i ∈ T.leafIndices, active i = true)
    (M : Fin m → Fin n) (hM : IsPartialBipMatching (icnfAdj φ) active M) :
    ∃ M' : Fin m → Fin n,
      IsPartialBipMatching (icnfAdj (idxUpdate φ idx₀ (T.root φ))) active M' ∧
      (∀ i : Fin m, i ∉ T.leafIndices → M' i = M i) ∧
      (∀ v : Fin n, (∃ i ∈ T.leafIndices, M' i = v) ↔ (∃ i ∈ T.leafIndices, M i = v)) ∧
      (∀ v : Fin n, (∃ i : Fin m, active i = true ∧ M' i = v) ↔
        (∃ i : Fin m, active i = true ∧ M i = v)) := by
  suffices h : ∀ (S : IdxResTree m n) (b : List (Fin n)), S.Valid φ → S.IsRegularFrom b →
      idx₀ ∈ S.leafIndices → (∀ i ∈ S.leafIndices, active i = true) →
      ∀ M₀ : Fin m → Fin n, IsPartialBipMatching (icnfAdj φ) active M₀ →
        ∃ M' : Fin m → Fin n, IsPartialBipMatching (icnfAdj (idxUpdate φ idx₀ (S.root φ))) active M' ∧
          (∀ i : Fin m, i ∉ S.leafIndices → M' i = M₀ i) ∧
          (∀ v : Fin n, (∃ i ∈ S.leafIndices, M' i = v) ↔ (∃ i ∈ S.leafIndices, M₀ i = v)) by
    obtain ⟨M', hM', hfr, hleaf⟩ := h T banned hv hreg hused hact M hM
    exact ⟨M', hM', hfr, hleaf, lift_eq_pred (fun i => active i = true) hact hfr hleaf⟩
  intro S
  induction S with
  | leaf idx =>
    intro _ _ _ hmem _ M₀ hM₀
    simp only [IdxResTree.leafIndices, List.mem_singleton] at hmem; subst hmem
    have heq : idxUpdate φ idx₀ (IdxResTree.root φ (IdxResTree.leaf idx₀)) = φ := funext fun i => by
      by_cases hi : i = idx₀
      · subst hi; simp [idxUpdate_self, IdxResTree.root]
      · exact idxUpdate_ne φ _ hi
    exact ⟨M₀, by rw [heq]; exact hM₀, fun _ _ => rfl, fun _ => Iff.rfl⟩
  | node piv c l r ihl ihr =>
    intro b hvS hregS hmem hactS M₀ hM₀
    obtain ⟨_, hzpiv_l, hzpiv_r, hD_has, hD_rev⟩ := node_res_basics hvS
    obtain ⟨hlv, hrv, hcwf, hstep⟩ := hvS
    obtain ⟨hreg_p, hreg_l, hreg_r⟩ := hregS
    have hact_l : ∀ i ∈ l.leafIndices, active i = true := fun i hi =>
      hactS i (by simp [IdxResTree.leafIndices, hi])
    have hact_r : ∀ i ∈ r.leafIndices, active i = true := fun i hi =>
      hactS i (by simp [IdxResTree.leafIndices, hi])
    have hLT_lr : ∀ i, i ∈ (IdxResTree.node piv c l r).leafIndices ↔ i ∈ l.leafIndices ∨ i ∈ r.leafIndices :=
      fun i => by simp [IdxResTree.leafIndices]
    have hLT_rl : ∀ i, i ∈ (IdxResTree.node piv c l r).leafIndices ↔ i ∈ r.leafIndices ∨ i ∈ l.leafIndices :=
      fun i => by simp [IdxResTree.leafIndices, or_comm]
    dsimp only [IdxResTree.root]
    by_cases hl_mem : idx₀ ∈ l.leafIndices
    · by_cases hr_mem : idx₀ ∈ r.leafIndices
      · rcases obs4_1_not_matched_both_sides ⟨hlv, hrv, hcwf, hstep⟩ ⟨hreg_p, hreg_l, hreg_r⟩
            hact_l hact_r hM₀ with hnz_l | hnz_r
        · exact lemma4_3_node_helper hLT_lr hD_has hrv hreg_r hzpiv_r hact_l hact_r hl_mem
            (ihl (piv :: b) hlv hreg_l hl_mem hact_l) hM₀ (fun _ => hnz_l)
        · exact lemma4_3_node_helper hLT_rl hD_rev hlv hreg_l hzpiv_l hact_r hact_l hr_mem
            (ihr (piv :: b) hrv hreg_r hr_mem hact_r) hM₀ (fun _ => hnz_r)
      · exact lemma4_3_node_helper hLT_lr hD_has hrv hreg_r hzpiv_r hact_l hact_r hl_mem
          (ihl (piv :: b) hlv hreg_l hl_mem hact_l) hM₀ (fun h => absurd h hr_mem)
    · have hr_mem : idx₀ ∈ r.leafIndices := by
        simp only [IdxResTree.leafIndices, List.mem_append] at hmem
        exact hmem.elim (fun h => absurd h hl_mem) id
      exact lemma4_3_node_helper hLT_rl hD_rev hlv hreg_l hzpiv_l hact_r hact_l hr_mem
        (ihr (piv :: b) hrv hreg_r hr_mem hact_r) hM₀ (fun h => absurd h hl_mem)

/-- **Repaired Lemma 4.3 (Full Indexed Matching Preservation):** replacing a leaf clause `φ idx₀`
by `T.root φ` in a valid regular `IdxResTree` preserves `IsICNFMatching` and the matched-variable
set (and leaves all matchings outside `T.leafIndices` unchanged). -/
theorem lemma4_3_replace_clause_matching {m n : Nat} (φ : Fin m → HClause n)
    (T : IdxResTree m n) (banned : List (Fin n)) (hv : T.Valid φ) (hreg : T.IsRegularFrom banned)
    {idx₀ : Fin m} (hused : idx₀ ∈ T.leafIndices) (M : Fin m → Fin n) (hM : IsICNFMatching φ M) :
    ∃ M' : Fin m → Fin n, IsICNFMatching (idxUpdate φ idx₀ (T.root φ)) M' ∧
      (∀ i : Fin m, i ∉ T.leafIndices → M' i = M i) ∧
      (∀ v : Fin n, (∃ i : Fin m, M' i = v) ↔ (∃ i : Fin m, M i = v)) := by
  obtain ⟨M', hM', hfr, _, hsw⟩ := lemma4_3_replace_partial φ T banned (fun _ => true) hv hreg hused
    (fun _ _ => rfl) M ((isBipMatching_iff_partial (icnfAdj φ) M).mp hM)
  exact ⟨M', (isBipMatching_iff_partial (icnfAdj (idxUpdate φ idx₀ (T.root φ))) M').mpr hM',
    hfr, fun v => by simpa using hsw v⟩

/-- **Repaired Lemma 4.3 (List CNF Replacement):** replacing `φ[idx₀]` by the root of a valid
regular derivation using `idx₀` preserves `IsMatchedCNF`. -/
theorem lemma4_3_replace_cnf_matching {n : Nat} (φ : CNF n)
    (T : IdxResTree φ.length n) (banned : List (Fin n))
    (hv : T.Valid (fun i => φ[i.val])) (hreg : T.IsRegularFrom banned)
    {idx₀ : Fin φ.length} (hused : idx₀ ∈ T.leafIndices) (hm : IsMatchedCNF φ) :
    IsMatchedCNF (φ.set idx₀.val (T.root (fun i => φ[i.val]))) := by
  obtain ⟨M, hM⟩ := hm
  obtain ⟨M', hM', _⟩ :=
    lemma4_3_replace_clause_matching (fun i : Fin φ.length => φ[i.val]) T banned hv hreg hused M hM
  let ψ := φ.set idx₀.val (T.root (fun i => φ[i.val]))
  have hlen : ψ.length = φ.length := List.length_set ..
  refine ⟨fun i => M' ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hlen⟩, fun i => ?_, fun i₁ i₂ heq => ?_⟩
  · have hlt : i.val < φ.length := Nat.lt_of_lt_of_eq i.isLt hlen
    have hget : ψ[i.val] = idxUpdate (fun k : Fin φ.length => φ[k.val]) idx₀
        (T.root (fun k => φ[k.val])) ⟨i.val, hlt⟩ := by
      by_cases hi : i.val = idx₀.val
      · rw [show (⟨i.val, hlt⟩ : Fin φ.length) = idx₀ from Fin.ext hi,
            idxUpdate_self, List.getElem_set]; simp [hi]
      · rw [idxUpdate_ne _ _ (fun h => hi (congrArg Fin.val h)), List.getElem_set_ne (Ne.symm hi)]
    have hadj := hM'.1 ⟨i.val, hlt⟩
    dsimp only [icnfAdj] at hadj ⊢
    rwa [hget]
  · exact Fin.ext (congrArg (fun k : Fin φ.length => k.val) (hM'.2 heq))

private theorem not_matched_of_hall_witness {n : Nat} (φ : CNF n) (S : Fin φ.length → Bool)
    (hfail : decide (countFin S ≤ countFin (nbr (icnfAdj fun i : Fin φ.length => φ[i.val]) S)) = false) :
    ¬ IsMatchedCNF φ := fun hm => by
  have h := decide_eq_true ((isMatchedICNF_iff_hall _).mp hm S)
  rw [hfail] at h; cases h

private def trap3Phi : CNF 3 :=
  [⟨[⟨0, by decide⟩, ⟨1, by decide⟩], []⟩, ⟨[⟨1, by decide⟩], [⟨0, by decide⟩]⟩,
   ⟨[⟨0, by decide⟩, ⟨2, by decide⟩], []⟩]
private def trap3Step1 : CNF 3 :=
  [⟨[⟨1, by decide⟩], []⟩, ⟨[⟨1, by decide⟩], [⟨0, by decide⟩]⟩, ⟨[⟨0, by decide⟩, ⟨2, by decide⟩], []⟩]
private def trap3Step2 : CNF 3 :=
  [⟨[⟨1, by decide⟩], []⟩, ⟨[⟨1, by decide⟩], []⟩, ⟨[⟨0, by decide⟩, ⟨2, by decide⟩], []⟩]
private def trap2Phi : CNF 2 :=
  [⟨[⟨0, by decide⟩, ⟨1, by decide⟩], []⟩, ⟨[⟨0, by decide⟩], [⟨1, by decide⟩]⟩]
private def trap2Step1 : CNF 2 :=
  [⟨[⟨0, by decide⟩], []⟩, ⟨[⟨0, by decide⟩], [⟨1, by decide⟩]⟩]
private def trap2Step2 : CNF 2 :=
  [⟨[⟨0, by decide⟩], []⟩, ⟨[⟨0, by decide⟩], []⟩]

/-- **Theorem 4.4 Redundancy-Trap Witness (`[CGK14-E4]`):**
both `(x₀ ∨ x₁) ∧ (¬x₀ ∨ x₁) ∧ (x₀ ∨ x₂)` and `(x ∨ y) ∧ (x ∨ ¬y)` are irredundant matched
CNFs, yet replacing clause `0` by a prime sub-implicate yields a redundant CNF (`¬IsIrredundantCNF`)
and continuing naive prime replacement produces a duplicate-unit CNF (`¬IsMatchedCNF`). -/
theorem theorem4_4_redundancy_trap_witness :
    (trap3Phi.WF ∧ IsMatchedCNF trap3Phi ∧ IsIrredundantCNF (fun v => trap3Phi.eval v) trap3Phi ∧
      cnfEquiv trap3Step1 trap3Phi ∧ ¬ IsIrredundantCNF (fun v => trap3Phi.eval v) trap3Step1 ∧
      cnfEquiv trap3Step2 trap3Phi ∧ ¬ IsMatchedCNF trap3Step2) ∧
    (trap2Phi.WF ∧ IsMatchedCNF trap2Phi ∧ IsIrredundantCNF (fun v => trap2Phi.eval v) trap2Phi ∧
      cnfEquiv trap2Step1 trap2Phi ∧ ¬ IsIrredundantCNF (fun v => trap2Phi.eval v) trap2Step1 ∧
      cnfEquiv trap2Step2 trap2Phi ∧ ¬ IsMatchedCNF trap2Step2) := by
  let M3 : Fin trap3Phi.length → Fin 3 := fun i =>
    match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨0, by decide⟩ | _ => ⟨2, by decide⟩
  let M2 : Fin trap2Phi.length → Fin 2 := fun i =>
    match i.val with | 0 => ⟨1, by decide⟩ | _ => ⟨0, by decide⟩
  exact ⟨⟨cnfWFB_eq_true_iff.mp (by decide),
      ⟨M3, fun i => by revert i; decide, fun i₁ i₂ h => by revert i₁ i₂ h; decide⟩,
      ⟨⟨cnfWFB_eq_true_iff.mp (by decide), fun _ => rfl⟩, fun i => by revert i; decide⟩,
      by decide, fun hirr => hirr.2 ⟨1, by decide⟩ (by decide), by decide,
      not_matched_of_hall_witness trap3Step2 (fun i => decide (i.val < 2)) (by decide)⟩,
    ⟨cnfWFB_eq_true_iff.mp (by decide),
      ⟨M2, fun i => by revert i; decide, fun i₁ i₂ h => by revert i₁ i₂ h; decide⟩,
      ⟨⟨cnfWFB_eq_true_iff.mp (by decide), fun _ => rfl⟩, fun i => by revert i; decide⟩,
      by decide, fun hirr => hirr.2 ⟨1, by decide⟩ (by decide), by decide,
      not_matched_of_hall_witness trap2Step2 (fun _ => true) (by decide)⟩⟩

/-- Number of non-prime clauses in `ψ` with respect to Boolean function `f`. -/
def nonPrimeCount {n : Nat} (f : BoolFunc n) (ψ : CNF n) : Nat :=
  ψ.countP (fun c => !decide (IsPrimeImplicate f c))

private theorem countP_eraseIdx_le {α : Type _} (p : α → Bool) :
    ∀ (l : List α) (k : Nat), (l.eraseIdx k).countP p ≤ l.countP p
  | [], _ => Nat.le_refl 0
  | _ :: as, 0 => by simp [List.countP_cons]
  | _ :: as, k + 1 => by
    simp only [List.eraseIdx_cons_succ, List.countP_cons]; have := countP_eraseIdx_le p as k; omega

private theorem countP_set_lt {α : Type _} (p : α → Bool) :
    ∀ (l : List α) (k : Nat) (d : α) (hk : k < l.length), p l[k] = true → p d = false →
      (l.set k d).countP p + 1 = l.countP p
  | [], k, _, hk, _, _ => absurd hk (Nat.not_lt_zero k)
  | _ :: _, 0, _, _, hpk, hpd => by
    simp only [List.set_cons_zero, List.countP_cons, List.getElem_cons_zero] at hpk ⊢
    rw [hpk, hpd]; simp
  | _ :: as, k + 1, d, hk, hpk, hpd => by
    simp only [List.set_cons_succ, List.countP_cons, List.getElem_cons_succ] at hpk ⊢
    have := countP_set_lt p as k d (Nat.lt_of_succ_lt_succ hk) hpk hpd; omega

private theorem mem_eraseIdx_of_ne {α : Type _} :
    ∀ (l : List α) (j k : Nat) (hj : j < l.length), j ≠ k → l[j] ∈ l.eraseIdx k
  | [], j, _, hj, _ => absurd hj (Nat.not_lt_zero j)
  | _ :: _, 0, 0, _, hne => absurd rfl hne
  | _ :: _, 0, _ + 1, _, _ => by simp
  | _ :: _, j + 1, 0, hj, _ => by
    simp only [List.eraseIdx_cons_zero, List.getElem_cons_succ]
    exact List.getElem_mem (Nat.lt_of_succ_lt_succ hj)
  | _ :: as, j + 1, k + 1, hj, hne => by
    simp only [List.eraseIdx_cons_succ, List.getElem_cons_succ, List.mem_cons]
    exact Or.inr (mem_eraseIdx_of_ne as j k (Nat.lt_of_succ_lt_succ hj) (fun h => hne (congrArg Nat.succ h)))

/-- **Repaired Theorem 4.4 (Existence of Prime Irredundant Matched Representation):**
every well-formed matched CNF `φ` has a logically equivalent well-formed CNF `φ'` of at most
`φ.length` clauses that is prime, irredundant, and matched (proved by strong induction on
`nonPrimeCount f ψ + ψ.length` with interleaved redundancy elimination). -/
theorem theorem4_4_prime_irredundant_matched {n : Nat} (φ : CNF n)
    (hwf : φ.WF) (hm : IsMatchedCNF φ) :
    ∃ φ' : CNF n, φ'.WF ∧ cnfEquiv φ' φ ∧ IsPrimeCNF (fun v => φ.eval v) φ' ∧
      IsIrredundantCNF (fun v => φ.eval v) φ' ∧ IsMatchedCNF φ' ∧ φ'.length ≤ φ.length := by
  let f : BoolFunc n := fun v => φ.eval v
  suffices h : ∀ (pot : Nat) (ψ : CNF n), nonPrimeCount f ψ + ψ.length = pot →
      ψ.WF → cnfEquiv ψ φ → IsMatchedCNF ψ → ψ.length ≤ φ.length →
      ∃ φ' : CNF n, φ'.WF ∧ cnfEquiv φ' φ ∧ IsPrimeCNF f φ' ∧ IsIrredundantCNF f φ' ∧
        IsMatchedCNF φ' ∧ φ'.length ≤ φ.length from
    h (nonPrimeCount f φ + φ.length) φ rfl hwf (cnfEquiv_refl φ) hm (Nat.le_refl _)
  intro pot
  refine Nat.strongRecOn pot fun pot ih ψ hpot hψwf hψeq hψm hψlen => ?_
  by_cases hirr : ∀ i : Fin ψ.length, ¬ cnfEquiv (ψ.eraseIdx i.val) ψ
  · by_cases hprime : ∀ i : Fin ψ.length, IsPrimeImplicate f ψ[i.val]
    · exact ⟨ψ, hψwf, hψeq, ⟨hψwf, fun c hc => by
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc; exact hprime ⟨k, hk⟩⟩,
        ⟨⟨hψwf, hψeq⟩, hirr⟩, hψm, hψlen⟩
    · have hex : ∃ idx₀ : Fin ψ.length, ¬ IsPrimeImplicate f ψ[idx₀.val] :=
        Classical.byContradiction fun hnone => hprime fun i =>
          Classical.byContradiction fun hnp => hnone ⟨i, hnp⟩
      obtain ⟨idx₀, hnotp⟩ := hex
      have himp : IsImplicate f ψ[idx₀.val] := ⟨hψwf _ (List.getElem_mem idx₀.isLt),
        fun v hv => cnf_eval_eq_true_iff.mp ((hψeq v).trans hv) _ (List.getElem_mem idx₀.isLt)⟩
      obtain ⟨P, hPp, hPsub⟩ := exists_primeImplicate_subsumes himp
      let φI : Fin ψ.length → HClause n := fun i => ψ[i.val]
      have hφI_eval : ∀ v : BoolVec n, CNF.eval (List.ofFn φI) v = f v := fun v => by
        rw [show List.ofFn φI = ψ from List.ext_getElem (by simp) (fun i _ _ => by simp [φI]), hψeq v]
      have hPp' : IsPrimeImplicate (fun v => CNF.eval (List.ofFn φI) v) P :=
        ⟨⟨hPp.1.1, fun v hv => hPp.1.2 v ((hφI_eval v).symm.trans hv)⟩,
         fun c' hc' hi' => hPp.2 c' hc' ⟨hi'.1, fun v hv => hi'.2 v ((hφI_eval v).trans hv)⟩⟩
      obtain ⟨T, hTv, hTreg, heqvD, _⟩ := lemma2_1_prime_implicate φI (fun i => hψwf _ (List.getElem_mem i.isLt)) hPp'
      let D := T.root φI
      have hused : idx₀ ∈ T.leafIndices := Classical.byContradiction fun hnotin => hirr idx₀ fun v => by
        cases h2 : ψ.eval v
        · cases h1 : CNF.eval (ψ.eraseIdx idx₀.val) v
          · rfl
          · exfalso
            have hD : D.eval v = true := T.sound hTv fun j hj => cnf_eval_eq_true_iff.mp h1 _
              (mem_eraseIdx_of_ne ψ j.val idx₀.val j.isLt (fun he => hnotin (Fin.ext he ▸ hj)))
            have ht : ψ.eval v = true := cnf_eval_eq_true_iff.mpr fun c hc => by
              obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
              by_cases hje : j = idx₀.val
              · subst hje; exact clause_eval_of_subsumes hPsub ((clause_eval_of_eqv heqvD v).symm.trans hD)
              · exact cnf_eval_eq_true_iff.mp h1 _ (mem_eraseIdx_of_ne ψ j idx₀.val hj hje)
            rw [h2] at ht; cases ht
        · exact cnf_eval_eq_true_iff.mpr fun c hc =>
            cnf_eval_eq_true_iff.mp h2 c ((List.eraseIdx_sublist ψ idx₀.val).subset hc)
      have hDp : IsPrimeImplicate f D := isPrimeImplicate_of_eqv (clauseEqv_symm heqvD) (T.root_WF hTv) hPp
      let ψ' : CNF n := ψ.set idx₀.val D
      have hlen' : ψ'.length = ψ.length := List.length_set ..
      have hψ'wf : CNF.WF ψ' := fun c hc => by
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
        by_cases hki : k = idx₀.val
        · rw [List.getElem_set]; simp [hki]; exact T.root_WF hTv
        · rw [List.getElem_set_ne (Ne.symm hki)]; exact hψwf _ (List.getElem_mem (hlen' ▸ hk))
      have hψ'eq : cnfEquiv ψ' ψ := fun v => by
        cases h2 : ψ.eval v
        · cases h1 : CNF.eval ψ' v
          · rfl
          · exfalso
            have hm := cnf_eval_eq_true_iff.mp h1 ψ'[idx₀.val] (List.getElem_mem (hlen'.symm ▸ idx₀.isLt))
            have hD : D.eval v = true := by rw [List.getElem_set] at hm; simp at hm; exact hm
            have ht : ψ.eval v = true := cnf_eval_eq_true_iff.mpr fun c hc => by
              obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
              by_cases hki : k = idx₀.val
              · subst hki; exact clause_eval_of_subsumes hPsub ((clause_eval_of_eqv heqvD v).symm.trans hD)
              · have hm' := cnf_eval_eq_true_iff.mp h1 ψ'[k] (List.getElem_mem (hlen'.symm ▸ hk))
                rwa [List.getElem_set_ne (Ne.symm hki)] at hm'
            rw [h2] at ht; cases ht
        · exact cnf_eval_eq_true_iff.mpr fun c hc => by
            obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
            by_cases hki : k = idx₀.val
            · rw [List.getElem_set]; simp [hki]; exact hDp.1.2 v ((hψeq v).symm.trans h2)
            · rw [List.getElem_set_ne (Ne.symm hki)]
              exact cnf_eval_eq_true_iff.mp h2 _ (List.getElem_mem (hlen' ▸ hk))
      have hψ'm := lemma4_3_replace_cnf_matching ψ T (clauseVars P) hTv hTreg hused hψm
      have hnp_lt : nonPrimeCount f ψ' + 1 = nonPrimeCount f ψ :=
        countP_set_lt (fun c => !decide (IsPrimeImplicate f c)) ψ idx₀.val D idx₀.isLt
          (by simp [hnotp]) (by simp [hDp])
      exact ih (nonPrimeCount f ψ' + ψ'.length) (by omega) ψ' rfl hψ'wf
        (cnfEquiv_trans hψ'eq hψeq) hψ'm (hlen' ▸ hψlen)
  · have hex : ∃ i : Fin ψ.length, cnfEquiv (ψ.eraseIdx i.val) ψ :=
      Classical.byContradiction fun hnone => hirr fun i heq => hnone ⟨i, heq⟩
    obtain ⟨i, heqv_drop⟩ := hex
    let ψ' : CNF n := ψ.eraseIdx i.val
    have hψ'wf : CNF.WF ψ' := fun c hc => hψwf c ((List.eraseIdx_sublist ψ i.val).subset hc)
    have hψ'm : IsMatchedCNF ψ' := isMatchedCNF_eraseIdx i.val hψm
    have hlen_lt : ψ'.length < ψ.length := by
      dsimp only [ψ']; rw [List.length_eraseIdx_of_lt i.isLt]; exact Nat.sub_lt i.pos Nat.zero_lt_one
    have hnp_le : nonPrimeCount f ψ' ≤ nonPrimeCount f ψ :=
      countP_eraseIdx_le (fun c => !decide (IsPrimeImplicate f c)) ψ i.val
    exact ih (nonPrimeCount f ψ' + ψ'.length) (by omega) ψ' rfl hψ'wf
      (cnfEquiv_trans heqv_drop hψeq) hψ'm (Nat.le_trans (Nat.le_of_lt hlen_lt) hψlen)


/-! ## Section 2: Clause-Minimum Matched Formula Theorem (`§5`) -/

private theorem countFin_or_le' {n : Nat} (p q : Fin n → Bool) :
    countFin (fun i => p i || q i) ≤ countFin p + countFin q := by
  dsimp only [countFin]
  induction (List.finRange n) with
  | nil => simp
  | cons a _ ih => simp only [List.countP_cons]; cases p a <;> cases q a <;> simp <;> omega

private theorem countFin_or_disj' {n : Nat} {p q : Fin n → Bool}
    (hdisj : ∀ i : Fin n, p i = true → q i = false) :
    countFin (fun i => p i || q i) = countFin p + countFin q := by
  suffices h : ∀ l : List (Fin n), (∀ i ∈ l, p i = true → q i = false) →
      l.countP (fun i => p i || q i) = l.countP p + l.countP q from
    h (List.finRange n) (fun i _ => hdisj i)
  intro l hl
  induction l with
  | nil => simp
  | cons a _ ih =>
    simp only [List.countP_cons]
    have has := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
    cases hp : p a
    · cases q a <;> simp [has] <;> omega
    · rw [hl a (List.mem_cons_self ..) hp]; simp [has]; omega

private theorem nodup_map_inj' {α β : Type _} {f : α → β} (hf : Function.Injective f) :
    ∀ {l : List α}, l.Nodup → (l.map f).Nodup
  | [], _ => List.nodup_nil
  | _ :: _, hl => by
    obtain ⟨ha, has⟩ := List.nodup_cons.mp hl
    refine List.nodup_cons.mpr ⟨fun hm => ?_, nodup_map_inj' hf has⟩
    obtain ⟨_, hb, heq⟩ := List.mem_map.mp hm
    exact ha (hf heq ▸ hb)

private theorem countFin_eq_of_image' {k m : Nat} {f : Fin k → Fin m} (hf : Function.Injective f)
    (T : Fin k → Bool) :
    countFin T = countFin (fun i => (List.finRange k).any (fun a => T a && decide (f a = i))) := by
  let S : Fin m → Bool := fun i => (List.finRange k).any (fun a => T a && decide (f a = i))
  change countFin T = countFin S
  let L₁ := ((List.finRange k).filter T).map f
  let L₂ := (List.finRange m).filter S
  have h1 := nodup_length_le_of_subset (nodup_map_inj' hf ((List.nodup_finRange k).filter T))
    (l₂ := L₂) fun i hi => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hi
      exact List.mem_filter.mpr ⟨List.mem_finRange (f a),
        List.any_eq_true.mpr ⟨a, List.mem_finRange a, by simp [(List.mem_filter.mp ha).2]⟩⟩
  have h2 := nodup_length_le_of_subset ((List.nodup_finRange m).filter S) (l₂ := L₁) fun i hi => by
    obtain ⟨a, _, ha⟩ := List.any_eq_true.mp (List.mem_filter.mp hi).2
    rw [Bool.and_eq_true, decide_eq_true_eq] at ha
    exact List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨List.mem_finRange a, ha.1⟩, ha.2⟩
  dsimp only [countFin, L₁, L₂] at h1 h2 ⊢
  rw [List.countP_eq_length_filter, List.countP_eq_length_filter, List.length_map] at *
  omega

/-- **Maximal Hall Violator Decomposition:** if `adj : Fin m → Fin n → Bool` has no left-saturating
matching, there exists a violating left subset `S_X` (`|nbr adj S_X| < |S_X|`) together with an
injective enumeration `idx₂ : Fin k₂ → Fin m` of the complement `!S_X` and a matching `M_Y` of
`!S_X` into `Y = !nbr adj S_X`. -/
theorem exists_max_hall_violator {m n : Nat} (adj : Fin m → Fin n → Bool)
    (hfail : ¬ ∃ M : Fin m → Fin n, IsBipMatching adj M) :
    ∃ (S_X : Fin m → Bool), countFin (nbr adj S_X) < countFin S_X ∧
      ∃ (k₂ : Nat) (idx₂ : Fin k₂ → Fin m), Function.Injective idx₂ ∧
        (∀ i : Fin m, S_X i = false ↔ ∃ b : Fin k₂, idx₂ b = i) ∧
        ∃ M_Y : Fin k₂ → Fin n, IsBipMatching (fun b j => !nbr adj S_X j && adj (idx₂ b) j) M_Y := by
  have hex0 : ∃ S : Fin m → Bool, countFin (nbr adj S) < countFin S :=
    Classical.byContradiction fun hnone => hfail ((theorem2_11_hall adj).mpr fun S =>
      Classical.byContradiction fun hlt => hnone ⟨S, Nat.lt_of_not_le hlt⟩)
  have hmax : ∃ S_X : Fin m → Bool, countFin (nbr adj S_X) < countFin S_X ∧
      ∀ S' : Fin m → Bool, countFin S_X < countFin S' → countFin S' ≤ countFin (nbr adj S') := by
    suffices h : ∀ (k : Nat) (S : Fin m → Bool), m - countFin S = k → countFin (nbr adj S) < countFin S →
        ∃ S_X : Fin m → Bool, countFin (nbr adj S_X) < countFin S_X ∧
          ∀ S' : Fin m → Bool, countFin S_X < countFin S' → countFin S' ≤ countFin (nbr adj S') from
      by obtain ⟨S₀, hS0⟩ := hex0; exact h (m - countFin S₀) S₀ rfl hS0
    intro k
    refine Nat.strongRecOn k fun k ih S hk hviol => ?_
    by_cases hm : ∀ S' : Fin m → Bool, countFin S < countFin S' → countFin S' ≤ countFin (nbr adj S')
    · exact ⟨S, hviol, hm⟩
    · have hex' : ∃ S' : Fin m → Bool, countFin S < countFin S' ∧ countFin (nbr adj S') < countFin S' :=
        Classical.byContradiction fun hnone => hm fun S' hlt =>
          Classical.byContradiction fun hnot => hnone ⟨S', hlt, Nat.lt_of_not_le hnot⟩
      obtain ⟨S', hlt, hviol'⟩ := hex'
      have hle := countFin_le S'
      exact ih (m - countFin S') (by omega) S' rfl hviol'
  obtain ⟨S_X, hviol, hmax_viol⟩ := hmax
  let L₂ := (List.finRange m).filter (fun i => !S_X i)
  let k₂ := L₂.length
  let idx₂ : Fin k₂ → Fin m := fun b => L₂[b.val]
  have hnd2 : L₂.Nodup := (List.nodup_finRange m).filter _
  have hinj2 : Function.Injective idx₂ := fun b₁ b₂ heq => by
    rcases Nat.lt_trichotomy b₁.val b₂.val with h | h | h
    · exact absurd heq ((List.pairwise_iff_getElem.mp hnd2) b₁.val b₂.val b₁.isLt b₂.isLt h)
    · exact Fin.ext h
    · exact absurd heq.symm ((List.pairwise_iff_getElem.mp hnd2) b₂.val b₁.val b₂.isLt b₁.isLt h)
  have hS2 : ∀ i : Fin m, S_X i = false ↔ ∃ b : Fin k₂, idx₂ b = i := fun i => by
    constructor
    · intro hf
      have hm : i ∈ L₂ := List.mem_filter.mpr ⟨List.mem_finRange i, by simp [hf]⟩
      obtain ⟨b, hb, heq⟩ := List.mem_iff_getElem.mp hm
      exact ⟨⟨b, hb⟩, heq⟩
    · rintro ⟨b, rfl⟩
      have hm := (List.mem_filter.mp (List.getElem_mem b.isLt)).2
      cases hs : S_X L₂[b.val] <;> simp [hs] at hm ⊢
  let X := nbr adj S_X
  let adj_Y : Fin k₂ → Fin n → Bool := fun b j => !X j && adj (idx₂ b) j
  have hHall_Y : ∀ T : Fin k₂ → Bool, countFin T ≤ countFin (nbr adj_Y T) := fun T => by
    cases hT : countFin T with
    | zero => omega
    | succ _ =>
      let S₂ : Fin m → Bool := fun i => (List.finRange k₂).any (fun b => T b && decide (idx₂ b = i))
      have hdisj : ∀ i : Fin m, S_X i = true → S₂ i = false := fun i hSi => by
        cases h2i : S₂ i
        · rfl
        · obtain ⟨b, _, hb⟩ := List.any_eq_true.mp h2i
          rw [Bool.and_eq_true, decide_eq_true_eq] at hb
          have hf : S_X (idx₂ b) = false := (hS2 (idx₂ b)).mpr ⟨b, rfl⟩
          rw [hb.2, hSi] at hf; cases hf
      let S' : Fin m → Bool := fun i => S_X i || S₂ i
      have hsumS : countFin S' = countFin S_X + countFin S₂ := countFin_or_disj' hdisj
      have hc2 : countFin T = countFin S₂ := countFin_eq_of_image' hinj2 T
      have hmax_le := hmax_viol S' (by omega)
      have hnbr_sub : ∀ j : Fin n, nbr adj S' j = true → (X j || nbr adj_Y T j) = true := fun j hj => by
        obtain ⟨i, hi, hadji⟩ := nbr_eq_true_iff.mp hj
        rw [Bool.or_eq_true] at hi ⊢
        rcases hi with hXi | h2i
        · exact Or.inl (nbr_eq_true_iff.mpr ⟨i, hXi, hadji⟩)
        · cases hXj : X j
          · obtain ⟨b, _, hb⟩ := List.any_eq_true.mp h2i
            rw [Bool.and_eq_true, decide_eq_true_eq] at hb
            exact Or.inr (nbr_eq_true_iff.mpr
              ⟨b, hb.1, by dsimp only [adj_Y]; rw [hXj]; simpa [hb.2] using hadji⟩)
          · exact Or.inl rfl
      have hle1 := countFin_mono hnbr_sub
      have hle2 := countFin_or_le' X (nbr adj_Y T)
      have hviol' : countFin X < countFin S_X := hviol
      omega
  obtain ⟨M_Y, hMY⟩ := (theorem2_11_hall adj_Y).mpr hHall_Y
  exact ⟨S_X, hviol, k₂, idx₂, hinj2, hS2, M_Y, hMY⟩

private theorem list_filter_length_eq_countFin {n : Nat} {φ : CNF n} (p : HClause n → Bool) :
    (φ.filter p).length = countFin (fun i : Fin φ.length => p φ[i.val]) := by
  rw [← List.countP_eq_length_filter]
  dsimp only [countFin]
  induction φ with
  | nil => simp [List.finRange]
  | cons c cs ih =>
    simp only [List.countP_cons, List.length_cons, List.finRange_succ, List.countP_map]
    rw [show ((fun i : Fin (cs.length + 1) => p (c :: cs)[i.val]) ∘ Fin.succ) =
        (fun x : Fin cs.length => p cs[x.val]) from rfl, ← ih,
      show (c :: cs)[(0 : Fin (cs.length + 1)).val] = c from rfl]

private theorem satClause_exists_dom_var {n : Nat} {t : PartialAssign n} {c : HClause n}
    (hs : t.satClause c = true) : ∃ j : Fin n, t.dom j = true ∧ clauseHasVar c j = true := by
  dsimp only [PartialAssign.satClause] at hs
  rw [Bool.or_eq_true, List.any_eq_true, List.any_eq_true] at hs
  rcases hs with ⟨j, hj, htj⟩ | ⟨j, hj, htj⟩
  · have heq : t j = some true := by simpa using htj
    exact ⟨j, by simp [PartialAssign.dom, heq], clauseHasVar_eq_true_iff.mpr (Or.inl hj)⟩
  · have heq : t j = some false := by simpa using htj
    exact ⟨j, by simp [PartialAssign.dom, heq], clauseHasVar_eq_true_iff.mpr (Or.inr hj)⟩

/-- **Flagship Theorem 5.1 (Every Clause-Minimum Representation of a Matched Function Is Matched):**
if Boolean function `f` is represented by a well-formed matched CNF `φ` and `ψ` is any
clause-minimum CNF representation of `f`, then `ψ` is matched (proved directly via `Theorem 4.4`,
`Corollary 2.9`, `exists_max_hall_violator`, and repaired `Lemma 2.10` without requiring `ψ ⊆ I(f)`). -/
theorem theorem5_1_clause_minimum_matched {n : Nat} {φ ψ : CNF n}
    (hφ_wf : φ.WF) (hφ_m : IsMatchedCNF φ) (hψ_min : IsClauseMinimumCNF (fun v => φ.eval v) ψ) :
    IsMatchedCNF ψ := by
  refine Classical.byContradiction fun hψ_nm => ?_
  obtain ⟨φ', hφ'wf, hφ'eq, hφ'p, _, hφ'm, _⟩ := theorem4_4_prime_irredundant_matched φ hφ_wf hφ_m
  let ψI : Fin ψ.length → HClause n := fun i => ψ[i.val]
  obtain ⟨S_X, hviol, k₂, idx₂, _, hS2, M_Y, hMY⟩ := exists_max_hall_violator (icnfAdj ψI) hψ_nm
  let X : Fin n → Bool := nbr (icnfAdj ψI) S_X
  let t : PartialAssign n := fun j =>
    if X j then none
    else match (List.finRange k₂).find? (fun b => decide (M_Y b = j)) with
      | some b => some ((ψI (idx₂ b)).pos.contains j)
      | none => some false
  have hdom_iff : ∀ j : Fin n, t.dom j = true ↔ X j = false := fun j => by
    dsimp only [PartialAssign.dom, t]
    cases X j <;> simp
    cases (List.find? (fun b => decide (M_Y b = j)) (List.finRange k₂)) <;> rfl
  have hsat_iff : ∀ i : Fin ψ.length, t.satClause (ψI i) = !S_X i := fun i => by
    cases hSi : S_X i
    · obtain ⟨b, rfl⟩ := (hS2 i).mp hSi
      have hMb := hMY.1 b
      simp only [Bool.and_eq_true, Bool.not_eq_true', icnfAdj] at hMb
      have hfind : (List.finRange k₂).find? (fun b' => decide (M_Y b' = M_Y b)) = some b := by
        cases hf : (List.finRange k₂).find? (fun b' => decide (M_Y b' = M_Y b)) with
        | none => exact absurd (List.find?_eq_none.mp hf b (List.mem_finRange b)) (by simp)
        | some b' => rw [hMY.2 (of_decide_eq_true (List.find?_some (p := fun b' => decide (M_Y b' = M_Y b)) hf))]
      have htj : t (M_Y b) = some ((ψI (idx₂ b)).pos.contains (M_Y b)) := by
        have hjX : X (M_Y b) = false := hMb.1
        dsimp only [t]; rw [hjX]; simp [hfind]
      simp only [Bool.not_false, PartialAssign.satClause, Bool.or_eq_true, List.any_eq_true]
      rcases clauseHasVar_eq_true_iff.mp hMb.2 with hp | hn
      · exact Or.inl ⟨M_Y b, hp, by simp [htj, List.contains_eq_mem, hp]⟩
      · have hnp : M_Y b ∉ (ψI (idx₂ b)).pos := fun hp =>
          (hψ_min.1.1 _ (List.getElem_mem (idx₂ b).isLt)).2.2 (M_Y b) hp hn
        exact Or.inr ⟨M_Y b, hn, by simp [htj, List.contains_eq_mem, hnp]⟩
    · simp only [Bool.not_true]
      cases hs : t.satClause (ψI i)
      · rfl
      · obtain ⟨j, hdom, hvar⟩ := satClause_exists_dom_var hs
        have hXf := (hdom_iff j).mp hdom
        have hXt : X j = true := nbr_eq_true_iff.mpr ⟨i, hSi, hvar⟩
        rw [hXf] at hXt; cases hXt
  have haut_ψ : IsAutarky t ψ := fun c hc ⟨j, hdom, hvar⟩ => by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    have hXf := (hdom_iff j).mp hdom
    have hSi_f : S_X ⟨i, hi⟩ = false := by
      cases hSi : S_X ⟨i, hi⟩
      · rfl
      · have hXt : X j = true := nbr_eq_true_iff.mpr ⟨⟨i, hi⟩, hSi, (hvar : icnfAdj ψI ⟨i, hi⟩ j = true)⟩
        rw [hXf] at hXt; cases hXt
    have hsat := hsat_iff ⟨i, hi⟩
    rwa [hSi_f] at hsat
  have haut_φ' : IsAutarky t φ' :=
    corollary2_9_autarky_rep hψ_min.1 haut_ψ (fun c hc => InResClosure.prime (hφ'p.2 c hc))
  have hlen_φ't : (t.applyCNF φ').length ≤ countFin X := by
    obtain ⟨M', hM'⟩ := isMatchedCNF_applyCNF_of_autarky haut_φ' hφ'm
    have hsub : ∀ j ∈ (List.finRange (t.applyCNF φ').length).map M', j ∈ (List.finRange n).filter X := by
      rintro j hj; obtain ⟨k, _, rfl⟩ := List.mem_map.mp hj
      refine List.mem_filter.mpr ⟨List.mem_finRange _, ?_⟩
      cases hXk : X (M' k)
      · have hdisj := PartialAssign.applyCNF_disjoint_dom t φ' (List.getElem_mem k.isLt)
          ((hdom_iff (M' k)).mpr hXk)
        have hvar := hM'.1 k; dsimp only [icnfAdj] at hvar; rw [hdisj] at hvar; cases hvar
      · rfl
    have hle := nodup_length_le_of_subset (nodup_map_inj' hM'.2 (List.nodup_finRange _)) hsub
    dsimp only [countFin] at *; rw [List.length_map, List.length_finRange] at hle
    rwa [List.countP_eq_length_filter]
  have hlen_ψt : (t.applyCNF ψ).length = countFin S_X := by
    rw [applyCNF_eq_filter_of_autarky haut_ψ, list_filter_length_eq_countFin]
    exact countFin_congr fun i => by rw [hsat_iff i]; simp
  let ψ_sat : CNF n := ψ.filter (fun c => t.satClause c)
  let ψ' : CNF n := ψ_sat ++ t.applyCNF φ'
  have hψ'wf : ψ'.WF := fun c hc => (List.mem_append.mp hc).elim
    (fun h1 => hψ_min.1.1 c (List.mem_filter.mp h1).1) (fun h2 => PartialAssign.applyCNF_WF t hφ'wf c h2)
  have hψ'eq : cnfEquiv ψ' ψ := fun v => by
    have heqv_t := applyCNF_equiv_of_autarky ⟨hφ'wf, fun u => hφ'eq u⟩ hψ_min.1 haut_φ' haut_ψ v
    have hsplit : ψ.eval v = (ψ_sat.eval v && (t.applyCNF ψ).eval v) := by
      rw [applyCNF_eq_filter_of_autarky haut_ψ]
      cases hψv : ψ.eval v
      · cases h1 : ψ_sat.eval v <;> cases h2 : CNF.eval (ψ.filter fun c => !t.satClause c) v <;> try rfl
        have ht : ψ.eval v = true := cnf_eval_eq_true_iff.mpr fun c hc => by
          cases hs : t.satClause c
          · exact cnf_eval_eq_true_iff.mp h2 c (List.mem_filter.mpr ⟨hc, by simp [hs]⟩)
          · exact cnf_eval_eq_true_iff.mp h1 c (List.mem_filter.mpr ⟨hc, hs⟩)
        rw [hψv] at ht; cases ht
      · rw [cnf_eval_eq_true_iff.mpr (fun c hc => cnf_eval_eq_true_iff.mp hψv c (List.mem_filter.mp hc).1),
          cnf_eval_eq_true_iff.mpr (fun c hc => cnf_eval_eq_true_iff.mp hψv c (List.mem_filter.mp hc).1)]
        rfl
    have hψ'_eval : ψ'.eval v = (ψ_sat.eval v && (t.applyCNF φ').eval v) := by
      dsimp only [ψ', CNF.eval]; rw [List.all_append]
    rw [hψ'_eval, heqv_t, hsplit]
  have hsum_ψ : ψ_sat.length + (t.applyCNF ψ).length = ψ.length := by
    rw [applyCNF_eq_filter_of_autarky haut_ψ, ← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
    exact countP_add_compl (fun c => t.satClause c) ψ
  have hmin := hψ_min.2 ψ' ⟨hψ'wf, fun v => (hψ'eq v).trans (hψ_min.1.2 v)⟩
  have hviol' : countFin X < countFin S_X := hviol
  dsimp only [ψ'] at hmin; rw [List.length_append] at hmin; omega

private def cor26Phi : CNF 3 :=
  [⟨[⟨0, by decide⟩], []⟩, ⟨[⟨1, by decide⟩, ⟨2, by decide⟩], []⟩]
private def cor26BadClause : HClause 3 := ⟨[⟨1, by decide⟩, ⟨2, by decide⟩], [⟨0, by decide⟩]⟩
private def cor26Psi : CNF 3 := [⟨[⟨0, by decide⟩], []⟩, cor26BadClause]

/-- **Witness `[P2-F5-1]` (`Corollary 2.6` Precondition Refutation for `Theorem 5.1`):**
`ψ = x ∧ (¬x ∨ y ∨ z)` is a clause-minimum (`2`-clause) matched CNF representation of
`f = x ∧ (y ∨ z)`, yet `(¬x ∨ y ∨ z) ∉ I(f)` (demonstrating why `Theorem 5.1` cannot rely on
`Corollary 2.6` and instead uses repaired `Lemma 2.10` directly). -/
theorem theorem5_1_cor26_non_If_witness :
    let f : BoolFunc 3 := fun v => cor26Phi.eval v
    cor26Phi.WF ∧ IsMatchedCNF cor26Phi ∧ cor26Psi.WF ∧ cnfEquiv cor26Psi cor26Phi ∧
    IsClauseMinimumCNF f cor26Psi ∧ IsMatchedCNF cor26Psi ∧ ¬ InResClosure f cor26BadClause := by
  intro f
  have hφ_wf : cor26Phi.WF := cnfWFB_eq_true_iff.mp (by decide)
  have hψ_wf : cor26Psi.WF := cnfWFB_eq_true_iff.mp (by decide)
  have heqv : cnfEquiv cor26Psi cor26Phi := by decide
  have hinj3 : ∀ {m} (f : Fin m → Fin 3), (∀ i₁ i₂, f i₁ = f i₂ → i₁.val = i₂.val) →
      Function.Injective f := fun _ h _ _ he => Fin.ext (h _ _ he)
  have hm_φ : IsMatchedCNF cor26Phi :=
    ⟨fun i => ⟨i.val, by simp [cor26Phi] at *; omega⟩, fun i => by revert i; decide,
      fun _ _ h => Fin.ext (congrArg (fun k : Fin 3 => k.val) h)⟩
  have hm_ψ : IsMatchedCNF cor26Psi :=
    ⟨fun i => ⟨i.val, by simp [cor26Psi] at *; omega⟩, fun i => by revert i; decide,
      fun _ _ h => Fin.ext (congrArg (fun k : Fin 3 => k.val) h)⟩
  have hmin : IsClauseMinimumCNF f cor26Psi := ⟨⟨hψ_wf, heqv⟩, fun γ hγ => by
    cases hlen : γ.length with
    | zero =>
      have h0 := hγ.2 (allZeros 3)
      simp [List.eq_nil_of_length_eq_zero hlen, CNF.eval, f, cor26Phi, allZeros, HClause.eval] at h0
    | succ k => cases k with
      | zero =>
        exfalso; obtain ⟨c, rfl⟩ := List.length_eq_one_iff.mp hlen
        obtain ⟨c', hc', heqc⟩ := exists_mem_allWFClauses_eqv (hγ.1 c (by simp)).2.2
        have hbad : (allWFClauses 3).all (fun d => !decide (cnfEquiv [d] cor26Phi)) = true := by decide
        have hnd := List.all_eq_true.mp hbad c' hc'
        simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hnd
        exact hnd fun v => by
          rw [show CNF.eval [c'] v = c'.eval v by simp [CNF.eval], clause_eval_of_eqv heqc v,
            ← show CNF.eval [c] v = c.eval v by simp [CNF.eval], hγ.2 v]
      | succ _ => simp [cor26Psi]⟩
  have hneg_nil : ∀ c : HClause 3, InResClosure f c → c.neg = [] := fun c hc => by
    induction hc with
    | @prime p hp =>
      obtain ⟨p', hp', heqp⟩ := exists_mem_allWFClauses_eqv hp.1.1.2.2
      have hpp' := isPrimeImplicate_of_eqv (clauseEqv_symm heqp) (allWFClauses_WF hp') hp
      have hchk : (allWFClauses 3).all (fun d => !decide (IsPrimeImplicate f d) || d.neg.isEmpty) =
          true := by decide
      have hpn := List.all_eq_true.mp hchk p' hp'
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hpn
      have hp'nil := List.isEmpty_iff.mp (hpn.elim (fun h => absurd hpp' h) id)
      cases hcn : p.neg with
      | nil => rfl
      | cons a _ => exact absurd (hp'nil ▸ (heqp.2 a).mpr (hcn ▸ List.mem_cons_self ..)) List.not_mem_nil
    | resolve hres _ _ _ ih2 =>
      have hm := hres.2.2.2.1; rw [ih2] at hm; exact absurd hm List.not_mem_nil
    | @eqv _ c₂ heq _ _ ih =>
      cases hcn : c₂.neg with
      | nil => rfl
      | cons a _ => exact absurd (ih ▸ (heq.2 a).mpr (hcn ▸ List.mem_cons_self ..)) List.not_mem_nil
  exact ⟨hφ_wf, hm_φ, hψ_wf, heqv, hmin, hm_ψ, fun hc => by
    have h := hneg_nil cor26BadClause hc; simp [cor26BadClause] at h⟩

private def vec3OfNat (k : Nat) : BoolVec 3 := fun i => Nat.testBit k i.val
private def natOfVec3 (v : BoolVec 3) : Nat :=
  (if v ⟨0, by omega⟩ then 1 else 0) + (if v ⟨1, by omega⟩ then 2 else 0) +
    (if v ⟨2, by omega⟩ then 4 else 0)
private theorem vec3OfNat_natOfVec3 (v : BoolVec 3) : vec3OfNat (natOfVec3 v) = v := by
  funext i; revert v i; decide
private theorem natOfVec3_lt (v : BoolVec 3) : natOfVec3 v < 8 := by revert v; decide

private def bitMaskList : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitMaskList bs

private theorem bitMaskList_lt : ∀ l : List Bool, bitMaskList l < 2 ^ l.length
  | [] => by simp [bitMaskList]
  | b :: bs => by
    have := bitMaskList_lt bs; simp only [bitMaskList, List.length_cons, Nat.pow_succ]
    cases b <;> simp <;> omega

private theorem bitMaskList_testBit : ∀ (l : List Bool) (k : Nat) (hk : k < l.length),
    Nat.testBit (bitMaskList l) k = l[k]
  | [], k, hk => absurd hk (Nat.not_lt_zero k)
  | b :: _, 0, _ => by cases b <;> simp [bitMaskList, Nat.testBit_zero]
  | b :: bs, k + 1, hk => by
    have hdiv : ((if b then 1 else 0) + 2 * bitMaskList bs) / 2 = bitMaskList bs := by
      cases b <;> simp <;> omega
    simpa [bitMaskList, Nat.testBit_succ, hdiv] using
      bitMaskList_testBit bs k (Nat.lt_of_succ_lt_succ hk)

private def bitMask8 (g : Nat → Bool) : Nat := bitMaskList ((List.range 8).map g)

private theorem bitMask8_spec (g : Nat → Bool) :
    bitMask8 g < 256 ∧ ∀ k < 8, Nat.testBit (bitMask8 g) k = g k :=
  ⟨by simpa [bitMask8] using bitMaskList_lt ((List.range 8).map g), fun k hk => by
    have ht := bitMaskList_testBit ((List.range 8).map g) k (by simpa using hk)
    simpa [bitMask8, List.getElem_map, List.getElem_range] using ht⟩

/-- Boolean function on `3` variables encoded by an `8`-bit truth-table mask `tt : Fin 256`. -/
def funcOfMask3 (tt : Fin 256) : BoolFunc 3 := fun v => Nat.testBit tt.val (natOfVec3 v)

/-- Truth-table index `Fin 256` of a `3`-variable Boolean function `f`. -/
def maskOfFunc3 (f : BoolFunc 3) : Fin 256 :=
  ⟨bitMask8 (fun k => f (vec3OfNat k)), (bitMask8_spec _).1⟩

/-- Every `3`-variable Boolean function `f` is equivalent to `funcOfMask3 (maskOfFunc3 f)`. -/
theorem funcEquiv_funcOfMask3 (f : BoolFunc 3) : funcEquiv f (funcOfMask3 (maskOfFunc3 f)) :=
  fun v => by
    dsimp only [funcOfMask3, maskOfFunc3]
    rw [(bitMask8_spec _).2 (natOfVec3 v) (natOfVec3_lt v), vec3OfNat_natOfVec3]

private def clauseMask3 (c : HClause 3) : Nat := bitMask8 (fun k => c.eval (vec3OfNat k))

private def cnfMask3 (φ : CNF 3) : Nat := φ.foldl (fun acc c => acc &&& clauseMask3 c) 255

private theorem cnfMask3_spec (φ : CNF 3) :
    cnfMask3 φ < 256 ∧ ∀ k < 8, Nat.testBit (cnfMask3 φ) k = φ.eval (vec3OfNat k) := by
  have h : ∀ (l : CNF 3) (acc : Nat), acc < 256 → (l.foldl (fun a c => a &&& clauseMask3 c) acc) < 256 ∧
      ∀ k < 8, Nat.testBit (l.foldl (fun a c => a &&& clauseMask3 c) acc) k =
        (Nat.testBit acc k && l.eval (vec3OfNat k)) := by
    intro l; induction l with
    | nil => intro acc hacc; exact ⟨hacc, fun _ _ => by simp [CNF.eval]⟩
    | cons c cs ih =>
      intro acc hacc
      have hc := bitMask8_spec (fun k => c.eval (vec3OfNat k))
      have ihs := ih (acc &&& clauseMask3 c) (Nat.lt_of_le_of_lt Nat.and_le_right hc.1)
      refine ⟨ihs.1, fun k hk => ?_⟩
      rw [List.foldl_cons, ihs.2 k hk, Nat.testBit_and]
      dsimp only [clauseMask3]; rw [hc.2 k hk]; simp [CNF.eval, Bool.and_assoc]
  have hs := h φ 255 (by omega)
  exact ⟨hs.1, fun k hk => by
    have h255 : Nat.testBit 255 k = true :=
      show Nat.testBit (bitMask8 (fun _ => true)) k = true from (bitMask8_spec _).2 k hk
    simpa [cnfMask3, h255] using hs.2 k hk⟩

private def clauses3 : List (HClause 3) := allWFClauses 3
private def allWF3Masks : List Nat := clauses3.map clauseMask3

private theorem natOfVec3_vec3OfNat {k : Nat} (hk : k < 8) : natOfVec3 (vec3OfNat k) = k := by
  match k, hk with
  | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl
  | 4, _ => rfl | 5, _ => rfl | 6, _ => rfl | 7, _ => rfl

private theorem testBit_ge8_of_lt_256 {m k : Nat} (hm : m < 256) (hk : 8 ≤ k) : Nat.testBit m k = false :=
  Nat.testBit_lt_two_pow
    (Nat.lt_of_lt_of_le hm (Nat.le_trans (by decide : 256 ≤ 2 ^ 8) (Nat.pow_le_pow_right (by omega) hk)))

private theorem bitMask8_congr {f g : Nat → Bool} (h : ∀ k < 8, f k = g k) : bitMask8 f = bitMask8 g := by
  apply Nat.eq_of_testBit_eq; intro k
  by_cases hk : k < 8
  · rw [(bitMask8_spec f).2 k hk, (bitMask8_spec g).2 k hk, h k hk]
  · rw [testBit_ge8_of_lt_256 (bitMask8_spec f).1 (by omega), testBit_ge8_of_lt_256 (bitMask8_spec g).1 (by omega)]

private def hasMatch3B (φ : CNF 3) : Bool :=
  let fs : List (Fin 3) := [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩]
  match φ with
  | [] => true
  | [c0] => fs.any (fun j => clauseHasVar c0 j)
  | [c0, c1] => fs.any (fun j0 => clauseHasVar c0 j0 && fs.any (fun j1 => j1 != j0 && clauseHasVar c1 j1))
  | [c0, c1, c2] => fs.any (fun j0 => clauseHasVar c0 j0 &&
      fs.any (fun j1 => j1 != j0 && (clauseHasVar c1 j1 &&
        fs.any (fun j2 => j2 != j0 && (j2 != j1 && clauseHasVar c2 j2)))))
  | _ => false

private theorem hasMatch3B_sound {φ : CNF 3} (h : hasMatch3B φ = true) : IsMatchedCNF φ := by
  rcases φ with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, cs⟩⟩⟩⟩
  · exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  · obtain ⟨j, _, hj⟩ := List.any_eq_true.mp h
    exact ⟨fun _ => j, fun i => by match i with | ⟨0, _⟩ => exact hj, fun i₁ i₂ _ => Fin.ext (by
      have h1 := i₁.isLt; have h2 := i₂.isLt; simp only [List.length_cons, List.length_nil] at h1 h2; omega)⟩
  · obtain ⟨j0, _, h0⟩ := List.any_eq_true.mp h; rw [Bool.and_eq_true] at h0
    obtain ⟨j1, _, h1⟩ := List.any_eq_true.mp h0.2; rw [Bool.and_eq_true, bne_iff_ne] at h1
    refine ⟨fun i => if i.val = 0 then j0 else j1,
      fun i => by match i with | ⟨0, _⟩ => exact h0.1 | ⟨1, _⟩ => exact h1.2, fun i₁ i₂ he => Fin.ext ?_⟩
    rcases i₁ with ⟨a, ha⟩; rcases i₂ with ⟨b, hb⟩; simp only [List.length_cons, List.length_nil] at ha hb
    match a, b with
    | 0, 0 | 1, 1 => rfl | 0, 1 => exact absurd he.symm h1.1 | 1, 0 => exact absurd he h1.1
    | _ + 2, _ | _, _ + 2 => omega
  · obtain ⟨j0, _, h0⟩ := List.any_eq_true.mp h; rw [Bool.and_eq_true] at h0
    obtain ⟨j1, _, h1⟩ := List.any_eq_true.mp h0.2; rw [Bool.and_eq_true, Bool.and_eq_true, bne_iff_ne] at h1
    obtain ⟨j2, _, h2⟩ := List.any_eq_true.mp h1.2.2
    rw [Bool.and_eq_true, Bool.and_eq_true, bne_iff_ne, bne_iff_ne] at h2
    refine ⟨fun i => match i.val with | 0 => j0 | 1 => j1 | _ => j2,
      fun i => by match i with | ⟨0, _⟩ => exact h0.1 | ⟨1, _⟩ => exact h1.2.1 | ⟨2, _⟩ => exact h2.2.2,
      fun i₁ i₂ he => Fin.ext ?_⟩
    rcases i₁ with ⟨a, ha⟩; rcases i₂ with ⟨b, hb⟩; simp only [List.length_cons, List.length_nil] at ha hb
    match a, b with
    | 0, 0 | 1, 1 | 2, 2 => rfl
    | 0, 1 => exact absurd he.symm h1.1 | 0, 2 => exact absurd he.symm h2.1 | 1, 0 => exact absurd he h1.1
    | 1, 2 => exact absurd he.symm h2.2.1 | 2, 0 => exact absurd he h2.1 | 2, 1 => exact absurd he h2.2.1
    | _ + 3, _ | _, _ + 3 => omega
  · simp [hasMatch3B] at h

private def bad10Fin : List (Fin 256) :=
  [22, 41, 73, 97, 104, 105, 134, 146, 148, 150].map (fun k => ⟨k % 256, Nat.mod_lt _ (Nat.succ_pos 255)⟩)

private def minSizeGe4B (tt : Nat) : Bool :=
  let imps := allWF3Masks.filter (fun m => (m &&& tt) == tt)
  (tt != 255) && imps.all (fun m1 => (m1 != tt) && imps.all (fun m2 => ((m1 &&& m2) != tt) &&
    imps.all (fun m3 => (((m1 &&& m2) &&& m3) != tt))))

private theorem cnfMask3_eq_of_rep {φ : CNF 3} {tt : Fin 256}
    (hrep : ∀ v : BoolVec 3, φ.eval v = funcOfMask3 tt v) : cnfMask3 φ = tt.val := by
  apply Nat.eq_of_testBit_eq; intro k
  by_cases hk : k < 8
  · rw [(cnfMask3_spec φ).2 k hk, hrep (vec3OfNat k)]; dsimp only [funcOfMask3]; rw [natOfVec3_vec3OfNat hk]
  · rw [testBit_ge8_of_lt_256 (cnfMask3_spec φ).1 (by omega), testBit_ge8_of_lt_256 tt.isLt (by omega)]

private theorem minSizeGe4B_sound {tt : Fin 256} (hmin : minSizeGe4B tt.val = true)
    {φ : CNF 3} (hwf : φ.WF) (hrep : ∀ v : BoolVec 3, φ.eval v = funcOfMask3 tt v) : ¬ φ.length ≤ 3 := by
  intro hlen
  dsimp only [minSizeGe4B] at hmin; rw [Bool.and_eq_true, bne_iff_ne] at hmin
  obtain ⟨h255, himps⟩ := hmin
  have imp_mem : ∀ c ∈ φ, ∃ m ∈ allWF3Masks.filter (fun m => (m &&& tt.val) == tt.val),
      clauseMask3 c = m := fun c hc => by
    obtain ⟨c', hc', heqc⟩ := exists_mem_allWFClauses_eqv (hwf c hc).2.2
    have hcm := bitMask8_congr fun k _ => (clause_eval_of_eqv heqc (vec3OfNat k)).symm
    have himp : (clauseMask3 c' &&& tt.val) = tt.val := by
      apply Nat.eq_of_testBit_eq; intro k
      by_cases hk : k < 8
      · rw [Nat.testBit_and]; cases htk : Nat.testBit tt.val k
        · simp
        · have hf : funcOfMask3 tt (vec3OfNat k) = true := by
            dsimp only [funcOfMask3]; rw [natOfVec3_vec3OfNat hk]; exact htk
          have hc'e := (clause_eval_of_eqv heqc (vec3OfNat k)).trans
            (cnf_eval_eq_true_iff.mp ((hrep (vec3OfNat k)).trans hf) c hc)
          dsimp only [clauseMask3]; rw [(bitMask8_spec _).2 k hk, hc'e]; simp
      · rw [Nat.testBit_and, testBit_ge8_of_lt_256 (k := k) tt.isLt (by omega), Bool.and_false]
    exact ⟨clauseMask3 c', List.mem_filter.mpr ⟨List.mem_map.mpr ⟨c', hc', rfl⟩, beq_iff_eq.mpr himp⟩, hcm⟩
  have h255_and : ∀ m < 256, 255 &&& m = m := fun m hm => by
    apply Nat.eq_of_testBit_eq; intro k
    by_cases hk : k < 8
    · have h1 : Nat.testBit 255 k = true :=
        show Nat.testBit (bitMask8 (fun _ => true)) k = true from (bitMask8_spec _).2 k hk
      simp [Nat.testBit_and, h1]
    · rw [Nat.testBit_and, testBit_ge8_of_lt_256 (k := k) hm (by omega), Bool.and_false]
  have hmask := cnfMask3_eq_of_rep hrep
  rcases φ with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, cs⟩⟩⟩⟩
  · exact h255 hmask.symm
  · obtain ⟨m1, hm1, hm1e⟩ := imp_mem c0 (by simp)
    have h1 := List.all_eq_true.mp himps m1 hm1; rw [Bool.and_eq_true, bne_iff_ne] at h1
    have hcm : cnfMask3 [c0] = m1 := by
      dsimp only [cnfMask3]; rw [List.foldl_cons, List.foldl_nil, h255_and (clauseMask3 c0) (bitMask8_spec _).1, hm1e]
    exact h1.1 (hcm.symm.trans hmask)
  · obtain ⟨m1, hm1, hm1e⟩ := imp_mem c0 (by simp); obtain ⟨m2, hm2, hm2e⟩ := imp_mem c1 (by simp)
    have h1 := List.all_eq_true.mp himps m1 hm1; rw [Bool.and_eq_true] at h1
    have h2 := List.all_eq_true.mp h1.2 m2 hm2; rw [Bool.and_eq_true, bne_iff_ne] at h2
    have hcm : cnfMask3 [c0, c1] = m1 &&& m2 := by
      dsimp only [cnfMask3]
      rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, h255_and (clauseMask3 c0) (bitMask8_spec _).1, hm1e, hm2e]
    exact h2.1 (hcm.symm.trans hmask)
  · obtain ⟨m1, hm1, hm1e⟩ := imp_mem c0 (by simp); obtain ⟨m2, hm2, hm2e⟩ := imp_mem c1 (by simp)
    obtain ⟨m3, hm3, hm3e⟩ := imp_mem c2 (by simp)
    have h1 := List.all_eq_true.mp himps m1 hm1; rw [Bool.and_eq_true] at h1
    have h2 := List.all_eq_true.mp h1.2 m2 hm2; rw [Bool.and_eq_true] at h2
    have h3 := List.all_eq_true.mp h2.2 m3 hm3; rw [bne_iff_ne] at h3
    have hcm : cnfMask3 [c0, c1, c2] = (m1 &&& m2) &&& m3 := by
      dsimp only [cnfMask3]
      rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil,
          h255_and (clauseMask3 c0) (bitMask8_spec _).1, hm1e, hm2e, hm3e]
    exact h3 (hcm.symm.trans hmask)
  · simp at hlen

private def pk0 : List Nat := [3656193, 3655938, 5549571, 3634692, 5548549, 3671046, 5550087, 3634440, 3664137,
  5548298, 5549835, 5548812, 5549325, 5549070, 5617167, 1849872, 5462545, 4087314, 5563923, 4903444, 5591573, 4962327,
  4889880, 4065561, 4087578, 5564187, 4904220, 5592349, 4963614, 5596191, 1849632, 3893793, 5462306]
private def pk1 : List Nat := [5556771, 4896804, 3894309, 3871782, 5557287, 4903208, 5591338, 4954923, 4903980,
  4956717, 5592110, 5595951, 5485104, 5499441, 5492274, 5614131, 4905012, 5593909, 4912182, 5593143, 4904760, 4919097,
  5593658, 5592891, 5594172, 5594685, 5594430, 5618751, 1828416, 4322881, 4122690, 4324419, 5441092, 5570117]
private def pk2 : List Nat := [4072518, 5571655, 4086600, 4086858, 4362315, 5563212, 4359501, 5563470, 5574735,
  5484112, 5527121, 4087890, 5566291, 5505620, 5613141, 4109398, 5564503, 4087128, 4130137, 5565018, 5566555, 5565532,
  5563741, 5565790, 5617759, 1864800, 2065506, 4525155, 2266212, 4496485, 5477478, 5578855]
private def pk3 : List Nat := [5291114, 5380203, 5305452, 5379693, 5606510, 5611119, 5485680, 3091569, 5492850,
  5528691, 5507188, 5500021, 5514358, 5614711, 5307000, 5336697, 5608058, 5609595, 5608572, 5609085, 5608830, 5619327,
  1828224, 3922305, 4322690, 4324227, 3893124, 3893637, 4355463, 5440904, 3864969, 5569930, 5571467]
private def pk4 : List Nat := [5556108, 5556621, 4352142, 5574543, 1857936, 2259345, 4725651, 5097877, 5186967,
  2058648, 5470617, 4689818, 5585819, 5105052, 5599645, 5185950, 5604255, 5483936, 3894177, 5526946, 5559203, 3893412,
  5558181, 3936422, 5559719, 5505448, 3915689, 5612970, 5557163, 5558444, 5558957, 5556398]
private def pk5 : List Nat := [5617583, 5485488, 5499825, 3084210, 5528499, 5106612, 5601205, 5142966, 5602743,
  5507000, 5521337, 5492666, 5614523, 5601468, 5601981, 5601726, 5619135, 5484480, 4323777, 4323522, 5573571, 5498820,
  5572549, 4337862, 5574087, 5491656, 4330953, 5572298, 5573835, 5613516, 5571021, 5570766, 5618127, 5485008, 5528017]
private def pk6 : List Nat := [4726482, 5587923, 2488788, 5499349, 4741590, 5588439, 5492184, 5535193, 5586650,
  5588187, 5506524, 5614045, 5587422, 5618655, 5484768, 4526049, 5527778, 5580771, 5499108, 5579749, 5542118, 5581287,
  2481384, 4533993, 5491946]
private def pk7 : List Nat := [5581035, 5506284, 5580525, 5613806, 5618415, 5615088, 5529585, 5529330, 5616627,
  5508084, 5615605, 5544438, 5617143, 5507832, 5537529, 5615354, 5616891, 5615868, 5616381, 5616126, 5619711]

private def packed245 : List Nat := pk0 ++ (pk1 ++ (pk2 ++ (pk3 ++ (pk4 ++ (pk5 ++ (pk6 ++ pk7))))))

private def clauseAt3 (idx : Nat) : CNF 3 := match clauses3[idx]? with | some c => [c] | none => []

private def decodeWitness3 (code : Nat) : Fin 256 × CNF 3 :=
  let r0 := code / 256; let r1 := r0 / 28
  (⟨code % 256, Nat.mod_lt _ (Nat.succ_pos 255)⟩, clauseAt3 (r0 % 28) ++ clauseAt3 (r1 % 28) ++ clauseAt3 (r1 / 28))

private def strictIncRange (lo hi : Nat) : List Nat → Bool
  | [] => true
  | a :: xs => decide (lo ≤ a) && decide (a < hi) && strictIncRange (a + 1) hi xs

private theorem strictIncRange_lt : ∀ {lo hi : Nat} {l : List Nat},
    strictIncRange lo hi l = true → l.Nodup ∧ ∀ x ∈ l, lo ≤ x ∧ x < hi
  | _, _, [], _ => ⟨List.nodup_nil, fun _ hx => nomatch hx⟩
  | lo, hi, a :: xs, h => by
    rw [strictIncRange, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
    have ih := strictIncRange_lt h.2
    refine ⟨List.nodup_cons.mpr ⟨fun hm => by have := (ih.2 a hm).1; omega, ih.1⟩, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hm; exact h.1; have := ih.2 x hm; omega

private theorem nodup_of_map {α β : Type _} (f : α → β) : ∀ {l : List α}, (l.map f).Nodup → l.Nodup
  | [], _ => List.nodup_nil
  | a :: _, h => let ⟨ha, has⟩ := List.nodup_cons.mp h
    List.nodup_cons.mpr ⟨fun hm => ha (List.mem_map.mpr ⟨a, hm, rfl⟩), nodup_of_map f has⟩

private def tts245 : List (Fin 256) := packed245.map (fun c => (decodeWitness3 c).1)

private def checkChunk (lo hi len : Nat) (c : List Nat) : Bool :=
  strictIncRange lo hi (c.map (· % 256)) && (c.length == len) && c.all (fun code =>
    let (tt, φ) := decodeWitness3 code
    (tt.val != 0) && !bad10Fin.contains tt && cnfWFB φ && (cnfMask3 φ == tt.val) && hasMatch3B φ)

private def ChunkOK (lo hi len : Nat) (c : List Nat) : Prop :=
  c.length = len ∧ (c.map (· % 256)).Nodup ∧ (∀ x ∈ c, lo ≤ x % 256 ∧ x % 256 < hi) ∧
  (∀ code ∈ c, let (tt, φ) := decodeWitness3 code
    tt.val ≠ 0 ∧ bad10Fin.contains tt = false ∧ φ.WF ∧ cnfMask3 φ = tt.val ∧ hasMatch3B φ = true)

private theorem checkChunk_ok {lo hi len : Nat} {c : List Nat} (h : checkChunk lo hi len c = true) :
    ChunkOK lo hi len c := by
  rw [checkChunk, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  have hr := strictIncRange_lt h.1.1
  refine ⟨h.1.2, hr.1, fun x hx => hr.2 (x % 256) (List.mem_map.mpr ⟨x, hx, rfl⟩), fun code hc => ?_⟩
  have hok := List.all_eq_true.mp h.2 code hc
  simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true', cnfWFB_eq_true_iff, beq_iff_eq] at hok
  exact ⟨hok.1.1.1.1, hok.1.1.1.2, hok.1.1.2, hok.1.2, hok.2⟩

private theorem chunkOK_append {lo mid hi l1 l2 : Nat} {xs ys : List Nat}
    (hx : ChunkOK lo mid l1 xs) (hy : ChunkOK mid hi l2 ys) (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    ChunkOK lo hi (l1 + l2) (xs ++ ys) := by
  refine ⟨by rw [List.length_append, hx.1, hy.1], ?_, fun x hm => ?_, fun c hm => ?_⟩
  · rw [List.map_append, List.nodup_append]
    refine ⟨hx.2.1, hy.2.1, fun a ha b hb heq => ?_⟩
    obtain ⟨x, hxm, rfl⟩ := List.mem_map.mp ha; obtain ⟨y, hym, hye⟩ := List.mem_map.mp hb
    have hxb := (hx.2.2.1 x hxm).2; have hyb := (hy.2.2.1 y hym).1; omega
  · rcases List.mem_append.mp hm with h | h
    · have := hx.2.2.1 x h; omega
    · have := hy.2.2.1 x h; omega
  · exact (List.mem_append.mp hm).elim (hx.2.2.2 c) (hy.2.2.2 c)

private theorem countFin_singleton256 (a : Fin 256) : countFin (fun x : Fin 256 => decide (x = a)) = 1 := by
  have hcg : countFin (fun x : Fin 256 => decide (x = a)) = countFin (fun x : Fin 256 => [a].contains x) :=
    countFin_congr fun x => by
      cases h : [a].contains x
      · exact decide_eq_false (fun heq => by subst heq; simp at h)
      · have hxeq : x = a := by simpa using contains_true_iff_mem.mp h
        subst hxeq; exact decide_eq_true rfl
  rw [hcg]; exact countFin_contains_nodup (List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩)

/-- **Exhaustive `3`-Variable Machine Proof-Check (`256` Functions):**
classifies all `256` Boolean functions on `3` variables (`245` matched + `1` unsatisfiable +
`10` with minimum CNF size `4`), certifies that none of the `1` unsatisfiable or `10`
`min_size = 4` functions has a matched representation, and applies
`theorem5_1_clause_minimum_matched` to every one of the `245` matched functions. -/
theorem exhaustive_3var_matched_min_check :
    countFin (fun tt : Fin 256 => decide (tt.val ≠ 0) && !bad10Fin.contains tt) = 245 ∧
    countFin (fun tt : Fin 256 => bad10Fin.contains tt) = 10 ∧
    (∀ f : BoolFunc 3, ∃ tt : Fin 256, funcEquiv f (funcOfMask3 tt)) ∧
    (∀ tt : Fin 256, tt.val ≠ 0 → bad10Fin.contains tt = false →
      ∃ φ : CNF 3, cnfRep φ (funcOfMask3 tt) ∧ IsMatchedCNF φ ∧
        ∀ ψ : CNF 3, IsClauseMinimumCNF (funcOfMask3 tt) ψ → IsMatchedCNF ψ) ∧
    (∀ tt : Fin 256, (tt.val = 0 ∨ bad10Fin.contains tt = true) →
      ¬ ∃ φ : CNF 3, cnfRep φ (funcOfMask3 tt) ∧ IsMatchedCNF φ) := by
  have hbad_nd : bad10Fin.Nodup := by decide
  have hbad_min : bad10Fin.all (fun t => minSizeGe4B t.val) = true := by decide
  have h_all : ChunkOK 0 256 245 packed245 :=
    let c57 := chunkOK_append (checkChunk_ok (by decide : checkChunk 175 210 35 pk5 = true))
      (chunkOK_append (checkChunk_ok (by decide : checkChunk 210 235 25 pk6 = true))
        (checkChunk_ok (by decide : checkChunk 235 256 21 pk7 = true)) (by decide) (by decide)) (by decide) (by decide)
    let c37 := chunkOK_append (checkChunk_ok (by decide : checkChunk 105 140 33 pk3 = true))
      (chunkOK_append (checkChunk_ok (by decide : checkChunk 140 175 32 pk4 = true)) c57
        (by decide) (by decide)) (by decide) (by decide)
    let c17 := chunkOK_append (checkChunk_ok (by decide : checkChunk 35 70 34 pk1 = true))
      (chunkOK_append (checkChunk_ok (by decide : checkChunk 70 105 32 pk2 = true)) c37
        (by decide) (by decide)) (by decide) (by decide)
    chunkOK_append (checkChunk_ok (by decide : checkChunk 0 35 33 pk0 = true)) c17 (by decide) (by decide)
  have h10 : countFin (fun tt : Fin 256 => bad10Fin.contains tt) = 10 := countFin_contains_nodup hbad_nd
  have h0 : countFin (fun tt : Fin 256 => decide (tt.val = 0)) = 1 := by
    let z : Fin 256 := ⟨0, Nat.succ_pos 255⟩
    have hc : countFin (fun tt : Fin 256 => decide (tt.val = 0)) =
        countFin (fun tt : Fin 256 => decide (tt = z)) := countFin_congr fun tt => by
      by_cases h : tt.val = 0
      · have heq : tt = z := Fin.ext h; subst heq; exact (decide_eq_true rfl).symm
      · exact (decide_eq_false h).trans (decide_eq_false fun heq => h (congrArg Fin.val heq)).symm
    rw [hc]; exact countFin_singleton256 z
  have hcomp := countFin_add_compl (fun tt : Fin 256 => decide (tt.val = 0) || bad10Fin.contains tt)
  have h11 := countFin_or_disj' (q := fun tt => bad10Fin.contains tt) (fun tt htt => by
    have : tt = ⟨0, Nat.succ_pos 255⟩ := Fin.ext (of_decide_eq_true htt); subst this; decide)
  rw [show countFin (fun tt : Fin 256 => decide (tt.val = 0) || bad10Fin.contains tt) = 11 by
    rw [h11, h0, h10]] at hcomp
  have h245 : countFin (fun tt : Fin 256 => decide (tt.val ≠ 0) && !bad10Fin.contains tt) = 245 := by
    have hc : countFin (fun tt : Fin 256 => decide (tt.val ≠ 0) && !bad10Fin.contains tt) =
        countFin (fun tt : Fin 256 => !(decide (tt.val = 0) || bad10Fin.contains tt)) :=
      countFin_congr fun tt => by cases bad10Fin.contains tt <;> by_cases hz : tt.val = 0 <;> simp [hz]
    rw [hc]; omega
  have htts_cnt : countFin (fun t => tts245.contains t) = 245 := by
    rw [countFin_contains_nodup (nodup_of_map Fin.val (by rw [tts245, List.map_map]; exact h_all.2.1)),
      tts245, List.length_map, h_all.1]
  refine ⟨h245, h10, fun f => ⟨maskOfFunc3 f, funcEquiv_funcOfMask3 f⟩,
    fun tt hnz hnotbad => ?_, fun tt hbad ⟨φ, hrep, hm⟩ => ?_⟩
  · have hmem_tts : tt ∈ tts245 := contains_true_iff_mem.mp (by
      cases hc : tts245.contains tt
      · exfalso
        have hle : countFin (fun x => decide (x = tt) || tts245.contains x) ≤ 245 := by
          rw [← h245]; apply countFin_mono; intro x hx
          rcases (Bool.or_eq_true _ _).mp hx with hx1 | hx2
          · rw [of_decide_eq_true hx1]; exact (Bool.and_eq_true _ _).mpr ⟨decide_eq_true hnz, by rw [hnotbad]; rfl⟩
          · obtain ⟨code, hcm, hceq⟩ := List.mem_map.mp (contains_true_iff_mem.mp hx2)
            obtain ⟨hcz, hcb, _⟩ := h_all.2.2.2 code hcm
            change bad10Fin.contains (decodeWitness3 code).1 = false at hcb
            rw [← hceq]; exact (Bool.and_eq_true _ _).mpr ⟨decide_eq_true hcz, by rw [hcb]; rfl⟩
        have hadd := countFin_or_disj' (p := fun x => decide (x = tt))
          (q := fun x => tts245.contains x) (fun x hx => by rw [of_decide_eq_true hx]; exact hc)
        have h1 := countFin_singleton256 tt; rw [hadd, htts_cnt, h1] at hle; omega
      · rfl)
    obtain ⟨code, hcm, hceq⟩ := List.mem_map.mp hmem_tts
    obtain ⟨_, _, hwf, hmask, hmatch⟩ := h_all.2.2.2 code hcm
    let φ := (decodeWitness3 code).2
    have hrepφ : cnfRep φ (funcOfMask3 tt) := ⟨hwf, fun v => by
      have ht := (cnfMask3_spec φ).2 (natOfVec3 v) (natOfVec3_lt v)
      change Nat.testBit (cnfMask3 φ) (natOfVec3 v) = φ.eval (vec3OfNat (natOfVec3 v)) at ht
      change cnfMask3 (decodeWitness3 code).2 = (decodeWitness3 code).1.val at hmask
      rw [hmask.trans (congrArg Fin.val hceq), vec3OfNat_natOfVec3] at ht; exact ht.symm⟩
    exact ⟨φ, hrepφ, hasMatch3B_sound hmatch, fun ψ hmin => theorem5_1_clause_minimum_matched hwf
      (hasMatch3B_sound hmatch) ⟨⟨hmin.1.1, fun v => (hmin.1.2 v).trans (hrepφ.2 v).symm⟩,
        fun ψ' hrep' => hmin.2 ψ' ⟨hrep'.1, fun v => (hrep'.2 v).trans (hrepφ.2 v)⟩⟩⟩
  · rcases hbad with h0 | hmem
    · obtain ⟨v, hv⟩ := isMatchedCNF_sat hrep.1 hm; have hf' := (hrep.2 v).symm.trans hv; simp [funcOfMask3, h0] at hf'
    · obtain ⟨M, hM⟩ := hm
      have hnd : ((List.finRange φ.length).map M).Nodup := nodup_map_inj' hM.2 (List.nodup_finRange _)
      have hlen : φ.length ≤ 3 := by
        simpa using nodup_length_le_of_subset hnd (l₂ := List.finRange 3) (fun x _ => List.mem_finRange x)
      exact minSizeGe4B_sound (List.all_eq_true.mp hbad_min tt (contains_true_iff_mem.mp hmem)) hrep.1 hrep.2 hlen

end PNP.CepekGK14
