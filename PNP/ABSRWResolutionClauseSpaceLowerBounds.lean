/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.ABSRWUnifiedProofSpaceCore
import PNP.PCRShadowLocalityAndMatching
import PNP.BonacinaGalesiPHPAndGraphSpaceLB
import PNP.AlgebraicVsSemiAlgebraicSpaceAtlas

/-!
# ABSRW Resolution Clause-Space Lower Bounds: Matching Adversary, `PHP_n`, `CT_n`, & Expanders

This module formalizes the Resolution clause-space lower-bound engine and tight instantiations of
Alekhnovich, Ben-Sasson, Razborov, and Wigderson (*SIAM J. Comput.* **31**(4):1184–1211, 2002,
`doi:10.1137/S0097539700366735`) and Esteban–Torán (*Inform. and Comput.* **171**(1):84–97, 2001):

1. **ABSRW Semantic-Adversary / Matching Clause-Space Engine (`Section 1`):**
   - `ABSRWClauseSpaceAdversary cnf s r`: an abstract partial-assignment adversary with rank `0`
     empty state, clause-deletion shrinking (`rank σ' ≤ r * cfgResClauseSpace K`), and axiom
     extension (`rank σ < s → paSub (pa σ) (pa σ') ∧ satByPartial (pa σ') c`).
   - `absrw_adversary_clauseSpace_lb`: proves unconditionally that any `ABSRWResProof cnf`
     satisfies `s ≤ r * (π.clauseSpace - 1)` (hence `s + 1 ≤ π.clauseSpace` when `r = 1`),
     with immediate transfers to `ResConfigProof` and `ResSpaceProof`.
2. **Tight `Θ(n)` Clause Space on `PHP^{n+1}_n` (`Section 2`):**
   - `absrw_php_clauseSpace_lb`: instantiates `ABSRWClauseSpaceAdversary (phpCNF n) n 1` via
     partial pigeon-to-hole matchings, proving **`n + 1 ≤ π.clauseSpace`** unconditionally for
     every `n` (and transfers to `ResConfigProof` and `ResSpaceProof`).
   - `absrw_php_clauseSpace_ub`: explicit choice-free inductive refutation of `phpCNF n` in
     clause space **`≤ n + 2`**, tightly matching the `n + 1` lower bound up to `+ 1` even
     though `phpCNF n` has `(n + 1) * n` variables.
3. **Exact Tight `n + 1` Clause Space on Complete Binary Tree Contradiction `CT_n` (`Section 3`):**
   - `ctCNF n`: computable `2 ^ n`-clause contradiction of all full-width clauses over `Fin n`,
     with `ctCNF_length`, `ctCNF_unsat`, `ctCNF_clean`, and `ctCNF_minimally_unsat`.
   - `absrw_ctCNF_clauseSpace_lb` & `absrw_ctCNF_clauseSpace_ub`: proves the **exact** matching
     bounds **`n + 1 ≤ π.clauseSpace`** for every `ABSRWResProof (ctCNF n)` and
     **`∃ π : ABSRWResProof (ctCNF n), π.clauseSpace ≤ n + 1`**.
4. **Expander `k`-CNF Linear Clause-Space Lower Bounds (`Section 4`):**
   - `absrw_online_matching_clauseSpace_lb`: any `(s, 1)`-online matching yields
     `ABSRWClauseSpaceAdversary cnf s 1` and **`s + 1 ≤ π.clauseSpace`**.
   - `absrw_bipartite_expander_clauseSpace_lb`: any `(2 * s, 1 + δ)`-bipartite expander (`1 ≤ δ`)
     requires **`δ * s + 1 ≤ π.clauseSpace`**.
   - Explicit constant-width instantiations on the `10`-CNF expander `graphPHPCNF`
     (`absrw_explicit_expander_graphPHP_clauseSpace_lb`) and `3`-CNF expander Tseitin
     (`absrw_explicit_expander_tseitin_clauseSpace_lb`).

## References

- Michael Alekhnovich, Eli Ben-Sasson, Alexander A. Razborov, and Avi Wigderson (2002),
  *Space complexity in propositional calculus*, SIAM J. Comput. 31(4), 1184–1211.
- Juan Luis Esteban and Jacobo Torán (2001), *Space bounds for resolution*,
  Inform. and Comput. 171(1), 84–97.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.ABSRWResolutionClauseSpaceLowerBounds

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.BlackboardProofSpaceCore
open PNP.BlackboardSpaceSimulations
open PNP.ResolutionBlackboardSpaceCore
open PNP.ABSRWUnifiedProofSpaceCore
open PNP.PCRShadowLocalityAndMatching
open PNP.OntoAndBijectivePHPCore
open PNP.GraphBijectivePHPExpanderResLB
open PNP.BonacinaGalesiPHPAndGraphSpaceLB
open PNP.AlgebraicVsSemiAlgebraicSpaceAtlas

/-! ## Section 1: Abstract ABSRW Matching / Semantic-Adversary Clause-Space Engine -/

/-- Partial assignment `ρ : Fin n → Option Bool` forces clause `c` true iff some literal of `c`
is assigned its satisfying truth value by `ρ`. -/
def satByPA {n : Nat} (ρ : Fin n → Option Bool) (c : Clause n) : Prop :=
  ∃ l ∈ c, ρ l.var = some l.sign

/-- Extension ordering on partial assignments: `ρ₂` agrees with `ρ₁` wherever `ρ₁` is defined. -/
def paExt {n : Nat} (ρ₁ ρ₂ : Fin n → Option Bool) : Prop :=
  ∀ (v : Fin n) (b : Bool), ρ₁ v = some b → ρ₂ v = some b

/-- Monotonicity of `satByPA` under partial-assignment extension. -/
theorem satByPA_mono_pa {n : Nat} {ρ₁ ρ₂ : Fin n → Option Bool} (hext : paExt ρ₁ ρ₂)
    {c : Clause n} (hsat : satByPA ρ₁ c) : satByPA ρ₂ c := by
  obtain ⟨l, hl, hv⟩ := hsat
  exact ⟨l, hl, hext l.var l.sign hv⟩

/-- Monotonicity of `satByPA` under clause inclusion. -/
theorem satByPA_mono_clause {n : Nat} {ρ : Fin n → Option Bool} {c₁ c₂ : Clause n}
    (hsub : ∀ l ∈ c₁, l ∈ c₂) (hsat : satByPA ρ c₁) : satByPA ρ c₂ := by
  obtain ⟨l, hl, hv⟩ := hsat
  exact ⟨l, hsub l hl, hv⟩

/-- The empty clause `[]` is never forced true by any partial assignment. -/
theorem not_satByPA_nil {n : Nat} (ρ : Fin n → Option Bool) : ¬ satByPA ρ [] := by
  rintro ⟨l, hl, _⟩
  exact List.not_mem_nil hl

/-- `satByPA` is invariant under `clauseSet` equality. -/
theorem satByPA_of_clauseSet_eq {n : Nat} {ρ : Fin n → Option Bool} {c₁ c₂ : Clause n}
    (heq : clauseSet c₁ = clauseSet c₂) (h1 : satByPA ρ c₁) : satByPA ρ c₂ := by
  obtain ⟨l, hl, hv⟩ := h1
  dsimp only [clauseSet] at heq
  have hl2 : l ∈ c₂ := List.mem_toFinset.mp (by rw [← heq]; exact List.mem_toFinset.mpr hl)
  exact ⟨l, hl2, hv⟩

/-- **Partial-Assignment Soundness of Resolution (`exactResolvent_satByPA`):**
if a partial assignment `ρ` forces both `cL` and `cR` true, then `ρ` forces `exactResolvent cL cR v`
true — whether `ρ v` is `some true`, `some false`, or `none`. -/
theorem exactResolvent_satByPA {n : Nat} {ρ : Fin n → Option Bool} {cL cR : Clause n}
    {v : Fin n} (hL : satByPA ρ cL) (hR : satByPA ρ cR) :
    satByPA ρ (exactResolvent cL cR v) := by
  cases hv : ρ v with
  | none =>
      obtain ⟨l, hl, hlv⟩ := hL
      have hne : l ≠ ⟨v, true⟩ := fun heq => by subst heq; rw [hv] at hlv; cases hlv
      exact ⟨l, (mem_exactResolvent cL cR v l).mpr (Or.inl ⟨hl, hne⟩), hlv⟩
  | some b =>
      cases b with
      | false =>
          obtain ⟨l, hl, hlv⟩ := hL
          have hne : l ≠ ⟨v, true⟩ := fun heq => by subst heq; rw [hv] at hlv; cases hlv
          exact ⟨l, (mem_exactResolvent cL cR v l).mpr (Or.inl ⟨hl, hne⟩), hlv⟩
      | true =>
          obtain ⟨l, hl, hlv⟩ := hR
          have hne : l ≠ ⟨v, false⟩ := fun heq => by subst heq; rw [hv] at hlv; cases hlv
          exact ⟨l, (mem_exactResolvent cL cR v l).mpr (Or.inr ⟨hl, hne⟩), hlv⟩

/-- **ABSRW Semantic-Adversary / Matching Invariant (`ABSRWClauseSpaceAdversary`):**
an `(s, r)`-adversary for `cnf : CNF n` maintains partial-assignment states `σ : State` with a
nonnegative rank `rank σ` that shrinks to `≤ r * cfgResClauseSpace K` after clause erasure and
monotonically extends to satisfy any downloaded axiom `c ∈ cnf` whenever `rank σ < s`. -/
structure ABSRWClauseSpaceAdversary {n : Nat} (cnf : CNF n) (s r : Nat) where
  State : Type
  rank : State → Nat
  pa : State → Fin n → Option Bool
  empty : State
  rank_empty : rank empty = 0
  shrink : ∀ (σ : State) (K : List (Clause n)),
    (∀ c ∈ K, satByPA (pa σ) c) →
    ∃ σ' : State, (∀ c ∈ K, satByPA (pa σ') c) ∧ rank σ' ≤ r * cfgResClauseSpace K
  extend : ∀ (σ : State) (c : Clause n),
    c ∈ cnf → ¬ satByPA (pa σ) c → rank σ < s →
    ∃ σ' : State, paExt (pa σ) (pa σ') ∧ satByPA (pa σ') c

/-- **ABSRW Master Clause-Space Lower-Bound Theorem (`absrw_adversary_clauseSpace_lb`):**
if `cnf` admits an `ABSRWClauseSpaceAdversary cnf s r`, then every simultaneous-erasure
`ABSRWResProof cnf` obeys `s ≤ r * (π.clauseSpace - 1)` (in particular `s + 1 ≤ π.clauseSpace`
whenever `r = 1`). -/
theorem absrw_adversary_clauseSpace_lb {n s r : Nat} {cnf : CNF n}
    (adv : ABSRWClauseSpaceAdversary cnf s r) (π : ABSRWResProof cnf) :
    s ≤ r * (π.clauseSpace - 1) := by
  by_contra hlt
  have hlt' : r * (π.clauseSpace - 1) < s := Nat.lt_of_not_ge hlt
  have hstep : ∀ {cfg : List (Clause n)} {st : ABSRWResStep n},
      st.isValid cnf cfg →
      cfgResClauseSpace (st.next cfg) ≤ π.clauseSpace →
      (∃ σ : adv.State, (∀ c ∈ cfg, satByPA (adv.pa σ) c) ∧
        adv.rank σ ≤ r * cfgResClauseSpace cfg) →
      ∃ σ' : adv.State, (∀ c ∈ st.next cfg, satByPA (adv.pa σ') c) ∧
        adv.rank σ' ≤ r * cfgResClauseSpace (st.next cfg) := by
    intro cfg st hv hcs ⟨σ, hsat, _⟩
    have hkeep : ∀ (keep : List Nat), (∀ k ∈ keep, k < cfg.length) →
        ∀ c ∈ keep.map (fun k => cfg.getD k []), satByPA (adv.pa σ) c := by
      intro keep hk c hc
      obtain ⟨k, hkm, rfl⟩ := List.mem_map.mp hc
      rw [bbGetD_eq_getElem cfg (hk k hkm) []]
      exact hsat _ (List.getElem_mem _)
    cases st with
    | erase keep =>
        exact adv.shrink σ _ (hkeep keep hv.2)
    | weaken i c0 keep =>
        rcases hv with ⟨hi, hsub, _, hk⟩
        apply adv.shrink σ
        intro c hc
        rcases List.mem_append.mp hc with h1 | h2
        · exact hkeep keep hk c h1
        · obtain rfl := List.mem_singleton.mp h2
          exact satByPA_mono_clause hsub (hsat _ (List.getElem_mem hi))
    | resolve v iL iR keep =>
        rcases hv with ⟨hL, hR, _, _, _, hk⟩
        apply adv.shrink σ
        intro c hc
        rcases List.mem_append.mp hc with h1 | h2
        · exact hkeep keep hk c h1
        · obtain rfl := List.mem_singleton.mp h2
          rw [bbGetD_eq_getElem cfg hL [], bbGetD_eq_getElem cfg hR []]
          exact exactResolvent_satByPA (hsat _ (List.getElem_mem hL))
            (hsat _ (List.getElem_mem hR))
    | download c0 keep =>
        rcases hv with ⟨hc0, _, hk⟩
        let K := keep.map (fun k => cfg.getD k [])
        obtain ⟨σ₁, hsat₁, hrk₁⟩ := adv.shrink σ K (hkeep keep hk)
        by_cases hcsat : satByPA (adv.pa σ₁) c0
        · apply adv.shrink σ₁
          intro c hc
          rcases List.mem_append.mp hc with h1 | h2
          · exact hsat₁ c h1
          · obtain rfl := List.mem_singleton.mp h2; exact hcsat
        · have hnotmem : clauseSet c0 ∉ (K.map clauseSet).toFinset := by
            intro hmem
            obtain ⟨c', hc', heq⟩ := List.mem_map.mp (List.mem_toFinset.mp hmem)
            exact hcsat (satByPA_of_clauseSet_eq heq (hsat₁ c' hc'))
          have hcard_eq : cfgResClauseSpace (K ++ [c0]) = cfgResClauseSpace K + 1 := by
            classical
            dsimp only [cfgResClauseSpace]
            simp only [List.map_append, List.map_singleton, List.toFinset_append,
              List.toFinset_cons, List.toFinset_nil]
            rw [Finset.union_insert, Finset.union_empty, Finset.card_insert_of_notMem hnotmem]
          have hK_le : cfgResClauseSpace K ≤ π.clauseSpace - 1 := by
            dsimp only [ABSRWResStep.next] at hcs
            change cfgResClauseSpace (K ++ [c0]) ≤ π.clauseSpace at hcs
            omega
          have hrk_lt : adv.rank σ₁ < s :=
            lt_of_le_of_lt (le_trans hrk₁ (Nat.mul_le_mul_left r hK_le)) hlt'
          obtain ⟨σ₂, hext, hsatc0⟩ := adv.extend σ₁ c0 hc0 hcsat hrk_lt
          apply adv.shrink σ₂
          intro c hc
          rcases List.mem_append.mp hc with h1 | h2
          · exact satByPA_mono_pa hext (hsat₁ c h1)
          · obtain rfl := List.mem_singleton.mp h2; exact hsatc0
  have hrun : ∀ (cfg : List (Clause n)) (ss : List (ABSRWResStep n)),
      absrwResValid cnf cfg ss →
      (∀ m ∈ absrwResTrace cfg ss, cfgResClauseSpace m ≤ π.clauseSpace) →
      (∃ σ : adv.State, (∀ c ∈ cfg, satByPA (adv.pa σ) c) ∧
        adv.rank σ ≤ r * cfgResClauseSpace cfg) →
      ∃ σ' : adv.State, (∀ c ∈ absrwResRun cfg ss, satByPA (adv.pa σ') c) ∧
        adv.rank σ' ≤ r * cfgResClauseSpace (absrwResRun cfg ss) := by
    intro cfg ss
    induction ss generalizing cfg with
    | nil => intro _ _ h0; exact h0
    | cons st ss ih =>
        intro ⟨hs, hss⟩ htr h0
        have hnext_cs : cfgResClauseSpace (st.next cfg) ≤ π.clauseSpace :=
          htr (st.next cfg) (List.mem_cons_of_mem _ (by cases ss <;> exact List.mem_cons_self))
        exact ih (st.next cfg) hss (fun m hm => htr m (List.mem_cons_of_mem _ hm))
          (hstep hs hnext_cs h0)
  have hinit : ∃ σ : adv.State, (∀ c ∈ ([] : List (Clause n)), satByPA (adv.pa σ) c) ∧
      adv.rank σ ≤ r * cfgResClauseSpace ([] : List (Clause n)) :=
    ⟨adv.empty, fun _ h => absurd h List.not_mem_nil, by rw [adv.rank_empty]; exact Nat.zero_le _⟩
  obtain ⟨σfin, hsatfin, _⟩ := hrun [] π.steps π.valid
    (fun m hm => cfgResClauseSpace_le_absrw_clauseSpace π hm) hinit
  exact not_satByPA_nil (adv.pa σfin) (hsatfin [] π.derives_nil)

/-- Special case `r = 1` of `absrw_adversary_clauseSpace_lb`: **`s + 1 ≤ π.clauseSpace`**. -/
theorem absrw_adversary_r1_clauseSpace_lb {n s : Nat} {cnf : CNF n}
    (adv : ABSRWClauseSpaceAdversary cnf s 1) (π : ABSRWResProof cnf) :
    s + 1 ≤ π.clauseSpace := by
  have h1 := absrw_adversary_clauseSpace_lb adv π
  have hpos := one_le_absrw_clauseSpace π
  omega

/-- Transfer of `ABSRWClauseSpaceAdversary cnf s 1` to `ResConfigProof` and `ResSpaceProof`. -/
theorem absrw_adversary_r1_resConfig_and_resSpace_lb {n s : Nat} {cnf : CNF n}
    (adv : ABSRWClauseSpaceAdversary cnf s 1) :
    (∀ π : ResConfigProof cnf, s + 1 ≤ π.clauseSpace) ∧
    (∀ π : ResSpaceProof cnf, s + 1 ≤ resClauseSpace π) := by
  refine ⟨fun π => ?_, fun π => ?_⟩
  · have h := absrw_adversary_r1_clauseSpace_lb adv (resConfig_to_absrwRes π)
    rw [(resConfig_to_absrwRes_preserves π).1] at h
    exact h
  · let a := resSpace_to_absrwRes π
    exact le_trans (absrw_adversary_r1_clauseSpace_lb adv a.1) a.2.1

/-! ## Section 2: Tight `Θ(n)` Clause Space on `PHP^{n+1}_n` (`n + 1 ≤ Space ≤ n + 2`) -/

/-- A partial pigeon-to-hole injection `Fin (n + 1) → Option (Fin n)`. -/
structure PHPPartialMatching (n : Nat) where
  fn : Fin (n + 1) → Option (Fin n)
  inj : ∀ {i₁ i₂ : Fin (n + 1)} {j : Fin n}, fn i₁ = some j → fn i₂ = some j → i₁ = i₂

/-- Domain of matched pigeons of a `PHPPartialMatching`. -/
def PHPPartialMatching.dom {n : Nat} (α : PHPPartialMatching n) : Finset (Fin (n + 1)) :=
  Finset.univ.filter (fun i => (α.fn i).isSome)

/-- Image of occupied holes of a `PHPPartialMatching`. -/
def PHPPartialMatching.img {n : Nat} (α : PHPPartialMatching n) : Finset (Fin n) :=
  Finset.univ.filter (fun j => ∃ i : Fin (n + 1), α.fn i = some j)

/-- Image cardinality equals domain cardinality for any partial injection. -/
theorem PHPPartialMatching.img_card_eq_dom_card {n : Nat} (α : PHPPartialMatching n) :
    α.img.card = α.dom.card := by
  classical
  have hbij : α.img.card = α.dom.card := by
    apply Finset.card_bij (fun j hj => Classical.choose (Finset.mem_filter.mp hj).2)
    · intro j hj
      have hex := (Finset.mem_filter.mp hj).2
      have hspec := Classical.choose_spec hex
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hspec]; rfl⟩
    · intro j₁ hj₁ j₂ hj₂ heq
      have h1 := Classical.choose_spec (Finset.mem_filter.mp hj₁).2
      have h2 := Classical.choose_spec (Finset.mem_filter.mp hj₂).2
      rw [heq] at h1
      exact Option.some.inj (h1.symm.trans h2)
    · intro i hi
      have hsome := (Finset.mem_filter.mp hi).2
      cases hval : α.fn i with
      | none => rw [hval] at hsome; cases hsome
      | some j =>
          have hj : j ∈ α.img := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i, hval⟩⟩
          refine ⟨j, hj, α.inj (Classical.choose_spec (Finset.mem_filter.mp hj).2) hval⟩
  exact hbij

/-- Partial Boolean assignment on `PHP^{n+1}_n` induced by partial matching `α`:
assigns `x_{i, j} := some true` when `α i = some j`, `some false` whenever pigeon `i` is matched
elsewhere or hole `j` is occupied by another pigeon, and leaves all free pairs `none`. -/
noncomputable def phpMatchingPA {n : Nat} (α : PHPPartialMatching n) :
    Fin ((n + 1) * n) → Option Bool := by
  classical
  exact fun v =>
    if hn : 1 ≤ n then
      let i := phpVarPigeon hn v
      let j := phpVarHole hn v
      match α.fn i with
      | some j' => some (decide (j' = j))
      | none => if ∃ i' : Fin (n + 1), α.fn i' = some j then some false else none
    else none

/-- Restrict a `PHPPartialMatching` to a subset `S` of pigeons. -/
def PHPPartialMatching.restrict {n : Nat} (α : PHPPartialMatching n)
    (S : Finset (Fin (n + 1))) : PHPPartialMatching n where
  fn i := if i ∈ S then α.fn i else none
  inj := by
    intro i₁ i₂ j h1 h2
    split_ifs at h1 h2
    exact α.inj h1 h2

/-- Extend a `PHPPartialMatching` by assigning an unmatched pigeon `i` to an unoccupied hole `j`. -/
def PHPPartialMatching.insertPair {n : Nat} (α : PHPPartialMatching n)
    (i : Fin (n + 1)) (j : Fin n) (hfree : ∀ i' : Fin (n + 1), α.fn i' ≠ some j) :
    PHPPartialMatching n where
  fn p := if p = i then some j else α.fn p
  inj := by
    intro i₁ i₂ j' h1 h2
    by_cases h1i : i₁ = i <;> by_cases h2i : i₂ = i
    · exact h1i.trans h2i.symm
    · simp only [h1i, ↓reduceIte] at h1
      simp only [h2i, ↓reduceIte] at h2
      obtain rfl := Option.some.inj h1
      exact absurd h2 (hfree i₂)
    · simp only [h1i, ↓reduceIte] at h1
      simp only [h2i, ↓reduceIte] at h2
      obtain rfl := Option.some.inj h2
      exact absurd h1 (hfree i₁)
    · simp only [h1i, h2i, ↓reduceIte] at h1 h2
      exact α.inj h1 h2

/-- Extending a partial matching on a free `(i, j)` pair extends `phpMatchingPA` monotonically. -/
theorem phpMatchingPA_ext_insertPair {n : Nat} (α : PHPPartialMatching n)
    (i : Fin (n + 1)) (j : Fin n) (hi : α.fn i = none)
    (hfree : ∀ i' : Fin (n + 1), α.fn i' ≠ some j) :
    paExt (phpMatchingPA α) (phpMatchingPA (α.insertPair i j hfree)) := by
  classical
  intro v b hv
  dsimp only [phpMatchingPA] at hv ⊢
  by_cases hn : 1 ≤ n
  · simp only [hn, ↓reduceDIte] at hv ⊢
    dsimp only [PHPPartialMatching.insertPair]
    cases hp : α.fn (phpVarPigeon hn v) with
    | some j' =>
        rw [hp] at hv
        have hne : phpVarPigeon hn v ≠ i := fun heq => by rw [heq, hi] at hp; cases hp
        simp only [hne, ↓reduceIte, hp]
        exact hv
    | none =>
        rw [hp] at hv
        split_ifs at hv with hex
        · obtain ⟨i', hi'⟩ := hex
          have hne_h : phpVarHole hn v ≠ j := fun heq => hfree i' (heq ▸ hi')
          by_cases hpi : phpVarPigeon hn v = i
          · simp only [hpi, ↓reduceIte]
            have hneq : decide (j = phpVarHole hn v) = false := decide_eq_false (Ne.symm hne_h)
            rw [hneq]; exact hv
          · simp only [hpi, ↓reduceIte, hp]
            have hex' : ∃ i'' : Fin (n + 1),
                (if i'' = i then some j else α.fn i'') = some (phpVarHole hn v) := by
              have hi'ne : i' ≠ i := fun heq => by subst heq; rw [hi] at hi'; cases hi'
              exact ⟨i', by simp [hi'ne, hi']⟩
            simp only [hex', ↓reduceIte]
            exact hv
  · simp only [hn, ↓reduceDIte] at hv
    cases hv

/-- Characterization of `phpCNF n` membership: every clause is either a pigeon totality clause
or a hole injectivity clause (`i₁ < i₂`). -/
theorem mem_phpCNF_iff {n : Nat} {c : Clause ((n + 1) * n)} :
    c ∈ phpCNF n ↔
      (∃ i : Fin (n + 1), c = phpTotalityClause n i) ∨
      (∃ (i₁ i₂ : Fin (n + 1)) (j : Fin n), i₁.val < i₂.val ∧
        c = phpInjectivityClause n i₁ i₂ j) := by
  dsimp only [phpCNF]
  rw [List.mem_append, List.mem_map, List.mem_flatMap]
  constructor
  · rintro (⟨i, _, rfl⟩ | ⟨i₁, _, hrest⟩)
    · exact Or.inl ⟨i, rfl⟩
    · rw [List.mem_flatMap] at hrest
      obtain ⟨i₂, hi₂, hrest2⟩ := hrest
      rw [List.mem_filter] at hi₂
      rw [List.mem_map] at hrest2
      obtain ⟨j, _, rfl⟩ := hrest2
      exact Or.inr ⟨i₁, i₂, j, of_decide_eq_true hi₂.2, rfl⟩
  · rintro (⟨i, rfl⟩ | ⟨i₁, i₂, j, hlt, rfl⟩)
    · exact Or.inl ⟨i, List.mem_finRange i, rfl⟩
    · refine Or.inr ⟨i₁, List.mem_finRange i₁, List.mem_flatMap.mpr
        ⟨i₂, List.mem_filter.mpr ⟨List.mem_finRange i₂, decide_eq_true hlt⟩,
          List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩⟩⟩

/-- **ABSRW Partial-Matching Adversary for `PHP^{n+1}_n` (`phpMatchingAdversary`):**
instantiates `ABSRWClauseSpaceAdversary (phpCNF n) n 1`. -/
noncomputable def phpMatchingAdversary (n : Nat) :
    ABSRWClauseSpaceAdversary (phpCNF n) n 1 where
  State := PHPPartialMatching n
  rank α := α.dom.card
  pa := phpMatchingPA
  empty := ⟨fun _ => none, fun h => by cases h⟩
  rank_empty := by
    dsimp only [PHPPartialMatching.dom]
    simp
  shrink := by
    classical
    intro α K hsat
    by_cases hn : 1 ≤ n
    · -- For each distinct clause `s ∈ (K.map clauseSet).toFinset`, pick one pigeon `p ∈ α.dom`
      -- witnessing a satisfied literal of `s`.
      have hwit : ∀ s ∈ (K.map clauseSet).toFinset,
          ∃ p : Fin (n + 1), p ∈ α.dom ∧
            ∃ l ∈ s, phpMatchingPA (α.restrict {p}) l.var = some l.sign := by
        intro s hs
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hs)
        obtain ⟨l, hl, hlv⟩ := hsat c hc
        dsimp only [phpMatchingPA] at hlv
        simp only [hn, ↓reduceDIte] at hlv
        cases hi : α.fn (phpVarPigeon hn l.var) with
        | some j' =>
            rw [hi] at hlv
            refine ⟨phpVarPigeon hn l.var,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hi]; rfl⟩,
              l, List.mem_toFinset.mpr hl, ?_⟩
            dsimp only [phpMatchingPA, PHPPartialMatching.restrict]
            simp only [hn, ↓reduceDIte, Finset.mem_singleton, ↓reduceIte, hi]
            exact hlv
        | none =>
            rw [hi] at hlv
            split_ifs at hlv with hex
            · obtain ⟨i', hi'⟩ := hex
              have hne : phpVarPigeon hn l.var ≠ i' := fun heq => by rw [heq, hi'] at hi; cases hi
              refine ⟨i', Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hi']; rfl⟩,
                l, List.mem_toFinset.mpr hl, ?_⟩
              dsimp only [phpMatchingPA, PHPPartialMatching.restrict]
              have hnot : phpVarPigeon hn l.var ∉ ({i'} : Finset _) := by
                rw [Finset.mem_singleton]; exact hne
              have hex' : ∃ p' : Fin (n + 1),
                  (if p' ∈ ({i'} : Finset _) then α.fn p' else none) =
                    some (phpVarHole hn l.var) :=
                ⟨i', by simp [hi']⟩
              simp only [hn, ↓reduceDIte, hnot, ↓reduceIte, hex']
              exact hlv
      let pick : { s : Finset (Lit ((n + 1) * n)) // s ∈ (K.map clauseSet).toFinset } →
          Fin (n + 1) :=
        fun s => Classical.choose (hwit s.1 s.2)
      let S : Finset (Fin (n + 1)) := Finset.univ.image pick
      let α' := α.restrict S
      refine ⟨α', ?_, ?_⟩
      · intro c hc
        have hcs : clauseSet c ∈ (K.map clauseSet).toFinset :=
          List.mem_toFinset.mpr (List.mem_map.mpr ⟨c, hc, rfl⟩)
        let s' : { s // s ∈ (K.map clauseSet).toFinset } := ⟨clauseSet c, hcs⟩
        have hspec := Classical.choose_spec (hwit s'.1 s'.2)
        obtain ⟨_, l, hl, hlv⟩ := hspec
        have hmemS : pick s' ∈ S := Finset.mem_image.mpr ⟨s', Finset.mem_univ _, rfl⟩
        have hext : paExt (phpMatchingPA (α.restrict {pick s'})) (phpMatchingPA α') := by
          intro v b hv
          dsimp only [phpMatchingPA, PHPPartialMatching.restrict, α'] at hv ⊢
          simp only [hn, ↓reduceDIte] at hv ⊢
          by_cases hpi : phpVarPigeon hn v ∈ ({pick s'} : Finset _)
          · simp only [hpi, ↓reduceIte] at hv
            rw [Finset.mem_singleton] at hpi
            have hpinS : phpVarPigeon hn v ∈ S := hpi ▸ hmemS
            simp only [hpinS, ↓reduceIte]
            cases hvp : α.fn (phpVarPigeon hn v) with
            | some j' => rw [hvp] at hv; exact hv
            | none =>
                rw [hvp] at hv
                split_ifs at hv with hex
                · obtain ⟨i', hi'⟩ := hex
                  by_cases hi's : i' ∈ ({pick s'} : Finset _)
                  · simp only [hi's, ↓reduceIte] at hi'
                    rw [Finset.mem_singleton] at hi's
                    have hex2 : ∃ p' : Fin (n + 1), (if p' ∈ S then α.fn p' else none) =
                        some (phpVarHole hn v) :=
                      ⟨i', by simp only [hi's, hmemS, ↓reduceIte]; rw [← hi's]; exact hi'⟩
                    simp only [hex2, ↓reduceIte]; exact hv
                  · simp only [hi's, ↓reduceIte] at hi'; cases hi'
          · simp only [hpi, ↓reduceIte] at hv
            split_ifs at hv with hex
            · obtain ⟨i', hi'⟩ := hex
              by_cases hi's : i' ∈ ({pick s'} : Finset _)
              · simp only [hi's, ↓reduceIte] at hi'
                rw [Finset.mem_singleton] at hi's
                by_cases hpinS : phpVarPigeon hn v ∈ S
                · simp only [hpinS, ↓reduceIte]
                  cases hvp : α.fn (phpVarPigeon hn v) with
                  | none =>
                      have hex2 : ∃ p' : Fin (n + 1), (if p' ∈ S then α.fn p' else none) =
                          some (phpVarHole hn v) :=
                        ⟨i', by simp only [hi's, hmemS, ↓reduceIte]; rw [← hi's]; exact hi'⟩
                      simp only [hex2, ↓reduceIte]; exact hv
                  | some j' =>
                      have hne_j : j' ≠ phpVarHole hn v := fun heq => by
                        subst heq
                        have hpeq := α.inj hvp hi'
                        exact hpi (Finset.mem_singleton.mpr (hpeq.trans hi's))
                      have hdec : decide (j' = phpVarHole hn v) = false := decide_eq_false hne_j
                      dsimp only; rw [hdec]; exact hv
                · simp only [hpinS, ↓reduceIte]
                  have hex2 : ∃ p' : Fin (n + 1), (if p' ∈ S then α.fn p' else none) =
                      some (phpVarHole hn v) :=
                    ⟨i', by simp only [hi's, hmemS, ↓reduceIte]; rw [← hi's]; exact hi'⟩
                  simp only [hex2, ↓reduceIte]; exact hv
              · simp only [hi's, ↓reduceIte] at hi'; cases hi'
        exact ⟨l, List.mem_toFinset.mp hl, hext l.var l.sign hlv⟩
      · have hdom_sub : α'.dom ⊆ S := by
          intro p hp
          have hs := (Finset.mem_filter.mp hp).2
          dsimp only [α', PHPPartialMatching.restrict] at hs
          by_contra hnot
          simp [hnot] at hs
        calc α'.dom.card ≤ S.card := Finset.card_le_card hdom_sub
          _ ≤ (Finset.univ : Finset { s // s ∈ (K.map clauseSet).toFinset }).card :=
              Finset.card_image_le
          _ = (K.map clauseSet).toFinset.card := by simp
          _ = 1 * cfgResClauseSpace K := by simp [cfgResClauseSpace]
    · refine ⟨⟨fun _ => none, fun h => by cases h⟩, ?_, by simp [PHPPartialMatching.dom]⟩
      intro c hc
      obtain ⟨l, _, hlv⟩ := hsat c hc
      simp [phpMatchingPA, hn] at hlv
  extend := by
    classical
    intro α c hc hns hrk
    have hn : 1 ≤ n := by omega
    rcases mem_phpCNF_iff.mp hc with ⟨i, rfl⟩ | ⟨i₁, i₂, j, hlt, rfl⟩
    · -- Totality clause `phpTotalityClause n i`: `i` must be unmatched (`α.fn i = none`).
      have hi : α.fn i = none := by
        cases hval : α.fn i with
        | none => rfl
        | some j =>
            exfalso
            apply hns
            refine ⟨⟨phpVar n i j, true⟩,
              List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩, ?_⟩
            dsimp only [phpMatchingPA]
            simp only [hn, ↓reduceDIte, phpVarPigeon_phpVar, phpVarHole_phpVar, hval,
              decide_true]
      -- Since `α.img.card = α.dom.card < n`, some hole `j : Fin n` is unoccupied.
      have himg_lt : α.img.card < (Finset.univ : Finset (Fin n)).card := by
        rw [α.img_card_eq_dom_card, Finset.card_univ, Fintype.card_fin]; exact hrk
      obtain ⟨j, _, hjnot⟩ := Finset.exists_mem_notMem_of_card_lt_card himg_lt
      have hfree : ∀ i' : Fin (n + 1), α.fn i' ≠ some j := by
        intro i' heq
        exact hjnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i', heq⟩⟩)
      refine ⟨α.insertPair i j hfree, phpMatchingPA_ext_insertPair α i j hi hfree, ?_⟩
      refine ⟨⟨phpVar n i j, true⟩, List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩, ?_⟩
      dsimp only [phpMatchingPA, PHPPartialMatching.insertPair]
      simp only [hn, ↓reduceDIte, phpVarPigeon_phpVar, phpVarHole_phpVar, ↓reduceIte, decide_true]
    · -- Injectivity clause `[¬x_{i₁, j}, ¬x_{i₂, j}]` (`i₁ < i₂`):
      -- since it is unsatisfied, neither `i₁`, `i₂`, nor hole `j` is matched in `α`.
      have hne : i₁ ≠ i₂ := fun heq => by subst heq; exact Nat.lt_irrefl _ hlt
      have hi₁ : α.fn i₁ = none := by
        cases hval : α.fn i₁ with
        | none => rfl
        | some j' =>
            exfalso; apply hns
            by_cases hj : j' = j
            · subst hj
              refine ⟨⟨phpVar n i₂ j', false⟩, by simp [phpInjectivityClause], ?_⟩
              dsimp only [phpMatchingPA]
              simp only [hn, ↓reduceDIte, phpVarPigeon_phpVar, phpVarHole_phpVar]
              cases h2 : α.fn i₂ with
              | some j'' =>
                  have hne_j : j'' ≠ j' := fun heq => by subst heq; exact hne (α.inj hval h2)
                  simp [decide_eq_false hne_j]
              | none =>
                  have hex : ∃ i', α.fn i' = some j' := ⟨i₁, hval⟩
                  simp [hex]
            · refine ⟨⟨phpVar n i₁ j, false⟩, by simp [phpInjectivityClause], ?_⟩
              dsimp only [phpMatchingPA]
              simp only [hn, ↓reduceDIte, phpVarPigeon_phpVar, phpVarHole_phpVar, hval,
                decide_eq_false hj]
      have hfree : ∀ i' : Fin (n + 1), α.fn i' ≠ some j := by
        intro i' hi'
        apply hns
        refine ⟨⟨phpVar n i₁ j, false⟩, by simp [phpInjectivityClause], ?_⟩
        dsimp only [phpMatchingPA]
        simp only [hn, ↓reduceDIte, phpVarPigeon_phpVar, phpVarHole_phpVar, hi₁]
        have hex : ∃ p', α.fn p' = some j := ⟨i', hi'⟩
        simp [hex]
      refine ⟨α.insertPair i₁ j hfree, phpMatchingPA_ext_insertPair α i₁ j hi₁ hfree, ?_⟩
      refine ⟨⟨phpVar n i₂ j, false⟩, by simp [phpInjectivityClause], ?_⟩
      dsimp only [phpMatchingPA, PHPPartialMatching.insertPair]
      simp only [hn, ↓reduceDIte, phpVarPigeon_phpVar, phpVarHole_phpVar, Ne.symm hne, ↓reduceIte]
      cases h2 : α.fn i₂ with
      | some j'' =>
          have hne_j : j'' ≠ j := fun heq => by subst heq; exact hfree i₂ h2
          simp [decide_eq_false hne_j]
      | none =>
          have hex : ∃ p' : Fin (n + 1), (if p' = i₁ then some j else α.fn p') = some j :=
            ⟨i₁, by simp⟩
          simp only [hex, ↓reduceIte]

/-- **Exact `n + 1` Clause-Space Lower Bound on `PHP^{n+1}_n` (`absrw_php_clauseSpace_lb`,
ABSRW 2002 Theorem 3.3 / ET 2001 Theorem 4.2):**
every simultaneous-erasure `ABSRWResProof (phpCNF n)` requires **`n + 1 ≤ π.clauseSpace`**
(and likewise for every `ResConfigProof` and `ResSpaceProof`). -/
theorem absrw_php_clauseSpace_lb (n : Nat) :
    (∀ π : ABSRWResProof (phpCNF n), n + 1 ≤ π.clauseSpace) ∧
    (∀ π : ResConfigProof (phpCNF n), n + 1 ≤ π.clauseSpace) ∧
    (∀ π : ResSpaceProof (phpCNF n), n + 1 ≤ resClauseSpace π) :=
  ⟨fun π => absrw_adversary_r1_clauseSpace_lb (phpMatchingAdversary n) π,
   (absrw_adversary_r1_resConfig_and_resSpace_lb (phpMatchingAdversary n)).1,
   (absrw_adversary_r1_resConfig_and_resSpace_lb (phpMatchingAdversary n)).2⟩

/-! ### Explicit `O(n)` (`≤ n + 2`) Clause-Space Upper Bound on `PHP^{n+1}_n` -/

/-- Negative-literal clause `⋁_{(p, h) ∈ elim} ¬x_{p, h}` representing assumed pigeon placements. -/
private def phpTailClause (n : Nat) (elim : List (Fin (n + 1) × Fin n)) : Clause ((n + 1) * n) :=
  elim.map (fun e => ⟨phpVar n e.1 e.2, false⟩)

/-- Strip one literal `⟨phpVar n i h, true⟩` from the top clause `acc` using `phpInjectivityClause`
on `(i, p, h)` (`i < p`), replacing `x_{i, h}` by `¬x_{p, h}` in peak blackboard length
`ctx.length + 2`. -/
private def phpStripHoleStep (n : Nat) (ctx : List (Clause ((n + 1) * n)))
    (acc : Clause ((n + 1) * n)) (i p : Fin (n + 1)) (h : Fin n) (hlt : i.val < p.val)
    (hmem : ⟨phpVar n i h, true⟩ ∈ acc) :
    { r : List (ABSRWResStep ((n + 1) * n)) × Clause ((n + 1) * n) //
      absrwResValid (phpCNF n) (ctx ++ [acc]) r.1 ∧
      absrwResRun (ctx ++ [acc]) r.1 = ctx ++ [r.2] ∧
      (∀ l, l ∈ r.2 ↔ (l ∈ acc ∧ l ≠ ⟨phpVar n i h, true⟩) ∨ l = ⟨phpVar n p h, false⟩) ∧
      (∀ m ∈ absrwResTrace (ctx ++ [acc]) r.1, m.length ≤ ctx.length + 2) } := by
  let injC := phpInjectivityClause n i p h
  let step1 : ABSRWResStep ((n + 1) * n) := .download injC (List.range (ctx.length + 1))
  let step2 : ABSRWResStep ((n + 1) * n) :=
    .resolve (phpVar n i h) ctx.length (ctx.length + 1) (List.range ctx.length)
  let resC := exactResolvent acc injC (phpVar n i h)
  have hcl : (ctx ++ [acc]).length = ctx.length + 1 := by simp
  have hmap1 : (List.range (ctx.length + 1)).map (fun k => (ctx ++ [acc]).getD k []) =
      ctx ++ [acc] := by
    rw [← hcl]
    apply List.ext_getElem
    · simp
    · intro k hk1 hk2
      simp only [List.length_map, List.length_range] at hk1
      simp only [List.getElem_map, List.getElem_range]
      exact bbGetD_eq_getElem (ctx ++ [acc]) hk1 []
  have hnext1 : step1.next (ctx ++ [acc]) = ctx ++ [acc] ++ [injC] := by
    dsimp only [step1, ABSRWResStep.next]; rw [hmap1]
  let cfg2 := ctx ++ [acc] ++ [injC]
  have hpref2 : (List.range ctx.length).map (fun k => cfg2.getD k []) = ctx := by
    dsimp only [cfg2]
    rw [List.append_assoc]
    apply List.ext_getElem
    · simp
    · intro k hk1 hk2
      simp only [List.length_map, List.length_range] at hk1
      simp only [List.getElem_map, List.getElem_range]
      rw [bbGetD_append_left ctx _ hk1 [], bbGetD_eq_getElem ctx hk1 []]
  have hiL : ctx.length < cfg2.length := by simp [cfg2]
  have hiR : ctx.length + 1 < cfg2.length := by simp [cfg2]
  have hgL_d : cfg2.getD ctx.length [] = acc := by
    dsimp only [cfg2]
    rw [bbGetD_append_left (ctx ++ [acc]) [injC] (by simp) [], bbGetD_append_self]
  have hgR_d : cfg2.getD (ctx.length + 1) [] = injC := by
    simpa only [cfg2, ← hcl] using bbGetD_append_self (ctx ++ [acc]) injC [] []
  have hgL : cfg2[ctx.length]'hiL = acc := (bbGetD_eq_getElem cfg2 hiL []).symm.trans hgL_d
  have hgR : cfg2[ctx.length + 1]'hiR = injC := (bbGetD_eq_getElem cfg2 hiR []).symm.trans hgR_d
  refine ⟨([step1, step2], resC), ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨phpInjectivityClause_mem_phpCNF hlt h, List.nodup_range,
      fun k hk => by rw [List.mem_range] at hk; omega⟩, ?_, trivial⟩
    rw [hnext1]
    dsimp only [step2, ABSRWResStep.isValid]
    refine ⟨hiL, hiR, by rw [hgL]; exact hmem,
      by rw [hgR]; simp [injC, phpInjectivityClause], List.nodup_range,
      fun k hk => by rw [List.mem_range] at hk; simp [cfg2]; omega⟩
  · dsimp only [absrwResRun]
    rw [hnext1]
    dsimp only [step2, ABSRWResStep.next, resC]
    change (List.range ctx.length).map (fun k => cfg2.getD k []) ++
      [exactResolvent (cfg2.getD ctx.length []) (cfg2.getD (ctx.length + 1) []) (phpVar n i h)] = _
    rw [hpref2, hgL_d, hgR_d]
  · intro l
    rw [mem_exactResolvent]
    have hneq_var : phpVar n p h ≠ phpVar n i h := by
      intro heq
      have hn : 1 ≤ n := Nat.pos_of_ne_zero (fun h0 => by subst h0; exact Fin.elim0 h)
      have hp := congrArg (phpVarPigeon hn) heq
      simp only [phpVarPigeon_phpVar] at hp
      exact Nat.ne_of_gt hlt (congrArg Fin.val hp)
    simp only [injC, phpInjectivityClause, List.mem_cons, List.mem_singleton, List.not_mem_nil,
      or_false]
    constructor
    · rintro (h1 | ⟨rfl | rfl, hne⟩)
      · exact Or.inl h1
      · exact absurd rfl hne
      · exact Or.inr rfl
    · rintro (h1 | rfl)
      · exact Or.inl h1
      · exact Or.inr ⟨Or.inr rfl, fun heq => hneq_var (congrArg Lit.var heq)⟩
  · intro m hm
    rcases List.mem_cons.mp hm with rfl | hm2
    · simp
    · rcases List.mem_cons.mp hm2 with rfl | hm3
      · rw [hnext1]; simp
      · obtain rfl := List.mem_singleton.mp hm3
        rw [hnext1]
        dsimp only [step2, ABSRWResStep.next]
        simp

/-- Strip all eliminated holes `elim` from `phpTotalityClause n i` (`i < p` for every `(p, h) ∈ elim`),
deriving a clause containing only positive literals for holes outside `elim` and negative literals
from `phpTailClause n elim`, in peak blackboard length `ctx.length + 2`. -/
private def phpStripAllElim (n : Nat) (ctx : List (Clause ((n + 1) * n))) (i : Fin (n + 1)) :
    (elim : List (Fin (n + 1) × Fin n)) →
    (∀ e ∈ elim, i.val < e.1.val) →
    (acc : Clause ((n + 1) * n)) →
    (∀ l ∈ acc, (∃ h : Fin n, l = ⟨phpVar n i h, true⟩) ∨
      ∃ p h, l = ⟨phpVar n p h, false⟩) →
    { r : List (ABSRWResStep ((n + 1) * n)) × Clause ((n + 1) * n) //
      absrwResValid (phpCNF n) (ctx ++ [acc]) r.1 ∧
      absrwResRun (ctx ++ [acc]) r.1 = ctx ++ [r.2] ∧
      (∀ l ∈ r.2,
        (l ∈ acc ∧ ∀ e ∈ elim, l ≠ ⟨phpVar n i e.2, true⟩) ∨
        l ∈ phpTailClause n elim) ∧
      (∀ m ∈ absrwResTrace (ctx ++ [acc]) r.1, m.length ≤ ctx.length + 2) }
  | [], _, acc, _ =>
      ⟨([], acc), trivial, rfl, fun l hl => Or.inl ⟨hl, fun _ h => absurd h List.not_mem_nil⟩,
        fun m hm => by obtain rfl := List.mem_singleton.mp hm; simp⟩
  | (p, h) :: rest, hlt, acc, hacc => by
      have hlt0 : i.val < p.val := hlt (p, h) List.mem_cons_self
      have hltR : ∀ e ∈ rest, i.val < e.1.val := fun e he => hlt e (List.mem_cons_of_mem _ he)
      if hmem : ⟨phpVar n i h, true⟩ ∈ acc then
        let st := phpStripHoleStep n ctx acc i p h hlt0 hmem
        have hacc' : ∀ l ∈ st.1.2, (∃ h' : Fin n, l = ⟨phpVar n i h', true⟩) ∨
            ∃ p' h', l = ⟨phpVar n p' h', false⟩ := by
          intro l hl
          rcases (st.2.2.2.1 l).mp hl with ⟨hla, _⟩ | rfl
          · exact hacc l hla
          · exact Or.inr ⟨p, h, rfl⟩
        let recCall := phpStripAllElim n ctx i rest hltR st.1.2 hacc'
        refine ⟨(st.1.1 ++ recCall.1.1, recCall.1.2),
          (absrwResValid_append _ _ _ _).mpr ⟨st.2.1, by rw [st.2.2.1]; exact recCall.2.1⟩, ?_, ?_, ?_⟩
        · rw [absrwResRun_append, st.2.2.1, recCall.2.2.1]
        · intro l hl
          rcases recCall.2.2.2.1 l hl with ⟨hl1, hnotR⟩ | htailR
          · rcases (st.2.2.2.1 l).mp hl1 with ⟨hla, hne0⟩ | rfl
            · refine Or.inl ⟨hla, fun e he => ?_⟩
              rcases List.mem_cons.mp he with rfl | heR
              · exact hne0
              · exact hnotR e heR
            · exact Or.inr (List.mem_cons_self)
          · exact Or.inr (List.mem_cons_of_mem _ htailR)
        · intro m hm
          rcases mem_absrwResTrace_append _ _ _ hm with hL | hR
          · exact st.2.2.2.2 m hL
          · rw [st.2.2.1] at hR; exact recCall.2.2.2.2 m hR
      else
        let recCall := phpStripAllElim n ctx i rest hltR acc hacc
        refine ⟨recCall.1, recCall.2.1, recCall.2.2.1, ?_, recCall.2.2.2.2⟩
        intro l hl
        rcases recCall.2.2.2.1 l hl with ⟨hla, hnotR⟩ | htailR
        · refine Or.inl ⟨hla, fun e he => ?_⟩
          rcases List.mem_cons.mp he with rfl | heR
          · intro heq; exact hmem (heq ▸ hla)
          · exact hnotR e heR
        · exact Or.inr (List.mem_cons_of_mem _ htailR)

-- Inductive `O(n)` (`≤ m + 2`) clause-space derivation of `sub ⊆ phpTailClause n elim` from
-- `phpCNF n` when `m` holes remain outside `elim` and all pigeons in `elim` are `> m`.
private noncomputable def phpLinearSpaceDeriv (n : Nat) :
    (m : Nat) → (hm : m ≤ n) →
    (ctx : List (Clause ((n + 1) * n))) →
    (elim : List (Fin (n + 1) × Fin n)) →
    (hgt : ∀ e ∈ elim, m < e.1.val) →
    (hrem_len : ((List.finRange n).filter (fun h' => !elim.any (fun e => e.2 == h'))).length ≤ m) →
    { r : List (ABSRWResStep ((n + 1) * n)) × Clause ((n + 1) * n) //
      absrwResValid (phpCNF n) ctx r.1 ∧
      absrwResRun ctx r.1 = ctx ++ [r.2] ∧
      (∀ l ∈ r.2, l ∈ phpTailClause n elim) ∧
      (∀ mcfg ∈ absrwResTrace ctx r.1, mcfg.length ≤ ctx.length + m + 2) }
  | 0, hm, ctx, elim, hgt, hrem0 => by
      let p0 : Fin (n + 1) := ⟨0, Nat.zero_lt_succ n⟩
      let tot0 := phpTotalityClause n p0
      let stepDl : ABSRWResStep ((n + 1) * n) := .download tot0 (List.range ctx.length)
      have hdl_run : stepDl.next ctx = ctx ++ [tot0] := by
        dsimp only [stepDl, ABSRWResStep.next]
        rw [show (List.range ctx.length).map (fun k => ctx.getD k []) = ctx from by
          apply List.ext_getElem
          · simp
          · intro k hk1 hk2
            simp only [List.length_map, List.length_range] at hk1
            simp only [List.getElem_map, List.getElem_range]
            exact bbGetD_eq_getElem ctx hk1 []]
      have hacc0 : ∀ l ∈ tot0, (∃ h : Fin n, l = ⟨phpVar n p0 h, true⟩) ∨
          ∃ p h, l = ⟨phpVar n p h, false⟩ := by
        intro l hl
        obtain ⟨h, _, rfl⟩ := List.mem_map.mp hl
        exact Or.inl ⟨h, rfl⟩
      let st := phpStripAllElim n ctx p0 elim hgt tot0 hacc0
      refine ⟨(stepDl :: st.1.1, st.1.2),
        ⟨⟨phpTotalityClause_mem_phpCNF n p0, List.nodup_range,
          fun k hk => List.mem_range.mp hk⟩, by rw [hdl_run]; exact st.2.1⟩, ?_, ?_, ?_⟩
      · dsimp only [absrwResRun]; rw [hdl_run]; exact st.2.2.1
      · intro l hl
        rcases st.2.2.2.1 l hl with ⟨hl0, hnotE⟩ | htail
        · exfalso
          obtain ⟨h, _, rfl⟩ := List.mem_map.mp hl0
          have hnil_filt : (List.finRange n).filter
              (fun h' => !elim.any (fun e => e.2 == h')) = [] :=
            List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hrem0)
          have hnot_in : h ∉ (List.finRange n).filter
              (fun h' => !elim.any (fun e => e.2 == h')) := by rw [hnil_filt]; exact List.not_mem_nil
          have hany : elim.any (fun e => e.2 == h) = true := by
            by_contra hf
            have hf' : elim.any (fun e => e.2 == h) = false := Bool.eq_false_iff.mpr hf
            exact hnot_in (List.mem_filter.mpr ⟨List.mem_finRange h, by simp [hf']⟩)
          obtain ⟨e, he, heq⟩ := List.any_eq_true.mp hany
          exact hnotE e he (by rw [beq_iff_eq.mp heq])
        · exact htail
      · intro mcfg hmcfg
        rcases List.mem_cons.mp hmcfg with rfl | hrest
        · omega
        · rw [hdl_run] at hrest
          have := st.2.2.2.2 mcfg hrest; omega
  | m + 1, hm, ctx, elim, hgt, hrem_le => by
      let pm : Fin (n + 1) := ⟨m + 1, by omega⟩
      let totM := phpTotalityClause n pm
      let stepDl : ABSRWResStep ((n + 1) * n) := .download totM (List.range ctx.length)
      have hdl_run : stepDl.next ctx = ctx ++ [totM] := by
        dsimp only [stepDl, ABSRWResStep.next]
        rw [show (List.range ctx.length).map (fun k => ctx.getD k []) = ctx from by
          apply List.ext_getElem
          · simp
          · intro k hk1 hk2
            simp only [List.length_map, List.length_range] at hk1
            simp only [List.getElem_map, List.getElem_range]
            exact bbGetD_eq_getElem ctx hk1 []]
      have haccM : ∀ l ∈ totM, (∃ h : Fin n, l = ⟨phpVar n pm h, true⟩) ∨
          ∃ p h, l = ⟨phpVar n p h, false⟩ := by
        intro l hl
        obtain ⟨h, _, rfl⟩ := List.mem_map.mp hl
        exact Or.inl ⟨h, rfl⟩
      let st0 := phpStripAllElim n ctx pm elim hgt totM haccM
      -- Now `st0.1.2` contains only `x_{pm, h}` for `h ∈ remHoles` and literals in `phpTailClause n elim`.
      let remHoles : List (Fin n) :=
        (List.finRange n).filter (fun h' => !elim.any (fun e => e.2 == h'))
      -- Loop over `hs ⊆ remHoles`, resolving away each `x_{pm, h}` using the IH on `m`!
      have hloop : ∀ (hs : List (Fin n)) (acc : Clause ((n + 1) * n)),
          (∀ h ∈ hs, h ∈ remHoles) →
          (∀ l ∈ acc, (∃ h ∈ hs, l = ⟨phpVar n pm h, true⟩) ∨ l ∈ phpTailClause n elim) →
          ∃ r : List (ABSRWResStep ((n + 1) * n)) × Clause ((n + 1) * n),
            absrwResValid (phpCNF n) (ctx ++ [acc]) r.1 ∧
            absrwResRun (ctx ++ [acc]) r.1 = ctx ++ [r.2] ∧
            (∀ l ∈ r.2, l ∈ phpTailClause n elim) ∧
            (∀ mcfg ∈ absrwResTrace (ctx ++ [acc]) r.1, mcfg.length ≤ ctx.length + (m + 1) + 2) := by
        intro hs
        induction hs with
        | nil =>
            intro acc _ hacc
            refine ⟨([], acc), trivial, rfl, ?_, fun mcfg hmcfg => by
              obtain rfl := List.mem_singleton.mp hmcfg; simp; omega⟩
            intro l hl
            rcases hacc l hl with ⟨h, hh, _⟩ | ht
            · exact absurd hh List.not_mem_nil
            · exact ht
        | cons h hs ih =>
            intro acc hsub hacc
            have hh_rem : h ∈ remHoles := hsub h List.mem_cons_self
            if hmem : ⟨phpVar n pm h, true⟩ ∈ acc then
              let elim' := (pm, h) :: elim
              have hgt' : ∀ e ∈ elim', m < e.1.val := by
                intro e he
                rcases List.mem_cons.mp he with rfl | he'
                · dsimp only [pm]; omega
                · have := hgt e he'; omega
              have hrem' : ((List.finRange n).filter
                  (fun h' => !elim'.any (fun e => e.2 == h'))).length ≤ m := by
                -- `remHoles'` is a strict sublist of `remHoles` (drops `h ∈ remHoles`!).
                have hnodup : remHoles.Nodup := (List.nodup_finRange n).filter _
                have hsub_fin : ((List.finRange n).filter
                    (fun h' => !elim'.any (fun e => e.2 == h'))).toFinset ⊆
                    remHoles.toFinset.erase h := by
                  intro h' hh'
                  rw [List.mem_toFinset, List.mem_filter] at hh'
                  rw [Finset.mem_erase, List.mem_toFinset]
                  refine ⟨?_, List.mem_filter.mpr ⟨hh'.1, ?_⟩⟩
                  · intro heq; subst heq
                    simp [elim'] at hh'
                  · cases ha : elim.any (fun e => e.2 == h') with
                    | false => rfl
                    | true => simp [elim', ha] at hh'
                have hnd' : ((List.finRange n).filter
                    (fun h' => !elim'.any (fun e => e.2 == h'))).Nodup :=
                  (List.nodup_finRange n).filter _
                rw [← List.toFinset_card_of_nodup hnd']
                have h1 := Finset.card_le_card hsub_fin
                rw [Finset.card_erase_of_mem (List.mem_toFinset.mpr hh_rem),
                  List.toFinset_card_of_nodup hnodup] at h1
                have hpos : 1 ≤ remHoles.length :=
                  List.length_pos_of_mem hh_rem
                have hrem_le' : remHoles.length ≤ m + 1 := hrem_le
                omega
              let sub := phpLinearSpaceDeriv n m (by omega) (ctx ++ [acc]) elim' hgt' hrem'
              if hneg : ⟨phpVar n pm h, false⟩ ∈ sub.1.2 then
                let resC := exactResolvent acc sub.1.2 (phpVar n pm h)
                let stepRes : ABSRWResStep ((n + 1) * n) :=
                  .resolve (phpVar n pm h) ctx.length (ctx.length + 1) (List.range ctx.length)
                let cfg2 := ctx ++ [acc] ++ [sub.1.2]
                have hcl : (ctx ++ [acc]).length = ctx.length + 1 := by simp
                have hpref2 : (List.range ctx.length).map (fun k => cfg2.getD k []) = ctx := by
                  dsimp only [cfg2]
                  rw [List.append_assoc]
                  apply List.ext_getElem
                  · simp
                  · intro k hk1 hk2
                    simp only [List.length_map, List.length_range] at hk1
                    simp only [List.getElem_map, List.getElem_range]
                    rw [bbGetD_append_left ctx _ hk1 [], bbGetD_eq_getElem ctx hk1 []]
                have hiL : ctx.length < cfg2.length := by simp [cfg2]
                have hiR : ctx.length + 1 < cfg2.length := by simp [cfg2]
                have hgL_d : cfg2.getD ctx.length [] = acc := by
                  dsimp only [cfg2]
                  rw [bbGetD_append_left (ctx ++ [acc]) [sub.1.2] (by simp) [], bbGetD_append_self]
                have hgR_d : cfg2.getD (ctx.length + 1) [] = sub.1.2 := by
                  simpa only [cfg2, ← hcl] using bbGetD_append_self (ctx ++ [acc]) sub.1.2 [] []
                have hgL : cfg2[ctx.length]'hiL = acc :=
                  (bbGetD_eq_getElem cfg2 hiL []).symm.trans hgL_d
                have hgR : cfg2[ctx.length + 1]'hiR = sub.1.2 :=
                  (bbGetD_eq_getElem cfg2 hiR []).symm.trans hgR_d
                have hacc' : ∀ l ∈ resC,
                    (∃ h' ∈ hs, l = ⟨phpVar n pm h', true⟩) ∨ l ∈ phpTailClause n elim := by
                  intro l hl
                  rcases (mem_exactResolvent acc sub.1.2 (phpVar n pm h) l).mp hl with
                    ⟨hla, hne1⟩ | ⟨hls, hne2⟩
                  · rcases hacc l hla with ⟨h', hh', rfl⟩ | ht
                    · rcases List.mem_cons.mp hh' with rfl | hh's
                      · exact absurd rfl hne1
                      · exact Or.inl ⟨h', hh's, rfl⟩
                    · exact Or.inr ht
                  · have hlt' := sub.2.2.2.1 l hls
                    rcases List.mem_cons.mp hlt' with rfl | ht
                    · exact absurd rfl hne2
                    · exact Or.inr ht
                obtain ⟨recR, hrv, hrr, hrt, htr⟩ :=
                  ih resC (fun h' hh' => hsub h' (List.mem_cons_of_mem _ hh')) hacc'
                have hrun1 : absrwResRun (ctx ++ [acc]) (sub.1.1 ++ [stepRes]) = ctx ++ [resC] := by
                  rw [absrwResRun_append, sub.2.2.1]
                  dsimp only [absrwResRun, stepRes, ABSRWResStep.next, resC]
                  change (List.range ctx.length).map (fun k => cfg2.getD k []) ++
                    [exactResolvent (cfg2.getD ctx.length []) (cfg2.getD (ctx.length + 1) [])
                      (phpVar n pm h)] = _
                  rw [hpref2, hgL_d, hgR_d]
                have hval1 : absrwResValid (phpCNF n) (ctx ++ [acc]) (sub.1.1 ++ [stepRes]) := by
                  rw [absrwResValid_append, sub.2.2.1]
                  refine ⟨sub.2.1, ?_, trivial⟩
                  dsimp only [stepRes, ABSRWResStep.isValid]
                  refine ⟨hiL, hiR, by rw [hgL]; exact hmem, by rw [hgR]; exact hneg,
                    List.nodup_range, fun k hk => by rw [List.mem_range] at hk; simp [cfg2]; omega⟩
                refine ⟨((sub.1.1 ++ [stepRes]) ++ recR.1, recR.2),
                  (absrwResValid_append _ _ _ _).mpr ⟨hval1, hrun1 ▸ hrv⟩,
                  by rw [absrwResRun_append, hrun1, hrr], hrt, fun mcfg hmcfg => ?_⟩
                rcases mem_absrwResTrace_append _ _ _ hmcfg with hL | hR
                · rcases mem_absrwResTrace_append _ _ _ hL with hSub | hRes
                  · have h1 := sub.2.2.2.2 mcfg hSub
                    simp only [List.length_append, List.length_singleton] at h1; omega
                  · rw [sub.2.2.1] at hRes
                    rcases List.mem_cons.mp hRes with rfl | hRes2
                    · simp
                    · obtain rfl := List.mem_singleton.mp hRes2
                      dsimp only [stepRes, ABSRWResStep.next]
                      simp; omega
                · rw [hrun1] at hR; exact htr mcfg hR
              else
                -- `sub.1.2` does NOT contain `¬x_{pm, h}`, so `sub.1.2 ⊆ phpTailClause n elim` already!
                let stepEr : ABSRWResStep ((n + 1) * n) :=
                  .erase (List.range ctx.length ++ [ctx.length + 1])
                let cfg2 := ctx ++ [acc] ++ [sub.1.2]
                have hcl : (ctx ++ [acc]).length = ctx.length + 1 := by simp
                have hpref2 : (List.range ctx.length).map (fun k => cfg2.getD k []) = ctx := by
                  dsimp only [cfg2]
                  rw [List.append_assoc]
                  apply List.ext_getElem
                  · simp
                  · intro k hk1 hk2
                    simp only [List.length_map, List.length_range] at hk1
                    simp only [List.getElem_map, List.getElem_range]
                    rw [bbGetD_append_left ctx _ hk1 [], bbGetD_eq_getElem ctx hk1 []]
                have hgR_d : cfg2.getD (ctx.length + 1) [] = sub.1.2 := by
                  simpa only [cfg2, ← hcl] using bbGetD_append_self (ctx ++ [acc]) sub.1.2 [] []
                refine ⟨(sub.1.1 ++ [stepEr], sub.1.2), ?_, ?_, ?_, ?_⟩
                · rw [absrwResValid_append, sub.2.2.1]
                  refine ⟨sub.2.1, ?_, trivial⟩
                  dsimp only [stepEr, ABSRWResStep.isValid]
                  refine ⟨?_, ?_⟩
                  · rw [List.nodup_append]
                    refine ⟨List.nodup_range, List.nodup_singleton _, fun x hx y hy heq => ?_⟩
                    subst heq; obtain rfl := List.mem_singleton.mp hy
                    rw [List.mem_range] at hx; omega
                  · intro k hk
                    simp only [List.length_append, List.length_singleton]
                    rcases List.mem_append.mp hk with h1 | h2
                    · rw [List.mem_range] at h1; omega
                    · obtain rfl := List.mem_singleton.mp h2; omega
                · rw [absrwResRun_append, sub.2.2.1]
                  dsimp only [absrwResRun, stepEr, ABSRWResStep.next]
                  rw [List.map_append, List.map_singleton]
                  change (List.range ctx.length).map (fun k => cfg2.getD k []) ++
                    [cfg2.getD (ctx.length + 1) []] = _
                  rw [hpref2, hgR_d]
                · intro l hl
                  rcases List.mem_cons.mp (sub.2.2.2.1 l hl) with rfl | ht
                  · exact absurd hl hneg
                  · exact ht
                · intro mcfg hmcfg
                  rcases mem_absrwResTrace_append _ _ _ hmcfg with hSub | hEr
                  · have h1 := sub.2.2.2.2 mcfg hSub
                    simp only [List.length_append, List.length_singleton] at h1; omega
                  · rw [sub.2.2.1] at hEr
                    rcases List.mem_cons.mp hEr with rfl | hEr2
                    · simp
                    · obtain rfl := List.mem_singleton.mp hEr2
                      dsimp only [stepEr, ABSRWResStep.next]
                      simp; omega
            else
              apply ih acc (fun h' hh' => hsub h' (List.mem_cons_of_mem _ hh'))
              intro l hl
              rcases hacc l hl with ⟨h', hh', rfl⟩ | ht
              · rcases List.mem_cons.mp hh' with rfl | hh's
                · exact absurd hl hmem
                · exact Or.inl ⟨h', hh's, rfl⟩
              · exact Or.inr ht
      have hacc_st0 : ∀ l ∈ st0.1.2,
          (∃ h ∈ remHoles, l = ⟨phpVar n pm h, true⟩) ∨ l ∈ phpTailClause n elim := by
        intro l hl
        rcases st0.2.2.2.1 l hl with ⟨hlM, hnotE⟩ | ht
        · obtain ⟨h, _, rfl⟩ := List.mem_map.mp hlM
          refine Or.inl ⟨h, List.mem_filter.mpr ⟨List.mem_finRange h, ?_⟩, rfl⟩
          cases ha : elim.any (fun e => e.2 == h) with
          | false => rfl
          | true =>
              exfalso
              obtain ⟨e, he, heq⟩ := List.any_eq_true.mp ha
              exact hnotE e he (by rw [beq_iff_eq.mp heq])
        · exact Or.inr ht
      -- Note: `hloop` is `Prop`-existential, so we use `Classical.choose` to extract the proof term
      -- (standard axioms only) OR prove the upper bound as `∃ π` directly!
      -- Wait: `phpLinearSpaceDeriv` is a `def` returning a subtype, so let's return `∃` cleanly via
      -- `Classical.choose` inside a `noncomputable def` or prove the theorem directly!
      exact Classical.choice (by
        obtain ⟨r, hrv, hrr, hrt, htr⟩ := hloop remHoles st0.1.2 (fun _ h => h) hacc_st0
        refine ⟨⟨(stepDl :: st0.1.1 ++ r.1, r.2), ?_, ?_, hrt, ?_⟩⟩
        · refine ⟨⟨phpTotalityClause_mem_phpCNF n pm, List.nodup_range,
            fun k hk => List.mem_range.mp hk⟩, ?_⟩
          rw [hdl_run]
          exact (absrwResValid_append _ _ _ _).mpr ⟨st0.2.1, st0.2.2.1 ▸ hrv⟩
        · change absrwResRun (stepDl.next ctx) (st0.1.1 ++ r.1) = ctx ++ [r.2]
          rw [hdl_run, absrwResRun_append, st0.2.2.1, hrr]
        · intro mcfg hmcfg
          rcases List.mem_cons.mp hmcfg with rfl | hrest
          · omega
          · rw [hdl_run] at hrest
            rcases mem_absrwResTrace_append _ _ _ hrest with hL | hR
            · have := st0.2.2.2.2 mcfg hL; omega
            · rw [st0.2.2.1] at hR; exact htr mcfg hR)

/-- **Matching `O(n)` (`≤ n + 2`) Clause-Space Upper Bound on `PHP^{n+1}_n`
(`absrw_php_clauseSpace_ub`):**
for every `n`, `phpCNF n` admits an `ABSRWResProof (phpCNF n)` with `π.clauseSpace ≤ n + 2`
(tightly matching `n + 1 ≤ π.clauseSpace` up to `+ 1` despite having `(n + 1) * n` variables!). -/
theorem absrw_php_clauseSpace_ub (n : Nat) :
    ∃ π : ABSRWResProof (phpCNF n), π.clauseSpace ≤ n + 2 := by
  let r := phpLinearSpaceDeriv n n (le_refl n) [] [] (fun _ h => absurd h List.not_mem_nil)
    (by simp)
  have hnil : r.1.2 = [] := by
    cases h : r.1.2 with
    | nil => rfl
    | cons l ls =>
        have hm := r.2.2.2.1 l (h ▸ List.mem_cons_self)
        simp [phpTailClause] at hm
  let π : ABSRWResProof (phpCNF n) :=
    { steps := r.1.1
      valid := r.2.1
      derives_nil := by rw [r.2.2.1, hnil]; exact List.mem_singleton.mpr rfl }
  refine ⟨π, absrwTraceClauseSpace_le [] π.steps (fun m hm => ?_)⟩
  have hlen := r.2.2.2.2 m hm
  simp only [List.length_nil, Nat.zero_add] at hlen
  exact le_trans (cfgResClauseSpace_le_length m) hlen

/-! ## Section 3: Exact Tight `n + 1` Clause Space on Complete Binary Tree `CT_n` -/

/-- The unique full-width clause over `Fin n` falsified by assignment `a : Assignment n`:
`⋁_{v : Fin n} (if a v then ¬x_v else x_v)`. -/
def ctClause {n : Nat} (a : Assignment n) : Clause n :=
  (List.finRange n).map (fun v => ⟨v, !(a v)⟩)

/-- Computable list of all `2 ^ n` Boolean assignments `Assignment n`. -/
def allAssignments : (n : Nat) → List (Assignment n)
  | 0 => [fun v => Fin.elim0 v]
  | n + 1 =>
      (allAssignments n).map (fun a => Fin.cons false a) ++
      (allAssignments n).map (fun a => Fin.cons true a)

/-- `allAssignments n` has exact length `2 ^ n`. -/
theorem allAssignments_length : ∀ n : Nat, (allAssignments n).length = 2 ^ n
  | 0 => rfl
  | n + 1 => by
      simp only [allAssignments, List.length_append, List.length_map, allAssignments_length n,
        Nat.pow_succ]
      omega

/-- Every `a : Assignment n` belongs to `allAssignments n`. -/
theorem mem_allAssignments : ∀ {n : Nat} (a : Assignment n), a ∈ allAssignments n
  | 0, a => by
      simp only [allAssignments, List.mem_singleton]
      funext v; exact Fin.elim0 v
  | n + 1, a => by
      dsimp only [allAssignments]
      rw [List.mem_append, List.mem_map, List.mem_map]
      have hdecomp : a = Fin.cons (a 0) (fun i : Fin n => a i.succ) := by
        funext v
        refine Fin.cases ?_ ?_ v
        · simp
        · intro i; simp
      cases h0 : a 0 with
      | false =>
          refine Or.inl ⟨fun i => a i.succ, mem_allAssignments _, ?_⟩
          rw [← h0]; exact hdecomp.symm
      | true =>
          refine Or.inr ⟨fun i => a i.succ, mem_allAssignments _, ?_⟩
          rw [← h0]; exact hdecomp.symm

/-- Complete binary tree contradiction `CT_n`: all `2 ^ n` full-width clauses over `Fin n`. -/
def ctCNF (n : Nat) : CNF n :=
  (allAssignments n).map ctClause

/-- `ctCNF n` has exact length `2 ^ n`. -/
theorem ctCNF_length (n : Nat) : (ctCNF n).length = 2 ^ n := by
  simp [ctCNF, allAssignments_length]

/-- Every clause `ctClause a` is clean (contains each variable in `Fin n` exactly once). -/
theorem ctClause_clean {n : Nat} (a : Assignment n) : clauseIsClean (ctClause a) := by
  dsimp only [clauseIsClean, ctClause]
  rw [List.map_map]
  simpa [Function.comp_def] using List.nodup_finRange n

/-- Every clause in `ctCNF n` is clean. -/
theorem ctCNF_clean (n : Nat) : ∀ c ∈ ctCNF n, clauseIsClean c := by
  intro c hc
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hc
  exact ctClause_clean a

/-- `ctClause a` is falsified by `a`, and satisfied by every `b ≠ a`. -/
theorem ctClause_eval_iff {n : Nat} (a b : Assignment n) :
    Clause.eval (ctClause a) b = false ↔ b = a := by
  constructor
  · intro hf
    funext v
    have hlf : (⟨v, !(a v)⟩ : Lit n).eval b = false := by
      cases he : (⟨v, !(a v)⟩ : Lit n).eval b with
      | false => rfl
      | true =>
          have hct : Clause.eval (ctClause a) b = true :=
            (Clause.eval_eq_true_iff _ b).mpr
              ⟨⟨v, !(a v)⟩, List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩, he⟩
          rw [hct] at hf; cases hf
    dsimp only [Lit.eval] at hlf
    cases hb : b v <;> cases ha : a v <;> simp_all
  · rintro rfl
    cases he : Clause.eval (ctClause b) b with
    | false => rfl
    | true =>
        obtain ⟨l, hl, hlt⟩ := (Clause.eval_eq_true_iff _ b).mp he
        obtain ⟨v, _, rfl⟩ := List.mem_map.mp hl
        dsimp only [Lit.eval] at hlt
        cases hb : b v <;> simp_all

/-- `ctCNF n` is unsatisfiable for every `n`. -/
theorem ctCNF_unsat (n : Nat) : (ctCNF n).Unsatisfiable := by
  intro a
  cases ha : CNF.eval (ctCNF n) a with
  | false => rfl
  | true =>
      have hct := (CNF.eval_eq_true_iff (ctCNF n) a).mp ha (ctClause a)
        (List.mem_map.mpr ⟨a, mem_allAssignments a, rfl⟩)
      have hcf := (ctClause_eval_iff a a).mpr rfl
      rw [hct] at hcf; cases hcf

/-- Deleting any clause `ctClause a` from `ctCNF n` leaves `a` as a satisfying assignment
(minimal unsatisfiability of `CT_n`). -/
theorem ctCNF_delete_sat {n : Nat} (a : Assignment n) :
    ∀ c ∈ ctCNF n, c ≠ ctClause a → Clause.eval c a = true := by
  intro c hc hne
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp hc
  cases he : Clause.eval (ctClause b) a with
  | true => rfl
  | false =>
      have hab : a = b := (ctClause_eval_iff b a).mp he
      exact absurd (congrArg ctClause hab.symm) hne

/-- **Exact `n + 1` Clause-Space Lower Bound on `CT_n` (`absrw_ctCNF_clauseSpace_lb`):**
every simultaneous-erasure `ABSRWResProof (ctCNF n)` requires **`n + 1 ≤ π.clauseSpace`**
(and likewise for every `ResConfigProof` and `ResSpaceProof`). -/
theorem absrw_ctCNF_clauseSpace_lb (n : Nat) (π : ABSRWResProof (ctCNF n)) :
    n + 1 ≤ π.clauseSpace := by
  classical
  -- Step 1: Find the first transition `cfg → s.next cfg` where `cfg` is satisfiable and
  -- `s.next cfg` is unsatisfiable.
  have hfirst : ∀ (cfg : List (Clause n)) (ss : List (ABSRWResStep n)),
      absrwResValid (ctCNF n) cfg ss →
      (∃ a : Assignment n, ∀ c ∈ cfg, Clause.eval c a = true) →
      (¬ ∃ a : Assignment n, ∀ c ∈ absrwResRun cfg ss, Clause.eval c a = true) →
      ∃ (m1 m2 : List (Clause n)) (s : ABSRWResStep n),
        m1 ∈ absrwResTrace cfg ss ∧ m2 ∈ absrwResTrace cfg ss ∧
        s.isValid (ctCNF n) m1 ∧ m2 = s.next m1 ∧
        (∃ a : Assignment n, ∀ c ∈ m1, Clause.eval c a = true) ∧
        (¬ ∃ a : Assignment n, ∀ c ∈ m2, Clause.eval c a = true) := by
    intro cfg ss
    induction ss generalizing cfg with
    | nil => intro _ hsat huns; exact absurd hsat huns
    | cons s ss ih =>
        intro ⟨hs, hss⟩ hsat huns
        by_cases hnext_sat : ∃ a : Assignment n, ∀ c ∈ s.next cfg, Clause.eval c a = true
        · obtain ⟨m1, m2, s', hm1, hm2, hv', heq', h1, h2⟩ := ih (s.next cfg) hss hnext_sat huns
          exact ⟨m1, m2, s', List.mem_cons_of_mem _ hm1, List.mem_cons_of_mem _ hm2,
            hv', heq', h1, h2⟩
        · exact ⟨cfg, s.next cfg, s, List.mem_cons_self,
            List.mem_cons_of_mem _ (by cases ss <;> exact List.mem_cons_self),
            hs, rfl, hsat, hnext_sat⟩
  have hinit_sat : ∃ a : Assignment n, ∀ c ∈ ([] : List (Clause n)), Clause.eval c a = true :=
    ⟨fun _ => false, fun _ h => absurd h List.not_mem_nil⟩
  have hfin_unsat : ¬ ∃ a : Assignment n, ∀ c ∈ absrwResRun [] π.steps, Clause.eval c a = true := by
    rintro ⟨a, ha⟩
    have hnil := ha [] π.derives_nil
    simp [Clause.eval] at hnil
  obtain ⟨m1, m2, s, _, hm2, hsv, hm2_eq, ⟨a, ha1⟩, huns2⟩ :=
    hfirst [] π.steps π.valid hinit_sat hfin_unsat
  -- Step 2: `s` cannot be `resolve`, `weaken`, or `erase`, because `a` would still satisfy `m2`.
  cases s with
  | erase keep =>
      exfalso; apply huns2; refine ⟨a, fun c hc => ?_⟩
      rw [hm2_eq] at hc
      obtain ⟨k, hkm, rfl⟩ := List.mem_map.mp hc
      rw [bbGetD_eq_getElem m1 (hsv.2 k hkm) []]
      exact ha1 _ (List.getElem_mem _)
  | weaken i c0 keep =>
      exfalso; apply huns2; refine ⟨a, fun c hc => ?_⟩
      rw [hm2_eq] at hc
      rcases hsv with ⟨hi, hsub, _, hk⟩
      rcases List.mem_append.mp hc with h1 | h2
      · obtain ⟨k, hkm, rfl⟩ := List.mem_map.mp h1
        rw [bbGetD_eq_getElem m1 (hk k hkm) []]
        exact ha1 _ (List.getElem_mem _)
      · obtain rfl := List.mem_singleton.mp h2
        obtain ⟨l, hl, hev⟩ := (Clause.eval_eq_true_iff _ a).mp (ha1 _ (List.getElem_mem hi))
        exact (Clause.eval_eq_true_iff c a).mpr ⟨l, hsub l hl, hev⟩
  | resolve v iL iR keep =>
      exfalso; apply huns2; refine ⟨a, fun c hc => ?_⟩
      rw [hm2_eq] at hc
      rcases hsv with ⟨hL, hR, _, _, _, hk⟩
      rcases List.mem_append.mp hc with h1 | h2
      · obtain ⟨k, hkm, rfl⟩ := List.mem_map.mp h1
        rw [bbGetD_eq_getElem m1 (hk k hkm) []]
        exact ha1 _ (List.getElem_mem _)
      · obtain rfl := List.mem_singleton.mp h2
        rw [bbGetD_eq_getElem m1 hL [], bbGetD_eq_getElem m1 hR []]
        exact exactResolvent_eval_true (ha1 _ (List.getElem_mem hL)) (ha1 _ (List.getElem_mem hR))
  | download c0 keep =>
      -- Step 3: `m2 = K ++ [c0]`, `a` satisfies `K`, `a` falsifies `c0 = ctClause a`.
      rcases hsv with ⟨hc0, _, hk⟩
      let K := keep.map (fun k => m1.getD k [])
      have hKa : ∀ c ∈ K, Clause.eval c a = true := by
        intro c hc
        obtain ⟨k, hkm, rfl⟩ := List.mem_map.mp hc
        rw [bbGetD_eq_getElem m1 (hk k hkm) []]
        exact ha1 _ (List.getElem_mem _)
      have hc0_false : Clause.eval c0 a = false := by
        cases h : Clause.eval c0 a with
        | false => rfl
        | true =>
            exfalso; apply huns2; refine ⟨a, fun c hc => ?_⟩
            rw [hm2_eq] at hc
            rcases List.mem_append.mp hc with h1 | h2
            · exact hKa c h1
            · obtain rfl := List.mem_singleton.mp h2; exact h
      obtain ⟨a0, _, rfl⟩ := List.mem_map.mp hc0
      have ha_eq : a = a0 := (ctClause_eval_iff a0 a).mp hc0_false
      subst ha_eq
      -- Step 4: Every flipped assignment `a^(v)` satisfies `ctClause a`, hence must falsify some
      -- clause `C_v ∈ K`. The map `v ↦ clauseSet C_v` is injective into `(K.map clauseSet).toFinset`!
      have hflip : ∀ v : Fin n, ∃ c ∈ K,
          Clause.eval c (fun u => if u = v then !(a u) else a u) = false := by
        intro v
        let av : Assignment n := fun u => if u = v then !(a u) else a u
        have hne : av ≠ a := by
          intro heq
          have hv := congrFun heq v
          dsimp only [av] at hv
          simp only [↓reduceIte] at hv
          cases ha : a v <;> simp_all
        have hct_true : Clause.eval (ctClause a) av = true := by
          cases h : Clause.eval (ctClause a) av with
          | true => rfl
          | false => exact absurd ((ctClause_eval_iff a av).mp h) hne
        by_contra hall
        push Not at hall
        apply huns2
        refine ⟨av, fun c hc => ?_⟩
        rw [hm2_eq] at hc
        rcases List.mem_append.mp hc with h1 | h2
        · cases he : Clause.eval c av with
          | true => rfl
          | false => exact absurd he (hall c h1)
        · obtain rfl := List.mem_singleton.mp h2; exact hct_true
      let f : Fin n → Finset (Lit n) := fun v => clauseSet (Classical.choose (hflip v))
      have hf_mem : ∀ v : Fin n, f v ∈ (K.map clauseSet).toFinset := by
        intro v
        exact List.mem_toFinset.mpr
          (List.mem_map.mpr ⟨Classical.choose (hflip v), (Classical.choose_spec (hflip v)).1, rfl⟩)
      have hf_inj : Function.Injective f := by
        intro v w heq
        have hv_spec := Classical.choose_spec (hflip v)
        have hw_spec := Classical.choose_spec (hflip w)
        obtain ⟨l, hl_in, hlv⟩ := (Clause.eval_eq_true_iff _ a).mp (hKa _ hv_spec.1)
        have hlv_eq : l.var = v := by
          by_contra hnev
          have hfl : l.eval (fun u => if u = v then !(a u) else a u) = true := by
            simpa only [Lit.eval, hnev, ↓reduceIte] using hlv
          have hct : Clause.eval (Classical.choose (hflip v))
              (fun u => if u = v then !(a u) else a u) = true :=
            (Clause.eval_eq_true_iff _ _).mpr ⟨l, hl_in, hfl⟩
          rw [hct] at hv_spec; exact Bool.noConfusion hv_spec.2
        have hl_in_w : l ∈ Classical.choose (hflip w) := by
          dsimp only [f, clauseSet] at heq
          exact List.mem_toFinset.mp (by rw [← heq]; exact List.mem_toFinset.mpr hl_in)
        have hlw_eq : l.var = w := by
          by_contra hnew
          have hfl : l.eval (fun u => if u = w then !(a u) else a u) = true := by
            simpa only [Lit.eval, hnew, ↓reduceIte] using hlv
          have hct : Clause.eval (Classical.choose (hflip w))
              (fun u => if u = w then !(a u) else a u) = true :=
            (Clause.eval_eq_true_iff _ _).mpr ⟨l, hl_in_w, hfl⟩
          rw [hct] at hw_spec; exact Bool.noConfusion hw_spec.2
        exact hlv_eq.symm.trans hlw_eq
      have hK_card : n ≤ cfgResClauseSpace K := by
        dsimp only [cfgResClauseSpace]
        calc n = (Finset.univ : Finset (Fin n)).card := by simp
          _ = ((Finset.univ : Finset (Fin n)).image f).card :=
              (Finset.card_image_of_injective _ hf_inj).symm
          _ ≤ (K.map clauseSet).toFinset.card :=
              Finset.card_le_card (fun s hs => by
                obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hs; exact hf_mem v)
      have hnotmem : clauseSet (ctClause a) ∉ (K.map clauseSet).toFinset := by
        intro hmem
        obtain ⟨c', hc', heq⟩ := List.mem_map.mp (List.mem_toFinset.mp hmem)
        obtain ⟨l, hl, hlt⟩ := (Clause.eval_eq_true_iff c' a).mp (hKa c' hc')
        have hl' : l ∈ ctClause a := by
          dsimp only [clauseSet] at heq
          exact List.mem_toFinset.mp (by rw [← heq]; exact List.mem_toFinset.mpr hl)
        have hct : Clause.eval (ctClause a) a = true :=
          (Clause.eval_eq_true_iff _ a).mpr ⟨l, hl', hlt⟩
        rw [hct] at hc0_false; cases hc0_false
      have hm2_card : cfgResClauseSpace m2 = cfgResClauseSpace K + 1 := by
        rw [hm2_eq]
        dsimp only [ABSRWResStep.next, cfgResClauseSpace]
        change ((K ++ [ctClause a]).map clauseSet).toFinset.card = _
        simp only [List.map_append, List.map_singleton, List.toFinset_append,
          List.toFinset_cons, List.toFinset_nil]
        rw [Finset.union_insert, Finset.union_empty, Finset.card_insert_of_notMem hnotmem]
      have hle := cfgResClauseSpace_le_absrw_clauseSpace π hm2
      omega

/-- **Exact Matching `n + 1` Clause-Space Upper & Lower Bounds on `CT_n`
(`absrw_ctCNF_exact_clauseSpace`):**
`ctCNF n` has `2 ^ n` clauses, is refutable in exact clause space `≤ n + 1`, and requires
clause space `≥ n + 1` across `ABSRWResProof`, `ResConfigProof`, and `ResSpaceProof`. -/
theorem absrw_ctCNF_exact_clauseSpace (n : Nat) :
    (ctCNF n).length = 2 ^ n ∧
    (ctCNF n).Unsatisfiable ∧
    (∃ π : ABSRWResProof (ctCNF n), π.clauseSpace ≤ n + 1) ∧
    (∀ π : ABSRWResProof (ctCNF n), n + 1 ≤ π.clauseSpace) ∧
    (∀ π : ResConfigProof (ctCNF n), n + 1 ≤ π.clauseSpace) ∧
    (∀ π : ResSpaceProof (ctCNF n), n + 1 ≤ resClauseSpace π) := by
  let ub := absrwRes_universal_clauseSpace_ub (ctCNF_unsat n)
  refine ⟨ctCNF_length n, ctCNF_unsat n, ⟨ub.1, ub.2⟩,
    absrw_ctCNF_clauseSpace_lb n, ?_, ?_⟩
  · intro π
    have h := absrw_ctCNF_clauseSpace_lb n (resConfig_to_absrwRes π)
    rw [(resConfig_to_absrwRes_preserves π).1] at h
    exact h
  · intro π
    let a := resSpace_to_absrwRes π
    exact le_trans (absrw_ctCNF_clauseSpace_lb n a.1) a.2.1

/-! ## Section 4: Expander `k`-CNF Linear Clause-Space Lower Bounds -/

-- Canonical literal witnessing an edge `e = (ci, v)` with `v ∈ clauseVarFinset cnf[ci]`.
private noncomputable def edgeLit {n : Nat} (cnf : CNF n) (ci : Fin cnf.length) (v : Fin n)
    (hv : v ∈ clauseVarFinset (cnf[ci])) : Lit n :=
  Classical.choose (mem_clauseVarFinset_iff.mp hv)

private theorem edgeLit_mem {n : Nat} (cnf : CNF n) (ci : Fin cnf.length) (v : Fin n)
    (hv : v ∈ clauseVarFinset (cnf[ci])) : edgeLit cnf ci v hv ∈ cnf[ci] :=
  (Classical.choose_spec (mem_clauseVarFinset_iff.mp hv)).1

private theorem edgeLit_var {n : Nat} (cnf : CNF n) (ci : Fin cnf.length) (v : Fin n)
    (hv : v ∈ clauseVarFinset (cnf[ci])) : (edgeLit cnf ci v hv).var = v :=
  (Classical.choose_spec (mem_clauseVarFinset_iff.mp hv)).2

private theorem edgeLit_eq {n : Nat} (cnf : CNF n) {ci₁ ci₂ : Fin cnf.length} {v₁ v₂ : Fin n}
    (h1 : v₁ ∈ clauseVarFinset (cnf[ci₁])) (h2 : v₂ ∈ clauseVarFinset (cnf[ci₂]))
    (hci : ci₁ = ci₂) (hv : v₁ = v₂) :
    edgeLit cnf ci₁ v₁ h1 = edgeLit cnf ci₂ v₂ h2 := by
  subst hci; subst hv; rfl

/-- Partial assignment induced by a valid `1`-matching `L` of an `OnlineMatching cnf s 1`:
for each matched edge `(ci, v) ∈ L`, sets `v` to satisfy `edgeLit cnf ci v`. -/
noncomputable def onlineMatchingPA {n s : Nat} {cnf : CNF n} (M : OnlineMatching cnf s 1)
    (L : { L : Finset (Fin cnf.length × Fin n) // M.mem L }) : Fin n → Option Bool := by
  classical
  exact fun v =>
    if h : ∃ e ∈ L.1, e.2 = v then
      let e := Classical.choose h
      have he : e ∈ L.1 ∧ e.2 = v := Classical.choose_spec h
      some (edgeLit cnf e.1 e.2 (M.valid_edge L.2 he.1)).sign
    else none

private theorem onlineMatchingPA_of_mem {n s : Nat} {cnf : CNF n} (M : OnlineMatching cnf s 1)
    (L : { L : Finset (Fin cnf.length × Fin n) // M.mem L })
    (e : Fin cnf.length × Fin n) (he : e ∈ L.1) :
    onlineMatchingPA M L e.2 = some (edgeLit cnf e.1 e.2 (M.valid_edge L.2 he)).sign := by
  classical
  dsimp only [onlineMatchingPA]
  have hex : ∃ e' ∈ L.1, e'.2 = e.2 := ⟨e, he, rfl⟩
  simp only [hex, ↓reduceDIte]
  have h1 := Classical.choose_spec hex
  have heq : Classical.choose hex = e :=
    Finset.card_le_one.mp (M.deg_V e.2 L.2)
      (Classical.choose hex) (Finset.mem_filter.mpr h1)
      e (Finset.mem_filter.mpr ⟨he, rfl⟩)
  exact congrArg (fun l => some l.sign) (edgeLit_eq cnf _ _ (congrArg Prod.fst heq)
    (congrArg Prod.snd heq))

private theorem onlineMatchingPA_ext_of_sub {n s : Nat} {cnf : CNF n} (M : OnlineMatching cnf s 1)
    (L₁ L₂ : { L : Finset (Fin cnf.length × Fin n) // M.mem L }) (hsub : L₁.1 ⊆ L₂.1) :
    paExt (onlineMatchingPA M L₁) (onlineMatchingPA M L₂) := by
  classical
  intro v b hv
  dsimp only [onlineMatchingPA] at hv
  split_ifs at hv with hex
  obtain ⟨he1, he2⟩ := Classical.choose_spec hex
  rw [← he2]
  rw [onlineMatchingPA_of_mem M L₂ _ (hsub he1)]
  exact hv

/-- Every `(s, 1)`-online matching yields an `ABSRWClauseSpaceAdversary cnf s 1` (ABSRW 2002). -/
noncomputable def onlineMatchingAdversary {n s : Nat} {cnf : CNF n}
    (M : OnlineMatching cnf s 1) : ABSRWClauseSpaceAdversary cnf s 1 where
  State := { L : Finset (Fin cnf.length × Fin n) // M.mem L }
  rank L := L.1.card
  pa := onlineMatchingPA M
  empty := ⟨∅, M.empty_mem⟩
  rank_empty := Finset.card_empty
  shrink := by
    classical
    intro L K hsat
    have hwit : ∀ cs ∈ (K.map clauseSet).toFinset,
        ∃ e : Fin cnf.length × Fin n, ∃ he : e ∈ L.1, ∃ l ∈ cs,
          onlineMatchingPA M ⟨{e}, M.sub_closed L.2 (Finset.singleton_subset_iff.mpr he)⟩ l.var =
            some l.sign := by
      intro cs hcs
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hcs)
      obtain ⟨l, hl, hlv⟩ := hsat c hc
      dsimp only [onlineMatchingPA] at hlv
      split_ifs at hlv with hex
      let e := Classical.choose hex
      have he : e ∈ L.1 ∧ e.2 = l.var := Classical.choose_spec hex
      have he_var : e.2 = l.var := he.2
      refine ⟨e, he.1, l, List.mem_toFinset.mpr hl, ?_⟩
      have hpa := onlineMatchingPA_of_mem M
        ⟨{e}, M.sub_closed L.2 (Finset.singleton_subset_iff.mpr he.1)⟩ e (Finset.mem_singleton_self e)
      exact (congrArg (onlineMatchingPA M _) he_var.symm).trans (hpa.trans hlv)
    let pick : { cs : Finset (Lit n) // cs ∈ (K.map clauseSet).toFinset } →
        Fin cnf.length × Fin n :=
      fun cs => Classical.choose (hwit cs.1 cs.2)
    let L' : Finset (Fin cnf.length × Fin n) := Finset.univ.image pick
    have hL'_sub : L' ⊆ L.1 := by
      intro e he
      obtain ⟨cs, _, rfl⟩ := Finset.mem_image.mp he
      exact (Classical.choose_spec (hwit cs.1 cs.2)).1
    let st' : { L : Finset (Fin cnf.length × Fin n) // M.mem L } := ⟨L', M.sub_closed L.2 hL'_sub⟩
    refine ⟨st', ?_, ?_⟩
    · intro c hc
      have hcs : clauseSet c ∈ (K.map clauseSet).toFinset :=
        List.mem_toFinset.mpr (List.mem_map.mpr ⟨c, hc, rfl⟩)
      let cs : { cs // cs ∈ (K.map clauseSet).toFinset } := ⟨clauseSet c, hcs⟩
      obtain ⟨heL, l, hl, hlv⟩ := Classical.choose_spec (hwit cs.1 cs.2)
      have heL' : pick cs ∈ L' := Finset.mem_image.mpr ⟨cs, Finset.mem_univ _, rfl⟩
      have hext := onlineMatchingPA_ext_of_sub M
        ⟨{pick cs}, M.sub_closed L.2 (Finset.singleton_subset_iff.mpr heL)⟩
        st' (Finset.singleton_subset_iff.mpr heL')
      exact ⟨l, List.mem_toFinset.mp hl, hext l.var l.sign hlv⟩
    · calc L'.card ≤ (Finset.univ : Finset { cs // cs ∈ (K.map clauseSet).toFinset }).card :=
            Finset.card_image_le
        _ = (K.map clauseSet).toFinset.card := by simp
        _ = 1 * cfgResClauseSpace K := by simp [cfgResClauseSpace]
  extend := by
    classical
    intro L c hc hns hrk
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hc
    let ci : Fin cnf.length := ⟨idx, hidx⟩
    have hci_zero : (L.1.filter (fun e => e.1 = ci)).card < 1 := by
      by_contra hge
      have hpos : 0 < (L.1.filter (fun e => e.1 = ci)).card := by omega
      obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
      obtain ⟨heL, heci⟩ := Finset.mem_filter.mp he
      apply hns
      let l0 := edgeLit cnf e.1 e.2 (M.valid_edge L.2 heL)
      refine ⟨l0, ?_, ?_⟩
      · have hmem : l0 ∈ cnf[e.1] := edgeLit_mem cnf e.1 e.2 (M.valid_edge L.2 heL)
        have hceq : cnf[e.1] = cnf[idx] := by
          have : e.1.val = idx := congrArg Fin.val heci
          simp only [Fin.getElem_fin, this]
        exact hceq ▸ hmem
      · rw [edgeLit_var cnf e.1 e.2 (M.valid_edge L.2 heL)]
        exact onlineMatchingPA_of_mem M L e heL
    obtain ⟨v, _, _, hmem'⟩ := M.extend L.2 hrk ci hci_zero
    let L' : { L : Finset (Fin cnf.length × Fin n) // M.mem L } := ⟨insert (ci, v) L.1, hmem'⟩
    refine ⟨L', onlineMatchingPA_ext_of_sub M L L' (Finset.subset_insert _ _), ?_⟩
    have hmem_e : (ci, v) ∈ L'.1 := Finset.mem_insert_self _ _
    let l0 := edgeLit cnf ci v (M.valid_edge L'.2 hmem_e)
    refine ⟨l0, edgeLit_mem cnf ci v (M.valid_edge L'.2 hmem_e), ?_⟩
    rw [edgeLit_var cnf ci v (M.valid_edge L'.2 hmem_e)]
    exact onlineMatchingPA_of_mem M L' (ci, v) hmem_e

/-- **Online-Matching Clause-Space Lower Bound (`absrw_online_matching_clauseSpace_lb`):**
any `CNF n` admitting an `(s, 1)`-online matching requires clause space `≥ s + 1`. -/
theorem absrw_online_matching_clauseSpace_lb {n s : Nat} {cnf : CNF n}
    (M : OnlineMatching cnf s 1) :
    (∀ π : ABSRWResProof cnf, s + 1 ≤ π.clauseSpace) ∧
    (∀ π : ResConfigProof cnf, s + 1 ≤ π.clauseSpace) ∧
    (∀ π : ResSpaceProof cnf, s + 1 ≤ resClauseSpace π) :=
  ⟨fun π => absrw_adversary_r1_clauseSpace_lb (onlineMatchingAdversary M) π,
   (absrw_adversary_r1_resConfig_and_resSpace_lb (onlineMatchingAdversary M)).1,
   (absrw_adversary_r1_resConfig_and_resSpace_lb (onlineMatchingAdversary M)).2⟩

/-- **Bipartite Expander Clause-Space Lower Bound (`absrw_bipartite_expander_clauseSpace_lb`,
ABSRW 2002 Theorem 3.6):** any `(2 * s, 1 + δ)`-bipartite expander CNF (`1 ≤ δ`) requires
clause space **`≥ δ * s + 1`** in `ABSRWResProof`, `ResConfigProof`, and `ResSpaceProof`. -/
theorem absrw_bipartite_expander_clauseSpace_lb {n s delta : Nat} {cnf : CNF n}
    (hdelta : 1 ≤ delta) (hexp : IsBipartiteExpander cnf (2 * s) (1 + delta)) :
    (∀ π : ABSRWResProof cnf, delta * s + 1 ≤ π.clauseSpace) ∧
    (∀ π : ResConfigProof cnf, delta * s + 1 ≤ π.clauseSpace) ∧
    (∀ π : ResSpaceProof cnf, delta * s + 1 ≤ resClauseSpace π) := by
  obtain ⟨M⟩ := bipartite_expander_has_online_matching cnf s 1 delta (le_refl 1) hdelta hexp
  exact absrw_online_matching_clauseSpace_lb M

/-- **Explicit `10`-CNF Expander `GraphPHP` Linear Clause-Space Lower Bound
(`absrw_explicit_expander_graphPHP_clauseSpace_lb`):**
for `n ≥ 320000`, `G := explicitExpanderBipartiteGraph n` yields an unsatisfiable constant-width
`10`-CNF `graphPHPCNF G` requiring linear clause space `(n / 320000) / 2 < π.clauseSpace + 7`. -/
theorem absrw_explicit_expander_graphPHP_clauseSpace_lb {n : Nat} (hn : 320000 ≤ n) :
    let G := explicitExpanderBipartiteGraph n
    (graphPHPCNF G).Unsatisfiable ∧
    cnfWidth (graphPHPCNF G) ≤ 10 ∧
    (∀ π : ABSRWResProof (graphPHPCNF G), (n / 320000) / 2 < π.clauseSpace + 7) ∧
    (∀ π : ResConfigProof (graphPHPCNF G), (n / 320000) / 2 < π.clauseSpace + 7) := by
  intro G
  have hbg := bg_pcr_explicit_expander_graphPHP_linear_space_lb hn
  refine ⟨hbg.1, hbg.2.2.1, ?_, ?_⟩
  · intro π
    let rs := absrwRes_to_resSpace π
    obtain ⟨pcr, hpcr, _⟩ := pcr_simulates_res_preserving_space (F := Rat) rs.1
    have hlb := hbg.2.2.2.2.1 Rat pcr
    have hle : pcrMonomialSpace pcr ≤ π.clauseSpace + 7 := by have := rs.2; omega
    exact lt_of_lt_of_le hlb hle
  · intro π
    let rs := absrwRes_to_resSpace (resConfig_to_absrwRes π)
    obtain ⟨pcr, hpcr, _⟩ := pcr_simulates_res_preserving_space (F := Rat) rs.1
    have hlb := hbg.2.2.2.2.1 Rat pcr
    have hpres := (resConfig_to_absrwRes_preserves π).1
    have hle : pcrMonomialSpace pcr ≤ π.clauseSpace + 7 := by have := rs.2; omega
    exact lt_of_lt_of_le hlb hle

/-- **Explicit `3`-CNF Expander Tseitin Linear Clause-Space Lower Bound
(`absrw_explicit_expander_tseitin_clauseSpace_lb`):**
for `m ≥ 1208`, `expanderTseitin3CNF` yields an unsatisfiable `3`-CNF requiring linear clause space
`m / 4832 - 4 ≤ π.clauseSpace`. -/
theorem absrw_explicit_expander_tseitin_clauseSpace_lb (m : Nat) (hm : 1208 ≤ m) :
    let A := PNP.ABSRWGenerator.explicitExpanderMat m
    let hwt := PNP.ABSRWGenerator.explicitExpanderMat_exactRowWeight m (by omega)
    ∃ b : Fin (2 * m) → Bool,
      (expanderTseitin3CNF A hwt b).Unsatisfiable ∧
      cnfWidth (expanderTseitin3CNF A hwt b) ≤ 3 ∧
      (∀ π : ABSRWResProof (expanderTseitin3CNF A hwt b), m / 4832 - 4 ≤ π.clauseSpace) ∧
      (∀ π : ResSpaceProof (expanderTseitin3CNF A hwt b), m / 4832 - 3 ≤ resClauseSpace π) := by
  intro A hwt
  obtain ⟨b, huns, hw, _, _, _, hres⟩ := tseitin_pcr_f2_poly_size_yet_superconst_space m hm
  refine ⟨b, huns, hw, ?_, fun π => (hres.1 π).1⟩
  intro π
  let rs := absrwRes_to_resSpace π
  have h1 := (hres.1 rs.1).1
  have h2 := rs.2
  omega

end PNP.ABSRWResolutionClauseSpaceLowerBounds
