/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PNP.BI87FiniteConditionsAndGenericForcingCore
import PNP.BI87OracleTermTableCombinators
import PNP.BI87ExactQuerySimulatorCore

/-!
# Blum & Impagliazzo (1987): Disjoint-Path Conflict Hitting and Generic Collapse Core

This module proves the core combinatorial hitting bounds and compiles the deterministic
conflict-hitting algorithm showing that unrelativized `P = NP` implies `P^G = NP^G ∩ co-NP^G`,
`P^G = UP^G`, and `P^G = ZPP^G` for every 1-generic oracle `G`, following:

- Manuel Blum and Russell Impagliazzo (1987),
  *"Generic Oracles and Oracle Classes"*,
  *28th Annual IEEE Symposium on Foundations of Computer Science (FOCS '87)*,
  pp. 118–126 (`doi:10.1109/sfcs.1987.30`).
- Stephen A. Fenner, Lance J. Fortnow, Stuart A. Kurtz, and Lide Li (2003),
  *"An Oracle Builder's Toolkit"*,
  *Information and Computation* **182**(2):95–136 (`doi:10.1016/s0890-5401(03)00018-x`).

## Contents

1. **Combinatorial Disjoint-System and Unique-Path Hitting Bounds (`Section 1`):**
   - Remaining unqueried query count `unqueriedCount Q β := (β.dom \ Q.dom).card`.
   - `bi87_disjoint_step_shrinks_remaining`: querying `G` on `α.dom` for any `α` compatible with
     `Q` and incompatible with `β` strictly decreases `unqueriedCount` for every surviving `β`.
   - `bi87_disjoint_path_hitting_bound` and `bi87_unique_path_hitting_bound`: `k`-round adaptive
     hitting induction (`≤ k * t ≤ t^2` total oracle queries) determining membership in both
     exhaustive disjoint systems (`NP^G ∩ co-NP^G`) and pairwise-incompatible systems (`UP^G`).
2. **Oracle-Free `OracleTerm` Word, Pairing, and Table Combinators (`Section 2`):**
   - `revTerm`, `appendTerm`, self-delimiting bit-doubling pairing `encPair` / `decFst` / `decSnd`
     with `encPairTerm`, `decFstTerm`, `decSndTerm`, `isPrefixTerm`, `polyUnaryTerm`, and
     `checkLenEqTerm` / `checkLenLeTerm`.
   - Finite oracle table codec `encodeTable` / `tableLookup` / `TableConsistent` together with
     strict (`lookupTableStrictTerm`), default-false (`lookupTableDefaultFalseTerm`), and
     consistency-checking (`checkTableConsistentTerm`) `OracleTerm`s.
3. **Fail-Closed Structural Query-Substitution Compiler (`Section 3`):**
   - `substQuery e handler` replacing every `.query` node structurally without shifting local
     registers, preserving `isOracleFree` and proving exact soundness, completeness, and
     hardcoded-condition equivalence (`evalTerm_substQuery_strict`, `evalTerm_substQuery_hardcode`).
4. **Generic Collapse Under `UnrelativizedPEqNP` (`Section 4`):**
   - Unrelativized `NP` consistent-path prefix language `hasConsistentPathLang M₀`,
     polynomial-time prefix-search witness recovery, and the concrete `t`-round deterministic
     oracle machine `hittingDetMach M₀ σ₀ S`.
   - Flagship collapses `bi87_peqnp_implies_generic_np_inter_conp_eq_p`,
     `bi87_peqnp_implies_generic_up_eq_p`, and `bi87_peqnp_implies_generic_zpp_eq_p`.
-/

set_option autoImplicit false

namespace PNP.BI87DisjointPathHittingAndCollapseCore

open PNP.BI87FiniteConditionsAndGenericForcingCore PNP.BI87OracleTermTableCombinators PNP.BI87ExactQuerySimulatorCore

/-! ## Section 1: Combinatorial Disjoint-System and Unique-Path Hitting Bounds -/

/-- Number of query strings in `β.dom` not yet queried in `Q.dom`. -/
def unqueriedCount (Q β : FinCond) : Nat :=
  (β.dom \ Q.dom).card

/-- A finite condition `α` is *strictly resolved* against `Q` when every query of `α` lies in
`Q.dom`; if `Q` and `α` are compatible and `MatchesOracle G Q`, then `MatchesOracle G α`. -/
theorem matchesOracle_of_compatible_of_unqueriedCount_zero {G : Oracle} {Q β : FinCond}
    (hGQ : MatchesOracle G Q) (hcomp : Compatible Q β) (hzero : unqueriedCount Q β = 0) :
    MatchesOracle G β := by
  intro w hw
  have hmem : w ∈ Q.dom := by
    by_contra hnot
    have hmemDiff : w ∈ β.dom \ Q.dom := Finset.mem_sdiff.mpr ⟨hw, hnot⟩
    have hpos : 0 < unqueriedCount Q β := Finset.card_pos.mpr ⟨w, hmemDiff⟩
    omega
  rw [hGQ w hmem, hcomp w hmem hw]

/-- Querying `G` on all strings in `S` extends `Q` while preserving `MatchesOracle G`. -/
def queryExtend (G : Oracle) (Q : FinCond) (S : Finset Word) : FinCond :=
  Q.union (FinCond.restrict G S)

/-- `queryExtend G Q S` extends `Q`. -/
theorem extends_queryExtend (G : Oracle) (Q : FinCond) (S : Finset Word) :
    Extends (queryExtend G Q S) Q :=
  extends_union_left Q (FinCond.restrict G S)

/-- `queryExtend G Q S` matches `G` whenever `Q` matches `G`. -/
theorem matchesOracle_queryExtend {G : Oracle} {Q : FinCond} (hGQ : MatchesOracle G Q)
    (S : Finset Word) : MatchesOracle G (queryExtend G Q S) :=
  matchesOracle_union_restrict hGQ S

/-- **Single-Step Disjoint Conflict-Shrinking Lemma (`bi87_disjoint_step_shrinks_remaining`)**:
Suppose `α` is compatible with `Q`, `β` is incompatible with `α`, and we query the real oracle `G`
on a finite set `S ⊇ α.dom \ Q.dom` to obtain `Q' := queryExtend G Q S`. Then every `β` that
remains compatible with `Q'` has strictly fewer unqueried strings:
`unqueriedCount Q' β + 1 ≤ unqueriedCount Q β`. -/
theorem bi87_disjoint_step_shrinks_remaining {G : Oracle} {Q α β : FinCond} {S : Finset Word}
    (hsub : α.dom \ Q.dom ⊆ S) (hcompQα : Compatible Q α) (hincomp : Incompatible α β)
    (hcompQ'β : Compatible (queryExtend G Q S) β) :
    unqueriedCount (queryExtend G Q S) β + 1 ≤ unqueriedCount Q β := by
  have hcompQβ : Compatible Q β := by
    intro w hwQ hwβ
    have hwQ' : w ∈ (queryExtend G Q S).dom := Finset.mem_union_left _ hwQ
    have hval := hcompQ'β w hwQ' hwβ
    simpa [queryExtend, FinCond.union, hwQ] using hval
  rcases hincomp with ⟨w, hwα, hwβ, hne⟩
  have hw_not_Q : w ∉ Q.dom := by
    intro hwQ
    have h1 := hcompQα w hwQ hwα
    have h2 := hcompQβ w hwQ hwβ
    exact hne (h1.symm.trans h2)
  have hw_in_Q' : w ∈ (queryExtend G Q S).dom :=
    Finset.mem_union_right _ (hsub (Finset.mem_sdiff.mpr ⟨hwα, hw_not_Q⟩))
  have hssub : β.dom \ (queryExtend G Q S).dom ⊂ β.dom \ Q.dom := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨?_, ?_⟩
    · intro u hu
      rw [Finset.mem_sdiff] at hu ⊢
      exact ⟨hu.1, fun huQ => hu.2 (Finset.mem_union_left _ huQ)⟩
    · intro heq
      have hmem : w ∈ β.dom \ Q.dom := Finset.mem_sdiff.mpr ⟨hwβ, hw_not_Q⟩
      rw [← heq, Finset.mem_sdiff] at hmem
      exact hmem.2 hw_in_Q'
  exact Finset.card_lt_card hssub

/-- An adaptive hitting execution state over a family `𝒜 : Set FinCond` with query budget `t` per
round: given a round count `r`, a selector choosing some `α ∈ 𝒜` compatible with `Q` together with
a superset `S ⊇ α.dom \ Q.dom` of size `≤ t`, advances `Q ↦ queryExtend G Q S`. -/
structure HittingTrace (G : Oracle) (𝒜 : Set FinCond) (t : Nat) where
  -- Initial finite sub-oracle `Q₀` matched by `G`.
  initQ : FinCond
  -- Round-by-round sequence of queried conditions `Q_r`.
  condAt : Nat → FinCond
  -- Total number of new queries issued across rounds `0..r-1`.
  queriesUsed : Nat → Nat
  -- Whether an accepting match `MatchesOracle G α` was hit on or before round `r`.
  found : Nat → Bool
  -- Whether round `r` already observed no compatible `α ∈ 𝒜`.
  exhausted : Nat → Bool
  -- Initial state conditions.
  init_eq : condAt 0 = initQ ∧ queriesUsed 0 = 0 ∧ found 0 = false ∧ exhausted 0 = false
  -- Matching invariant for `Q₀`.
  init_matches : MatchesOracle G initQ
  -- Step transition invariant for every round `r`.
  step_spec : ∀ r : Nat,
    (found r = true →
      condAt (r + 1) = condAt r ∧ queriesUsed (r + 1) = queriesUsed r ∧
      found (r + 1) = true ∧ exhausted (r + 1) = exhausted r) ∧
    (found r = false → exhausted r = true →
      condAt (r + 1) = condAt r ∧ queriesUsed (r + 1) = queriesUsed r ∧
      found (r + 1) = false ∧ exhausted (r + 1) = true) ∧
    (found r = false → exhausted r = false →
      ((∀ α ∈ 𝒜, ¬ Compatible (condAt r) α) ∧
        condAt (r + 1) = condAt r ∧ queriesUsed (r + 1) = queriesUsed r ∧
        found (r + 1) = false ∧ exhausted (r + 1) = true) ∨
      (∃ α ∈ 𝒜, ∃ S : Finset Word,
        Compatible (condAt r) α ∧ α.dom \ (condAt r).dom ⊆ S ∧ S.card ≤ t ∧
        condAt (r + 1) = queryExtend G (condAt r) S ∧
        queriesUsed (r + 1) = queriesUsed r + S.card ∧
        (found (r + 1) = true → MatchesOracle G α) ∧
        exhausted (r + 1) = false))

/-- Every state `condAt r` of a `HittingTrace` matches `G`, extends `initQ`, and uses at most
`r * t` oracle queries. -/
theorem HittingTrace.invariants {G : Oracle} {𝒜 : Set FinCond} {t : Nat}
    (T : HittingTrace G 𝒜 t) :
    ∀ r : Nat,
      MatchesOracle G (T.condAt r) ∧
      Extends (T.condAt r) T.initQ ∧
      T.queriesUsed r ≤ r * t ∧
      (T.found r = true → ∃ α ∈ 𝒜, MatchesOracle G α) ∧
      (T.exhausted r = true → ∀ α ∈ 𝒜, ¬ MatchesOracle G α) := by
  intro r
  induction r with
  | zero =>
    rcases T.init_eq with ⟨h0, hq0, hf0, he0⟩
    refine ⟨h0 ▸ T.init_matches, h0 ▸ extends_refl _, by omega,
      (fun h => by rw [hf0] at h; cases h),
      (fun h => by rw [he0] at h; cases h)⟩
  | succ r ih =>
    rcases ih with ⟨hM, hExt, hQ, hF, hE⟩
    rcases T.step_spec r with ⟨hsF, hsE, hsRun⟩
    cases hf : T.found r with
    | true =>
      rcases hsF hf with ⟨hc, hqu, hf', he'⟩
      exact ⟨hc ▸ hM, hc ▸ hExt, by rw [hqu, Nat.succ_mul]; omega,
        (fun _ => hF hf), (fun h => hE (he' ▸ h))⟩
    | false =>
      cases he : T.exhausted r with
      | true =>
        rcases hsE hf he with ⟨hc, hqu, hf', he'⟩
        exact ⟨hc ▸ hM, hc ▸ hExt, by rw [hqu, Nat.succ_mul]; omega,
          (fun h => by rw [hf'] at h; cases h), (fun _ => hE he)⟩
      | false =>
        rcases hsRun hf he with ⟨hnone, hc, hqu, hf', _⟩ |
          ⟨α, hα, S, hcomp, hsub, hcard, hc, hqu, hf', he'⟩
        · refine ⟨hc ▸ hM, hc ▸ hExt, by rw [hqu, Nat.succ_mul]; omega,
            (fun h => by rw [hf'] at h; cases h), fun _ β hβ hGβ => ?_⟩
          exact hnone β hβ ((compatible_iff_exists_common_oracle _ _).mpr ⟨G, hM, hGβ⟩)
        · refine ⟨hc ▸ matchesOracle_queryExtend hM S,
            hc ▸ extends_trans (extends_queryExtend G _ S) hExt,
            by rw [hqu, Nat.succ_mul]; omega, ?_, (fun h => by rw [he'] at h; cases h)⟩
          intro hf1
          exact ⟨α, hα, hf' hf1⟩

/-- **Combinatorial Disjoint-System Hitting Theorem (`bi87_disjoint_path_hitting_bound`)**:
Let `𝒜, ℬ : Set FinCond` be pairwise incompatible (`∀ α ∈ 𝒜, ∀ β ∈ ℬ, Incompatible α β`) with
every `β ∈ ℬ` having `β.dom.card ≤ t`. Then in ANY `HittingTrace G 𝒜 t`:
1. At round `r ≤ t`, if `found r = false` and `exhausted r = false`, every `β ∈ ℬ` compatible with
   `condAt r` satisfies `unqueriedCount (condAt r) β + r ≤ t`.
2. Consequently, after `t` rounds (`≤ t^2` queries to `G`), if `ℬ` contains some `β` matched by `G`
   (the `co-NP` witness), then `found t = false` AND NO `α ∈ 𝒜` is compatible with `condAt t`;
   conversely, if `𝒜` contains some `α` matched by `G`, then either `found t = true` OR `α`
   remains compatible with `condAt t`. -/
theorem bi87_disjoint_path_hitting_bound {G : Oracle} {𝒜 ℬ : Set FinCond} {t : Nat}
    (hdisj : ∀ α ∈ 𝒜, ∀ β ∈ ℬ, Incompatible α β)
    (hBcard : ∀ β ∈ ℬ, β.dom.card ≤ t)
    (T : HittingTrace G 𝒜 t) :
    (∀ r : Nat, T.found r = false → T.exhausted r = false →
      ∀ β ∈ ℬ, Compatible (T.condAt r) β → unqueriedCount (T.condAt r) β + r ≤ t) ∧
    (T.queriesUsed t ≤ t * t) ∧
    ((∃ β ∈ ℬ, MatchesOracle G β) →
      T.found t = false ∧ ∀ α ∈ 𝒜, ¬ Compatible (T.condAt t) α) ∧
    ((∃ α ∈ 𝒜, MatchesOracle G α) →
      T.found t = true ∨ ∃ α ∈ 𝒜, Compatible (T.condAt t) α) := by
  have hshrink : ∀ r : Nat, T.found r = false → T.exhausted r = false →
      ∀ β ∈ ℬ, Compatible (T.condAt r) β → unqueriedCount (T.condAt r) β + r ≤ t := by
    intro r
    induction r with
    | zero =>
      intro _ _ β hβ _
      have hsub : β.dom \ (T.condAt 0).dom ⊆ β.dom := Finset.sdiff_subset
      have h1 : unqueriedCount (T.condAt 0) β ≤ β.dom.card := Finset.card_le_card hsub
      have h2 := hBcard β hβ
      omega
    | succ r ih =>
      intro hf1 he1 β hβ hcomp1
      -- First show `found r = false` and `exhausted r = false`.
      rcases T.step_spec r with ⟨hsF, hsE, hsRun⟩
      have hf0 : T.found r = false := by
        cases h : T.found r with
        | false => rfl
        | true => rw [(hsF h).2.2.1] at hf1; cases hf1
      have he0 : T.exhausted r = false := by
        cases h : T.exhausted r with
        | false => rfl
        | true => rw [(hsE hf0 h).2.2.2] at he1; cases he1
      rcases hsRun hf0 he0 with ⟨_, _, _, _, he'⟩ |
        ⟨α, hα, S, hcompQα, hsub, _, hc, _, _, _⟩
      · rw [he'] at he1; cases he1
      · rw [hc] at hcomp1 ⊢
        have hstep := bi87_disjoint_step_shrinks_remaining hsub hcompQα (hdisj α hα β hβ) hcomp1
        have hcomp0 : Compatible (T.condAt r) β := by
          intro w hwQ hwβ
          have hwQ' : w ∈ (queryExtend G (T.condAt r) S).dom := Finset.mem_union_left _ hwQ
          have hval := hcomp1 w hwQ' hwβ
          simpa [queryExtend, FinCond.union, hwQ] using hval
        have hprev := ih hf0 he0 β hβ hcomp0
        omega
  refine ⟨hshrink, (T.invariants t).2.2.1, ?_, ?_⟩
  · rintro ⟨β, hβ, hGβ⟩
    have hM := (T.invariants t).1
    have hf_false : T.found t = false := by
      cases hf : T.found t with
      | false => rfl
      | true =>
        obtain ⟨α, hα, hGα⟩ := (T.invariants t).2.2.2.1 hf
        exact False.elim ((incompatible_iff_no_common_oracle α β).mp (hdisj α hα β hβ) G ⟨hGα, hGβ⟩)
    refine ⟨hf_false, fun α hα hcompα => ?_⟩
    cases he : T.exhausted t with
    | true =>
      -- Exhausted at some `r ≤ t`: in fact `condAt t` already rules out `α`? Wait: check!
      -- If `exhausted t = true`, then at the first round `r₀` where `exhausted` became `true`,
      -- `condAt r₀` had NO compatible `α ∈ 𝒜`, and `condAt t = condAt r₀`!
      have hno_compat : ∀ r : Nat, T.exhausted r = true → ∀ a ∈ 𝒜, ¬ Compatible (T.condAt r) a := by
        intro r
        induction r with
        | zero => intro h; rw [T.init_eq.2.2.2] at h; cases h
        | succ r ihr =>
          intro hr
          rcases T.step_spec r with ⟨hsF, hsE, hsRun⟩
          cases hf' : T.found r with
          | true =>
            have h1 := hsF hf'
            exact h1.1 ▸ ihr (h1.2.2.2 ▸ hr)
          | false =>
            cases he' : T.exhausted r with
            | true =>
              have h1 := hsE hf' he'
              exact h1.1 ▸ ihr he'
            | false =>
              rcases hsRun hf' he' with ⟨hnone, hc, _, _, _⟩ | ⟨_, _, _, _, _, _, _, _, _, he''⟩
              · exact hc ▸ hnone
              · rw [he''] at hr; cases hr
      exact hno_compat t he α hα hcompα
    | false =>
      have hcompβ : Compatible (T.condAt t) β :=
        (compatible_iff_exists_common_oracle _ _).mpr ⟨G, hM, hGβ⟩
      have hzero : unqueriedCount (T.condAt t) β = 0 := by
        have hle := hshrink t hf_false he β hβ hcompβ
        omega
      -- `β.dom ⊆ (T.condAt t).dom`, so `T.condAt t` extends `β`, contradicting `Incompatible α β`!
      rcases hdisj α hα β hβ with ⟨w, hwα, hwβ, hne⟩
      have hwQ : w ∈ (T.condAt t).dom := by
        by_contra hnot
        have hpos : 0 < unqueriedCount (T.condAt t) β :=
          Finset.card_pos.mpr ⟨w, Finset.mem_sdiff.mpr ⟨hwβ, hnot⟩⟩
        omega
      have h1 := hcompα w hwQ hwα
      have h2 := hcompβ w hwQ hwβ
      exact hne (h1.symm.trans h2)
  · rintro ⟨α, hα, hGα⟩
    cases hf : T.found t with
    | true => exact Or.inl rfl
    | false =>
      refine Or.inr ⟨α, hα, ?_⟩
      exact (compatible_iff_exists_common_oracle _ _).mpr ⟨G, (T.invariants t).1, hGα⟩

/-- **Combinatorial Unique-Path (`UP`) Self-Disjoint Hitting Theorem
(`bi87_unique_path_hitting_bound`)**:
Let `𝒜 : Set FinCond` be pairwise incompatible (`∀ α₁ ∈ 𝒜, ∀ α₂ ∈ 𝒜, α₁ ≠ α₂ → Incompatible α₁ α₂`
or more generally: any two compatible `α₁, α₂ ∈ 𝒜` agree on `MatchesOracle G`) with every
`α ∈ 𝒜` having `α.dom.card ≤ t`. If no `α ∈ 𝒜` matches `G`, then after `t` rounds (`≤ t^2`
queries to `G`), `found t = false` AND NO `α ∈ 𝒜` remains compatible with `condAt t`; conversely,
if some `α ∈ 𝒜` matches `G`, then `found t = true ∨ ∃ α ∈ 𝒜, Compatible (condAt t) α`. -/
theorem bi87_unique_path_hitting_bound {G : Oracle} {𝒜 : Set FinCond} {t : Nat}
    (hselfDisj : ∀ α₁ ∈ 𝒜, ∀ α₂ ∈ 𝒜, ¬ MatchesOracle G α₁ → Incompatible α₁ α₂ ∨ α₁ = α₂)
    (hAcard : ∀ α ∈ 𝒜, α.dom.card ≤ t)
    (T : HittingTrace G 𝒜 t) :
    ((∀ α ∈ 𝒜, ¬ MatchesOracle G α) →
      ∀ r : Nat, T.found r = false → T.exhausted r = false →
        ∀ β ∈ 𝒜, Compatible (T.condAt r) β → unqueriedCount (T.condAt r) β + r ≤ t) ∧
    (T.queriesUsed t ≤ t * t) ∧
    ((∀ α ∈ 𝒜, ¬ MatchesOracle G α) →
      T.found t = false ∧ ∀ α ∈ 𝒜, ¬ Compatible (T.condAt t) α) ∧
    ((∃ α ∈ 𝒜, MatchesOracle G α) →
      T.found t = true ∨ ∃ α ∈ 𝒜, Compatible (T.condAt t) α) := by
  have hshrink : (∀ α ∈ 𝒜, ¬ MatchesOracle G α) →
      ∀ r : Nat, T.found r = false → T.exhausted r = false →
        ∀ β ∈ 𝒜, Compatible (T.condAt r) β → unqueriedCount (T.condAt r) β + r ≤ t := by
    intro hnone r
    induction r with
    | zero =>
      intro _ _ β hβ _
      have h1 : unqueriedCount (T.condAt 0) β ≤ β.dom.card := Finset.card_le_card Finset.sdiff_subset
      have h2 := hAcard β hβ
      omega
    | succ r ih =>
      intro hf1 he1 β hβ hcomp1
      rcases T.step_spec r with ⟨hsF, hsE, hsRun⟩
      have hf0 : T.found r = false := by
        cases h : T.found r with
        | false => rfl
        | true => rw [(hsF h).2.2.1] at hf1; cases hf1
      have he0 : T.exhausted r = false := by
        cases h : T.exhausted r with
        | false => rfl
        | true => rw [(hsE hf0 h).2.2.2] at he1; cases he1
      rcases hsRun hf0 he0 with ⟨_, _, _, _, he'⟩ |
        ⟨α, hα, S, hcompQα, hsub, _, hc, _, _, _⟩
      · rw [he'] at he1; cases he1
      · have hnotGα : ¬ MatchesOracle G α := hnone α hα
        -- `β` cannot equal `α`, because `β` is compatible with `queryExtend G _ S` which agrees
        -- with `G` on `(condAt r).dom ∪ S ⊇ α.dom`, which would force `MatchesOracle G α`!
        have hne_αβ : α ≠ β := by
          intro heq
          subst heq
          apply hnotGα
          intro w hw
          have hwQ' : w ∈ (queryExtend G (T.condAt r) S).dom := by
            by_cases hwQ : w ∈ (T.condAt r).dom
            · exact Finset.mem_union_left _ hwQ
            · exact Finset.mem_union_right _ (hsub (Finset.mem_sdiff.mpr ⟨hw, hwQ⟩))
          rw [hc] at hcomp1
          have hval := hcomp1 w hwQ' hw
          have hG' := matchesOracle_queryExtend (T.invariants r).1 S w hwQ'
          rw [hG', hval]
        have hincomp : Incompatible α β := by
          rcases hselfDisj α hα β hβ hnotGα with hinc | heq
          · exact hinc
          · exact absurd heq hne_αβ
        rw [hc] at hcomp1 ⊢
        have hstep := bi87_disjoint_step_shrinks_remaining hsub hcompQα hincomp hcomp1
        have hcomp0 : Compatible (T.condAt r) β := by
          intro w hwQ hwβ
          have hwQ' : w ∈ (queryExtend G (T.condAt r) S).dom := Finset.mem_union_left _ hwQ
          have hval := hcomp1 w hwQ' hwβ
          simpa [queryExtend, FinCond.union, hwQ] using hval
        have hprev := ih hf0 he0 β hβ hcomp0
        omega
  refine ⟨hshrink, (T.invariants t).2.2.1, ?_, ?_⟩
  · intro hnone
    have hf_false : T.found t = false := by
      cases hf : T.found t with
      | false => rfl
      | true =>
        obtain ⟨α, hα, hGα⟩ := (T.invariants t).2.2.2.1 hf
        exact absurd hGα (hnone α hα)
    refine ⟨hf_false, fun α hα hcompα => ?_⟩
    cases he : T.exhausted t with
    | true =>
      have hno_compat : ∀ r : Nat, T.exhausted r = true → ∀ a ∈ 𝒜, ¬ Compatible (T.condAt r) a := by
        intro r
        induction r with
        | zero => intro h; rw [T.init_eq.2.2.2] at h; cases h
        | succ r ihr =>
          intro hr
          rcases T.step_spec r with ⟨hsF, hsE, hsRun⟩
          cases hf' : T.found r with
          | true => exact (hsF hf').1 ▸ ihr ((hsF hf').2.2.2 ▸ hr)
          | false =>
            cases he' : T.exhausted r with
            | true => exact (hsE hf' he').1 ▸ ihr he'
            | false =>
              rcases hsRun hf' he' with ⟨hno, hc, _, _, _⟩ | ⟨_, _, _, _, _, _, _, _, _, he''⟩
              · exact hc ▸ hno
              · rw [he''] at hr; cases hr
      exact hno_compat t he α hα hcompα
    | false =>
      have hzero : unqueriedCount (T.condAt t) α = 0 := by
        have hle := hshrink hnone t hf_false he α hα hcompα
        omega
      exact hnone α hα
        (matchesOracle_of_compatible_of_unqueriedCount_zero (T.invariants t).1 hcompα hzero)
  · rintro ⟨α, hα, hGα⟩
    cases hf : T.found t with
    | true => exact Or.inl rfl
    | false =>
      exact Or.inr ⟨α, hα, (compatible_iff_exists_common_oracle _ _).mpr ⟨G, (T.invariants t).1, hGα⟩⟩

/-! ## Section 2: Unrelativized Consistent-Path Language, Prefix Search & Generic Collapses -/

/-- Exact padded witness-pair length `padWitnessLen M₀ n` for `hasConsistentPathLang M₀`.
Bounds `2 * |encPair (encodeTable T) w| + 2` so `encPair (encPair (encodeTable T) w) pad` can
always be padded to exact length `padWitnessPolyC M₀ * (n + 1) ^ padWitnessPolyD M₀`. -/
def padWitnessLen (M₀ : NPOracleMach) (n : Nat) : Nat :=
  let t := M₀.clock n
  let b := M₀.witBound n
  let maxQ := max (max n b) (maxConstLen M₀.term) + t
  2 * (2 * (t * (2 * maxQ + 4)) + 2 + b) + 2

/-- Polynomial upper bound on `padWitnessLen M₀ n`. -/
def padWitnessPolyC (M₀ : NPOracleMach) : Nat :=
  4 * M₀.wc + 6 + 4 * M₀.c * (2 * (1 + M₀.wc + maxConstLen M₀.term + M₀.c) + 4)

/-- Polynomial degree of `padWitnessLen M₀ n`. -/
def padWitnessPolyD (M₀ : NPOracleMach) : Nat :=
  2 * (max M₀.d M₀.wd + 1)

/-- `padWitnessLen M₀ n` is bounded by `padWitnessPolyC M₀ * (n + 1) ^ padWitnessPolyD M₀`. -/
theorem padWitnessLen_le_poly (M₀ : NPOracleMach) (n : Nat) :
    padWitnessLen M₀ n ≤ padWitnessPolyC M₀ * (n + 1) ^ padWitnessPolyD M₀ := by
  unfold padWitnessLen padWitnessPolyC padWitnessPolyD
  set m := n + 1
  set d := max M₀.d M₀.wd
  have hm1 : 1 ≤ m := Nat.succ_pos n
  have hpow_c : m ^ M₀.d ≤ m ^ (d + 1) := Nat.pow_le_pow_right hm1 (by omega)
  have hpow_w : m ^ M₀.wd ≤ m ^ (d + 1) := Nat.pow_le_pow_right hm1 (by omega)
  have hpow_1 : m ≤ m ^ (d + 1) := by
    calc m = m ^ 1 := (Nat.pow_one m).symm
      _ ≤ m ^ (d + 1) := Nat.pow_le_pow_right hm1 (by omega)
  have hpow_0 : 1 ≤ m ^ (d + 1) := Nat.one_le_pow _ _ hm1
  have hpow_le_sq : m ^ (d + 1) ≤ m ^ (2 * (d + 1)) := Nat.pow_le_pow_right hm1 (by omega)
  have hsq : m ^ (2 * (d + 1)) = m ^ (d + 1) * m ^ (d + 1) := by rw [two_mul, pow_add]
  have ht : M₀.clock n ≤ M₀.c * m ^ (d + 1) :=
    Nat.mul_le_mul_left _ hpow_c
  have hb : M₀.witBound n ≤ M₀.wc * m ^ (d + 1) :=
    Nat.mul_le_mul_left _ hpow_w
  have hmaxQ : max (max n (M₀.witBound n)) (maxConstLen M₀.term) + M₀.clock n ≤
      (1 + M₀.wc + maxConstLen M₀.term + M₀.c) * m ^ (d + 1) := by
    have h1 : n ≤ 1 * m ^ (d + 1) := by omega
    have h2 : maxConstLen M₀.term ≤ maxConstLen M₀.term * m ^ (d + 1) :=
      Nat.le_mul_of_pos_right _ hpow_0
    have h3 : max (max n (M₀.witBound n)) (maxConstLen M₀.term) ≤
        (1 + M₀.wc + maxConstLen M₀.term) * m ^ (d + 1) := by
      simp only [Nat.max_le]
      refine ⟨⟨?_, ?_⟩, ?_⟩ <;> nlinarith
    nlinarith
  have hprod : M₀.clock n * (2 * (max (max n (M₀.witBound n)) (maxConstLen M₀.term) + M₀.clock n) + 4) ≤
      M₀.c * (2 * (1 + M₀.wc + maxConstLen M₀.term + M₀.c) + 4) *
        (m ^ (d + 1) * m ^ (d + 1)) := by
    have h4 : 4 ≤ 4 * m ^ (d + 1) := by omega
    have hr : 2 * (max (max n (M₀.witBound n)) (maxConstLen M₀.term) + M₀.clock n) + 4 ≤
        (2 * (1 + M₀.wc + maxConstLen M₀.term + M₀.c) + 4) * m ^ (d + 1) := by nlinarith
    have hmul := Nat.mul_le_mul ht hr
    calc M₀.clock n * (2 * (max (max n (M₀.witBound n)) (maxConstLen M₀.term) + M₀.clock n) + 4)
        ≤ (M₀.c * m ^ (d + 1)) *
          ((2 * (1 + M₀.wc + maxConstLen M₀.term + M₀.c) + 4) * m ^ (d + 1)) := hmul
      _ = M₀.c * (2 * (1 + M₀.wc + maxConstLen M₀.term + M₀.c) + 4) *
          (m ^ (d + 1) * m ^ (d + 1)) := by ring
  rw [hsq]
  have h1 : 1 ≤ m ^ (d + 1) * m ^ (d + 1) := Nat.mul_pos hpow_0 hpow_0
  have h2 : m ^ (d + 1) ≤ m ^ (d + 1) * m ^ (d + 1) := Nat.le_mul_of_pos_right _ hpow_0
  nlinarith

/-- Unrelativized `NP` language `hasConsistentPathLang M₀`:
given an encoded input `encPair x (encPair qWord pref)`, accepts iff there exists a witness `w`
(`|w| ≤ M₀.witBound |x|`), a query-answer list `T` (`|T| ≤ M₀.clock |x|`), and a padding suffix
`pad` such that:
1. `pref` is a prefix of `encPair (encPair (encodeTable T) w) pad` (which has exact length
   `padWitnessPolyC M₀ * (|x| + 1) ^ padWitnessPolyD M₀`, and whose `decFst` recovers
   `encPair (encodeTable T) w` identically for any `pad`),
2. `decodeTable qWord ++ T` is `TableConsistent`, and
3. `M₀` accepts `x` with witness `w` under ANY oracle matching `decodeTable qWord ++ T` (with all
   queries of that run contained in `decodeTable qWord ++ T`). -/
def HasConsistentPathPred (M₀ : NPOracleMach) (inp : Word) : Prop :=
  let x := decFst inp
  let qWord := decFst (decSnd inp)
  let pref := decSnd (decSnd inp)
  ∃ (w : Word) (T : List (Word × Bool)) (pad : Word),
    w.length ≤ M₀.witBound x.length ∧
    T.length ≤ M₀.clock x.length ∧
    (encPair (encPair (encodeTable T) w) pad).length =
      padWitnessPolyC M₀ * (x.length + 1) ^ padWitnessPolyD M₀ ∧
    pref <+: encPair (encPair (encodeTable T) w) pad ∧
    TableConsistent (decodeTable (qWord ++ encodeTable T)) ∧
    ∃ H : Oracle, (∀ p ∈ decodeTable (qWord ++ encodeTable T), H p.1 = p.2) ∧
      npVerifies M₀ H x w = true ∧
      ∀ q ∈ npTrace M₀ H x w, ∃ b, (q, b) ∈ decodeTable (qWord ++ encodeTable T)

/-- Classical Boolean decision function of `HasConsistentPathPred M₀`. -/
noncomputable def hasConsistentPathLang (M₀ : NPOracleMach) (inp : Word) : Bool :=
  @decide (HasConsistentPathPred M₀ inp) (Classical.dec _)

/-- Exact characterization of `hasConsistentPathLang M₀ inp = true`. -/
theorem hasConsistentPathLang_eq_true (M₀ : NPOracleMach) (inp : Word) :
    hasConsistentPathLang M₀ inp = true ↔ HasConsistentPathPred M₀ inp := by
  unfold hasConsistentPathLang
  rw [@decide_eq_true_eq (HasConsistentPathPred M₀ inp) (Classical.dec _)]

/-- Auxiliary helper: any consistent table `T` has a realizing total oracle `H`. -/
theorem exists_oracle_matching_consistent {T : List (Word × Bool)} (hcons : TableConsistent T) :
    ∃ H : Oracle, ∀ p ∈ T, H p.1 = p.2 :=
  ⟨(tableToFinCond T).toOracle, fun p hp =>
    (matchesOracle_tableToFinCond_iff hcons _).mp (matchesOracle_toOracle _) p hp⟩

/-- Index permutation aligning `[x, w, 1^t, encPair x w]` with `[1^t, x, w]`. -/
def idxSimCall : Nat → Nat
  | 0 => 2
  | 1 => 0
  | 2 => 1
  | n + 3 => n + 4

/-- Verifier `OracleTerm` for `hasConsistentPathLang M₀` (oracle-free!).
Takes `var 0 = inp` (`encPair x (encPair qWord pref)`), `var 1 = fullWit` (`encPair z pad` where
`z = encPair w tauWord`). Checks:
1. `|z ++ pad| = W(|x|)` and `pref <+: z ++ pad`,
2. `|w| ≤ M₀.witBound |x|`,
3. `tableWellFormedAux (M₀.clock |x|) tauWord = true`,
4. `TableConsistent (decodeTable (qWord ++ tauWord))`,
5. `evalExactTerm M₀.term` with `ctx = encPair [] (qWord ++ tauWord)` and
   `env = [1^(M₀.clock |x|), x, w]` succeeds with `.ok out` where `decSnd out = true :: v` and
   `v` is non-empty! -/
def consistentPathVerifierTerm (M₀ : NPOracleMach) : OracleTerm :=
  .letIn (.call1 (.var 0) decFstTerm)                                       -- v0 = x
    (.letIn (.call1 (.var 1) decSndTerm)                                    -- v0 = qp, v1 = x
      (.letIn (.call1 (.var 0) decFstTerm)                                  -- v0 = qWord, v1 = qp, v2 = x
        (.letIn (.call1 (.var 1) decSndTerm)                                -- v0=pref, v1=qWord, v3=x, v5=fullWit
          (.letIn (.call1 (.var 5) decFstTerm)                              -- v0=z, v1=pref, v2=qWord, v4=x, v6=fullWit
            (.letIn (.call1 (.var 6) decSndTerm)                            -- v0=pad, v1=z, v2=pref, v3=qWord, v5=x
              (.letIn (.call2 (.var 1) (.var 0) encPairTerm)                -- v0=encPair z pad, v2=z, v3=pref, v6=x
                (.ite (.call2 (.var 0) (.call1 (.var 6)
                    (polyUnaryTerm (padWitnessPolyC M₀) (padWitnessPolyD M₀))) checkLenEqTerm)
                  (.ite (.call2 (.var 3) (.var 0) isPrefixTerm)
                    (.letIn (.call1 (.var 2) decSndTerm)                    -- v0=w, v1=fullWit, v3=z, v5=qWord, v7=x
                      (.letIn (.call1 (.var 3) decFstTerm)                  -- v0=tau, v1=w, ..., v6=qWord, v8=x
                        (.ite (.eqWord (.call2 (.var 0) (.var 1) encPairTerm) (.var 4))
                          (.ite (.call2 (.var 1) (.call1 (.var 8)
                              (polyUnaryTerm M₀.wc M₀.wd)) checkLenLeTerm)
                          (.letIn (.call1 (.var 8) (polyUnaryTerm M₀.c M₀.d)) -- v0=1^t, v1=tau, v2=w, v7=qWord, v9=x
                            (.ite (.call2 (.var 0) (.var 1) tableWellFormedTerm)
                              (.letIn (.call2 (.var 7) (.var 1) appendTerm) -- v0=qWord++tau, v1=1^t, v2=tau, v10=x
                                (.ite (.withCtx (.var 0) checkTableConsistentTerm)
                                  (.withCtx (.call2 (.constWord []) (.var 0) encPairTerm)
                                    (.letIn (.call2 (.var 1) (.call2 (.var 10) (.var 3) encPairTerm)
                                        (.letIn (.call1 (.var 1) decSndTerm)
                                          (.letIn (.call1 (.var 2) decFstTerm)
                                            (reindexEnv idxSimCall (evalExactTerm M₀.term)))))
                                      (.ite (.var 0)
                                        (.letIn (.call1 (.var 0) decSndTerm)
                                          (.ite (.var 0) (.tailWord (.var 0)) (.constWord [])))
                                        (.constWord []))))
                                  (.constWord [])))
                              (.constWord [])))
                          (.constWord []))
                          (.constWord []))))
                    (.constWord []))
                  (.constWord []))))))))

/-- `consistentPathVerifierTerm M₀` is strictly oracle-free. -/
theorem isOracleFree_consistentPathVerifierTerm (M₀ : NPOracleMach) :
    (consistentPathVerifierTerm M₀).isOracleFree = true := by
  have hpoly : ∀ c d, (polyUnaryTerm c d).isOracleFree = true := by
    intro c d; unfold polyUnaryTerm
    have hp : ∀ k, (powUnaryTerm k).isOracleFree = true := by
      intro k; induction k with
      | zero => rfl
      | succ k ih =>
        simp [powUnaryTerm, OracleTerm.isOracleFree, ih, isOracleFree_mulUnaryTerm]
        decide
    simp [OracleTerm.isOracleFree, hp, isOracleFree_mulUnaryTerm]
  simp [consistentPathVerifierTerm, OracleTerm.call1, OracleTerm.isOracleFree,
    isOracleFree_decFstTerm, isOracleFree_decSndTerm.2, isOracleFree_appendTerm,
    isOracleFree_checkLenTerms.1, isOracleFree_checkLenTerms.2, isOracleFree_isPrefixTerm,
    isOracleFree_tableWellFormedTerm, isOracleFree_checkTableConsistentTerm,
    isOracleFree_encPairTerm, isOracleFree_reindexEnv, isOracleFree_evalExactTerm, hpoly]

/-- Explicit length bound on `decSnd s`: `(decSnd s).length ≤ s.length`. -/
theorem decSnd_length_le (s : Word) : (decSnd s).length ≤ s.length := by
  unfold decSnd
  cases h : decSndRaw s with
  | nil => simp
  | cons tg rest =>
    cases tg with
    | false =>
      -- Show `decSndRaw s` either is `[]` or `true :: rest` with `rest.length < s.length`
      have htag : ∀ n (rem acc : Word), (acc = [] ∨ ∃ r, acc = true :: r ∧ r.length ≤ s.length) →
          rem.length ≤ s.length →
          ((Nat.iterate decSndStep n (rem, acc)).2 = [] ∨
            ∃ r, (Nat.iterate decSndStep n (rem, acc)).2 = true :: r ∧ r.length ≤ s.length) := by
        intro n
        induction n with
        | zero => intro rem acc ha _; exact ha
        | succ n ih =>
          intro rem acc ha hrem
          rw [Function.iterate_succ_apply]
          rcases ha with rfl | ⟨r, rfl, hr⟩
          · cases rem with
            | nil => exact ih [] [] (Or.inl rfl) (by simp)
            | cons b1 t1 =>
              cases t1 with
              | nil => cases b1 <;> exact ih [] [] (Or.inl rfl) (by simp)
              | cons b2 t2 =>
                cases b1 <;> cases b2
                · exact ih t2 [] (Or.inl rfl) (by simp at hrem; omega)
                · exact ih (false :: true :: t2) (true :: t2)
                    (Or.inr ⟨t2, rfl, by simp at hrem; omega⟩) hrem
                · exact ih t2 [] (Or.inl rfl) (by simp at hrem; omega)
                · exact ih t2 [] (Or.inl rfl) (by simp at hrem; omega)
          · exact ih rem (true :: r) (Or.inr ⟨r, rfl, hr⟩) hrem
      have h0 := htag s.length s [] (Or.inl rfl) le_rfl
      change decSndRaw s = [] ∨ ∃ r, decSndRaw s = true :: r ∧ r.length ≤ s.length at h0
      rw [h] at h0; rcases h0 with h1 | ⟨_, h1, _⟩ <;> cases h1
    | true =>
      have hlt := decSndRaw_length_lt s rest h
      simp; omega

/-- Helper: `x = decFst inp` has length `≤ inp.length`, and `qWord = decFst (decSnd inp)` has
length `≤ inp.length`. -/
theorem dec_inp_lengths (inp : Word) :
    (decFst inp).length ≤ inp.length ∧
    (decSnd inp).length ≤ inp.length ∧
    (decFst (decSnd inp)).length ≤ inp.length ∧
    (decSnd (decSnd inp)).length ≤ inp.length :=
  ⟨decFst_length_le inp, decSnd_length_le inp,
    le_trans (decFst_length_le _) (decSnd_length_le inp),
    le_trans (decSnd_length_le _) (decSnd_length_le inp)⟩

/-- Helper lemma: `qWord` canonical table decoding when `qWord = encodeTable Q`. -/
theorem decodeTable_append_canonical {Q : List (Word × Bool)} {s₂ : Word} :
    decodeTable (encodeTable Q ++ s₂) = Q ++ decodeTable s₂ :=
  decodeTable_encodeTable_append Q s₂

/-- Helper: extracting the first-match query-answer pair from `tableLookup T q = some b`. -/
theorem mem_of_tableLookup_eq_some {T : List (Word × Bool)} {q : Word} {b : Bool}
    (h : tableLookup T q = some b) : (q, b) ∈ T := by
  induction T with
  | nil => simp [tableLookup] at h
  | cons hd tl ih =>
    rcases hd with ⟨q', b'⟩; simp only [tableLookup] at h
    split_ifs at h with hq
    · simp only [Option.some.injEq] at h; rw [beq_iff_eq.mp hq, h]; simp
    · exact List.mem_cons_of_mem _ (ih h)

/-- Helper: every entry `(q, b) ∈ T` ensures `(tableLookup T q).isSome = true`. -/
theorem isSome_tableLookup_of_mem {T : List (Word × Bool)} {p : Word × Bool} (hp : p ∈ T) :
    (tableLookup T p.1).isSome = true := by
  induction T with
  | nil => cases hp
  | cons hd tl ih =>
    rcases hd with ⟨q', b'⟩; simp only [tableLookup]
    split_ifs with hq
    · rfl
    · rcases List.mem_cons.mp hp with rfl | htl
      · exact absurd (beq_self_eq_true _) hq
      · exact ih htl

/-- Helper: `RunsWithin` soundness inversion for `letIn`. -/
private theorem evalTerm_letIn_ok_inv {A : Oracle} {f c₁ : Nat} {ctx : Word} {env : List Word}
    {v b : OracleTerm} {vv out : Word} {r : Nat} {qs : List Word}
    (hv : RunsWithin A c₁ ctx env v (.ok vv) [])
    (heq : evalTerm A f ctx env (.letIn v b) = (.ok out, r, qs)) :
    ∃ f', f' < f ∧ evalTerm A f' ctx (vv :: env) b = (.ok out, r, qs) := by
  cases f with
  | zero => simp [evalTerm] at heq
  | succ f' =>
    simp only [evalTerm, bindEval] at heq
    rcases h1 : evalTerm A f' ctx env v with ⟨st₁, r₁, qs₁⟩; rw [h1] at heq
    cases st₁ with
    | failed | timeout => simp at heq
    | ok w =>
      have hw := evalTerm_eq_of_runsWithin_ok hv h1; subst hw
      have hr1 := evalTerm_rem_le A f' ctx env v; rw [h1] at hr1; dsimp only at hr1
      rcases hv with ⟨_, r₀, h₀⟩
      have hqs1 : qs₁ = [] := (evalTerm_ok_unique h1 h₀).2
      subst hqs1
      dsimp only at heq; rw [Nat.min_eq_left hr1] at heq
      rcases h2 : evalTerm A r₁ ctx (w :: env) b with ⟨st₂, r₂, qs₂⟩
      rw [h2] at heq; simp only [List.nil_append, Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl, rfl⟩
      exact ⟨r₁, by omega, h2⟩

/-- Helper: `RunsWithin` soundness inversion for `ite` when the condition is `[]` (false) or non-empty. -/
private theorem evalTerm_ite_ok_inv {A : Oracle} {f c₁ : Nat} {ctx : Word} {env : List Word}
    {cond t e : OracleTerm} {vc out : Word} {r : Nat} {qs : List Word}
    (hc : RunsWithin A c₁ ctx env cond (.ok vc) [])
    (heq : evalTerm A f ctx env (.ite cond t e) = (.ok out, r, qs)) :
    ∃ f', f' < f ∧ evalTerm A f' ctx env (if vc.isEmpty then e else t) = (.ok out, r, qs) := by
  cases f with
  | zero => simp [evalTerm] at heq
  | succ f' =>
    simp only [evalTerm, bindEval] at heq
    rcases h1 : evalTerm A f' ctx env cond with ⟨st₁, r₁, qs₁⟩; rw [h1] at heq
    cases st₁ with
    | failed | timeout => simp at heq
    | ok w =>
      have hw := evalTerm_eq_of_runsWithin_ok hc h1; subst hw
      have hr1 := evalTerm_rem_le A f' ctx env cond; rw [h1] at hr1; dsimp only at hr1
      rcases hc with ⟨_, r₀, h₀⟩
      have hqs1 : qs₁ = [] := (evalTerm_ok_unique h1 h₀).2
      subst hqs1
      dsimp only at heq; rw [Nat.min_eq_left hr1] at heq
      cases hemp : w.isEmpty with
      | true =>
        simp only [hemp, ite_true] at heq ⊢
        rcases h2 : evalTerm A r₁ ctx env e with ⟨st₂, r₂, qs₂⟩
        rw [h2] at heq; simp only [List.nil_append, Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl, rfl⟩; exact ⟨r₁, by omega, h2⟩
      | false =>
        simp only [hemp, Bool.false_eq_true, ite_false] at heq ⊢
        rcases h2 : evalTerm A r₁ ctx env t with ⟨st₂, r₂, qs₂⟩
        rw [h2] at heq; simp only [List.nil_append, Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl, rfl⟩; exact ⟨r₁, by omega, h2⟩

/-- Helper: `RunsWithin` soundness inversion for `withCtx`. -/
private theorem evalTerm_withCtx_ok_inv {A : Oracle} {f c₁ : Nat} {ctx : Word} {env : List Word}
    {ce b : OracleTerm} {vc out : Word} {r : Nat} {qs : List Word}
    (hc : RunsWithin A c₁ ctx env ce (.ok vc) [])
    (heq : evalTerm A f ctx env (.withCtx ce b) = (.ok out, r, qs)) :
    ∃ f', f' < f ∧ evalTerm A f' vc env b = (.ok out, r, qs) := by
  cases f with
  | zero => simp [evalTerm] at heq
  | succ f' =>
    simp only [evalTerm, bindEval] at heq
    rcases h1 : evalTerm A f' ctx env ce with ⟨st₁, r₁, qs₁⟩; rw [h1] at heq
    cases st₁ with
    | failed | timeout => simp at heq
    | ok w =>
      have hw := evalTerm_eq_of_runsWithin_ok hc h1; subst hw
      have hr1 := evalTerm_rem_le A f' ctx env ce; rw [h1] at hr1; dsimp only at hr1
      rcases hc with ⟨_, r₀, h₀⟩
      have hqs1 : qs₁ = [] := (evalTerm_ok_unique h1 h₀).2
      subst hqs1
      dsimp only at heq; rw [Nat.min_eq_left hr1] at heq
      rcases h2 : evalTerm A r₁ w env b with ⟨st₂, r₂, qs₂⟩
      rw [h2] at heq; simp only [List.nil_append, Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl, rfl⟩; exact ⟨r₁, by omega, h2⟩

/-- Helper: `evalTerm` on `.constWord []` can never return a non-empty word `.ok (b :: bs)`. -/
private theorem evalTerm_constNil_ne_cons {A : Oracle} {f : Nat} {ctx : Word} {env : List Word}
    {b : Bool} {bs : Word} {r : Nat} {qs : List Word} :
    evalTerm A f ctx env (.constWord []) ≠ (.ok (b :: bs), r, qs) := by
  cases f <;> simp [evalTerm]

/-- Helper: `RunsWithin` soundness inversion for `call2`. -/
private theorem evalTerm_call2_ok_inv {A : Oracle} {f c₁ c₂ : Nat} {ctx : Word} {env : List Word}
    {a b body : OracleTerm} {va vb out : Word} {r : Nat} {qs : List Word}
    (ha : RunsWithin A c₁ ctx env a (.ok va) [])
    (hb : RunsWithin A c₂ ctx env b (.ok vb) [])
    (heq : evalTerm A f ctx env (.call2 a b body) = (.ok out, r, qs)) :
    ∃ f', f' < f ∧ evalTerm A f' ctx [va, vb] body = (.ok out, r, qs) := by
  cases f with
  | zero => simp [evalTerm] at heq
  | succ f' =>
    simp only [evalTerm, bindEval] at heq
    rcases h1 : evalTerm A f' ctx env a with ⟨st₁, r₁, qs₁⟩; rw [h1] at heq
    cases st₁ with
    | failed | timeout => simp at heq
    | ok wa =>
      have hwa := evalTerm_eq_of_runsWithin_ok ha h1; subst hwa
      have hr1 := evalTerm_rem_le A f' ctx env a; rw [h1] at hr1; dsimp only at hr1
      rcases ha with ⟨_, _, ha₀⟩; have := (evalTerm_ok_unique h1 ha₀).2; subst this
      dsimp only at heq; rw [Nat.min_eq_left hr1] at heq
      rcases h2 : evalTerm A r₁ ctx env b with ⟨st₂, r₂, qs₂⟩; rw [h2] at heq
      cases st₂ with
      | failed | timeout => simp at heq
      | ok wb =>
        have hwb := evalTerm_eq_of_runsWithin_ok hb h2; subst hwb
        have hr2 := evalTerm_rem_le A r₁ ctx env b; rw [h2] at hr2; dsimp only at hr2
        rcases hb with ⟨_, _, hb₀⟩; have := (evalTerm_ok_unique h2 hb₀).2; subst this
        dsimp only at heq; rw [Nat.min_eq_left hr2] at heq
        rcases h3 : evalTerm A r₂ ctx [wa, wb] body with ⟨st₃, r₃, qs₃⟩
        rw [h3] at heq; simp only [List.nil_append, Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl, rfl⟩; exact ⟨r₂, by omega, h3⟩

/-- **Soundness of `consistentPathVerifierTerm M₀`**: if `consistentPathVerifierTerm M₀` returns a
non-empty word `.ok (b :: bs)` on `[inp, fullWit]` at ANY fuel bound, then
`HasConsistentPathPred M₀ inp` holds! -/
theorem consistentPathVerifierTerm_sound (M₀ : NPOracleMach) (A : Oracle) (inp fullWit : Word)
    (f : Nat) (b : Bool) (bs : Word) (r : Nat) (qs : List Word)
    (heq : evalTerm A f [] [inp, fullWit] (consistentPathVerifierTerm M₀) = (.ok (b :: bs), r, qs)) :
    HasConsistentPathPred M₀ inp := by
  let x := decFst inp
  let qp := decSnd inp
  let qWord := decFst qp
  let pref := decSnd qp
  let z := decFst fullWit
  let pad := decSnd fullWit
  obtain ⟨f1, _, h1⟩ := evalTerm_letIn_ok_inv
    (runsWithin_call1 (runsWithin_var A [] [inp, fullWit] 0) (runsWithin_decFstTerm A [] inp [[]])) heq
  obtain ⟨f2, _, h2⟩ := evalTerm_letIn_ok_inv
    (runsWithin_call1 (runsWithin_var A [] [x, inp, fullWit] 1) (runsWithin_decSndTerm A [] inp [[]])) h1
  obtain ⟨f3, _, h3⟩ := evalTerm_letIn_ok_inv
    (runsWithin_call1 (runsWithin_var A [] [qp, x, inp, fullWit] 0) (runsWithin_decFstTerm A [] qp [[]])) h2
  obtain ⟨f4, _, h4⟩ := evalTerm_letIn_ok_inv
    (runsWithin_call1 (runsWithin_var A [] [qWord, qp, x, inp, fullWit] 1) (runsWithin_decSndTerm A [] qp [[]])) h3
  obtain ⟨f5, _, h5⟩ := evalTerm_letIn_ok_inv
    (runsWithin_call1 (runsWithin_var A [] [pref, qWord, qp, x, inp, fullWit] 5)
      (runsWithin_decFstTerm A [] fullWit [[]])) h4
  obtain ⟨f6, _, h6⟩ := evalTerm_letIn_ok_inv
    (runsWithin_call1 (runsWithin_var A [] [z, pref, qWord, qp, x, inp, fullWit] 6)
      (runsWithin_decSndTerm A [] fullWit [[]])) h5
  obtain ⟨f7, _, h7⟩ := evalTerm_letIn_ok_inv
    (runsWithin_call2 (runsWithin_var A [] [pad, z, pref, qWord, qp, x, inp, fullWit] 1)
      (runsWithin_var A [] [pad, z, pref, qWord, qp, x, inp, fullWit] 0)
      (runsWithin_encPairTerm A [] z pad [])) h6
  -- 1. Length check `|encPair z pad| = padWitnessPolyC M₀ * (|x| + 1) ^ padWitnessPolyD M₀`
  obtain ⟨Cw, hCw⟩ := runsWithin_polyUnaryTerm (padWitnessPolyC M₀) (padWitnessPolyD M₀)
  let env7 := (encPair z pad) :: pad :: z :: pref :: qWord :: qp :: x :: inp :: fullWit :: []
  have hlenEq := runsWithin_call2 (runsWithin_var A [] env7 0)
    (runsWithin_call1 (runsWithin_var A [] env7 6) (hCw A [] x [[]]))
    (runsWithin_checkLenEqTerm A [] (encPair z pad)
      (List.replicate (padWitnessPolyC M₀ * (x.length + 1) ^ padWitnessPolyD M₀) true) [])
  obtain ⟨f8, _, h8⟩ := evalTerm_ite_ok_inv hlenEq h7
  by_cases hlen : (encPair z pad).length = padWitnessPolyC M₀ * (x.length + 1) ^ padWitnessPolyD M₀
  swap
  · simp only [List.length_replicate, hlen, ite_false, List.isEmpty_nil, ite_true] at h8
    exact absurd h8 evalTerm_constNil_ne_cons
  simp only [List.length_replicate, hlen, ite_true, List.isEmpty_cons, Bool.false_eq_true, ite_false] at h8
  -- 2. Prefix check `pref <+: encPair z pad`
  obtain ⟨vpre, hpreRW, hpreIff⟩ := runsWithin_isPrefixTerm A [] pref (encPair z pad) []
  have hpreCall := runsWithin_call2 (runsWithin_var A [] env7 3) (runsWithin_var A [] env7 0) hpreRW
  obtain ⟨f9, _, h9⟩ := evalTerm_ite_ok_inv hpreCall h8
  by_cases hpreEmp : vpre.isEmpty = true
  · simp only [hpreEmp, ite_true] at h9; exact absurd h9 evalTerm_constNil_ne_cons
  have hpref : pref <+: encPair z pad := hpreIff.mp (by cases vpre <;> simp_all)
  simp only [Bool.eq_false_iff.mpr hpreEmp, Bool.false_eq_true, ite_false] at h9
  -- 3. Unpack `w = decSnd z`, `tau = decFst z`
  let w := decSnd z; let tau := decFst z
  obtain ⟨f10, _, h10⟩ := evalTerm_letIn_ok_inv
    (runsWithin_call1 (runsWithin_var A [] env7 2) (runsWithin_decSndTerm A [] z [[]])) h9
  obtain ⟨f11, _, h11⟩ := evalTerm_letIn_ok_inv
    (runsWithin_call1 (runsWithin_var A [] (w :: env7) 3) (runsWithin_decFstTerm A [] z [[]])) h10
  let env11 := tau :: w :: env7
  -- 4. Canonical pairing check `encPair tau w = z`
  have hcan := runsWithin_eqWord
    (runsWithin_call2 (runsWithin_var A [] env11 0) (runsWithin_var A [] env11 1)
      (runsWithin_encPairTerm A [] tau w []))
    (runsWithin_var A [] env11 4)
  have hcan' : RunsWithin A (1 + 1 + (26 * tau.length + 18) + 1 + 1 + 1) [] env11
      (.eqWord (.call2 (.var 0) (.var 1) encPairTerm) (.var 4))
      (.ok (if (encPair tau w == z) = true then [true] else [])) [] := by
    have hv : env11.getD 4 [] = z := rfl
    rw [hv] at hcan; simpa using hcan
  obtain ⟨f12, _, h12⟩ := evalTerm_ite_ok_inv hcan' h11
  by_cases hz : encPair tau w = z
  swap
  · have hbeq : (encPair tau w == z) = false := beq_false_of_ne hz
    simp only [hbeq, Bool.false_eq_true, ite_false, List.isEmpty_nil, ite_true] at h12
    exact absurd h12 evalTerm_constNil_ne_cons
  have hbeq : (encPair tau w == z) = true := beq_iff_eq.mpr hz
  simp only [hbeq, ite_true, List.isEmpty_cons, Bool.false_eq_true, ite_false] at h12
  -- 5. Witness length check `w.length ≤ M₀.witBound x.length`
  obtain ⟨Cwb, hCwb⟩ := runsWithin_polyUnaryTerm M₀.wc M₀.wd
  have hwlRW := runsWithin_call2 (runsWithin_var A [] env11 1)
    (runsWithin_call1 (runsWithin_var A [] env11 8) (hCwb A [] x [[]]))
    (runsWithin_checkLenLeTerm A [] w (List.replicate (M₀.witBound x.length) true) [])
  obtain ⟨f13, _, h13⟩ := evalTerm_ite_ok_inv hwlRW h12
  by_cases hwl : w.length ≤ M₀.witBound x.length
  swap
  · simp only [List.length_replicate, hwl, ite_false, List.isEmpty_nil, ite_true] at h13
    exact absurd h13 evalTerm_constNil_ne_cons
  simp only [List.length_replicate, hwl, ite_true, List.isEmpty_cons, Bool.false_eq_true, ite_false] at h13
  -- 6. Clock unary `1^t` and `tableWellFormedAux t tau = true`
  obtain ⟨Cck, hCck⟩ := runsWithin_polyUnaryTerm M₀.c M₀.d
  obtain ⟨f14, _, h14⟩ := evalTerm_letIn_ok_inv
    (runsWithin_call1 (runsWithin_var A [] env11 8) (hCck A [] x [[]])) h13
  let t1 := List.replicate (M₀.clock x.length) true
  let env14 := t1 :: env11
  have hwfRW := runsWithin_call2 (runsWithin_var A [] env14 0) (runsWithin_var A [] env14 1)
    (runsWithin_tableWellFormedTerm A [] t1 tau [])
  obtain ⟨f15, _, h15⟩ := evalTerm_ite_ok_inv hwfRW h14
  by_cases hwf : tableWellFormedAux (M₀.clock x.length) tau = true
  swap
  · have hwfF : tableWellFormedAux (M₀.clock x.length) tau = false := Bool.eq_false_iff.mpr hwf
    simp only [t1, List.length_replicate, hwfF, Bool.false_eq_true, ite_false, List.isEmpty_nil,
      ite_true] at h15
    exact absurd h15 evalTerm_constNil_ne_cons
  simp only [t1, List.length_replicate, hwf, ite_true, List.isEmpty_cons, Bool.false_eq_true, ite_false] at h15
  obtain ⟨htau_enc, htau_len⟩ := wf_implies_canonical_and_len hwf
  -- 7. Append `sAll := qWord ++ tau` and check `TableConsistent (decodeTable sAll)`
  obtain ⟨f16, _, h16⟩ := evalTerm_letIn_ok_inv
    (runsWithin_call2 (runsWithin_var A [] env14 7) (runsWithin_var A [] env14 1)
      (runsWithin_appendTerm A [] qWord tau [])) h15
  let sAll := qWord ++ tau
  let env16 := sAll :: env14
  have hconsRW := runsWithin_withCtx (runsWithin_var A [] env16 0)
    (runsWithin_checkTableConsistentTerm A sAll env16)
  obtain ⟨f17, _, h17⟩ := evalTerm_ite_ok_inv hconsRW h16
  by_cases hcc : checkConsistentAux sAll sAll.length sAll = true
  swap
  · have hccF : checkConsistentAux sAll sAll.length sAll = false := Bool.eq_false_iff.mpr hcc
    simp only [hccF, Bool.false_eq_true, ite_false, List.isEmpty_nil, ite_true] at h17
    exact absurd h17 evalTerm_constNil_ne_cons
  simp only [hcc, ite_true, List.isEmpty_cons, Bool.false_eq_true, ite_false] at h17
  have hTableCons : TableConsistent (decodeTable sAll) := (checkConsistentAux_top_iff sAll).mp hcc
  -- 8. Run `evalExactTerm M₀.term` inside `ctx = encPair [] sAll`
  have hctxRW := runsWithin_call2 (runsWithin_constWord A [] env16 [])
    (runsWithin_var A [] env16 0) (runsWithin_encPairTerm A [] [] sAll [])
  obtain ⟨f18, _, h18⟩ := evalTerm_withCtx_ok_inv hctxRW h17
  -- Unpack outer `letIn` calling `evalExactTerm M₀.term` via `call2`
  cases f18 with
  | zero => simp [evalTerm] at h18
  | succ f18' =>
    simp only [evalTerm, bindEval] at h18
    rcases hsim : evalTerm A f18' (encPair [] sAll) env16
      (.call2 (.var 1) (.call2 (.var 10) (.var 3) encPairTerm)
        (.letIn (.call1 (.var 1) decSndTerm)
          (.letIn (.call1 (.var 2) decFstTerm)
            (reindexEnv idxSimCall (evalExactTerm M₀.term))))) with ⟨st_s, r_s, qs_s⟩
    rw [hsim] at h18
    cases st_s with
    | failed | timeout => simp at h18
    | ok outSim =>
      dsimp only at h18
      -- Extract `decSnd outSim = true :: b :: bs` from the tail check!
      have hr_s : r_s ≤ f18' := by
        have := evalTerm_rem_le A f18' (encPair [] sAll) env16
          (.call2 (.var 1) (.call2 (.var 10) (.var 3) encPairTerm)
            (.letIn (.call1 (.var 1) decSndTerm)
              (.letIn (.call1 (.var 2) decFstTerm)
                (reindexEnv idxSimCall (evalExactTerm M₀.term)))))
        rw [hsim] at this; exact this
      rw [Nat.min_eq_left hr_s] at h18
      rcases htail : evalTerm A r_s (encPair [] sAll) (outSim :: env16)
        (.ite (.var 0) (.letIn (.call1 (.var 0) decSndTerm)
          (.ite (.var 0) (.tailWord (.var 0)) (.constWord []))) (.constWord [])) with ⟨st_t, r_t, qs_t⟩
      rw [htail] at h18; simp only [Prod.mk.injEq] at h18
      have hst_t : st_t = .ok (b :: bs) := h18.1
      subst hst_t
      have hv0_o : RunsWithin A 1 (encPair [] sAll) (outSim :: env16) (.var 0) (.ok outSim) [] :=
        runsWithin_var A (encPair [] sAll) (outSim :: env16) 0
      obtain ⟨f19, _, h19⟩ := evalTerm_ite_ok_inv hv0_o htail
      by_cases houtE : outSim.isEmpty = true
      · simp only [houtE, ite_true] at h19; exact absurd h19 evalTerm_constNil_ne_cons
      simp only [Bool.eq_false_iff.mpr houtE, Bool.false_eq_true, ite_false] at h19
      obtain ⟨f20, _, h20⟩ := evalTerm_letIn_ok_inv
        (runsWithin_call1 hv0_o (runsWithin_decSndTerm A (encPair [] sAll) outSim [[]])) h19
      have hv0_ds : RunsWithin A 1 (encPair [] sAll) (decSnd outSim :: outSim :: env16)
          (.var 0) (.ok (decSnd outSim)) [] := runsWithin_var A _ _ 0
      obtain ⟨f21, _, h21⟩ := evalTerm_ite_ok_inv hv0_ds h20
      cases hds : decSnd outSim with
      | nil =>
        simp only [hds, List.isEmpty_nil, ite_true] at h21
        exact absurd h21 evalTerm_constNil_ne_cons
      | cons tg vout =>
        simp only [hds, List.isEmpty_cons, Bool.false_eq_true, ite_false] at h21
        have hvout : b :: bs = vout :=
          evalTerm_eq_of_runsWithin_ok
            (runsWithin_tailWord (runsWithin_var A (encPair [] sAll) ((tg :: vout) :: outSim :: env16) 0)) h21
        subst hvout
        -- Invert `hsim` to obtain `evalTerm A _ (encPair [] sAll) [t1, x, w] (evalExactTerm M₀.term)`.
        have hpairXW := runsWithin_call2 (runsWithin_var A (encPair [] sAll) env16 10)
          (runsWithin_var A (encPair [] sAll) env16 3) (runsWithin_encPairTerm A (encPair [] sAll) x w [])
        obtain ⟨fc1, _, hc1⟩ := evalTerm_call2_ok_inv
          (runsWithin_var A (encPair [] sAll) env16 1) hpairXW hsim
        have hdecS := runsWithin_call1
          (runsWithin_var A (encPair [] sAll) [t1, encPair x w] 1)
          (runsWithin_decSndTerm A (encPair [] sAll) (encPair x w) [[]])
        rw [decSnd_encPair] at hdecS
        obtain ⟨fc2, _, hc2⟩ := evalTerm_letIn_ok_inv hdecS hc1
        have hdecF := runsWithin_call1
          (runsWithin_var A (encPair [] sAll) [w, t1, encPair x w] 2)
          (runsWithin_decFstTerm A (encPair [] sAll) (encPair x w) [[]])
        rw [decFst_encPair] at hdecF
        obtain ⟨fc3, _, hc3⟩ := evalTerm_letIn_ok_inv hdecF hc2
        have hidx : ∀ i, ([x, w, t1, encPair x w]).getD (idxSimCall i) [] = ([t1, x, w]).getD i [] := by
          intro i; cases i with
          | zero => rfl
          | succ i => cases i with
            | zero => rfl
            | succ i => cases i with | zero => rfl | succ j => simp [idxSimCall, List.getD]
        rw [(evalTerm_and_iter_reindexEnv A fc3).1 (encPair [] sAll) [t1, x, w] [x, w, t1, encPair x w]
          idxSimCall (evalExactTerm M₀.term) hidx] at hc3
        -- Realize `decodeTable sAll` by `H`, then apply `evalExactTerm_sound`!
        obtain ⟨H, hH⟩ := exists_oracle_matching_consistent hTableCons
        -- `tg` must be `true` since `encodeExactOut` encodes `.ok` as `true :: v` and `.failed` as `[]`.
        have htg : tg = true := by
          let B := max ([] : Word).length (max (maxEnvLen [x, w]) (maxConstLen M₀.term))
          rcases hrun : evalTerm H (M₀.clock x.length) [] [x, w] M₀.term with ⟨stH, remH, qsH⟩
          have hsp := (evalTerm_evalExactTerm A H sAll hH (M₀.clock x.length)).1 B [] [x, w]
            M₀.term stH remH qsH (le_max_left _ _)
            (le_trans (le_max_left _ _) (le_max_right _ _))
            (le_trans (le_max_right _ _) (le_max_right _ _)) hrun
          have hcov : ∀ q ∈ qsH, (tableLookup (decodeTable sAll) q).isSome := by
            by_contra hnot; push Not at hnot
            rcases hnot with ⟨qm, hqm, hns⟩
            exact hsp.2 ⟨qm, hqm, by cases h : tableLookup (decodeTable sAll) qm <;> simp_all⟩
              fc3 outSim _ _ hc3
          have hout_eq := evalTerm_eq_of_runsWithin_ok (hsp.1 hcov) hc3
          rw [hout_eq] at hds
          cases stH with
          | timeout => simp [encodeExactOut, decSnd, decSndRaw] at hds
          | failed => simp [encodeExactOut] at hds
          | ok _ => simp [encodeExactOut] at hds; exact hds.1
        subst htg
        obtain ⟨remH, qsH, hevalH, hqsH⟩ := evalExactTerm_sound hH hc3 hds
        refine ⟨w, decodeTable tau, pad, hwl, htau_len, ?_, ?_, ?_, H, ?_, ?_, ?_⟩
        · rw [htau_enc, hz]; exact hlen
        · rw [htau_enc, hz]; exact hpref
        · rw [htau_enc]; exact hTableCons
        · rw [htau_enc]; exact hH
        · unfold npVerifies evalNP; rw [hevalH]
        · unfold npTrace evalNP; rw [hevalH]; rw [htau_enc]; exact hqsH

/-- Helper: executes `consistentPathVerifierTerm M₀` on a valid `(inp, fullWit)` witness and returns
a compact fuel bound for the run. -/
private theorem consistentPathVerifier_runs_raw (M₀ : NPOracleMach)
    {Cw Cwb Cck : Nat}
    (hCw : ∀ A ctx x env, RunsWithin A (Cw * (x.length + 1) ^ (padWitnessPolyD M₀ + 1)) ctx (x :: env)
      (polyUnaryTerm (padWitnessPolyC M₀) (padWitnessPolyD M₀))
      (.ok (List.replicate (padWitnessPolyC M₀ * (x.length + 1) ^ padWitnessPolyD M₀) true)) [])
    (hCwb : ∀ A ctx x env, RunsWithin A (Cwb * (x.length + 1) ^ (M₀.wd + 1)) ctx (x :: env)
      (polyUnaryTerm M₀.wc M₀.wd) (.ok (List.replicate (M₀.witBound x.length) true)) [])
    (hCck : ∀ A ctx x env, RunsWithin A (Cck * (x.length + 1) ^ (M₀.d + 1)) ctx (x :: env)
      (polyUnaryTerm M₀.c M₀.d) (.ok (List.replicate (M₀.clock x.length) true)) [])
    (inp w : Word) (T : List (Word × Bool)) (pad : Word) (H : Oracle)
    (bv : Bool) (bvs : Word) (remH : Nat) (qsH : List Word)
    (hwl : w.length ≤ M₀.witBound (decFst inp).length)
    (hTl : T.length ≤ M₀.clock (decFst inp).length)
    (hlenTot : (encPair (encPair (encodeTable T) w) pad).length =
      padWitnessPolyC M₀ * ((decFst inp).length + 1) ^ padWitnessPolyD M₀)
    (hpref : decSnd (decSnd inp) <+: encPair (encPair (encodeTable T) w) pad)
    (hCons : TableConsistent (decodeTable (decFst (decSnd inp) ++ encodeTable T)))
    (hH : ∀ p ∈ decodeTable (decFst (decSnd inp) ++ encodeTable T), H p.1 = p.2)
    (hrun : evalTerm H (M₀.clock (decFst inp).length) [] [decFst inp, w] M₀.term =
      (.ok (bv :: bvs), remH, qsH))
    (hTr : ∀ q ∈ npTrace M₀ H (decFst inp) w,
      ∃ b, (q, b) ∈ decodeTable (decFst (decSnd inp) ++ encodeTable T)) :
    let x := decFst inp
    let qp := decSnd inp
    let qWord := decFst qp
    let pref := decSnd qp
    let tau := encodeTable T
    let z := encPair tau w
    let fullWit := encPair z pad
    let sAll := qWord ++ tau
    let B := max (max x.length w.length) (maxConstLen M₀.term)
    let outSim := encodeExactOut (.ok (bv :: bvs)) (List.replicate remH true)
    RunsWithin emptyOracle
      (Cw * (x.length + 1) ^ (padWitnessPolyD M₀ + 1) +
        Cwb * (x.length + 1) ^ (M₀.wd + 1) +
        Cck * (x.length + 1) ^ (M₀.d + 1) +
        M₀.clock x.length * (180 * tau.length + 100) +
        sAll.length * (sAll.length * (180 * sAll.length + 90) + 180 * sAll.length + 120) +
        (6 * (M₀.clock x.length - remH) + 1) * exactStepK (B + M₀.clock x.length) sAll.length +
        45 * outSim.length +
        300 * (inp.length + qp.length + fullWit.length + z.length + pad.length + fullWit.length +
          pref.length + w.length + x.length + qWord.length + tau.length + sAll.length +
          M₀.witBound x.length + M₀.clock x.length +
          padWitnessPolyC M₀ * (x.length + 1) ^ padWitnessPolyD M₀ + 3))
      [] [inp, fullWit] (consistentPathVerifierTerm M₀) (.ok (bv :: bvs)) [] := by
  intro x qp qWord pref tau z fullWit sAll B outSim
  have hr1 := runsWithin_call1 (runsWithin_var emptyOracle [] [inp, fullWit] 0)
    (runsWithin_decFstTerm emptyOracle [] inp [[]])
  have hr2 := runsWithin_call1 (runsWithin_var emptyOracle [] [x, inp, fullWit] 1)
    (runsWithin_decSndTerm emptyOracle [] inp [[]])
  have hr3 := runsWithin_call1 (runsWithin_var emptyOracle [] [qp, x, inp, fullWit] 0)
    (runsWithin_decFstTerm emptyOracle [] qp [[]])
  have hr4 := runsWithin_call1 (runsWithin_var emptyOracle [] [qWord, qp, x, inp, fullWit] 1)
    (runsWithin_decSndTerm emptyOracle [] qp [[]])
  have hr5 := runsWithin_call1 (runsWithin_var emptyOracle [] [pref, qWord, qp, x, inp, fullWit] 5)
    (runsWithin_decFstTerm emptyOracle [] fullWit [[]])
  rw [decFst_encPair] at hr5
  have hr6 := runsWithin_call1 (runsWithin_var emptyOracle [] [z, pref, qWord, qp, x, inp, fullWit] 6)
    (runsWithin_decSndTerm emptyOracle [] fullWit [[]])
  rw [decSnd_encPair] at hr6
  have hr7 := runsWithin_call2 (runsWithin_var emptyOracle [] [pad, z, pref, qWord, qp, x, inp, fullWit] 1)
    (runsWithin_var emptyOracle [] [pad, z, pref, qWord, qp, x, inp, fullWit] 0)
    (runsWithin_encPairTerm emptyOracle [] z pad [])
  let env7 := fullWit :: pad :: z :: pref :: qWord :: qp :: x :: inp :: fullWit :: []
  have hlenEq := runsWithin_call2 (runsWithin_var emptyOracle [] env7 0)
    (runsWithin_call1 (runsWithin_var emptyOracle [] env7 6) (hCw emptyOracle [] x [[]]))
    (runsWithin_checkLenEqTerm emptyOracle [] fullWit
      (List.replicate (padWitnessPolyC M₀ * (x.length + 1) ^ padWitnessPolyD M₀) true) [])
  have hlenEqT := by
    have hlen_x : fullWit.length = padWitnessPolyC M₀ * (x.length + 1) ^ padWitnessPolyD M₀ := hlenTot
    simp only [List.length_replicate, hlen_x, ite_true] at hlenEq
    exact hlenEq
  obtain ⟨vpre, hpreRW, hpreIff⟩ := runsWithin_isPrefixTerm emptyOracle [] pref fullWit []
  have hpreCall := runsWithin_call2 (runsWithin_var emptyOracle [] env7 3)
    (runsWithin_var emptyOracle [] env7 0) hpreRW
  have hpreNE : vpre.isEmpty = false := by
    have := hpreIff.mpr hpref; cases vpre <;> simp_all
  have hr10 := runsWithin_call1 (runsWithin_var emptyOracle [] env7 2)
    (runsWithin_decSndTerm emptyOracle [] z [[]])
  rw [decSnd_encPair] at hr10
  have hr11 := runsWithin_call1 (runsWithin_var emptyOracle [] (w :: env7) 3)
    (runsWithin_decFstTerm emptyOracle [] z [[]])
  rw [decFst_encPair] at hr11
  let env11 := tau :: w :: env7
  have hcan := by
    have h := runsWithin_eqWord
      (runsWithin_call2 (runsWithin_var emptyOracle [] env11 0)
        (runsWithin_var emptyOracle [] env11 1) (runsWithin_encPairTerm emptyOracle [] tau w []))
      (runsWithin_var emptyOracle [] env11 4)
    have hv : env11.getD 4 [] = z := rfl
    rw [hv] at h; simpa [z] using h
  have hwlC := by
    have h := runsWithin_call2 (runsWithin_var emptyOracle [] env11 1)
      (runsWithin_call1 (runsWithin_var emptyOracle [] env11 8) (hCwb emptyOracle [] x [[]]))
      (runsWithin_checkLenLeTerm emptyOracle [] w (List.replicate (M₀.witBound x.length) true) [])
    have hwl_x : w.length ≤ M₀.witBound x.length := hwl
    simp only [List.length_replicate, hwl_x, ite_true] at h
    exact h
  have hr14 := runsWithin_call1 (runsWithin_var emptyOracle [] env11 8) (hCck emptyOracle [] x [[]])
  let t1 := List.replicate (M₀.clock x.length) true
  let env14 := t1 :: env11
  have hwfC : RunsWithin emptyOracle (1 + 1 + (M₀.clock x.length * (180 * tau.length + 100) + 15) + 1)
      [] env14 (.call2 (.var 0) (.var 1) tableWellFormedTerm) (.ok [true]) [] := by
    have h := runsWithin_call2 (runsWithin_var emptyOracle [] env14 0)
      (runsWithin_var emptyOracle [] env14 1) (runsWithin_tableWellFormedTerm emptyOracle [] t1 tau [])
    simpa [t1, tau, tableWellFormedAux_encodeTable T (M₀.clock x.length) hTl] using h
  have hr16 := runsWithin_call2 (runsWithin_var emptyOracle [] env14 7)
    (runsWithin_var emptyOracle [] env14 1) (runsWithin_appendTerm emptyOracle [] qWord tau [])
  let env16 := sAll :: env14
  have hconsC := by
    have h := runsWithin_withCtx (runsWithin_var emptyOracle [] env16 0)
      (runsWithin_checkTableConsistentTerm emptyOracle sAll env16)
    simpa [(checkConsistentAux_top_iff sAll).mpr hCons] using h
  have hctxC := runsWithin_call2 (runsWithin_constWord emptyOracle [] env16 [])
    (runsWithin_var emptyOracle [] env16 0) (runsWithin_encPairTerm emptyOracle [] [] sAll [])
  have hcov : ∀ q ∈ qsH, (tableLookup (decodeTable sAll) q).isSome := by
    intro q hq
    have hq' : q ∈ npTrace M₀ H x w := by unfold npTrace evalNP; rw [hrun]; exact hq
    obtain ⟨bq, hbq⟩ := hTr q hq'
    exact isSome_tableLookup_of_mem hbq
  have hsim := (evalTerm_evalExactTerm emptyOracle H sAll hH (M₀.clock x.length)).1
    B [] [x, w] M₀.term (.ok (bv :: bvs)) remH qsH (by simp)
    (by simp only [maxEnvLen, Nat.max_le, B]; exact ⟨by omega, by omega, Nat.zero_le _⟩)
    (le_max_right _ _) hrun |>.1 hcov
  have hidx : ∀ i, ([x, w, t1, encPair x w]).getD (idxSimCall i) [] = ([t1, x, w]).getD i [] := by
    intro i; cases i with
    | zero => rfl
    | succ i => cases i with
      | zero => rfl
      | succ i => cases i with | zero => rfl | succ j => simp [idxSimCall, List.getD]
  have hdecS := runsWithin_call1
    (runsWithin_var emptyOracle (encPair [] sAll) [t1, encPair x w] 1)
    (runsWithin_decSndTerm emptyOracle (encPair [] sAll) (encPair x w) [[]])
  rw [decSnd_encPair] at hdecS
  have hdecF := runsWithin_call1
    (runsWithin_var emptyOracle (encPair [] sAll) [w, t1, encPair x w] 2)
    (runsWithin_decFstTerm emptyOracle (encPair [] sAll) (encPair x w) [[]])
  rw [decFst_encPair] at hdecF
  have hcallSim := runsWithin_call2
    (runsWithin_var emptyOracle (encPair [] sAll) env16 1)
    (runsWithin_call2 (runsWithin_var emptyOracle (encPair [] sAll) env16 10)
      (runsWithin_var emptyOracle (encPair [] sAll) env16 3)
      (runsWithin_encPairTerm emptyOracle (encPair [] sAll) x w []))
    (runsWithin_letIn hdecS (runsWithin_letIn hdecF (runsWithin_reindexEnv hidx hsim)))
  have houtNE : outSim.isEmpty = false := by
    cases h : outSim with
    | nil => have := congrArg List.length h; simp [outSim, encodeExactOut] at this
    | cons _ _ => rfl
  have hdsOut := runsWithin_call1
    (runsWithin_var emptyOracle (encPair [] sAll) (outSim :: env16) 0)
    (runsWithin_decSndTerm emptyOracle (encPair [] sAll) outSim [[]])
  have hds_eq : decSnd outSim = true :: bv :: bvs := decSnd_encPair _ _
  rw [hds_eq] at hdsOut
  have htailOut :=
    runsWithin_ite (e := .constWord [])
      (runsWithin_var emptyOracle (encPair [] sAll) (outSim :: env16) 0)
      (by
        simpa [houtNE] using runsWithin_letIn hdsOut
          (runsWithin_ite (e := .constWord [])
            (runsWithin_var emptyOracle (encPair [] sAll) ((true :: bv :: bvs) :: outSim :: env16) 0)
            (runsWithin_tailWord (runsWithin_var emptyOracle (encPair [] sAll)
              ((true :: bv :: bvs) :: outSim :: env16) 0))))
  have hinner := runsWithin_withCtx hctxC (runsWithin_letIn hcallSim htailOut)
  have h16_ite := runsWithin_ite (e := .constWord []) hconsC hinner
  have h15_let := runsWithin_letIn hr16 h16_ite
  have h14_ite := runsWithin_ite (e := .constWord []) hwfC h15_let
  have h13_let := runsWithin_letIn hr14 h14_ite
  have h12_ite := runsWithin_ite (e := .constWord []) hwlC h13_let
  have h11_ite := runsWithin_ite (e := .constWord []) hcan h12_ite
  have h10_let := runsWithin_letIn hr11 h11_ite
  have h9_let := runsWithin_letIn hr10 h10_let
  have h8_ite := runsWithin_ite (e := .constWord []) hpreCall (by simpa [hpreNE] using h9_let)
  have h7_ite := runsWithin_ite (e := .constWord []) hlenEqT h8_ite
  have hfull := runsWithin_letIn hr1 (runsWithin_letIn hr2 (runsWithin_letIn hr3
    (runsWithin_letIn hr4 (runsWithin_letIn hr5 (runsWithin_letIn hr6
      (runsWithin_letIn hr7 h7_ite))))))
  refine hfull.mono ?_
  have h1 : (encPair x w).length = 2 * x.length + 2 + w.length := encPair_length x w
  have h2 : t1.length = M₀.clock x.length := List.length_replicate
  have h3 : ([] : Word).length = 0 := rfl
  have h4 : (List.replicate (M₀.witBound x.length) true).length = M₀.witBound x.length :=
    List.length_replicate
  have h5 : (List.replicate (padWitnessPolyC M₀ * (x.length + 1) ^ padWitnessPolyD M₀) true).length =
      padWitnessPolyC M₀ * (x.length + 1) ^ padWitnessPolyD M₀ := List.length_replicate
  omega

/-- **Polynomial Completeness of `consistentPathVerifierTerm M₀`**: there exist constants `C, D`
such that whenever `HasConsistentPathPred M₀ inp` holds, there exists a witness `fullWit` with
`|fullWit| ≤ (3 * padWitnessPolyC M₀ + 4) * (|inp| + 1) ^ padWitnessPolyD M₀` accepted by
`consistentPathVerifierTerm M₀` within `C * (|inp| + 1) ^ D` fuel! -/
theorem hasConsistentPath_in_NPUnrel (M₀ : NPOracleMach) :
    InNPUnrel (hasConsistentPathLang M₀) := by
  obtain ⟨Cw, hCw⟩ := runsWithin_polyUnaryTerm (padWitnessPolyC M₀) (padWitnessPolyD M₀)
  obtain ⟨Cwb, hCwb⟩ := runsWithin_polyUnaryTerm M₀.wc M₀.wd
  obtain ⟨Cck, hCck⟩ := runsWithin_polyUnaryTerm M₀.c M₀.d
  let wd := padWitnessPolyD M₀
  let wc := 3 * padWitnessPolyC M₀ + 4
  let dBase := max (max (padWitnessPolyD M₀ + 1) (max (M₀.wd + 1) (M₀.d + 1))) 1
  let cd := 3 * dBase + 3
  let Wc := padWitnessPolyC M₀
  let Bc := 1 + M₀.wc + maxConstLen M₀.term + M₀.c
  let Sc := 1 + Wc
  let Kc := Sc * (180 * Sc + 90) + 300 * Bc * Bc + 3000 * Bc + 300 * Sc + 2500
  let cc := Cw + Cwb + Cck + 600 * (Sc + 1) ^ 3 + 200 * (Wc + 1) ^ 2 +
    (6 * M₀.c + 2) * Kc + 15000 * (M₀.c + M₀.wc + Wc + 1)
  refine ⟨⟨consistentPathVerifierTerm M₀, cc, cd, wc, wd⟩,
    isOracleFree_consistentPathVerifierTerm M₀, fun inp => ?_⟩
  rw [hasConsistentPathLang_eq_true]
  constructor
  · rintro ⟨fullWit, _, hver⟩
    unfold npVerifies evalNP at hver
    rcases heq : evalTerm emptyOracle _ [] [inp, fullWit] (consistentPathVerifierTerm M₀) with ⟨st, r, qs⟩
    rw [heq] at hver
    cases st with
    | failed | timeout => cases hver
    | ok v =>
      cases v with
      | nil => cases hver
      | cons b bs => exact consistentPathVerifierTerm_sound M₀ emptyOracle inp fullWit _ b bs r qs heq
  · rintro ⟨w, T, pad, hwl, hTl, hlenTot, hpref, hCons, H, hH, hVer, hTr⟩
    let x := decFst inp; let qp := decSnd inp; let qWord := decFst qp; let pref := decSnd qp
    let tau := encodeTable T; let z := encPair tau w; let fullWit := encPair z pad
    have hdecL := dec_inp_lengths inp
    have hx_le : x.length ≤ inp.length := hdecL.1
    have hqp_le : qp.length ≤ inp.length := hdecL.2.1
    have hq_le : qWord.length ≤ inp.length := hdecL.2.2.1
    have hpre_le : pref.length ≤ inp.length := hdecL.2.2.2
    have hxn : x.length + 1 ≤ inp.length + 1 := Nat.succ_le_succ hx_le
    set m := inp.length + 1
    have hm1 : 1 ≤ m := Nat.succ_pos _
    have hpow_mono : ∀ {a b : Nat}, a ≤ b → m ^ a ≤ m ^ b := fun h => Nat.pow_le_pow_right hm1 h
    have hWle : padWitnessPolyC M₀ * (x.length + 1) ^ padWitnessPolyD M₀ ≤ Wc * m ^ wd :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hxn _)
    have hz_le : z.length ≤ Wc * m ^ wd := by
      have hfl : fullWit.length = 2 * z.length + 2 + pad.length := encPair_length z pad
      change fullWit.length = padWitnessPolyC M₀ * (x.length + 1) ^ padWitnessPolyD M₀ at hlenTot
      omega
    have hpad_le : pad.length ≤ Wc * m ^ wd := by
      have hfl : fullWit.length = 2 * z.length + 2 + pad.length := encPair_length z pad
      change fullWit.length = padWitnessPolyC M₀ * (x.length + 1) ^ padWitnessPolyD M₀ at hlenTot
      omega
    have hfw_len : fullWit.length ≤ wc * m ^ wd := by
      have h1 : 1 ≤ m ^ wd := Nat.one_le_pow _ _ hm1
      have hwc : wc * m ^ wd = 3 * (Wc * m ^ wd) + 4 * m ^ wd := by dsimp only [wc]; ring
      change fullWit.length = padWitnessPolyC M₀ * (x.length + 1) ^ padWitnessPolyD M₀ at hlenTot
      omega
    refine ⟨fullWit, hfw_len, ?_⟩
    unfold npVerifies evalNP at hVer
    rcases hrun : evalTerm H (M₀.clock x.length) [] [x, w] M₀.term with ⟨stH, remH, qsH⟩
    rw [hrun] at hVer
    cases stH with
    | failed | timeout => cases hVer
    | ok vH =>
      cases vH with
      | nil => cases hVer
      | cons bv bvs =>
        have hraw := consistentPathVerifier_runs_raw M₀ hCw hCwb hCck inp w T pad H bv bvs remH qsH
          hwl hTl hlenTot hpref hCons hH hrun hTr
        let sAll := qWord ++ tau
        let B := max (max x.length w.length) (maxConstLen M₀.term)
        let outSim := encodeExactOut (.ok (bv :: bvs)) (List.replicate remH true)
        have hraw' : RunsWithin emptyOracle
            (Cw * (x.length + 1) ^ (padWitnessPolyD M₀ + 1) +
              Cwb * (x.length + 1) ^ (M₀.wd + 1) +
              Cck * (x.length + 1) ^ (M₀.d + 1) +
              M₀.clock x.length * (180 * tau.length + 100) +
              sAll.length * (sAll.length * (180 * sAll.length + 90) + 180 * sAll.length + 120) +
              (6 * (M₀.clock x.length - remH) + 1) * exactStepK (B + M₀.clock x.length) sAll.length +
              45 * outSim.length +
              300 * (inp.length + qp.length + fullWit.length + z.length + pad.length + fullWit.length +
                pref.length + w.length + x.length + qWord.length + tau.length + sAll.length +
                M₀.witBound x.length + M₀.clock x.length +
                padWitnessPolyC M₀ * (x.length + 1) ^ padWitnessPolyD M₀ + 3))
            [] [inp, fullWit] (consistentPathVerifierTerm M₀) (.ok (bv :: bvs)) [] := hraw
        have hfull_m : RunsWithin emptyOracle (cc * m ^ cd) [] [inp, fullWit]
            (consistentPathVerifierTerm M₀) (.ok (bv :: bvs)) [] := by
          refine hraw'.mono ?_
          set P := m ^ dBase
          set Q := m ^ cd
          have hmD : 1 ≤ P := Nat.one_le_pow _ _ hm1
          have hcd1 : 1 ≤ Q := Nat.one_le_pow _ _ hm1
          have hpow1 : m ^ (padWitnessPolyD M₀ + 1) ≤ P := hpow_mono (by omega)
          have hpow2 : m ^ (M₀.wd + 1) ≤ P := hpow_mono (by omega)
          have hpow3 : m ^ (M₀.d + 1) ≤ P := hpow_mono (by omega)
          have hpowW : m ^ wd ≤ P := hpow_mono (by omega)
          have hpowM : m ≤ P := by
            calc m = m ^ 1 := (Nat.pow_one m).symm
              _ ≤ P := hpow_mono (by omega)
          have hpow3D : P ^ 3 ≤ Q := by
            change (m ^ dBase) ^ 3 ≤ m ^ cd; rw [← pow_mul]; exact hpow_mono (by omega)
          have hpow2D : P ^ 2 ≤ Q := by
            change (m ^ dBase) ^ 2 ≤ m ^ cd; rw [← pow_mul]; exact hpow_mono (by omega)
          have hpow1D : P ≤ Q := hpow_mono (by omega)
          have hPsq1 : 1 ≤ P ^ 2 := Nat.one_le_pow _ _ hmD
          have hPsq2 : P ≤ P ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ hmD
          have htau_le : tau.length ≤ Wc * P := by
            have h1 : tau.length ≤ z.length := by simp [z, encPair_length]; omega
            exact le_trans h1 (le_trans hz_le (Nat.mul_le_mul_left _ hpowW))
          have hsAll_le : sAll.length ≤ Sc * P := by
            have h1 : sAll.length = qWord.length + tau.length := List.length_append
            have hq : qWord.length ≤ P := by omega
            have hSc : Sc * P = P + Wc * P := by dsimp only [Sc]; ring
            omega
          have hck_P : M₀.clock x.length ≤ M₀.c * P :=
            Nat.mul_le_mul_left _ (le_trans (Nat.pow_le_pow_left hxn _) (hpow_mono (by omega)))
          have hwb_P : M₀.witBound x.length ≤ M₀.wc * P :=
            Nat.mul_le_mul_left _ (le_trans (Nat.pow_le_pow_left hxn _) (hpow_mono (by omega)))
          have hB_le : B + M₀.clock x.length ≤ Bc * P := by
            have h1 : x.length ≤ P := by omega
            have h2 : w.length ≤ M₀.wc * P := le_trans hwl hwb_P
            have h3 : maxConstLen M₀.term ≤ maxConstLen M₀.term * P := Nat.le_mul_of_pos_right _ hmD
            have hmax : B ≤ (1 + M₀.wc + maxConstLen M₀.term) * P := by
              have hsum : (1 + M₀.wc + maxConstLen M₀.term) * P =
                  P + M₀.wc * P + maxConstLen M₀.term * P := by ring
              dsimp only [B]; simp only [Nat.max_le]; omega
            have hBc : Bc * P = (1 + M₀.wc + maxConstLen M₀.term) * P + M₀.c * P := by
              dsimp only [Bc]; ring
            omega
          have hK_le : exactStepK (B + M₀.clock x.length) sAll.length ≤ Kc * P ^ 2 := by
            unfold exactStepK
            have hS1 : 180 * sAll.length + 90 ≤ (180 * Sc + 90) * P := by
              have : (180 * Sc + 90) * P = 180 * (Sc * P) + 90 * P := by ring
              omega
            have hSsq : sAll.length * (180 * sAll.length + 90) ≤ Sc * (180 * Sc + 90) * P ^ 2 := by
              calc sAll.length * (180 * sAll.length + 90)
                  ≤ (Sc * P) * ((180 * Sc + 90) * P) := Nat.mul_le_mul hsAll_le hS1
                _ = Sc * (180 * Sc + 90) * P ^ 2 := by ring
            have hBsq : 300 * (B + M₀.clock x.length) * (B + M₀.clock x.length) ≤
                300 * Bc * Bc * P ^ 2 := by
              calc 300 * (B + M₀.clock x.length) * (B + M₀.clock x.length)
                  = 300 * ((B + M₀.clock x.length) * (B + M₀.clock x.length)) := by ring
                _ ≤ 300 * ((Bc * P) * (Bc * P)) :=
                    Nat.mul_le_mul_left _ (Nat.mul_le_mul hB_le hB_le)
                _ = 300 * Bc * Bc * P ^ 2 := by ring
            have hBp : 3000 * (B + M₀.clock x.length) ≤ 3000 * Bc * P ^ 2 :=
              le_trans (Nat.mul_le_mul_left 3000 hB_le)
                (by rw [← mul_assoc]; exact Nat.mul_le_mul_left _ hPsq2)
            have hSp : 300 * sAll.length ≤ 300 * Sc * P ^ 2 :=
              le_trans (Nat.mul_le_mul_left 300 hsAll_le)
                (by rw [← mul_assoc]; exact Nat.mul_le_mul_left _ hPsq2)
            have h2500 : 2500 ≤ 2500 * P ^ 2 := Nat.le_mul_of_pos_right 2500 hPsq1
            have hKcE : Kc * P ^ 2 = Sc * (180 * Sc + 90) * P ^ 2 + 300 * Bc * Bc * P ^ 2 +
                3000 * Bc * P ^ 2 + 300 * Sc * P ^ 2 + 2500 * P ^ 2 := by
              dsimp only [Kc]; ring
            omega
          have hsim_le : (6 * (M₀.clock x.length - remH) + 1) *
              exactStepK (B + M₀.clock x.length) sAll.length ≤ (6 * M₀.c + 1) * Kc * Q := by
            have hc1 : 6 * (M₀.clock x.length - remH) + 1 ≤ (6 * M₀.c + 1) * P := by
              have : (6 * M₀.c + 1) * P = 6 * (M₀.c * P) + P := by ring
              omega
            calc (6 * (M₀.clock x.length - remH) + 1) * exactStepK (B + M₀.clock x.length) sAll.length
                ≤ ((6 * M₀.c + 1) * P) * (Kc * P ^ 2) := Nat.mul_le_mul hc1 hK_le
              _ = (6 * M₀.c + 1) * Kc * P ^ 3 := by ring
              _ ≤ (6 * M₀.c + 1) * Kc * Q := Nat.mul_le_mul_left _ hpow3D
          have hcons_le : sAll.length * (sAll.length * (180 * sAll.length + 90) +
              180 * sAll.length + 120) ≤ 600 * (Sc + 1) ^ 3 * Q := by
            have hS1 : 180 * sAll.length + 90 ≤ (180 * Sc + 90) * P := by
              have : (180 * Sc + 90) * P = 180 * (Sc * P) + 90 * P := by ring
              omega
            have hSsq : sAll.length * (180 * sAll.length + 90) ≤ Sc * (180 * Sc + 90) * P ^ 2 := by
              calc sAll.length * (180 * sAll.length + 90)
                  ≤ (Sc * P) * ((180 * Sc + 90) * P) := Nat.mul_le_mul hsAll_le hS1
                _ = Sc * (180 * Sc + 90) * P ^ 2 := by ring
            have h180 : 180 * sAll.length ≤ 180 * Sc * P ^ 2 :=
              le_trans (Nat.mul_le_mul_left 180 hsAll_le)
                (by rw [← mul_assoc]; exact Nat.mul_le_mul_left _ hPsq2)
            have h120 : 120 ≤ 120 * P ^ 2 := Nat.le_mul_of_pos_right 120 hPsq1
            have h1 : sAll.length * (180 * sAll.length + 90) + 180 * sAll.length + 120 ≤
                (Sc * (180 * Sc + 90) + 180 * Sc + 120) * P ^ 2 := by
              have : (Sc * (180 * Sc + 90) + 180 * Sc + 120) * P ^ 2 =
                  Sc * (180 * Sc + 90) * P ^ 2 + 180 * Sc * P ^ 2 + 120 * P ^ 2 := by ring
              omega
            have h2 : sAll.length * (sAll.length * (180 * sAll.length + 90) + 180 * sAll.length + 120) ≤
                Sc * (Sc * (180 * Sc + 90) + 180 * Sc + 120) * P ^ 3 := by
              calc sAll.length * (sAll.length * (180 * sAll.length + 90) + 180 * sAll.length + 120)
                  ≤ (Sc * P) * ((Sc * (180 * Sc + 90) + 180 * Sc + 120) * P ^ 2) :=
                    Nat.mul_le_mul hsAll_le h1
                _ = Sc * (Sc * (180 * Sc + 90) + 180 * Sc + 120) * P ^ 3 := by ring
            have hcub : Sc * (Sc * (180 * Sc + 90) + 180 * Sc + 120) ≤ 600 * (Sc + 1) ^ 3 := by
              have hS2 : Sc ≤ Sc * Sc := Nat.le_mul_self Sc
              have hS3 : Sc * Sc ≤ Sc * Sc * Sc := Nat.le_mul_of_pos_right _ (by dsimp only [Sc]; omega)
              have hexp1 : Sc * (Sc * (180 * Sc + 90) + 180 * Sc + 120) =
                  180 * (Sc * Sc * Sc) + 270 * (Sc * Sc) + 120 * Sc := by ring
              have hexp2 : 600 * (Sc + 1) ^ 3 =
                  600 * (Sc * Sc * Sc) + 1800 * (Sc * Sc) + 1800 * Sc + 600 := by ring
              omega
            exact le_trans h2 (le_trans (Nat.mul_le_mul_left _ hpow3D) (Nat.mul_le_mul_right Q hcub))
          have hMc_le : M₀.c ≤ Wc := by
            dsimp only [Wc, padWitnessPolyC]
            have h1 : 1 ≤ 2 * (1 + M₀.wc + maxConstLen M₀.term + M₀.c) + 4 := by omega
            have h2 := Nat.le_mul_of_pos_right (4 * M₀.c) h1
            omega
          have hwf_le : M₀.clock x.length * (180 * tau.length + 100) ≤ 200 * (Wc + 1) ^ 2 * Q := by
            have h2 : 180 * tau.length + 100 ≤ (180 * Wc + 100) * P := by
              have : (180 * Wc + 100) * P = 180 * (Wc * P) + 100 * P := by ring
              omega
            have h3 : M₀.clock x.length * (180 * tau.length + 100) ≤
                M₀.c * (180 * Wc + 100) * P ^ 2 := by
              calc M₀.clock x.length * (180 * tau.length + 100)
                  ≤ (M₀.c * P) * ((180 * Wc + 100) * P) := Nat.mul_le_mul hck_P h2
                _ = M₀.c * (180 * Wc + 100) * P ^ 2 := by ring
            have h4 : M₀.c * (180 * Wc + 100) ≤ 200 * (Wc + 1) ^ 2 := by
              have hm1' := Nat.mul_le_mul_right (180 * Wc + 100) hMc_le
              have hexp1 : Wc * (180 * Wc + 100) = 180 * (Wc * Wc) + 100 * Wc := by ring
              have hexp2 : 200 * (Wc + 1) ^ 2 = 200 * (Wc * Wc) + 400 * Wc + 200 := by ring
              omega
            exact le_trans h3 (le_trans (Nat.mul_le_mul_left _ hpow2D) (Nat.mul_le_mul_right Q h4))
          have hbv_len : (bv :: bvs).length ≤ B + M₀.clock x.length := by
            have hb := (evalTerm_and_iter_word_len_bound H (M₀.clock x.length)).1 [] [x, w] M₀.term B
              (by simp only [maxEnvLen, Nat.max_le, B]; exact ⟨by omega, by omega, Nat.zero_le _⟩)
              (by simp) (le_max_right _ _)
            rw [hrun] at hb; have := hb.1 (bv :: bvs) rfl; omega
          have hout_len : outSim.length ≤ (4 * Bc + 10) * Q := by
            have hrem_le : remH ≤ M₀.clock x.length := by
              have := evalTerm_rem_le H (M₀.clock x.length) [] [x, w] M₀.term; rw [hrun] at this; exact this
            have hlen_out : outSim.length = 2 * remH + 2 + (1 + (bv :: bvs).length) := by
              simp only [outSim, encodeExactOut, encPair_length, List.length_replicate, List.length_cons]
              omega
            have hMc_Bc : M₀.c ≤ Bc := by dsimp only [Bc]; omega
            have hP1 : 2 * remH + (bv :: bvs).length ≤ 3 * Bc * P := by
              have : 3 * Bc * P = 2 * (Bc * P) + Bc * P := by ring
              have hremP : remH ≤ Bc * P := le_trans hrem_le (le_trans hck_P (Nat.mul_le_mul_right P hMc_Bc))
              omega
            have hP2 : outSim.length ≤ 4 * Bc * P + 10 := by
              have : 3 * Bc * P ≤ 4 * Bc * P := Nat.mul_le_mul_right P (by omega)
              omega
            have hQ1 : 4 * Bc * P ≤ 4 * Bc * Q := Nat.mul_le_mul_left (4 * Bc) hpow1D
            have hQ2 : (4 * Bc + 10) * Q = 4 * Bc * Q + 10 * Q := by ring
            omega
          have h100Bc : 200 * Bc + 500 ≤ Kc := by dsimp only [Kc]; omega
          have hout_Kc : 45 * outSim.length ≤ Kc * Q := by
            have h1 : 45 * ((4 * Bc + 10) * Q) = (180 * Bc + 450) * Q := by ring
            have h2 := Nat.mul_le_mul_right Q h100Bc
            have h3 : (180 * Bc + 450) * Q ≤ (200 * Bc + 500) * Q := Nat.mul_le_mul_right Q (by omega)
            omega
          have hcw_le : Cw * (x.length + 1) ^ (padWitnessPolyD M₀ + 1) ≤ Cw * Q :=
            Nat.mul_le_mul_left _ (le_trans (Nat.pow_le_pow_left hxn _) (le_trans hpow1 hpow1D))
          have hcwb_le : Cwb * (x.length + 1) ^ (M₀.wd + 1) ≤ Cwb * Q :=
            Nat.mul_le_mul_left _ (le_trans (Nat.pow_le_pow_left hxn _) (le_trans hpow2 hpow1D))
          have hcck_le : Cck * (x.length + 1) ^ (M₀.d + 1) ≤ Cck * Q :=
            Nat.mul_le_mul_left _ (le_trans (Nat.pow_le_pow_left hxn _) (le_trans hpow3 hpow1D))
          have h_inp : inp.length ≤ Q := by omega
          have h_qp : qp.length ≤ Q := by omega
          have h_fw : fullWit.length ≤ wc * Q := le_trans hfw_len (Nat.mul_le_mul_left _ (le_trans hpowW hpow1D))
          have h_z : z.length ≤ Wc * Q := le_trans hz_le (Nat.mul_le_mul_left _ (le_trans hpowW hpow1D))
          have h_pad : pad.length ≤ Wc * Q := le_trans hpad_le (Nat.mul_le_mul_left _ (le_trans hpowW hpow1D))
          have h_zp : fullWit.length ≤ Wc * Q := by
            rw [hlenTot]; exact le_trans hWle (Nat.mul_le_mul_left _ (le_trans hpowW hpow1D))
          have h_pref : pref.length ≤ Q := by omega
          have h_w : w.length ≤ M₀.wc * Q := le_trans hwl (le_trans hwb_P (Nat.mul_le_mul_left _ hpow1D))
          have h_x : x.length ≤ Q := by omega
          have h_qW : qWord.length ≤ Q := by omega
          have h_tau : tau.length ≤ Wc * Q := le_trans htau_le (Nat.mul_le_mul_left _ hpow1D)
          have h_sAll : sAll.length ≤ Sc * Q := le_trans hsAll_le (Nat.mul_le_mul_left _ hpow1D)
          have h_wb : M₀.witBound x.length ≤ M₀.wc * Q := le_trans hwb_P (Nat.mul_le_mul_left _ hpow1D)
          have h_ck : M₀.clock x.length ≤ M₀.c * Q := le_trans hck_P (Nat.mul_le_mul_left _ hpow1D)
          have h_Wlen : padWitnessPolyC M₀ * (x.length + 1) ^ padWitnessPolyD M₀ ≤ Wc * Q :=
            le_trans hWle (Nat.mul_le_mul_left _ (le_trans hpowW hpow1D))
          have hwc_Q : wc * Q = 3 * (Wc * Q) + 4 * Q := by dsimp only [wc]; ring
          have hSc_Q : Sc * Q = Q + Wc * Q := by dsimp only [Sc]; ring
          have hlin_sum :
              inp.length + qp.length + fullWit.length + z.length + pad.length + fullWit.length +
                pref.length + w.length + x.length + qWord.length + tau.length + sAll.length +
                M₀.witBound x.length + M₀.clock x.length +
                padWitnessPolyC M₀ * (x.length + 1) ^ padWitnessPolyD M₀ + 3 ≤
              12 * (M₀.c * Q) + 12 * (M₀.wc * Q) + 12 * (Wc * Q) + 15 * Q := by
            omega
          have hcc_Q : cc * Q = Cw * Q + Cwb * Q + Cck * Q + 600 * (Sc + 1) ^ 3 * Q +
              200 * (Wc + 1) ^ 2 * Q + (6 * M₀.c + 1) * Kc * Q + Kc * Q +
              15000 * (M₀.c * Q) + 15000 * (M₀.wc * Q) + 15000 * (Wc * Q) + 15000 * Q := by
            dsimp only [cc]; ring
          linarith [hcw_le, hcwb_le, hcck_le, hwf_le, hcons_le, hsim_le, hout_Kc, hlin_sum, hcc_Q]
        rcases hfull_m with ⟨_, r_tot, heq_tot⟩
        unfold npVerifies evalNP NPOracleMach.clock
        change (match (evalTerm emptyOracle (cc * m ^ cd) [] [inp, fullWit]
          (consistentPathVerifierTerm M₀)).1 with | .ok (_ :: _) => true | _ => false) = true
        rw [heq_tot]

/-! ### Prefix Search, Oracle Table Querying, and Adaptive Hitting Machine -/

/-- General `evalIter2` runner allowing arbitrary oracle queries in each iteration step. -/
theorem evalIter2_runsWithin_anyQ {A : Oracle} {ctx : Word} {env : List Word}
    {s₁ s₂ : OracleTerm} (stepCost : Nat)
    (P : Nat → Word → Word → Prop)
    (hstep : ∀ k acc1 acc2, P (k + 1) acc1 acc2 →
      ∃ v₁ v₂ c₁ c₂ qs₁ qs₂, c₁ + c₂ + 1 ≤ stepCost ∧
        RunsWithin A c₁ ctx (acc1 :: acc2 :: env) s₁ (.ok v₁) qs₁ ∧
        RunsWithin A c₂ ctx (acc1 :: acc2 :: env) s₂ (.ok v₂) qs₂ ∧
        P k v₁ v₂) :
    ∀ k acc1 acc2, P k acc1 acc2 →
      ∃ fin1 fin2 r qs, P 0 fin1 fin2 ∧
        evalIter2 A (k * stepCost) ctx env s₁ s₂ k acc1 acc2 = (.ok fin2, r, qs) := by
  intro k
  induction k with
  | zero =>
    intro acc1 acc2 hP
    exact ⟨acc1, acc2, 0, [], hP, by simp [evalIter2]⟩
  | succ k' ih =>
    intro acc1 acc2 hP
    obtain ⟨v₁, v₂, c₁, c₂, qs₁, qs₂, hle, h1, h2, hP'⟩ := hstep k' acc1 acc2 hP
    have hfuel : (k' + 1) * stepCost = (k' * stepCost + (stepCost - 1)) + 1 := by
      rw [Nat.succ_mul]; omega
    rw [hfuel]
    obtain ⟨r₁, hr₁ge, hr₁le, heq₁⟩ :=
      h1.eval_ge (by omega : c₁ ≤ k' * stepCost + (stepCost - 1))
    obtain ⟨r₂, hr₂ge, hr₂le, heq₂⟩ := h2.eval_ge (by omega : c₂ ≤ r₁)
    obtain ⟨fin1, fin2, r₃, qs₃, hP0, heq₃⟩ := ih v₁ v₂ hP'
    have hadd := (evalTerm_and_iter_fuel_add A (r₂ - k' * stepCost) (k' * stepCost)).2
      ctx env s₁ s₂ k' v₁ v₂ (.ok fin2) r₃ qs₃ (ok_ne_timeout _) heq₃
    have hr₂eq : k' * stepCost + (r₂ - k' * stepCost) = r₂ := by omega
    rw [hr₂eq] at hadd
    refine ⟨fin1, fin2, r₃ + (r₂ - k' * stepCost), qs₁ ++ qs₂ ++ qs₃, hP0, ?_⟩
    simp only [evalIter2, bindEval, heq₁, Nat.min_eq_left hr₁le, heq₂, Nat.min_eq_left hr₂le,
      hadd, List.append_assoc]

/-- `RunsWithin` wrapper for `OracleTerm.iter2` allowing oracle queries in all subterms. -/
theorem runsWithin_iter2_anyQ {A : Oracle} {cc c₁ c₂ cloop : Nat}
    {ctx : Word} {env : List Word} {cnt i₁ i₂ s₁ s₂ : OracleTerm}
    {wc w₁ w₂ wout : Word} {qsc qs₁ qs₂ qsl : List Word}
    (hc : RunsWithin A cc ctx env cnt (.ok wc) qsc)
    (hi₁ : RunsWithin A c₁ ctx env i₁ (.ok w₁) qs₁)
    (hi₂ : RunsWithin A c₂ ctx env i₂ (.ok w₂) qs₂)
    (hloop : ∃ r, evalIter2 A cloop ctx env s₁ s₂ wc.length w₁ w₂ = (.ok wout, r, qsl)) :
    RunsWithin A (cc + c₁ + c₂ + cloop + 1) ctx env (.iter2 cnt i₁ i₂ s₁ s₂)
      (.ok wout) (qsc ++ qs₁ ++ qs₂ ++ qsl) := by
  obtain ⟨r₁, hr₁ge, hr₁le, heq₁⟩ := hc.eval_ge (by omega : cc ≤ cc + c₁ + c₂ + cloop)
  obtain ⟨r₂, hr₂ge, hr₂le, heq₂⟩ := hi₁.eval_ge (by omega : c₁ ≤ r₁)
  obtain ⟨r₃, hr₃ge, hr₃le, heq₃⟩ := hi₂.eval_ge (by omega : c₂ ≤ r₂)
  obtain ⟨rl, heql⟩ := hloop
  have hadd := (evalTerm_and_iter_fuel_add A (r₃ - cloop) cloop).2
    ctx env s₁ s₂ wc.length w₁ w₂ (.ok wout) rl qsl (ok_ne_timeout _) heql
  have hr₃eq : cloop + (r₃ - cloop) = r₃ := by omega
  rw [hr₃eq] at hadd
  refine ⟨ok_ne_timeout _, rl + (r₃ - cloop), ?_⟩
  simp only [evalTerm, bindEval, heq₁, Nat.min_eq_left hr₁le, heq₂, Nat.min_eq_left hr₂le,
    heq₃, Nat.min_eq_left hr₃le, hadd, List.append_assoc]

/-- Subroutine invocation running an oracle-free `DetOracleMach S` on the word computed by `eU`. -/
def callDetMach (S : DetOracleMach) (eU : OracleTerm) : OracleTerm :=
  .call1 eU (.withCtx (.constWord []) S.term)

/-- `RunsWithin` soundness for calling an oracle-free decider `S` on `eU` under any oracle `G`. -/
theorem runsWithin_callDetMach {G : Oracle} {S : DetOracleMach} {L : Word → Bool}
    (hSof : S.term.isOracleFree = true) (hSdec : DetDecides S emptyOracle L)
    {cU : Nat} {ctx : Word} {env : List Word} {eU : OracleTerm} {u : Word} {qsU : List Word}
    (hU : RunsWithin G cU ctx env eU (.ok u) qsU) :
    ∃ w : Word, (!w.isEmpty) = L u ∧
      RunsWithin G (cU + S.clock u.length + 4) ctx env (callDetMach S eU) (.ok w) qsU := by
  obtain ⟨w, hw, hbool⟩ := hSdec u
  unfold evalDet at hw
  rcases hrun : evalTerm emptyOracle (S.clock u.length) [] [u, []] S.term with ⟨st, r, qs⟩
  rw [hrun] at hw; dsimp only at hw; subst hw
  have hqs : qs = [] := by
    have := (evalTerm_and_iter_oracleFree emptyOracle (S.clock u.length)).1 [] [u, []] S.term hSof
    rw [hrun] at this; exact this
  subst hqs
  have hG : evalTerm G (S.clock u.length) [] [u, []] S.term = (.ok w, r, []) := by
    rw [evalTerm_oracleFree_indep G emptyOracle _ _ _ _ hSof]; exact hrun
  have hSrw : RunsWithin G (S.clock u.length) [] [u, []] S.term (.ok w) [] :=
    ⟨ok_ne_timeout _, r, hG⟩
  have hwc := runsWithin_withCtx (runsWithin_constWord G ctx [u, []] []) hSrw
  have hcall := runsWithin_call1 hU hwc
  simp only [List.append_nil] at hcall
  exact ⟨w, hbool, hcall.mono (by omega)⟩

/-- One bit-extension step of `prefixSearchTerm`: given `env = [acc1, pref, x, qWord, ...]`, tests
`S` on `encPair x (encPair qWord (pref ++ [false]))` and appends `false` if accepted, else `true`. -/
def prefixStep2Term (S : DetOracleMach) : OracleTerm :=
  .letIn (.call2 (.var 1) (.constWord [false]) appendTerm)
    (.ite (callDetMach S (.call2 (.var 3) (.call2 (.var 4) (.var 0) encPairTerm) encPairTerm))
      (.var 0)
      (.call2 (.var 2) (.constWord [true]) appendTerm))

/-- Self-reducibility prefix search `OracleTerm`: takes `env = [x, qWord, ...]` and runs
`W(|x|) = padWitnessPolyC M₀ * (|x| + 1) ^ padWitnessPolyD M₀` oracle-free calls to `S` to recover
a full padded witness word `fullWit` of exact length `W(|x|)`. -/
def prefixSearchTerm (M₀ : NPOracleMach) (S : DetOracleMach) : OracleTerm :=
  .iter2 (.call1 (.var 0) (polyUnaryTerm (padWitnessPolyC M₀) (padWitnessPolyD M₀)))
    (.constWord []) (.constWord []) (.constWord []) (prefixStep2Term S)

/-- Monotonicity of `DetOracleMach.clock` in input length. -/
theorem detClock_mono (S : DetOracleMach) {n₁ n₂ : Nat} (hle : n₁ ≤ n₂) :
    S.clock n₁ ≤ S.clock n₂ :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ hle) _)

/-- Helper: if `pref <+: full` and `pref.length < full.length`, then `pref ++ [b] <+: full` for
some bit `b : Bool`. -/
private theorem prefix_extend_one_bit {pref full : Word} (hpre : pref <+: full)
    (hlt : pref.length < full.length) :
    ∃ b : Bool, pref ++ [b] <+: full := by
  rcases hpre with ⟨suf, hsuf⟩
  cases suf with
  | nil => simp [← hsuf] at hlt
  | cons b rest =>
    refine ⟨b, rest, ?_⟩
    rw [List.append_assoc, List.singleton_append]; exact hsuf

/-- Correctness and exact fuel bound of `prefixSearchTerm M₀ S` whenever a consistent path exists
for `(x, qWord)` and `S` decides `hasConsistentPathLang M₀`. -/
theorem runsWithin_prefixSearchTerm (M₀ : NPOracleMach) {S : DetOracleMach}
    (hSof : S.term.isOracleFree = true)
    (hSdec : DetDecides S emptyOracle (hasConsistentPathLang M₀))
    {Cw : Nat}
    (hCw : ∀ A ctx x env, RunsWithin A (Cw * (x.length + 1) ^ (padWitnessPolyD M₀ + 1)) ctx (x :: env)
      (polyUnaryTerm (padWitnessPolyC M₀) (padWitnessPolyD M₀))
      (.ok (List.replicate (padWitnessPolyC M₀ * (x.length + 1) ^ padWitnessPolyD M₀) true)) [])
    (G : Oracle) (ctx x qWord : Word) (rest : List Word)
    (hex : HasConsistentPathPred M₀ (encPair x (encPair qWord []))) :
    let W := padWitnessPolyC M₀ * (x.length + 1) ^ padWitnessPolyD M₀
    ∃ fullWit : Word,
      fullWit.length = W ∧
      HasConsistentPathPred M₀ (encPair x (encPair qWord fullWit)) ∧
      RunsWithin G
        (Cw * (x.length + 1) ^ (padWitnessPolyD M₀ + 1) +
          W * (S.clock (2 * x.length + 2 * qWord.length + W + 5) +
            60 * (x.length + qWord.length + W + 2)) + 20)
        ctx (x :: qWord :: rest) (prefixSearchTerm M₀ S) (.ok fullWit) [] := by
  intro W
  let stepB := S.clock (2 * x.length + 2 * qWord.length + W + 5) +
    60 * (x.length + qWord.length + W + 2)
  have hloop := evalIter2_runsWithin (A := G) (ctx := ctx) (env := x :: qWord :: rest)
    (s₁ := .constWord []) (s₂ := prefixStep2Term S) stepB
    (fun k _ pref => pref.length + k = W ∧ HasConsistentPathPred M₀ (encPair x (encPair qWord pref)))
    (fun k acc1 pref ⟨hlen, hpred⟩ => by
      have hlen_le : pref.length ≤ W := by omega
      let env0 := acc1 :: pref :: x :: qWord :: rest
      let pf0 := pref ++ [false]
      have hpf0 := runsWithin_call2 (runsWithin_var G ctx env0 1)
        (runsWithin_constWord G ctx env0 [false]) (runsWithin_appendTerm G ctx pref [false] [])
      let env1 := pf0 :: env0
      let u := encPair x (encPair qWord pf0)
      have hpair1 := runsWithin_call2 (runsWithin_var G ctx env1 4) (runsWithin_var G ctx env1 0)
        (runsWithin_encPairTerm G ctx qWord pf0 [])
      have hpair2 := runsWithin_call2 (runsWithin_var G ctx env1 3) hpair1
        (runsWithin_encPairTerm G ctx x (encPair qWord pf0) [])
      obtain ⟨wS, hwS, hcallS⟩ := runsWithin_callDetMach hSof hSdec hpair2
      have hu_len : (encPair x (encPair qWord pf0)).length ≤ 2 * x.length + 2 * qWord.length + W + 5 := by
        simp only [pf0, encPair_length, List.length_append, List.length_singleton]; omega
      have hclk : S.clock (encPair x (encPair qWord pf0)).length ≤
          S.clock (2 * x.length + 2 * qWord.length + W + 5) :=
        detClock_mono S hu_len
      cases hne : wS.isEmpty with
      | false =>
        have htrue : hasConsistentPathLang M₀ u = true := by rw [← hwS, hne]; rfl
        have hpred0 : HasConsistentPathPred M₀ u := (hasConsistentPathLang_eq_true M₀ u).mp htrue
        have hite := runsWithin_ite (e := .call2 (.var 2) (.constWord [true]) appendTerm) hcallS
          (by simpa [hne] using runsWithin_var G ctx env1 0)
        have hlet := runsWithin_letIn hpf0 hite
        simp only [List.nil_append] at hlet
        refine ⟨[], pf0, 1, _, ?_, runsWithin_constWord G ctx env0 [], hlet, ?_, hpred0⟩
        · dsimp only [stepB]; omega
        · simp only [pf0, List.length_append, List.length_singleton]; omega
      | true =>
        have hfalse : hasConsistentPathLang M₀ u = false := by rw [← hwS, hne]; rfl
        have hnot0 : ¬ HasConsistentPathPred M₀ (encPair x (encPair qWord pf0)) := by
          intro hp; rw [(hasConsistentPathLang_eq_true M₀ u).mpr hp] at hfalse; cases hfalse
        have hpred1 : HasConsistentPathPred M₀ (encPair x (encPair qWord (pref ++ [true]))) := by
          unfold HasConsistentPathPred at hpred hnot0 ⊢
          simp only [decFst_encPair, decSnd_encPair] at hpred hnot0 ⊢
          rcases hpred with ⟨w, T, pad, hwl, hTl, hlenTot, hpre, hCons, H, hH, hVer, hTr⟩
          obtain ⟨b, hb⟩ := prefix_extend_one_bit hpre (by omega)
          cases b with
          | false =>
            exact False.elim (hnot0 ⟨w, T, pad, hwl, hTl, hlenTot, hb, hCons, H, hH, hVer, hTr⟩)
          | true =>
            exact ⟨w, T, pad, hwl, hTl, hlenTot, hb, hCons, H, hH, hVer, hTr⟩
        have hpf1 := runsWithin_call2 (runsWithin_var G ctx env1 2)
          (runsWithin_constWord G ctx env1 [true]) (runsWithin_appendTerm G ctx pref [true] [])
        have hite := runsWithin_ite (t := .var 0) hcallS (by simpa [hne] using hpf1)
        have hlet := runsWithin_letIn hpf0 hite
        simp only [List.nil_append] at hlet
        refine ⟨[], pref ++ [true], 1, _, ?_, runsWithin_constWord G ctx env0 [], hlet, ?_, hpred1⟩
        · dsimp only [stepB]; omega
        · simp only [List.length_append, List.length_singleton]; omega)
    W [] [] ⟨by simp, hex⟩
  obtain ⟨_, fullWit, rL, ⟨hlen0, hpred0⟩, heqL⟩ := hloop
  have hcnt := runsWithin_call1 (runsWithin_var G ctx (x :: qWord :: rest) 0) (hCw G ctx x [[]])
  have htop := runsWithin_iter2_oracleFree hcnt (runsWithin_constWord G ctx _ [])
    (runsWithin_constWord G ctx _ [])
    (by simpa [W, List.length_replicate] using ⟨rL, heqL⟩)
  refine ⟨fullWit, by omega, hpred0, htop.mono ?_⟩
  dsimp only [W, stepB]; omega

/-- Step 1 of `queryTableTerm`: drops the head entry `(b :: q)` from remaining `tauWord`. -/
def queryTableStep1Term : OracleTerm :=
  .ite (.var 0) (.call1 (.var 0) decSndTerm) (.constWord [])

/-- Step 2 of `queryTableTerm`: pops `(b :: q)` from `rem`, queries the real oracle on `q`,
updates the `allMatched` flag, and prepends `(G q :: q)` onto `curQ`. -/
def queryTableStep2Term : OracleTerm :=
  .ite (.var 0)
    (.letIn (.call1 (.var 0) decFstTerm)
      (.letIn (.tailWord (.var 0))
        (.letIn (.query (.var 0))
          (.letIn (.call1 (.var 4) decFstTerm)
            (.letIn (.call1 (.var 5) decSndTerm)
              (.letIn (.ite (.var 1)
                  (.eqWord (.ite (.var 2) (.constWord [true]) (.constWord [false]))
                    (.headBit (.var 4)))
                  (.constWord []))
                (.letIn (.ite (.var 3) (.consBit true (.var 4)) (.consBit false (.var 4)))
                  (.call2 (.var 1) (.call2 (.var 0) (.var 2) encPairTerm) encPairTerm))))))))
    (.var 1)

/-- Queries the real oracle `G` on every entry of `tauWord = encodeTable T` (`|T| ≤ |t1|`),
takes `env = [t1, encPair tauWord qWord, ...]`, and returns `encPair allMatched newQ` where
`newQ = encodeTable (T.reverse.map (fun p => (p.1, G p.1)) ++ Q)` and `allMatched = [true]` iff
every `(q, b) ∈ T` agreed with `G`. -/
def queryTableTerm : OracleTerm :=
  .iter2 (.var 0) (.call1 (.var 1) decFstTerm)
    (.call2 (.constWord [true]) (.call1 (.var 1) decSndTerm) encPairTerm)
    queryTableStep1Term queryTableStep2Term

/-- Correctness, exact length preservation, and fuel bound for `queryTableTerm`. -/
theorem runsWithin_queryTableTerm (G : Oracle) (ctx : Word) (t : Nat)
    (T Q : List (Word × Bool)) (hTl : T.length ≤ t) (rest : List Word) :
    let t1 := List.replicate t true
    let tauWord := encodeTable T
    let qWord := encodeTable Q
    let Treal := T.reverse.map (fun p => (p.1, G p.1))
    let allM := decide (∀ p ∈ T, G p.1 = p.2)
    ∃ qs : List Word,
      (encodeTable (Treal ++ Q)).length = tauWord.length + qWord.length ∧
      RunsWithin G (t * (260 * (tauWord.length + qWord.length) + 700) +
          120 * (encPair tauWord qWord).length + 100)
        ctx (t1 :: encPair tauWord qWord :: rest) queryTableTerm
        (.ok (encPair (if allM then [true] else []) (encodeTable (Treal ++ Q)))) qs := by
  intro t1 tauWord qWord Treal allM
  let M := tauWord.length + qWord.length
  let stepB := 260 * M + 700
  have hloop := evalIter2_runsWithin_anyQ (A := G) (ctx := ctx)
    (env := t1 :: encPair tauWord qWord :: rest)
    (s₁ := queryTableStep1Term) (s₂ := queryTableStep2Term) stepB
    (fun k rem acc2 =>
      ∃ (R accQ : List (Word × Bool)) (fl : Bool),
        rem = encodeTable R ∧
        R.length ≤ k ∧
        acc2 = encPair (if fl then [true] else []) (encodeTable accQ) ∧
        (encodeTable R).length + (encodeTable accQ).length = M ∧
        R.reverse.map (fun p => (p.1, G p.1)) ++ accQ = Treal ++ Q ∧
        (fl = true ∧ (∀ p ∈ R, G p.1 = p.2) ↔ allM = true))
    (fun k rem acc2 ⟨R, accQ, fl, hrem, hRle, hacc2, hlenM, hrev, hfl⟩ => by
      let env0 := rem :: acc2 :: t1 :: encPair tauWord qWord :: rest
      cases R with
      | nil =>
        subst hrem
        have hs1 := runsWithin_ite (t := .call1 (.var 0) decSndTerm)
          (runsWithin_var G ctx env0 0) (runsWithin_constWord G ctx env0 [])
        have hs2 := runsWithin_ite
          (t := .letIn (.call1 (.var 0) decFstTerm)
            (.letIn (.tailWord (.var 0))
              (.letIn (.query (.var 0))
                (.letIn (.call1 (.var 4) decFstTerm)
                  (.letIn (.call1 (.var 5) decSndTerm)
                    (.letIn (.ite (.var 1)
                        (.eqWord (.ite (.var 2) (.constWord [true]) (.constWord [false]))
                          (.headBit (.var 4)))
                        (.constWord []))
                      (.letIn (.ite (.var 3) (.consBit true (.var 4)) (.consBit false (.var 4)))
                        (.call2 (.var 1) (.call2 (.var 0) (.var 2) encPairTerm) encPairTerm))))))))
          (runsWithin_var G ctx env0 0) (runsWithin_var G ctx env0 1)
        refine ⟨[], acc2, _, _, [], [], ?_, hs1, hs2, [], accQ, fl, rfl, Nat.zero_le _, hacc2,
          hlenM, hrev, hfl⟩
        dsimp only [stepB]; omega
      | cons entry R' =>
        rcases entry with ⟨q, b⟩
        have hrem_eq : rem = encPair (b :: q) (encodeTable R') := hrem
        have hrem_ne : rem.isEmpty = false := by
          rw [hrem_eq]; cases h : encPair (b :: q) (encodeTable R') with
          | nil => have := congrArg List.length h; simp [encPair_length] at this
          | cons _ _ => rfl
        have hrem_le : rem.length ≤ M := by rw [← hlenM, hrem]; omega
        have haccQ_le : (encodeTable accQ).length ≤ M := by omega
        have hfl_len : (if fl then [true] else ([] : Word)).length ≤ 1 := by cases fl <;> simp
        have hacc2_le : acc2.length ≤ M + 4 := by
          rw [hacc2, encPair_length]; omega
        have hq_le : q.length + 1 ≤ rem.length := by
          rw [hrem_eq, encPair_length, List.length_cons]; omega
        have hds_rem : decSnd rem = encodeTable R' := by rw [hrem_eq, decSnd_encPair]
        have hdf_rem : decFst rem = b :: q := by rw [hrem_eq, decFst_encPair]
        have hdf_acc2 : decFst acc2 = if fl then [true] else [] := by rw [hacc2, decFst_encPair]
        have hds_acc2 : decSnd acc2 = encodeTable accQ := by rw [hacc2, decSnd_encPair]
        -- Step 1: `decSnd rem = encodeTable R'`
        have hs1_b := runsWithin_call1 (runsWithin_var G ctx env0 0)
          (runsWithin_decSndTerm G ctx rem [[]])
        rw [hds_rem] at hs1_b
        have hs1 := runsWithin_ite (e := .constWord []) (runsWithin_var G ctx env0 0)
          (by simpa [env0, hrem_ne] using hs1_b)
        -- Step 2:
        have hl1 := runsWithin_call1 (runsWithin_var G ctx env0 0)
          (runsWithin_decFstTerm G ctx rem [[]])
        rw [hdf_rem] at hl1
        let env1 := (b :: q) :: env0
        have hl2 := runsWithin_tailWord (runsWithin_var G ctx env1 0)
        let env2 := q :: env1
        have hl3 := runsWithin_query (runsWithin_var G ctx env2 0)
        let gBit := if G q then [true] else ([] : Word)
        let env3 := gBit :: env2
        have hl4 := runsWithin_call1 (runsWithin_var G ctx env3 4)
          (runsWithin_decFstTerm G ctx acc2 [[]])
        rw [hdf_acc2] at hl4
        let oldFl := if fl then [true] else ([] : Word)
        let env4 := oldFl :: env3
        have hl5 := runsWithin_call1 (runsWithin_var G ctx env4 5)
          (runsWithin_decSndTerm G ctx acc2 [[]])
        rw [hds_acc2] at hl5
        let curQ := encodeTable accQ
        let env5 := curQ :: env4
        -- Compute `newFl`: `[true]` iff `fl = true ∧ G q = b`
        let fl' : Bool := fl && decide (G q = b)
        let newFl := if fl' then [true] else ([] : Word)
        have hgb_ite : RunsWithin G 3 ctx env5
            (.ite (.var 2) (.constWord [true]) (.constWord [false])) (.ok [G q]) [] := by
          have h := runsWithin_ite (t := .constWord [true]) (e := .constWord [false])
            (runsWithin_var G ctx env5 2)
            (by
              change RunsWithin G 1 ctx env5
                (if gBit.isEmpty then .constWord [false] else .constWord [true]) (.ok [G q]) []
              cases hGq : G q with
              | true => simp [gBit, hGq]; exact runsWithin_constWord G ctx env5 [true]
              | false => simp [gBit, hGq]; exact runsWithin_constWord G ctx env5 [false])
          exact h.mono (by omega)
        have hhb : RunsWithin G 2 ctx env5 (.headBit (.var 4)) (.ok [b]) [] :=
          runsWithin_headBit (runsWithin_var G ctx env5 4)
        have heqw := runsWithin_eqWord hgb_ite hhb
        have hbeq_gb : ([G q] == [b]) = decide (G q = b) := by
          cases G q <;> cases b <;> rfl
        rw [hbeq_gb] at heqw
        have hl6 : RunsWithin G 9 ctx env5
            (.ite (.var 1)
              (.eqWord (.ite (.var 2) (.constWord [true]) (.constWord [false])) (.headBit (.var 4)))
              (.constWord [])) (.ok newFl) [] := by
          have h := runsWithin_ite (runsWithin_var G ctx env5 1)
            (by
              change RunsWithin G 7 ctx env5
                (if oldFl.isEmpty then .constWord [] else
                  .eqWord (.ite (.var 2) (.constWord [true]) (.constWord [false]))
                    (.headBit (.var 4)))
                (.ok newFl) []
              cases fl with
              | false =>
                simp [oldFl, newFl, fl']
                exact (runsWithin_constWord G ctx env5 []).mono (by omega)
              | true =>
                simp [oldFl, newFl, fl']
                simpa using heqw.mono (by omega))
          exact h.mono (by omega)
        let env6 := newFl :: env5
        have hl7 : RunsWithin G 4 ctx env6
            (.ite (.var 3) (.consBit true (.var 4)) (.consBit false (.var 4)))
            (.ok (G q :: q)) [] := by
          have h := runsWithin_ite (t := .consBit true (.var 4)) (e := .consBit false (.var 4))
            (runsWithin_var G ctx env6 3)
            (by
              change RunsWithin G 2 ctx env6
                (if gBit.isEmpty then .consBit false (.var 4) else .consBit true (.var 4))
                (.ok (G q :: q)) []
              cases hGq : G q with
              | true =>
                simp [gBit, hGq]
                exact runsWithin_consBit true (runsWithin_var G ctx env6 4)
              | false =>
                simp [gBit, hGq]
                exact runsWithin_consBit false (runsWithin_var G ctx env6 4))
          exact h.mono (by omega)
        let env7 := (G q :: q) :: env6
        have hbody := runsWithin_call2 (runsWithin_var G ctx env7 1)
          (runsWithin_call2 (runsWithin_var G ctx env7 0) (runsWithin_var G ctx env7 2)
            (runsWithin_encPairTerm G ctx (G q :: q) curQ []))
          (runsWithin_encPairTerm G ctx newFl (encPair (G q :: q) curQ) [])
        have hs2_in := runsWithin_letIn hl1 (runsWithin_letIn hl2 (runsWithin_letIn hl3
          (runsWithin_letIn hl4 (runsWithin_letIn hl5 (runsWithin_letIn hl6
            (runsWithin_letIn hl7 hbody))))))
        have hs2 := runsWithin_ite (e := .var 1) (runsWithin_var G ctx env0 0)
          (by simpa [env0, hrem_ne] using hs2_in)
        have hnewFl_len : newFl.length ≤ 1 := by dsimp only [newFl]; cases fl' <;> simp
        have hlen_next : (encodeTable R').length + (encodeTable ((q, G q) :: accQ)).length = M := by
          simp only [encodeTable, encPair_length, List.length_cons] at hlenM ⊢
          omega
        have hrev_next : R'.reverse.map (fun p => (p.1, G p.1)) ++ ((q, G q) :: accQ) = Treal ++ Q := by
          rw [← hrev]; simp [List.reverse_cons, List.map_append, List.append_assoc]
        have hfl_next : (fl' = true ∧ (∀ p ∈ R', G p.1 = p.2)) ↔ allM = true := by
          rw [← hfl]
          simp only [fl', Bool.and_eq_true, decide_eq_true_eq, List.mem_cons, forall_eq_or_imp]
          tauto
        refine ⟨encodeTable R', encPair newFl (encodeTable ((q, G q) :: accQ)), _, _, _, _,
          ?_, hs1, hs2, R', (q, G q) :: accQ, fl', rfl, by simp at hRle; omega, rfl,
          hlen_next, hrev_next, hfl_next⟩
        have hlen_g : (G q :: q).length = q.length + 1 := rfl
        dsimp only [stepB]; omega)
    t tauWord (encPair [true] qWord)
    ⟨T, Q, true, rfl, hTl, rfl, rfl, rfl, by simp [allM]⟩
  obtain ⟨_, fin2, rL, qsl, ⟨R0, accQ0, fl0, _, hR0, hfin2, hlen0, hrev0, hfl0⟩, heqL⟩ := hloop
  have hR0_nil : R0 = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hR0)
  subst hR0_nil
  simp only [List.reverse_nil, List.map_nil, List.nil_append] at hrev0
  subst hrev0
  have hfl0_eq : fl0 = allM := by
    have h1 : fl0 = true ↔ allM = true := by simpa using hfl0
    exact Bool.eq_iff_iff.mpr h1
  subst hfl0_eq
  have hlen_fin : (encodeTable (Treal ++ Q)).length = tauWord.length + qWord.length := by
    simpa [encodeTable, M] using hlen0
  have hi1 := runsWithin_call1 (runsWithin_var G ctx (t1 :: encPair tauWord qWord :: rest) 1)
    (runsWithin_decFstTerm G ctx (encPair tauWord qWord) [[]])
  rw [decFst_encPair] at hi1
  have hi2_q := runsWithin_call1 (runsWithin_var G ctx (t1 :: encPair tauWord qWord :: rest) 1)
    (runsWithin_decSndTerm G ctx (encPair tauWord qWord) [[]])
  rw [decSnd_encPair] at hi2_q
  have hi2 := runsWithin_call2 (runsWithin_constWord G ctx (t1 :: encPair tauWord qWord :: rest) [true])
    hi2_q (runsWithin_encPairTerm G ctx [true] qWord [])
  have hloop' : ∃ r, evalIter2 G (t * stepB) ctx (t1 :: encPair tauWord qWord :: rest)
      queryTableStep1Term queryTableStep2Term t1.length tauWord (encPair [true] qWord) =
      (.ok (encPair (if allM then [true] else []) (encodeTable (Treal ++ Q))), r, qsl) := by
    refine ⟨rL, ?_⟩
    rw [show t1.length = t from List.length_replicate, ← hfin2]
    exact heqL
  have htop := runsWithin_iter2_anyQ (runsWithin_var G ctx (t1 :: encPair tauWord qWord :: rest) 0)
    hi1 hi2 hloop'
  refine ⟨_, hlen_fin, htop.mono ?_⟩
  simp only [List.length_singleton, stepB, M]; omega

/-! ### Accepting-Path Families and Exact Bridge to `HasConsistentPathPred` -/

/-- Canonical finite condition matching `H` on `S` and `false` outside `S`, so extensional equality
on `dom` implies syntactic equality in `FinCond`. -/
def canonFinCond (H : Oracle) (S : Finset Word) : FinCond where
  dom := S
  val := fun w => if w ∈ S then H w else false

/-- `MatchesOracle G (canonFinCond H S)` iff `G` agrees with `H` on `S`. -/
theorem matchesOracle_canonFinCond_iff (G H : Oracle) (S : Finset Word) :
    MatchesOracle G (canonFinCond H S) ↔ ∀ w ∈ S, G w = H w := by
  constructor
  · intro h w hw; simpa [canonFinCond, hw] using h w hw
  · intro h w hw
    have hw' : w ∈ S := hw
    simp [canonFinCond, hw', h w hw']

/-- Two canonical finite conditions with the same domain and matching a common oracle are equal. -/
theorem canonFinCond_eq_of_matches {H₁ H₂ H : Oracle} {S₁ S₂ : Finset Word}
    (hdom : S₁ = S₂) (h1 : MatchesOracle H (canonFinCond H₁ S₁))
    (h2 : MatchesOracle H (canonFinCond H₂ S₂)) :
    canonFinCond H₁ S₁ = canonFinCond H₂ S₂ := by
  subst hdom
  unfold canonFinCond
  congr 1
  funext w
  split_ifs with hw
  · have a := (matchesOracle_canonFinCond_iff H H₁ S₁).mp h1 w hw
    have b := (matchesOracle_canonFinCond_iff H H₂ S₁).mp h2 w hw
    rw [← a, b]
  · rfl

/-- Three pairwise-compatible finite conditions always share a single common total oracle. -/
theorem exists_common_oracle_three {σ α β : FinCond}
    (h1 : Compatible σ α) (h2 : Compatible σ β) (h3 : Compatible α β) :
    ∃ H : Oracle, MatchesOracle H σ ∧ MatchesOracle H α ∧ MatchesOracle H β := by
  refine ⟨fun w => if w ∈ σ.dom then σ.val w else if w ∈ α.dom then α.val w else β.val w,
    ?_, ?_, ?_⟩
  · intro w hw; simp [hw]
  · intro w hw
    by_cases hs : w ∈ σ.dom
    · simp [hs, h1 w hs hw]
    · simp [hs, hw]
  · intro w hw
    by_cases hs : w ∈ σ.dom
    · simp [hs, h2 w hs hw]
    · by_cases ha : w ∈ α.dom
      · simp [hs, ha, h3 w ha hw]
      · simp [hs, ha]

/-- Family of canonical accepting oracle-query conditions of `M₀` on input `x` consistent with
base condition `σ₀`. -/
def acceptPaths (M₀ : NPOracleMach) (σ₀ : FinCond) (x : Word) : Set FinCond :=
  { α : FinCond | ∃ (w : Word) (H : Oracle),
      MatchesOracle H σ₀ ∧
      w.length ≤ M₀.witBound x.length ∧
      npVerifies M₀ H x w = true ∧
      α = canonFinCond H (npTrace M₀ H x w).toFinset }

/-- Every `α ∈ acceptPaths M₀ σ₀ x` has domain size `≤ M₀.clock x.length`. -/
theorem acceptPaths_card_le (M₀ : NPOracleMach) (σ₀ : FinCond) (x : Word)
    {α : FinCond} (hα : α ∈ acceptPaths M₀ σ₀ x) : α.dom.card ≤ M₀.clock x.length := by
  rcases hα with ⟨w, H, _, _, _, rfl⟩
  exact le_trans (List.toFinset_card_le _) (npTrace_length_le M₀ H x w)

/-- If `MatchesOracle G σ₀`, then `npAccepts M₀ G x` iff some `α ∈ acceptPaths M₀ σ₀ x` matches `G`. -/
theorem npAccepts_iff_exists_acceptPath {M₀ : NPOracleMach} {σ₀ : FinCond} {G : Oracle}
    (hGσ : MatchesOracle G σ₀) (x : Word) :
    npAccepts M₀ G x ↔ ∃ α ∈ acceptPaths M₀ σ₀ x, MatchesOracle G α := by
  constructor
  · rintro ⟨w, hwl, hver⟩
    refine ⟨canonFinCond G (npTrace M₀ G x w).toFinset,
      ⟨w, G, hGσ, hwl, hver, rfl⟩, ?_⟩
    exact (matchesOracle_canonFinCond_iff G G _).mpr (fun _ _ => rfl)
  · rintro ⟨α, ⟨w, H, _, hwl, hver, rfl⟩, hGα⟩
    refine ⟨w, hwl, ?_⟩
    have hag : ∀ q ∈ (evalTerm H (M₀.clock x.length) [] [x, w] M₀.term).2.2, H q = G q := by
      intro q hq
      have hq' : q ∈ (npTrace M₀ H x w).toFinset := List.mem_toFinset.mpr hq
      exact ((matchesOracle_canonFinCond_iff G H _).mp hGα q hq').symm
    have heq := evalTerm_agree_on_trace H G (M₀.clock x.length) [] [x, w] M₀.term hag
    unfold npVerifies evalNP at hver ⊢
    rw [← heq]; exact hver

/-- If `M₀` and `M₁` are forced disjoint above `σ₀`, then every `α ∈ acceptPaths M₀ σ₀ x` and
`β ∈ acceptPaths M₁ σ₀ x` are strictly incompatible. -/
theorem acceptPaths_disjoint {M₀ M₁ : NPOracleMach} {σ₀ : FinCond}
    (hdisj : ∀ H : Oracle, MatchesOracle H σ₀ → ∀ x, ¬ (npAccepts M₀ H x ∧ npAccepts M₁ H x))
    (x : Word) :
    ∀ α ∈ acceptPaths M₀ σ₀ x, ∀ β ∈ acceptPaths M₁ σ₀ x, Incompatible α β := by
  intro α hα β hβ
  rw [incompatible_iff_not_compatible]
  intro hcomp
  rcases hα with ⟨w₀, H₀, hH₀σ, hw₀, hver₀, rfl⟩
  rcases hβ with ⟨w₁, H₁, hH₁σ, hw₁, hver₁, rfl⟩
  have hσα : Compatible σ₀ (canonFinCond H₀ (npTrace M₀ H₀ x w₀).toFinset) :=
    (compatible_iff_exists_common_oracle _ _).mpr
      ⟨H₀, hH₀σ, (matchesOracle_canonFinCond_iff H₀ H₀ _).mpr (fun _ _ => rfl)⟩
  have hσβ : Compatible σ₀ (canonFinCond H₁ (npTrace M₁ H₁ x w₁).toFinset) :=
    (compatible_iff_exists_common_oracle _ _).mpr
      ⟨H₁, hH₁σ, (matchesOracle_canonFinCond_iff H₁ H₁ _).mpr (fun _ _ => rfl)⟩
  obtain ⟨H, hHσ, hHα, hHβ⟩ := exists_common_oracle_three hσα hσβ hcomp
  have hacc₀ : npAccepts M₀ H x :=
    (npAccepts_iff_exists_acceptPath hHσ x).mpr ⟨_, ⟨w₀, H₀, hH₀σ, hw₀, hver₀, rfl⟩, hHα⟩
  have hacc₁ : npAccepts M₁ H x :=
    (npAccepts_iff_exists_acceptPath hHσ x).mpr ⟨_, ⟨w₁, H₁, hH₁σ, hw₁, hver₁, rfl⟩, hHβ⟩
  exact hdisj H hHσ x ⟨hacc₀, hacc₁⟩

/-- If `M₀` is forced unambiguous (`IsUnambiguous M₀`) above `σ₀`, then any two distinct paths in
`acceptPaths M₀ σ₀ x` are strictly incompatible. -/
theorem acceptPaths_selfDisj {M₀ : NPOracleMach} {σ₀ : FinCond}
    (hunamb : ∀ H : Oracle, MatchesOracle H σ₀ → IsUnambiguous M₀ H) (x : Word) :
    ∀ α₁ ∈ acceptPaths M₀ σ₀ x, ∀ α₂ ∈ acceptPaths M₀ σ₀ x, Incompatible α₁ α₂ ∨ α₁ = α₂ := by
  intro α₁ h1 α₂ h2
  by_cases hcomp : Compatible α₁ α₂
  · right
    rcases h1 with ⟨w₁, H₁, hH₁σ, hw₁, hver₁, rfl⟩
    rcases h2 with ⟨w₂, H₂, hH₂σ, hw₂, hver₂, rfl⟩
    have hσα₁ : Compatible σ₀ (canonFinCond H₁ (npTrace M₀ H₁ x w₁).toFinset) :=
      (compatible_iff_exists_common_oracle _ _).mpr
        ⟨H₁, hH₁σ, (matchesOracle_canonFinCond_iff H₁ H₁ _).mpr (fun _ _ => rfl)⟩
    have hσα₂ : Compatible σ₀ (canonFinCond H₂ (npTrace M₀ H₂ x w₂).toFinset) :=
      (compatible_iff_exists_common_oracle _ _).mpr
        ⟨H₂, hH₂σ, (matchesOracle_canonFinCond_iff H₂ H₂ _).mpr (fun _ _ => rfl)⟩
    obtain ⟨H, hHσ, hHα₁, hHα₂⟩ := exists_common_oracle_three hσα₁ hσα₂ hcomp
    have heq₁ : evalTerm H₁ (M₀.clock x.length) [] [x, w₁] M₀.term =
        evalTerm H (M₀.clock x.length) [] [x, w₁] M₀.term :=
      evalTerm_agree_on_trace H₁ H _ _ _ _ (fun q hq =>
        ((matchesOracle_canonFinCond_iff H H₁ _).mp hHα₁ q (List.mem_toFinset.mpr hq)).symm)
    have heq₂ : evalTerm H₂ (M₀.clock x.length) [] [x, w₂] M₀.term =
        evalTerm H (M₀.clock x.length) [] [x, w₂] M₀.term :=
      evalTerm_agree_on_trace H₂ H _ _ _ _ (fun q hq =>
        ((matchesOracle_canonFinCond_iff H H₂ _).mp hHα₂ q (List.mem_toFinset.mpr hq)).symm)
    have hv1 : npVerifies M₀ H x w₁ = true := by unfold npVerifies evalNP at hver₁ ⊢; rw [← heq₁]; exact hver₁
    have hv2 : npVerifies M₀ H x w₂ = true := by unfold npVerifies evalNP at hver₂ ⊢; rw [← heq₂]; exact hver₂
    have hw_eq : w₁ = w₂ := hunamb H hHσ x w₁ w₂ hw₁ hw₂ hv1 hv2
    subst hw_eq
    have htr_eq : (npTrace M₀ H₁ x w₁).toFinset = (npTrace M₀ H₂ x w₁).toFinset := by
      unfold npTrace evalNP; rw [heq₁, heq₂]
    exact canonFinCond_eq_of_matches htr_eq hHα₁ hHα₂
  · left; exact (incompatible_iff_not_compatible _ _).mpr hcomp

/-- Exact equivalence between `HasConsistentPathPred M₀ (encPair x (encPair (encodeTable Q) []))`
and existence of a compatible accepting path in `acceptPaths M₀ σ₀ x`, for any `G`-consistent
table `Q` extending `σ₀`. -/
theorem hasConsistentPath_iff_exists_compat_acceptPath {M₀ : NPOracleMach} {σ₀ : FinCond}
    {G : Oracle} {Q : List (Word × Bool)}
    (hGQ : ∀ p ∈ Q, G p.1 = p.2)
    (hext : Extends (tableToFinCond Q) σ₀) (x : Word) :
    HasConsistentPathPred M₀ (encPair x (encPair (encodeTable Q) [])) ↔
      ∃ α ∈ acceptPaths M₀ σ₀ x, Compatible (tableToFinCond Q) α := by
  have hconsQ : TableConsistent Q := fun p₁ h1 p₂ h2 heq => by
    rw [← hGQ p₁ h1, ← hGQ p₂ h2, heq]
  have hMGQ : MatchesOracle G (tableToFinCond Q) :=
    (matchesOracle_tableToFinCond_iff hconsQ G).mpr hGQ
  unfold HasConsistentPathPred
  simp only [decFst_encPair, decSnd_encPair]
  constructor
  · rintro ⟨w, T, _, hwl, _, _, _, hCons, H, hH, hVer, hTr⟩
    rw [decodeTable_encodeTable_append, decodeTable_encodeTable] at hH
    have hHQ : MatchesOracle H (tableToFinCond Q) :=
      (matchesOracle_tableToFinCond_iff hconsQ H).mpr (fun p hp => hH p (List.mem_append_left T hp))
    have hHσ : MatchesOracle H σ₀ := matchesOracle_of_extends hHQ hext
    refine ⟨canonFinCond H (npTrace M₀ H x w).toFinset,
      ⟨w, H, hHσ, hwl, hVer, rfl⟩, ?_⟩
    exact (compatible_iff_exists_common_oracle _ _).mpr
      ⟨H, hHQ, (matchesOracle_canonFinCond_iff H H _).mpr (fun _ _ => rfl)⟩
  · rintro ⟨α, ⟨w, H₁, hH₁σ, hwl, hver₁, rfl⟩, hcomp⟩
    obtain ⟨H, hHQ, hHα⟩ := (compatible_iff_exists_common_oracle _ _).mp hcomp
    have heqH : evalTerm H₁ (M₀.clock x.length) [] [x, w] M₀.term =
        evalTerm H (M₀.clock x.length) [] [x, w] M₀.term :=
      evalTerm_agree_on_trace H₁ H _ _ _ _ (fun q hq =>
        ((matchesOracle_canonFinCond_iff H H₁ _).mp hHα q (List.mem_toFinset.mpr hq)).symm)
    have hverH : npVerifies M₀ H x w = true := by
      unfold npVerifies evalNP at hver₁ ⊢; rw [← heqH]; exact hver₁
    let tr := npTrace M₀ H x w
    let T := tr.map (fun q => (q, H q))
    have hTl : T.length ≤ M₀.clock x.length := by
      simp only [T, List.length_map]; exact npTrace_length_le M₀ H x w
    -- Bound `(encodeTable T).length` via `evalTerm_and_iter_word_len_bound`
    let maxQ := max (max x.length (M₀.witBound x.length)) (maxConstLen M₀.term) + M₀.clock x.length
    have hq_bound : ∀ p ∈ T, p.1.length ≤ maxQ := by
      intro p hp
      simp only [T, List.mem_map] at hp
      rcases hp with ⟨q, hq, rfl⟩
      have hwb := (evalTerm_and_iter_word_len_bound H (M₀.clock x.length)).1 [] [x, w] M₀.term
        (max (max x.length (M₀.witBound x.length)) (maxConstLen M₀.term))
        (by simp only [maxEnvLen, Nat.max_le]; exact ⟨by omega, by omega, Nat.zero_le _⟩)
        (by simp) (le_max_right _ _)
      have hql := hwb.2 q hq
      dsimp only [maxQ]; omega
    have htau_len : (encodeTable T).length ≤ M₀.clock x.length * (2 * maxQ + 4) :=
      le_trans (encodeTable_length_le T maxQ hq_bound) (Nat.mul_le_mul_right _ hTl)
    have hz_len : 2 * (encPair (encodeTable T) w).length + 2 ≤
        padWitnessPolyC M₀ * (x.length + 1) ^ padWitnessPolyD M₀ := by
      have h1 : 2 * (encPair (encodeTable T) w).length + 2 ≤ padWitnessLen M₀ x.length := by
        simp only [encPair_length, padWitnessLen]
        dsimp only [maxQ] at htau_len
        omega
      exact le_trans h1 (padWitnessLen_le_poly M₀ x.length)
    let W := padWitnessPolyC M₀ * (x.length + 1) ^ padWitnessPolyD M₀
    let pad := List.replicate (W - (2 * (encPair (encodeTable T) w).length + 2)) false
    have hlenTot : (encPair (encPair (encodeTable T) w) pad).length = W := by
      rw [encPair_length, List.length_replicate]; dsimp only [W]; omega
    have hH_all : ∀ p ∈ decodeTable (encodeTable Q ++ encodeTable T), H p.1 = p.2 := by
      rw [decodeTable_encodeTable_append, decodeTable_encodeTable]
      intro p hp
      rcases List.mem_append.mp hp with hpQ | hpT
      · exact (matchesOracle_tableToFinCond_iff hconsQ H).mp hHQ p hpQ
      · simp only [T, List.mem_map] at hpT
        rcases hpT with ⟨q, _, rfl⟩; rfl
    have hCons_all : TableConsistent (decodeTable (encodeTable Q ++ encodeTable T)) :=
      fun p₁ h1 p₂ h2 heq => by rw [← hH_all p₁ h1, ← hH_all p₂ h2, heq]
    refine ⟨w, T, pad, hwl, hTl, hlenTot, List.nil_prefix, hCons_all, H, hH_all, hverH, ?_⟩
    intro q hq
    rw [decodeTable_encodeTable_append, decodeTable_encodeTable]
    exact ⟨H q, List.mem_append_right Q (List.mem_map.mpr ⟨q, hq, rfl⟩)⟩

/-- Helper: two finite conditions matching the same oracle `G` with identical domains have
identical compatibility with every condition `α`. -/
theorem compatible_iff_of_same_dom_matches {G : Oracle} {σ₁ σ₂ : FinCond}
    (h1 : MatchesOracle G σ₁) (h2 : MatchesOracle G σ₂) (hdom : σ₁.dom = σ₂.dom) (α : FinCond) :
    Compatible σ₁ α ↔ Compatible σ₂ α := by
  constructor
  · intro hc w hw2 hwα
    have hw1 : w ∈ σ₁.dom := hdom.symm ▸ hw2
    rw [← h2 w hw2, h1 w hw1]; exact hc w hw1 hwα
  · intro hc w hw1 hwα
    have hw2 : w ∈ σ₂.dom := hdom ▸ hw1
    rw [← h1 w hw1, h2 w hw2]; exact hc w hw2 hwα

/-- Helper: status encoding for a hitting round: `[true]` = found, `[false]` = exhausted,
`[]` = active. -/
def hittingStatusWord (found exhausted : Bool) : Word :=
  if found then [true] else if exhausted then [false] else []

/-- Single hitting-round step term inside `hittingTerm`.
Given `env = [acc1, state, t1, x, ...]` with `state = encPair status qWord`:
- If `status ≠ []`, leaves `state` unchanged.
- Otherwise queries `S` on `encPair x (encPair qWord [])`; if false, marks exhausted (`[false]`);
  if true, runs `prefixSearchTerm M₀ S`, unpacks `tauWord = decFst (decFst fullWit)`, queries the
  real oracle along `tauWord` via `queryTableTerm`, and sets `status = [true]` if all entries
  matched the real oracle (else `[]`), paired with the extended query table `newQ`. -/
def hittingStep2Term (M₀ : NPOracleMach) (S : DetOracleMach) : OracleTerm :=
  .letIn (.call1 (.var 1) decFstTerm)
    (.ite (.var 0)
      (.var 2)
      (.letIn (.call1 (.var 2) decSndTerm)
        (.ite (callDetMach S (.call2 (.var 5) (.call2 (.var 0) (.constWord []) encPairTerm) encPairTerm))
          (.letIn (.call2 (.var 5) (.var 0) (prefixSearchTerm M₀ S))
            (.letIn (.call1 (.call1 (.var 0) decFstTerm) decFstTerm)
              (.letIn (.call2 (.var 6) (.call2 (.var 0) (.var 2) encPairTerm) queryTableTerm)
                (.ite (.call1 (.var 0) decFstTerm)
                  (.call2 (.constWord [true]) (.call1 (.var 0) decSndTerm) encPairTerm)
                  (.call2 (.constWord []) (.call1 (.var 0) decSndTerm) encPairTerm)))))
          (.call2 (.constWord [false]) (.var 0) encPairTerm))))

/-- Top-level deterministic oracle term for the BI87 adaptive hitting machine with base condition
`σ₀`, consistent-path solver `S`, and polynomial round count `rc * (|x| + 1) ^ rd`. -/
noncomputable def hittingTerm (M₀ : NPOracleMach) (σ₀ : FinCond) (S : DetOracleMach)
    (rc rd : Nat) : OracleTerm :=
  .letIn (.call1 (.var 0) (polyUnaryTerm rc rd))
    (.letIn (.iter2 (.var 0) (.constWord [])
        (.constWord (encPair [] (encodeTable (finCondToTable σ₀))))
        (.constWord []) (hittingStep2Term M₀ S))
      (.ite (.eqWord (.call1 (.var 0) decFstTerm) (.constWord [true]))
        (.constWord [true])
        (callDetMach S (.call2 (.var 2) (.call2 (.call1 (.var 0) decSndTerm)
          (.constWord []) encPairTerm) encPairTerm))))

/-- Round-`r` invariant bundle coupling the concrete query table `Q` manipulated by `hittingTerm`
with the abstract `FinCond` state used in `HittingTrace`. -/
private structure HittingRoundData (M₀ : NPOracleMach) (σ₀ : FinCond) (G : Oracle) (x : Word)
    (r : Nat) where
  -- Concrete `G`-consistent table stored as `encodeTable Q`.
  Q : List (Word × Bool)
  -- Abstract finite condition advanced by `queryExtend G`.
  cond : FinCond
  -- Cumulative query budget counted in `HittingTrace`.
  queriesUsed : Nat
  -- Whether an accepting path matching `G` was hit.
  found : Bool
  -- Whether no compatible accepting path remains.
  exhausted : Bool
  -- Every entry in `Q` agrees with `G`.
  hGQ : ∀ p ∈ Q, G p.1 = p.2
  -- Exact domain synchronization between `cond` and `tableToFinCond Q`.
  hdom : cond.dom = (tableToFinCond Q).dom
  -- `cond` matches `G`.
  hM : MatchesOracle G cond
  -- `tableToFinCond Q` extends the forced base condition `σ₀`.
  hext : Extends (tableToFinCond Q) σ₀
  -- Linear-in-`r` bit-length growth bound on `encodeTable Q`.
  hQlen : (encodeTable Q).length ≤
    (encodeTable (finCondToTable σ₀)).length +
      r * (padWitnessPolyC M₀ * (x.length + 1) ^ padWitnessPolyD M₀)
  -- `found` and `exhausted` cannot simultaneously be true.
  hnotBoth : ¬ (found = true ∧ exhausted = true)

/-- Helper: uniform step cost for one round of `hittingStep2Term` when `(encodeTable Q).length ≤ qCap`
and the query-table loop uses `t` steps. -/
private def hittingStepBudget (M₀ : NPOracleMach) (S : DetOracleMach) (Cw : Nat)
    (x : Word) (t qCap : Nat) : Nat :=
  let W := padWitnessPolyC M₀ * (x.length + 1) ^ padWitnessPolyD M₀
  Cw * (x.length + 1) ^ (padWitnessPolyD M₀ + 1) +
    (W + 1) * S.clock (2 * x.length + 2 * qCap + W + 5) +
    (60 * W + 300 * t + 1200) * (x.length + W + qCap + 10)

/-- Single-round simulation + `HittingTrace` transition lemma for `hittingStep2Term M₀ S`. -/
private theorem hittingStep_advance (M₀ : NPOracleMach) (σ₀ : FinCond) {S : DetOracleMach}
    (hSof : S.term.isOracleFree = true)
    (hSdec : DetDecides S emptyOracle (hasConsistentPathLang M₀))
    {Cw : Nat}
    (hCw : ∀ A ctx x env, RunsWithin A (Cw * (x.length + 1) ^ (padWitnessPolyD M₀ + 1)) ctx (x :: env)
      (polyUnaryTerm (padWitnessPolyC M₀) (padWitnessPolyD M₀))
      (.ok (List.replicate (padWitnessPolyC M₀ * (x.length + 1) ^ padWitnessPolyD M₀) true)) [])
    (G : Oracle) (x : Word) (t : Nat) (ht_ge : M₀.clock x.length ≤ t)
    (r : Nat) (d : HittingRoundData M₀ σ₀ G x r) :
    let t1 := List.replicate t true
    let qCap := (encodeTable (finCondToTable σ₀)).length +
      r * (padWitnessPolyC M₀ * (x.length + 1) ^ padWitnessPolyD M₀)
    ∃ d' : HittingRoundData M₀ σ₀ G x (r + 1),
      (∀ acc1, ∃ qs,
        RunsWithin G (hittingStepBudget M₀ S Cw x t qCap) []
          (acc1 :: encPair (hittingStatusWord d.found d.exhausted) (encodeTable d.Q) :: t1 :: x :: [[]])
          (hittingStep2Term M₀ S)
          (.ok (encPair (hittingStatusWord d'.found d'.exhausted) (encodeTable d'.Q))) qs) ∧
      (d.found = true →
        d'.cond = d.cond ∧ d'.queriesUsed = d.queriesUsed ∧
        d'.found = true ∧ d'.exhausted = d.exhausted) ∧
      (d.found = false → d.exhausted = true →
        d'.cond = d.cond ∧ d'.queriesUsed = d.queriesUsed ∧
        d'.found = false ∧ d'.exhausted = true) ∧
      (d.found = false → d.exhausted = false →
        ((∀ α ∈ acceptPaths M₀ σ₀ x, ¬ Compatible d.cond α) ∧
          d'.cond = d.cond ∧ d'.queriesUsed = d.queriesUsed ∧
          d'.found = false ∧ d'.exhausted = true) ∨
        (∃ α ∈ acceptPaths M₀ σ₀ x, ∃ Sset : Finset Word,
          Compatible d.cond α ∧ α.dom \ d.cond.dom ⊆ Sset ∧ Sset.card ≤ t ∧
          d'.cond = queryExtend G d.cond Sset ∧
          d'.queriesUsed = d.queriesUsed + Sset.card ∧
          (d'.found = true → MatchesOracle G α) ∧
          d'.exhausted = false)) := by
  intro t1 qCap
  let W := padWitnessPolyC M₀ * (x.length + 1) ^ padWitnessPolyD M₀
  let qWord := encodeTable d.Q
  let stW := hittingStatusWord d.found d.exhausted
  let state := encPair stW qWord
  have hqCap_ge : qWord.length ≤ qCap := d.hQlen
  have hstW_len : stW.length ≤ 1 := by
    dsimp only [stW, hittingStatusWord]; cases d.found <;> cases d.exhausted <;> simp
  have hstate_len : state.length ≤ qCap + 4 := by
    simp only [state, encPair_length]; omega
  have hconsQ : TableConsistent d.Q := fun p₁ h1 p₂ h2 heq => by
    rw [← d.hGQ p₁ h1, ← d.hGQ p₂ h2, heq]
  have hMGQ : MatchesOracle G (tableToFinCond d.Q) :=
    (matchesOracle_tableToFinCond_iff hconsQ G).mpr d.hGQ
  -- Case split on whether round `r` is already terminal (`found = true` or `exhausted = true`)
  cases hf : d.found with
  | true =>
    have hst_eq : stW = [true] := by simp [stW, hittingStatusWord, hf]
    let d' : HittingRoundData M₀ σ₀ G x (r + 1) :=
      { Q := d.Q, cond := d.cond, queriesUsed := d.queriesUsed, found := true,
        exhausted := d.exhausted, hGQ := d.hGQ, hdom := d.hdom, hM := d.hM, hext := d.hext,
        hQlen := le_trans d.hQlen (Nat.add_le_add_left (Nat.mul_le_mul_right W (Nat.le_succ r)) _),
        hnotBoth := by simpa [hf] using d.hnotBoth }
    refine ⟨d', fun acc1 => ?_, fun _ => ⟨rfl, rfl, rfl, rfl⟩,
      (fun h => by cases h), (fun h => by cases h)⟩
    let env0 := acc1 :: state :: t1 :: x :: [[]]
    have hl1 := runsWithin_call1 (runsWithin_var G [] env0 1) (runsWithin_decFstTerm G [] state [[]])
    rw [show decFst state = [true] by simp [state, hst_eq]] at hl1
    have hite := runsWithin_ite (e := .letIn (.call1 (.var 2) decSndTerm)
        (.ite (callDetMach S (.call2 (.var 5) (.call2 (.var 0) (.constWord []) encPairTerm) encPairTerm))
          (.letIn (.call2 (.var 5) (.var 0) (prefixSearchTerm M₀ S))
            (.letIn (.call1 (.call1 (.var 0) decFstTerm) decFstTerm)
              (.letIn (.call2 (.var 6) (.call2 (.var 0) (.var 2) encPairTerm) queryTableTerm)
                (.ite (.call1 (.var 0) decFstTerm)
                  (.call2 (.constWord [true]) (.call1 (.var 0) decSndTerm) encPairTerm)
                  (.call2 (.constWord []) (.call1 (.var 0) decSndTerm) encPairTerm)))))
          (.call2 (.constWord [false]) (.var 0) encPairTerm)))
      (runsWithin_var G [] ([true] :: env0) 0) (runsWithin_var G [] ([true] :: env0) 2)
    have hrun := runsWithin_letIn hl1 hite
    refine ⟨[], ?_⟩
    have hst'_eq : hittingStatusWord d'.found d'.exhausted = stW := by
      simp [d', hittingStatusWord, hst_eq]
    rw [hst'_eq]
    refine hrun.mono ?_
    unfold hittingStepBudget
    have hmul : 1200 * (x.length + W + qCap + 10) ≤
        (60 * W + 300 * t + 1200) * (x.length + W + qCap + 10) := Nat.mul_le_mul_right _ (by omega)
    dsimp only [W] at hstate_len hmul ⊢; omega
  | false =>
    cases he : d.exhausted with
    | true =>
      have hst_eq : stW = [false] := by simp [stW, hittingStatusWord, hf, he]
      let d' : HittingRoundData M₀ σ₀ G x (r + 1) :=
        { Q := d.Q, cond := d.cond, queriesUsed := d.queriesUsed, found := false,
          exhausted := true, hGQ := d.hGQ, hdom := d.hdom, hM := d.hM, hext := d.hext,
          hQlen := le_trans d.hQlen (Nat.add_le_add_left (Nat.mul_le_mul_right W (Nat.le_succ r)) _),
          hnotBoth := by simp }
      refine ⟨d', fun acc1 => ?_, (fun h => by cases h), fun _ _ => ⟨rfl, rfl, rfl, rfl⟩,
        (fun _ h => by cases h)⟩
      let env0 := acc1 :: state :: t1 :: x :: [[]]
      have hl1 := runsWithin_call1 (runsWithin_var G [] env0 1) (runsWithin_decFstTerm G [] state [[]])
      rw [show decFst state = [false] by simp [state, hst_eq]] at hl1
      have hite := runsWithin_ite (e := .letIn (.call1 (.var 2) decSndTerm)
          (.ite (callDetMach S (.call2 (.var 5) (.call2 (.var 0) (.constWord []) encPairTerm) encPairTerm))
            (.letIn (.call2 (.var 5) (.var 0) (prefixSearchTerm M₀ S))
              (.letIn (.call1 (.call1 (.var 0) decFstTerm) decFstTerm)
                (.letIn (.call2 (.var 6) (.call2 (.var 0) (.var 2) encPairTerm) queryTableTerm)
                  (.ite (.call1 (.var 0) decFstTerm)
                    (.call2 (.constWord [true]) (.call1 (.var 0) decSndTerm) encPairTerm)
                    (.call2 (.constWord []) (.call1 (.var 0) decSndTerm) encPairTerm)))))
            (.call2 (.constWord [false]) (.var 0) encPairTerm)))
        (runsWithin_var G [] ([false] :: env0) 0) (runsWithin_var G [] ([false] :: env0) 2)
      have hrun := runsWithin_letIn hl1 hite
      refine ⟨[], ?_⟩
      have hst'_eq : hittingStatusWord d'.found d'.exhausted = stW := by
        simp [d', hittingStatusWord, hst_eq]
      rw [hst'_eq]
      refine hrun.mono ?_
      unfold hittingStepBudget
      have hmul : 1200 * (x.length + W + qCap + 10) ≤
          (60 * W + 300 * t + 1200) * (x.length + W + qCap + 10) := Nat.mul_le_mul_right _ (by omega)
      dsimp only [W] at hstate_len hmul ⊢; omega
    | false =>
      -- Active round: `found = false ∧ exhausted = false`, so `stW = []`
      have hst_eq : stW = [] := by simp [stW, hittingStatusWord, hf, he]
      let u0 := encPair x (encPair qWord [])
      have hu0_len : u0.length ≤ 2 * x.length + 2 * qCap + W + 5 := by
        simp only [u0, encPair_length, List.length_nil]; omega
      have hclk0 : S.clock u0.length ≤ S.clock (2 * x.length + 2 * qCap + W + 5) :=
        detClock_mono S hu0_len
      by_cases hex : HasConsistentPathPred M₀ u0
      · -- Active + consistent path exists! Run `prefixSearchTerm M₀ S` and `queryTableTerm`!
        obtain ⟨fullWit, hfw_len, hfw_pred, hps_gen⟩ :=
          runsWithin_prefixSearchTerm M₀ hSof hSdec hCw G [] x qWord [] hex
        -- Unpack `fullWit = encPair (encPair (encodeTable T) w) pad` from `hfw_pred`!
        have hex_unpack : ∃ (w : Word) (T : List (Word × Bool)) (pad : Word),
            w.length ≤ M₀.witBound x.length ∧
            T.length ≤ t ∧
            fullWit = encPair (encPair (encodeTable T) w) pad ∧
            TableConsistent (decodeTable (qWord ++ encodeTable T)) ∧
            ∃ H : Oracle, (∀ p ∈ decodeTable (qWord ++ encodeTable T), H p.1 = p.2) ∧
              npVerifies M₀ H x w = true ∧
              ∀ q ∈ npTrace M₀ H x w, ∃ b, (q, b) ∈ decodeTable (qWord ++ encodeTable T) := by
          unfold HasConsistentPathPred at hfw_pred
          simp only [decFst_encPair, decSnd_encPair] at hfw_pred
          rcases hfw_pred with ⟨w, T, pad, hwl, hTl, hlenTot, hpre, hCons, H, hH, hVer, hTr⟩
          have hfeq : fullWit = encPair (encPair (encodeTable T) w) pad := by
            rcases hpre with ⟨suf, hsuf⟩
            have hsuf_len : suf.length = 0 := by
              have := congrArg List.length hsuf
              rw [List.length_append, hfw_len, hlenTot] at this; omega
            have hsuf_nil : suf = [] := List.eq_nil_of_length_eq_zero hsuf_len
            subst hsuf_nil; simpa using hsuf
          exact ⟨w, T, pad, hwl, le_trans hTl ht_ge, hfeq, hCons, H, hH, hVer, hTr⟩
        rcases hex_unpack with ⟨w, T, pad, hwl, hTl, hfw_eq, hCons, H, hH, hVer, hTr⟩
        let tauWord := encodeTable T
        have htau_le_W : tauWord.length ≤ W := by
          have := congrArg List.length hfw_eq
          rw [hfw_len, encPair_length, encPair_length] at this
          dsimp only [tauWord]; omega
        -- Realize `α ∈ acceptPaths M₀ σ₀ x` and queried set `Sset := (T.map Prod.fst).toFinset`
        rw [decodeTable_encodeTable_append, decodeTable_encodeTable] at hH hTr
        have hHQ : MatchesOracle H (tableToFinCond d.Q) :=
          (matchesOracle_tableToFinCond_iff hconsQ H).mpr (fun p hp => hH p (List.mem_append_left T hp))
        have hHσ : MatchesOracle H σ₀ := matchesOracle_of_extends hHQ d.hext
        let α := canonFinCond H (npTrace M₀ H x w).toFinset
        have hα_mem : α ∈ acceptPaths M₀ σ₀ x := ⟨w, H, hHσ, hwl, hVer, rfl⟩
        have hcompQα : Compatible (tableToFinCond d.Q) α :=
          (compatible_iff_exists_common_oracle _ _).mpr
            ⟨H, hHQ, (matchesOracle_canonFinCond_iff H H _).mpr (fun _ _ => rfl)⟩
        have hcompCα : Compatible d.cond α :=
          (compatible_iff_of_same_dom_matches d.hM hMGQ d.hdom α).mpr hcompQα
        let Sset : Finset Word := (T.map Prod.fst).toFinset
        have hSset_sub : α.dom \ d.cond.dom ⊆ Sset := by
          intro q hq
          rw [Finset.mem_sdiff, d.hdom] at hq
          have hq_tr : q ∈ npTrace M₀ H x w := List.mem_toFinset.mp hq.1
          obtain ⟨b, hb⟩ := hTr q hq_tr
          rcases List.mem_append.mp hb with hbQ | hbT
          · exact False.elim (hq.2 (List.mem_toFinset.mpr (List.mem_map.mpr ⟨(q, b), hbQ, rfl⟩)))
          · exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨(q, b), hbT, rfl⟩)
        have hSset_card : Sset.card ≤ t :=
          le_trans (le_trans (List.toFinset_card_le _) (by simp)) hTl
        -- New concrete table `Q' := Treal ++ d.Q` and `allM := decide (∀ p ∈ T, G p.1 = p.2)`
        let Treal := T.reverse.map (fun p => (p.1, G p.1))
        let Q' := Treal ++ d.Q
        let allM := decide (∀ p ∈ T, G p.1 = p.2)
        have hGQ' : ∀ p ∈ Q', G p.1 = p.2 := by
          intro p hp
          rcases List.mem_append.mp hp with hpR | hpQ
          · simp only [Treal, List.mem_map] at hpR
            rcases hpR with ⟨⟨q', _⟩, _, rfl⟩; rfl
          · exact d.hGQ p hpQ
        have hconsQ' : TableConsistent Q' := fun p₁ h1 p₂ h2 heq => by
          rw [← hGQ' p₁ h1, ← hGQ' p₂ h2, heq]
        have hdom' : (queryExtend G d.cond Sset).dom = (tableToFinCond Q').dom := by
          ext q
          simp only [queryExtend, FinCond.union, FinCond.restrict, Finset.mem_union,
            d.hdom, tableToFinCond, Q', Treal, Sset, List.mem_toFinset, List.mem_map,
            List.mem_append, List.mem_reverse, Prod.exists]
          constructor
          · rintro (⟨a, b, hb, rfl⟩ | ⟨a, b, hb, rfl⟩)
            · exact ⟨a, b, Or.inr hb, rfl⟩
            · exact ⟨a, G a, Or.inl ⟨a, b, hb, rfl⟩, rfl⟩
          · rintro ⟨a, b, (⟨a', b', hb', heq⟩ | hbQ), rfl⟩
            · cases heq; exact Or.inr ⟨a, b', hb', rfl⟩
            · exact Or.inl ⟨a, b, hbQ, rfl⟩
        have hext' : Extends (tableToFinCond Q') σ₀ := by
          rw [extends_iff]
          have hd_ext := (extends_iff (tableToFinCond d.Q) σ₀).mp d.hext
          refine ⟨fun w hw => ?_, fun w hw => ?_⟩
          · have hwQ : w ∈ (tableToFinCond d.Q).dom := hd_ext.1 hw
            rw [← d.hdom] at hwQ
            rw [← hdom']; exact Finset.mem_union_left _ hwQ
          · have h1 := (matchesOracle_tableToFinCond_iff hconsQ' G).mpr hGQ' w
              (by rw [← hdom']; exact Finset.mem_union_left _ (d.hdom.symm ▸ hd_ext.1 hw))
            have h2 := matchesOracle_of_extends hMGQ d.hext w hw
            rw [← h1, h2]
        have hlenQ' : (encodeTable Q').length ≤
            (encodeTable (finCondToTable σ₀)).length + (r + 1) * W := by
          obtain ⟨_, hlenEq, _⟩ := runsWithin_queryTableTerm G [] t T d.Q hTl []
          have h1 : (encodeTable Q').length = (encodeTable T).length + (encodeTable d.Q).length := hlenEq
          have h2 : (r + 1) * W = r * W + W := by ring
          have h3 : (encodeTable T).length ≤ W := htau_le_W
          have h4 : (encodeTable d.Q).length ≤ (encodeTable (finCondToTable σ₀)).length + r * W := d.hQlen
          omega
        have hallM_sound : allM = true → MatchesOracle G α := by
          intro hall
          have hGT : ∀ p ∈ T, G p.1 = p.2 := (decide_eq_true_iff).mp hall
          rw [matchesOracle_canonFinCond_iff]
          intro q hq
          obtain ⟨b, hb⟩ := hTr q (List.mem_toFinset.mp hq)
          have hHb := hH (q, b) hb
          rcases List.mem_append.mp hb with hbQ | hbT
          · rw [d.hGQ (q, b) hbQ, ← hHb]
          · rw [hGT (q, b) hbT, ← hHb]
        let d' : HittingRoundData M₀ σ₀ G x (r + 1) :=
          { Q := Q', cond := queryExtend G d.cond Sset, queriesUsed := d.queriesUsed + Sset.card,
            found := allM, exhausted := false, hGQ := hGQ', hdom := hdom',
            hM := matchesOracle_queryExtend d.hM Sset, hext := hext', hQlen := hlenQ',
            hnotBoth := by simp }
        refine ⟨d', fun acc1 => ?_, (fun h => by cases h), (fun _ h => by cases h), fun _ _ =>
          Or.inr ⟨α, hα_mem, Sset, hcompCα, hSset_sub, hSset_card, rfl, rfl, hallM_sound, rfl⟩⟩
        -- Verify `hittingStep2Term M₀ S` runs within `hittingStepBudget` and outputs `d'`!
        let env0 := acc1 :: state :: t1 :: x :: [[]]
        have hl1 := runsWithin_call1 (runsWithin_var G [] env0 1) (runsWithin_decFstTerm G [] state [[]])
        rw [show decFst state = [] by simp [state, hst_eq]] at hl1
        let env1 := ([] : Word) :: env0
        have hl2 := runsWithin_call1 (runsWithin_var G [] env1 2) (runsWithin_decSndTerm G [] state [[]])
        rw [show decSnd state = qWord by simp [state]] at hl2
        let env2 := qWord :: env1
        have hp_u0 := runsWithin_call2 (runsWithin_var G [] env2 5)
          (runsWithin_call2 (runsWithin_var G [] env2 0) (runsWithin_constWord G [] env2 [])
            (runsWithin_encPairTerm G [] qWord [] []))
          (runsWithin_encPairTerm G [] x (encPair qWord []) [])
        obtain ⟨wS0, hwS0, hcallS0⟩ := runsWithin_callDetMach hSof hSdec hp_u0
        have hwS0_ne : wS0.isEmpty = false := by
          have h1 : hasConsistentPathLang M₀ u0 = true := (hasConsistentPathLang_eq_true M₀ u0).mpr hex
          rw [← hwS0] at h1; cases wS0 <;> simp_all
        have hps_call := runsWithin_call2 (runsWithin_var G [] env2 5) (runsWithin_var G [] env2 0) hps_gen
        let env3 := fullWit :: env2
        have hdf1 := runsWithin_call1 (runsWithin_var G [] env3 0) (runsWithin_decFstTerm G [] fullWit [[]])
        rw [show decFst fullWit = encPair tauWord w by rw [hfw_eq, decFst_encPair]] at hdf1
        have hdf2 := runsWithin_call1 hdf1 (runsWithin_decFstTerm G [] (encPair tauWord w) [[]])
        rw [decFst_encPair] at hdf2
        let env4 := tauWord :: env3
        obtain ⟨qsQT, hlenQT, hqt_gen⟩ := runsWithin_queryTableTerm G [] t T d.Q hTl []
        have hqt_call := runsWithin_call2 (runsWithin_var G [] env4 6)
          (runsWithin_call2 (runsWithin_var G [] env4 0) (runsWithin_var G [] env4 2)
            (runsWithin_encPairTerm G [] tauWord qWord []))
          hqt_gen
        let resQT := encPair (if allM then [true] else []) (encodeTable Q')
        let env5 := resQT :: env4
        have hresF := runsWithin_call1 (runsWithin_var G [] env5 0) (runsWithin_decFstTerm G [] resQT [[]])
        rw [show decFst resQT = if allM then [true] else [] by simp [resQT]] at hresF
        have hresS := runsWithin_call1 (runsWithin_var G [] env5 0) (runsWithin_decSndTerm G [] resQT [[]])
        rw [show decSnd resQT = encodeTable Q' by simp [resQT]] at hresS
        have hst'_eq : hittingStatusWord d'.found d'.exhausted = if allM then [true] else [] := by
          dsimp only [d', hittingStatusWord]; cases allM <;> rfl
        have hite_fin : RunsWithin G (1 + 1 + (70 * resQT.length + 16) + 1 +
            (1 + (1 + 1 + (40 * resQT.length + 6) + 1) + (26 * 1 + 18) + 1) + 1) [] env5
            (.ite (.call1 (.var 0) decFstTerm)
              (.call2 (.constWord [true]) (.call1 (.var 0) decSndTerm) encPairTerm)
              (.call2 (.constWord []) (.call1 (.var 0) decSndTerm) encPairTerm))
            (.ok (encPair (hittingStatusWord d'.found d'.exhausted) (encodeTable Q'))) [] := by
          have h_br : RunsWithin G (1 + (1 + 1 + (40 * resQT.length + 6) + 1) + (26 * 1 + 18) + 1) [] env5
              (if (if allM then [true] else ([] : Word)).isEmpty then
                .call2 (.constWord []) (.call1 (.var 0) decSndTerm) encPairTerm
              else .call2 (.constWord [true]) (.call1 (.var 0) decSndTerm) encPairTerm)
              (.ok (encPair (if allM then [true] else []) (encodeTable Q'))) [] := by
            cases allM with
            | true =>
              simp only [ite_true, List.isEmpty_cons, Bool.false_eq_true, ite_false]
              have hc := runsWithin_call2 (runsWithin_constWord G [] env5 [true]) hresS
                (runsWithin_encPairTerm G [] [true] (encodeTable Q') [])
              simpa using hc.mono (by simp)
            | false =>
              simp only [Bool.false_eq_true, ite_false, List.isEmpty_nil, ite_true]
              have hc := runsWithin_call2 (runsWithin_constWord G [] env5 []) hresS
                (runsWithin_encPairTerm G [] [] (encodeTable Q') [])
              simpa using hc.mono (by simp)
          have h := runsWithin_ite hresF h_br
          rw [hst'_eq]; simpa using h.mono (by omega)
        have hpair_ew : (encPair tauWord w).length ≤ W := by
          have := congrArg List.length hfw_eq; rw [hfw_len, encPair_length] at this
          dsimp only [tauWord]; omega
        have hpair_tq : (encPair tauWord qWord).length ≤ 2 * W + 2 + qCap := by
          rw [encPair_length]; omega
        have hres_len : resQT.length ≤ W + qCap + 4 := by
          have hfl_l : (if allM then [true] else ([] : Word)).length ≤ 1 := by cases allM <;> simp
          have hlenQT' : (encodeTable Q').length = tauWord.length + qWord.length := hlenQT
          simp only [resQT, encPair_length]; omega
        have hclk_ps : S.clock (2 * x.length + 2 * qWord.length + W + 5) ≤
            S.clock (2 * x.length + 2 * qCap + W + 5) :=
          detClock_mono S (by omega)
        have hW_mul : W * S.clock (2 * x.length + 2 * qWord.length + W + 5) ≤
            W * S.clock (2 * x.length + 2 * qCap + W + 5) := Nat.mul_le_mul_left W hclk_ps
        have hqt_mul : t * (260 * (tauWord.length + qWord.length) + 700) ≤
            300 * t * (x.length + W + qCap + 10) := by
          have h1 : 260 * (tauWord.length + qWord.length) + 700 ≤ 300 * (x.length + W + qCap + 10) := by omega
          calc t * (260 * (tauWord.length + qWord.length) + 700)
              ≤ t * (300 * (x.length + W + qCap + 10)) := Nat.mul_le_mul_left t h1
            _ = 300 * t * (x.length + W + qCap + 10) := by ring
        have hW_lin : W * (60 * (x.length + qWord.length + W + 2)) ≤
            60 * W * (x.length + W + qCap + 10) := by
          have : 60 * (x.length + qWord.length + W + 2) ≤ 60 * (x.length + W + qCap + 10) := by omega
          calc W * (60 * (x.length + qWord.length + W + 2))
              ≤ W * (60 * (x.length + W + qCap + 10)) := Nat.mul_le_mul_left W this
            _ = 60 * W * (x.length + W + qCap + 10) := by ring
        have hl1' := hl1.mono (by omega : _ ≤ 70 * qCap + 310)
        have hl2' := hl2.mono (by omega : _ ≤ 40 * qCap + 180)
        have hcallS0' := hcallS0.mono (by
          dsimp only [u0] at hclk0
          omega : _ ≤ S.clock (2 * x.length + 2 * qCap + W + 5) + 30 * x.length + 30 * qCap + 60)
        have hps_call' := hps_call.mono (by
          have hps_dist : W * (S.clock (2 * x.length + 2 * qWord.length + W + 5) +
              60 * (x.length + qWord.length + W + 2)) =
              W * S.clock (2 * x.length + 2 * qWord.length + W + 5) +
              W * (60 * (x.length + qWord.length + W + 2)) := by ring
          dsimp only [W, qWord] at hps_dist hW_mul hW_lin ⊢
          omega : _ ≤ Cw * (x.length + 1) ^ (padWitnessPolyD M₀ + 1) +
            W * S.clock (2 * x.length + 2 * qCap + W + 5) +
            60 * W * (x.length + W + qCap + 10) + 30)
        have hdf2' := hdf2.mono (by dsimp only [W] at hfw_len hpair_ew ⊢; omega : _ ≤ 140 * W + 40)
        have hqt_call' := hqt_call.mono (by
          dsimp only [W, qWord, tauWord] at hqt_mul hpair_tq htau_le_W ⊢
          omega : _ ≤ 300 * t * (x.length + W + qCap + 10) + 270 * W + 120 * qCap + 380)
        have hite_fin' := hite_fin.mono (by omega : _ ≤ 110 * W + 110 * qCap + 530)
        have hbody_t := runsWithin_letIn hps_call' (runsWithin_letIn hdf2' (runsWithin_letIn hqt_call' hite_fin'))
        have hite_S := runsWithin_ite (e := .call2 (.constWord [false]) (.var 0) encPairTerm)
          hcallS0' (by simpa [hwS0_ne] using hbody_t)
        have hbody_e := runsWithin_letIn hl2' hite_S
        have hite_st := runsWithin_ite (t := .var 2) (runsWithin_var G [] env1 0) hbody_e
        have hfull := runsWithin_letIn hl1' hite_st
        have henv0 : env0 = acc1 :: encPair (hittingStatusWord false false) (encodeTable d.Q) ::
            t1 :: x :: [[]] := by simp [env0, state, stW, hf, he, qWord]
        rw [henv0] at hfull
        refine ⟨_, hfull.mono ?_⟩
        have hW_dist : (W + 1) * S.clock (2 * x.length + 2 * qCap + W + 5) =
            W * S.clock (2 * x.length + 2 * qCap + W + 5) +
            S.clock (2 * x.length + 2 * qCap + W + 5) := by ring
        have hB_dist : (60 * W + 300 * t + 1200) * (x.length + W + qCap + 10) =
            60 * W * (x.length + W + qCap + 10) + 300 * t * (x.length + W + qCap + 10) +
            1200 * (x.length + W + qCap + 10) := by ring
        unfold hittingStepBudget
        dsimp only [W] at hW_dist hB_dist ⊢
        omega
      · -- Active + NO consistent path exists -> transition to `exhausted = true`!
        have hno_compat : ∀ α ∈ acceptPaths M₀ σ₀ x, ¬ Compatible d.cond α := by
          intro α hα hcompC
          have hcompQ : Compatible (tableToFinCond d.Q) α :=
            (compatible_iff_of_same_dom_matches d.hM hMGQ d.hdom α).mp hcompC
          exact hex ((hasConsistentPath_iff_exists_compat_acceptPath d.hGQ d.hext x).mpr ⟨α, hα, hcompQ⟩)
        let d' : HittingRoundData M₀ σ₀ G x (r + 1) :=
          { Q := d.Q, cond := d.cond, queriesUsed := d.queriesUsed, found := false,
            exhausted := true, hGQ := d.hGQ, hdom := d.hdom, hM := d.hM, hext := d.hext,
            hQlen := le_trans d.hQlen (Nat.add_le_add_left (Nat.mul_le_mul_right W (Nat.le_succ r)) _),
            hnotBoth := by simp }
        refine ⟨d', fun acc1 => ?_, (fun h => by cases h), (fun _ h => by cases h), fun _ _ =>
          Or.inl ⟨hno_compat, rfl, rfl, rfl, rfl⟩⟩
        let env0 := acc1 :: state :: t1 :: x :: [[]]
        have hl1 := runsWithin_call1 (runsWithin_var G [] env0 1) (runsWithin_decFstTerm G [] state [[]])
        rw [show decFst state = [] by simp [state, hst_eq]] at hl1
        let env1 := ([] : Word) :: env0
        have hl2 := runsWithin_call1 (runsWithin_var G [] env1 2) (runsWithin_decSndTerm G [] state [[]])
        rw [show decSnd state = qWord by simp [state]] at hl2
        let env2 := qWord :: env1
        have hp_u0 := runsWithin_call2 (runsWithin_var G [] env2 5)
          (runsWithin_call2 (runsWithin_var G [] env2 0) (runsWithin_constWord G [] env2 [])
            (runsWithin_encPairTerm G [] qWord [] []))
          (runsWithin_encPairTerm G [] x (encPair qWord []) [])
        obtain ⟨wS0, hwS0, hcallS0⟩ := runsWithin_callDetMach hSof hSdec hp_u0
        have hwS0_e : wS0.isEmpty = true := by
          have h1 : hasConsistentPathLang M₀ u0 = false := by
            by_contra hne
            have ht : hasConsistentPathLang M₀ u0 = true := by cases h : hasConsistentPathLang M₀ u0 <;> simp_all
            exact hex ((hasConsistentPathLang_eq_true M₀ u0).mp ht)
          rw [← hwS0] at h1; cases wS0 <;> simp_all
        have hfalse_b := runsWithin_call2 (runsWithin_constWord G [] env2 [false])
          (runsWithin_var G [] env2 0) (runsWithin_encPairTerm G [] [false] qWord [])
        have hite_S := runsWithin_ite
          (t := .letIn (.call2 (.var 5) (.var 0) (prefixSearchTerm M₀ S))
            (.letIn (.call1 (.call1 (.var 0) decFstTerm) decFstTerm)
              (.letIn (.call2 (.var 6) (.call2 (.var 0) (.var 2) encPairTerm) queryTableTerm)
                (.ite (.call1 (.var 0) decFstTerm)
                  (.call2 (.constWord [true]) (.call1 (.var 0) decSndTerm) encPairTerm)
                  (.call2 (.constWord []) (.call1 (.var 0) decSndTerm) encPairTerm)))))
          hcallS0 (by simpa [hwS0_e] using hfalse_b)
        have hbody_e := runsWithin_letIn hl2 hite_S
        have hite_st := runsWithin_ite (t := .var 2) (runsWithin_var G [] env1 0) hbody_e
        have hfull := runsWithin_letIn hl1 hite_st
        have henv0 : env0 = acc1 :: encPair (hittingStatusWord false false) (encodeTable d.Q) ::
            t1 :: x :: [[]] := by simp [env0, state, stW, hf, he, qWord]
        rw [henv0] at hfull
        simp only [List.nil_append] at hfull
        refine ⟨[], ?_⟩
        have hst'_eq : hittingStatusWord d'.found d'.exhausted = [false] := rfl
        rw [hst'_eq]
        refine hfull.mono ?_
        unfold hittingStepBudget
        have hS1 : S.clock (2 * x.length + 2 * qCap + W + 5) ≤
            (W + 1) * S.clock (2 * x.length + 2 * qCap + W + 5) :=
          Nat.le_mul_of_pos_left _ (Nat.succ_pos W)
        have hmul : 1200 * (x.length + W + qCap + 10) ≤
            (60 * W + 300 * t + 1200) * (x.length + W + qCap + 10) := Nat.mul_le_mul_right _ (by omega)
        dsimp only [W, qWord, u0] at hstate_len hclk0 hS1 hmul hqCap_ge ⊢; omega

/-- Helper: monotonicity of `hittingStepBudget` in the query-table length cap `qCap`. -/
private theorem hittingStepBudget_mono (M₀ : NPOracleMach) (S : DetOracleMach) (Cw : Nat)
    (x : Word) (t : Nat) {q₁ q₂ : Nat} (hle : q₁ ≤ q₂) :
    hittingStepBudget M₀ S Cw x t q₁ ≤ hittingStepBudget M₀ S Cw x t q₂ := by
  unfold hittingStepBudget
  let W := padWitnessPolyC M₀ * (x.length + 1) ^ padWitnessPolyD M₀
  have h1 := Nat.mul_le_mul_left (W + 1)
    (detClock_mono S (by omega : 2 * x.length + 2 * q₁ + W + 5 ≤ 2 * x.length + 2 * q₂ + W + 5))
  have h2 := Nat.mul_le_mul_left (60 * W + 300 * t + 1200)
    (by omega : x.length + W + q₁ + 10 ≤ x.length + W + q₂ + 10)
  exact Nat.add_le_add (Nat.add_le_add_left h1 _) h2

/-- Helper: `tableToFinCond (finCondToTable σ₀)` has the exact domain of `σ₀` and extends `σ₀`. -/
private theorem tableToFinCond_finCondToTable_props (σ₀ : FinCond) :
    σ₀.dom = (tableToFinCond (finCondToTable σ₀)).dom ∧
    Extends (tableToFinCond (finCondToTable σ₀)) σ₀ := by
  have hdom : σ₀.dom = (tableToFinCond (finCondToTable σ₀)).dom := by
    ext w
    simp [tableToFinCond, finCondToTable]
  refine ⟨hdom, ?_⟩
  rw [extends_iff]
  refine ⟨fun w hw => hdom ▸ hw, fun w hw => ?_⟩
  simp only [tableToFinCond, tableLookup_finCondToTable, hw, ite_true, Option.getD_some]

/-- **Polynomial-Time Deterministic Hitting Machine Construction (`hittingDetMach_exists`)**:
Given an `NPOracleMach M₀`, a finite base condition `σ₀ : FinCond`, an oracle-free polynomial-time
decider `S : DetOracleMach` for `hasConsistentPathLang M₀`, and a polynomial round-count bound
`rc * (n + 1) ^ rd ≥ M₀.clock n`, there exists a polynomial-time deterministic oracle machine
`M_hit : DetOracleMach` such that for EVERY oracle `G` matching `σ₀` and EVERY input `x : Word`,
there exists a `HittingTrace G (acceptPaths M₀ σ₀ x) (rc * (x.length + 1) ^ rd)` with initial
condition `σ₀` such that `evalDet M_hit G x` halts cleanly with `.ok out` satisfying:
`(!out.isEmpty) = true ↔ (T.found t = true ∨ ∃ α ∈ acceptPaths M₀ σ₀ x, Compatible (T.condAt t) α)`. -/
theorem hittingDetMach_exists (M₀ : NPOracleMach) (σ₀ : FinCond) {S : DetOracleMach}
    (hSof : S.term.isOracleFree = true)
    (hSdec : DetDecides S emptyOracle (hasConsistentPathLang M₀))
    (rc rd : Nat) (hrc : ∀ n, M₀.clock n ≤ rc * (n + 1) ^ rd) :
    ∃ M_hit : DetOracleMach,
      ∀ (G : Oracle), MatchesOracle G σ₀ → ∀ (x : Word),
        let t := rc * (x.length + 1) ^ rd
        ∃ (T : HittingTrace G (acceptPaths M₀ σ₀ x) t) (out : Word),
          T.initQ = σ₀ ∧
          (evalDet M_hit G x).1 = .ok out ∧
          ((!out.isEmpty) = true ↔
            T.found t = true ∨
              ∃ α ∈ acceptPaths M₀ σ₀ x, Compatible (T.condAt t) α) := by
  obtain ⟨Cw, hCw⟩ := runsWithin_polyUnaryTerm (padWitnessPolyC M₀) (padWitnessPolyD M₀)
  obtain ⟨Cck, hCck⟩ := runsWithin_polyUnaryTerm rc rd
  let q0Len := (encodeTable (finCondToTable σ₀)).length
  let Wc := padWitnessPolyC M₀
  let Wd := padWitnessPolyD M₀
  let dQ := rd + Wd
  let Qc := q0Len + rc * Wc
  let dA := max dQ 1
  let Ac := 2 + 2 * Qc + Wc + 6
  let dHit := max (rd + 1) (max (rd + Wd + 1) (rd + max rd Wd + dA * S.d + dA)) + 1
  let ScPow := S.c * Ac ^ S.d
  let cHit := Cck + rc * Cw + (rc * (Wc + 1) + 1) * ScPow +
    rc * (60 * Wc + 300 * rc + 1200) * (1 + Wc + Qc + 10) +
    2 * rc + 200 * (1 + Qc + 10) + 50
  refine ⟨⟨hittingTerm M₀ σ₀ S rc rd, cHit, dHit⟩, fun G hGσ x => ?_⟩
  let t := rc * (x.length + 1) ^ rd
  let W := Wc * (x.length + 1) ^ Wd
  let t1 := List.replicate t true
  have ht_ge : M₀.clock x.length ≤ t := hrc x.length
  have hinitProps := tableToFinCond_finCondToTable_props σ₀
  have hGQ0 : ∀ p ∈ finCondToTable σ₀, G p.1 = p.2 := by
    intro p hp
    simp only [finCondToTable, List.mem_map, Finset.mem_toList] at hp
    rcases hp with ⟨w, hw, rfl⟩
    exact hGσ w hw
  let d0 : HittingRoundData M₀ σ₀ G x 0 :=
    { Q := finCondToTable σ₀, cond := σ₀, queriesUsed := 0, found := false, exhausted := false,
      hGQ := hGQ0, hdom := hinitProps.1, hM := hGσ, hext := hinitProps.2,
      hQlen := by simp, hnotBoth := by simp }
  let stepFn : ∀ r, HittingRoundData M₀ σ₀ G x r → HittingRoundData M₀ σ₀ G x (r + 1) :=
    fun r d => Classical.choose (hittingStep_advance M₀ σ₀ hSof hSdec hCw G x t ht_ge r d)
  let seq : ∀ r, HittingRoundData M₀ σ₀ G x r := fun r =>
    Nat.rec d0 stepFn r
  have hstepSpec : ∀ r,
      (∀ acc1, ∃ qs,
        RunsWithin G (hittingStepBudget M₀ S Cw x t (q0Len + r * W)) []
          (acc1 :: encPair (hittingStatusWord (seq r).found (seq r).exhausted)
            (encodeTable (seq r).Q) :: t1 :: x :: [[]])
          (hittingStep2Term M₀ S)
          (.ok (encPair (hittingStatusWord (seq (r + 1)).found (seq (r + 1)).exhausted)
            (encodeTable (seq (r + 1)).Q))) qs) ∧
      ((seq r).found = true →
        (seq (r + 1)).cond = (seq r).cond ∧ (seq (r + 1)).queriesUsed = (seq r).queriesUsed ∧
        (seq (r + 1)).found = true ∧ (seq (r + 1)).exhausted = (seq r).exhausted) ∧
      ((seq r).found = false → (seq r).exhausted = true →
        (seq (r + 1)).cond = (seq r).cond ∧ (seq (r + 1)).queriesUsed = (seq r).queriesUsed ∧
        (seq (r + 1)).found = false ∧ (seq (r + 1)).exhausted = true) ∧
      ((seq r).found = false → (seq r).exhausted = false →
        ((∀ α ∈ acceptPaths M₀ σ₀ x, ¬ Compatible (seq r).cond α) ∧
          (seq (r + 1)).cond = (seq r).cond ∧ (seq (r + 1)).queriesUsed = (seq r).queriesUsed ∧
          (seq (r + 1)).found = false ∧ (seq (r + 1)).exhausted = true) ∨
        (∃ α ∈ acceptPaths M₀ σ₀ x, ∃ Sset : Finset Word,
          Compatible (seq r).cond α ∧ α.dom \ (seq r).cond.dom ⊆ Sset ∧ Sset.card ≤ t ∧
          (seq (r + 1)).cond = queryExtend G (seq r).cond Sset ∧
          (seq (r + 1)).queriesUsed = (seq r).queriesUsed + Sset.card ∧
          ((seq (r + 1)).found = true → MatchesOracle G α) ∧
          (seq (r + 1)).exhausted = false)) :=
    fun r => Classical.choose_spec (hittingStep_advance M₀ σ₀ hSof hSdec hCw G x t ht_ge r (seq r))
  let T : HittingTrace G (acceptPaths M₀ σ₀ x) t :=
    { initQ := σ₀,
      condAt := fun r => (seq r).cond,
      queriesUsed := fun r => (seq r).queriesUsed,
      found := fun r => (seq r).found,
      exhausted := fun r => (seq r).exhausted,
      init_eq := ⟨rfl, rfl, rfl, rfl⟩,
      init_matches := hGσ,
      step_spec := fun r => ⟨(hstepSpec r).2.1, (hstepSpec r).2.2.1, (hstepSpec r).2.2.2⟩ }
  let qCapMax := q0Len + t * W
  let stepCap := hittingStepBudget M₀ S Cw x t qCapMax + 2
  have hloop := evalIter2_runsWithin_anyQ (A := G) (ctx := []) (env := [t1, x, []])
    (s₁ := .constWord []) (s₂ := hittingStep2Term M₀ S) stepCap
    (fun k _ acc2 => ∃ r, r + k = t ∧
      acc2 = encPair (hittingStatusWord (seq r).found (seq r).exhausted) (encodeTable (seq r).Q))
    (fun k acc1 acc2 ⟨r, hrk, hacc2⟩ => by
      subst hacc2
      obtain ⟨qs, hrunStep⟩ := (hstepSpec r).1 acc1
      have hrle : r ≤ t := by omega
      have hcap_le : hittingStepBudget M₀ S Cw x t (q0Len + r * W) ≤
          hittingStepBudget M₀ S Cw x t qCapMax :=
        hittingStepBudget_mono M₀ S Cw x t (Nat.add_le_add_left (Nat.mul_le_mul_right W hrle) _)
      refine ⟨[], encPair (hittingStatusWord (seq (r + 1)).found (seq (r + 1)).exhausted)
          (encodeTable (seq (r + 1)).Q), 1, hittingStepBudget M₀ S Cw x t qCapMax, [], qs,
        by dsimp only [stepCap]; omega, runsWithin_constWord G [] _ [], hrunStep.mono hcap_le,
        r + 1, by omega, rfl⟩)
    t [] (encPair [] (encodeTable (finCondToTable σ₀))) ⟨0, by omega, rfl⟩
  obtain ⟨_, finSt, rL, qsl, ⟨rf, hrf, hfinSt⟩, heqL⟩ := hloop
  have hrf_eq : rf = t := by omega
  subst hrf_eq
  have hr1 := runsWithin_call1 (runsWithin_var G [] [x, []] 0) (hCck G [] x [[]])
  have hiter_loop : ∃ r, evalIter2 G (t * stepCap) [] [t1, x, []] (.constWord [])
      (hittingStep2Term M₀ S) t1.length [] (encPair [] (encodeTable (finCondToTable σ₀))) =
      (.ok finSt, r, qsl) := by
    refine ⟨rL, ?_⟩
    rw [show t1.length = t from List.length_replicate]; exact heqL
  have hr2 := runsWithin_iter2_anyQ (runsWithin_var G [] [t1, x, []] 0)
    (runsWithin_constWord G [] [t1, x, []] [])
    (runsWithin_constWord G [] [t1, x, []] (encPair [] (encodeTable (finCondToTable σ₀))))
    hiter_loop
  let env2 := [finSt, t1, x, []]
  let stFin := hittingStatusWord (seq t).found (seq t).exhausted
  let qFin := encodeTable (seq t).Q
  have hfinSt_eq : finSt = encPair stFin qFin := hfinSt
  have hqFin_len : qFin.length ≤ qCapMax := (seq t).hQlen
  have hstFin_len : stFin.length ≤ 1 := by
    dsimp only [stFin, hittingStatusWord]; cases (seq t).found <;> cases (seq t).exhausted <;> simp
  have hfinSt_len : finSt.length ≤ qCapMax + 4 := by
    rw [hfinSt_eq, encPair_length]; omega
  have hdfFin := runsWithin_call1 (runsWithin_var G [] env2 0) (runsWithin_decFstTerm G [] finSt [[]])
  rw [show decFst finSt = stFin by rw [hfinSt_eq, decFst_encPair]] at hdfFin
  have heqTrue := runsWithin_eqWord hdfFin (runsWithin_constWord G [] env2 [true])
  have hst_iff : (stFin == [true]) = (seq t).found := by
    dsimp only [stFin, hittingStatusWord]
    cases (seq t).found <;> cases (seq t).exhausted <;> rfl
  rw [hst_iff] at heqTrue
  have hfin_branch : ∃ (out : Word) (qsF : List Word),
      ((!out.isEmpty) = true ↔
        T.found t = true ∨ ∃ α ∈ acceptPaths M₀ σ₀ x, Compatible (T.condAt t) α) ∧
      RunsWithin G (S.clock (2 * x.length + 2 * qCapMax + W + 5) +
          180 * (x.length + qCapMax + 10)) [] env2
        (.ite (.eqWord (.call1 (.var 0) decFstTerm) (.constWord [true]))
          (.constWord [true])
          (callDetMach S (.call2 (.var 2) (.call2 (.call1 (.var 0) decSndTerm)
            (.constWord []) encPairTerm) encPairTerm)))
        (.ok out) qsF := by
    cases hfT : (seq t).found with
    | true =>
      have hite := runsWithin_ite
        (e := callDetMach S (.call2 (.var 2) (.call2 (.call1 (.var 0) decSndTerm)
          (.constWord []) encPairTerm) encPairTerm))
        (by simpa [hfT] using heqTrue) (runsWithin_constWord G [] env2 [true])
      refine ⟨[true], [], ⟨fun _ => Or.inl hfT, fun _ => rfl⟩, hite.mono ?_⟩
      omega
    | false =>
      have hdsFin := runsWithin_call1 (runsWithin_var G [] env2 0) (runsWithin_decSndTerm G [] finSt [[]])
      rw [show decSnd finSt = qFin by rw [hfinSt_eq, decSnd_encPair]] at hdsFin
      have hpF := runsWithin_call2 (runsWithin_var G [] env2 2)
        (runsWithin_call2 hdsFin (runsWithin_constWord G [] env2 [])
          (runsWithin_encPairTerm G [] qFin [] []))
        (runsWithin_encPairTerm G [] x (encPair qFin []) [])
      obtain ⟨wF, hwF, hcallF⟩ := runsWithin_callDetMach hSof hSdec hpF
      have hite := runsWithin_ite (t := .constWord [true])
        (by simpa [hfT] using heqTrue) hcallF
      have hiffF : (!wF.isEmpty) = true ↔
          T.found t = true ∨ ∃ α ∈ acceptPaths M₀ σ₀ x, Compatible (T.condAt t) α := by
        rw [hwF, hasConsistentPathLang_eq_true,
          hasConsistentPath_iff_exists_compat_acceptPath (seq t).hGQ (seq t).hext x]
        have hconsF : TableConsistent (seq t).Q := fun p₁ h1 p₂ h2 heq => by
          rw [← (seq t).hGQ p₁ h1, ← (seq t).hGQ p₂ h2, heq]
        have hMF : MatchesOracle G (tableToFinCond (seq t).Q) :=
          (matchesOracle_tableToFinCond_iff hconsF G).mpr (seq t).hGQ
        constructor
        · rintro ⟨α, hα, hcomp⟩
          exact Or.inr ⟨α, hα, (compatible_iff_of_same_dom_matches (seq t).hM hMF (seq t).hdom α).mpr hcomp⟩
        · rintro (hft | ⟨α, hα, hcomp⟩)
          · change (seq t).found = true at hft; rw [hfT] at hft; cases hft
          · exact ⟨α, hα, (compatible_iff_of_same_dom_matches (seq t).hM hMF (seq t).hdom α).mp hcomp⟩
      have huF_len : (encPair x (encPair qFin [])).length ≤ 2 * x.length + 2 * qCapMax + W + 5 := by
        simp only [encPair_length, List.length_nil]; omega
      have hclkF := detClock_mono S huF_len
      refine ⟨wF, _, hiffF, hite.mono ?_⟩
      omega
  obtain ⟨out, qsF, houtIff, hfinRW⟩ := hfin_branch
  have hfull := runsWithin_letIn hr1 (runsWithin_letIn hr2 hfinRW)
  set m := x.length + 1
  have hm1 : 1 ≤ m := Nat.succ_pos _
  have hpow_mono : ∀ {a b : Nat}, a ≤ b → m ^ a ≤ m ^ b := fun h => Nat.pow_le_pow_right hm1 h
  have h1D : 1 ≤ m ^ dHit := Nat.one_le_pow _ _ hm1
  have hm_dA : m ≤ m ^ dA := by
    calc m = m ^ 1 := (Nat.pow_one m).symm
      _ ≤ m ^ dA := hpow_mono (le_max_right _ _)
  have h1_dA : 1 ≤ m ^ dA := Nat.one_le_pow _ _ hm1
  have ht_eq : t = rc * m ^ rd := rfl
  have hW_eq : W = Wc * m ^ Wd := rfl
  have hqCap_le : qCapMax ≤ Qc * m ^ dQ := by
    have h1Q : 1 ≤ m ^ dQ := Nat.one_le_pow _ _ hm1
    have hq0 : q0Len ≤ q0Len * m ^ dQ := Nat.le_mul_of_pos_right _ h1Q
    have htw : t * W = rc * Wc * m ^ dQ := by
      rw [ht_eq, hW_eq]; dsimp only [dQ]; rw [pow_add]; ring
    have hQc : Qc * m ^ dQ = q0Len * m ^ dQ + rc * Wc * m ^ dQ := by dsimp only [Qc]; ring
    dsimp only [qCapMax]; omega
  have hqCap_dA : qCapMax ≤ Qc * m ^ dA :=
    le_trans hqCap_le (Nat.mul_le_mul_left _ (hpow_mono (le_max_left _ _)))
  have hW_dA : W ≤ Wc * m ^ dA := by
    rw [hW_eq]; exact Nat.mul_le_mul_left _ (hpow_mono (le_trans (Nat.le_add_left Wd rd) (le_max_left _ _)))
  have harg_le : 2 * x.length + 2 * qCapMax + W + 5 + 1 ≤ Ac * m ^ dA := by
    have hx_dA : x.length ≤ m ^ dA := by omega
    have hAc : Ac * m ^ dA = 2 * m ^ dA + 2 * (Qc * m ^ dA) + Wc * m ^ dA + 6 * m ^ dA := by
      dsimp only [Ac]; ring
    omega
  have hS_le : S.clock (2 * x.length + 2 * qCapMax + W + 5) ≤ ScPow * m ^ (dA * S.d) := by
    unfold DetOracleMach.clock
    calc S.c * (2 * x.length + 2 * qCapMax + W + 5 + 1) ^ S.d
        ≤ S.c * (Ac * m ^ dA) ^ S.d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg_le _)
      _ = S.c * (Ac ^ S.d * (m ^ dA) ^ S.d) := by rw [mul_pow]
      _ = ScPow * m ^ (dA * S.d) := by rw [← pow_mul]; dsimp only [ScPow]; ring
  have hCck_le : Cck * m ^ (rd + 1) ≤ Cck * m ^ dHit :=
    Nat.mul_le_mul_left _ (hpow_mono (le_trans (le_max_left _ _) (Nat.le_succ _)))
  have htCw_le : t * (Cw * m ^ (Wd + 1)) ≤ rc * Cw * m ^ dHit := by
    have h1 : t * (Cw * m ^ (Wd + 1)) = rc * Cw * m ^ (rd + Wd + 1) := by
      rw [ht_eq, show rd + Wd + 1 = rd + (Wd + 1) by omega, pow_add]; ring
    rw [h1]
    exact Nat.mul_le_mul_left _ (hpow_mono (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (Nat.le_succ _)))
  have htW_le : t * (W + 1) ≤ rc * (Wc + 1) * m ^ (rd + Wd) := by
    have h1 : W + 1 ≤ (Wc + 1) * m ^ Wd := by
      have h1W : 1 ≤ m ^ Wd := Nat.one_le_pow _ _ hm1
      have : (Wc + 1) * m ^ Wd = Wc * m ^ Wd + m ^ Wd := by ring
      rw [hW_eq]; omega
    calc t * (W + 1) ≤ (rc * m ^ rd) * ((Wc + 1) * m ^ Wd) := Nat.mul_le_mul_left _ h1
      _ = rc * (Wc + 1) * m ^ (rd + Wd) := by rw [pow_add]; ring
  have htS_le : t * ((W + 1) * S.clock (2 * x.length + 2 * qCapMax + W + 5)) ≤
      rc * (Wc + 1) * ScPow * m ^ dHit := by
    calc t * ((W + 1) * S.clock (2 * x.length + 2 * qCapMax + W + 5))
        = (t * (W + 1)) * S.clock (2 * x.length + 2 * qCapMax + W + 5) := by ring
      _ ≤ (rc * (Wc + 1) * m ^ (rd + Wd)) * (ScPow * m ^ (dA * S.d)) :=
          Nat.mul_le_mul htW_le hS_le
      _ = rc * (Wc + 1) * ScPow * m ^ (rd + Wd + dA * S.d) := by rw [pow_add]; ring
      _ ≤ rc * (Wc + 1) * ScPow * m ^ dHit := Nat.mul_le_mul_left _ (hpow_mono (by dsimp only [dHit]; omega))
  have hS_single : S.clock (2 * x.length + 2 * qCapMax + W + 5) ≤ ScPow * m ^ dHit :=
    le_trans hS_le (Nat.mul_le_mul_left _ (hpow_mono (by dsimp only [dHit]; omega)))
  have hquad_le : t * ((60 * W + 300 * t + 1200) * (x.length + W + qCapMax + 10) + 2) ≤
      rc * (60 * Wc + 300 * rc + 1200) * (1 + Wc + Qc + 10) * m ^ dHit + 2 * rc * m ^ dHit := by
    have h60 : 60 * W + 300 * t + 1200 ≤ (60 * Wc + 300 * rc + 1200) * m ^ max rd Wd := by
      have h1M : 1 ≤ m ^ max rd Wd := Nat.one_le_pow _ _ hm1
      have htM : t ≤ rc * m ^ max rd Wd := by
        rw [ht_eq]; exact Nat.mul_le_mul_left _ (hpow_mono (le_max_left _ _))
      have hWM : W ≤ Wc * m ^ max rd Wd := by
        rw [hW_eq]; exact Nat.mul_le_mul_left _ (hpow_mono (le_max_right _ _))
      have hexp : (60 * Wc + 300 * rc + 1200) * m ^ max rd Wd =
          60 * (Wc * m ^ max rd Wd) + 300 * (rc * m ^ max rd Wd) + 1200 * m ^ max rd Wd := by ring
      omega
    have hxq : x.length + W + qCapMax + 10 ≤ (1 + Wc + Qc + 10) * m ^ dA := by
      have hexp : (1 + Wc + Qc + 10) * m ^ dA = m ^ dA + Wc * m ^ dA + Qc * m ^ dA + 10 * m ^ dA := by ring
      omega
    have hp1 : (60 * W + 300 * t + 1200) * (x.length + W + qCapMax + 10) ≤
        (60 * Wc + 300 * rc + 1200) * (1 + Wc + Qc + 10) * m ^ (max rd Wd + dA) := by
      calc (60 * W + 300 * t + 1200) * (x.length + W + qCapMax + 10)
          ≤ ((60 * Wc + 300 * rc + 1200) * m ^ max rd Wd) * ((1 + Wc + Qc + 10) * m ^ dA) :=
            Nat.mul_le_mul h60 hxq
        _ = (60 * Wc + 300 * rc + 1200) * (1 + Wc + Qc + 10) * m ^ (max rd Wd + dA) := by
            rw [pow_add]; ring
    have hp2 : t * ((60 * W + 300 * t + 1200) * (x.length + W + qCapMax + 10)) ≤
        rc * (60 * Wc + 300 * rc + 1200) * (1 + Wc + Qc + 10) * m ^ dHit := by
      calc t * ((60 * W + 300 * t + 1200) * (x.length + W + qCapMax + 10))
          ≤ (rc * m ^ rd) * ((60 * Wc + 300 * rc + 1200) * (1 + Wc + Qc + 10) *
              m ^ (max rd Wd + dA)) := Nat.mul_le_mul_left _ hp1
        _ = rc * (60 * Wc + 300 * rc + 1200) * (1 + Wc + Qc + 10) *
              m ^ (rd + (max rd Wd + dA)) := by rw [pow_add]; ring
        _ ≤ rc * (60 * Wc + 300 * rc + 1200) * (1 + Wc + Qc + 10) * m ^ dHit := by
            refine Nat.mul_le_mul_left _ (hpow_mono ?_)
            dsimp only [dHit, dA, dQ]; omega
    have h2t : t * 2 ≤ 2 * rc * m ^ dHit := by
      have : t * 2 = 2 * rc * m ^ rd := by rw [ht_eq]; ring
      rw [this]; exact Nat.mul_le_mul_left _ (hpow_mono (by dsimp only [dHit]; omega))
    have hdistL : t * ((60 * W + 300 * t + 1200) * (x.length + W + qCapMax + 10) + 2) =
        t * ((60 * W + 300 * t + 1200) * (x.length + W + qCapMax + 10)) + t * 2 := by ring
    linarith [hp2, h2t, hdistL]
  have hfin_lin : 180 * (x.length + qCapMax + 10) + 20 ≤ 200 * (1 + Qc + 10) * m ^ dHit + 20 * m ^ dHit := by
    have h1 : x.length + qCapMax + 10 ≤ (1 + Qc + 10) * m ^ dA := by
      have : (1 + Qc + 10) * m ^ dA = m ^ dA + Qc * m ^ dA + 10 * m ^ dA := by ring
      omega
    have h2 : (1 + Qc + 10) * m ^ dA ≤ (1 + Qc + 10) * m ^ dHit :=
      Nat.mul_le_mul_left _ (hpow_mono (by dsimp only [dHit]; omega))
    have h3 : 180 * ((1 + Qc + 10) * m ^ dHit) ≤ 200 * (1 + Qc + 10) * m ^ dHit := by
      have : 200 * (1 + Qc + 10) * m ^ dHit = 200 * ((1 + Qc + 10) * m ^ dHit) := by ring
      omega
    omega
  have hfull_m := hfull.mono (c₂ := cHit * m ^ dHit) (by
    have ht_dist : t * stepCap =
        t * (Cw * m ^ (Wd + 1)) +
        t * ((W + 1) * S.clock (2 * x.length + 2 * qCapMax + W + 5)) +
        t * ((60 * W + 300 * t + 1200) * (x.length + W + qCapMax + 10) + 2) := by
      dsimp only [stepCap, hittingStepBudget, t, W, m, Wc, Wd]; ring
    have hcHit_dist : cHit * m ^ dHit =
        Cck * m ^ dHit + rc * Cw * m ^ dHit +
        rc * (Wc + 1) * ScPow * m ^ dHit + ScPow * m ^ dHit +
        rc * (60 * Wc + 300 * rc + 1200) * (1 + Wc + Qc + 10) * m ^ dHit +
        2 * rc * m ^ dHit + 200 * (1 + Qc + 10) * m ^ dHit + 50 * m ^ dHit := by
      dsimp only [cHit]; ring
    dsimp only [t, W, m, Wc, Wd] at ht_dist hCck_le htCw_le htS_le hS_single hquad_le hfin_lin hcHit_dist h1D ⊢
    linarith [ht_dist, hCck_le, htCw_le, htS_le, hS_single, hquad_le, hfin_lin, hcHit_dist, h1D])
  rcases hfull_m with ⟨_, r_tot, heq_tot⟩
  refine ⟨T, out, rfl, ?_, houtIff⟩
  unfold evalDet DetOracleMach.clock hittingTerm
  change (evalTerm G (cHit * m ^ dHit) [] [x, []] _).1 = .ok out
  rw [heq_tot]

/-! ### Flagship Blum–Impagliazzo (1987) Conditional Generic-Oracle Collapses -/

/-- **Blum–Impagliazzo (1987) Theorem 1 (`bi87_peqnp_implies_generic_np_inter_conp_eq_p`)**:
If unrelativized `P = NP`, then for every 1-generic oracle `G`, `NP^G ∩ co-NP^G = P^G`. -/
theorem bi87_peqnp_implies_generic_np_inter_conp_eq_p (hPEqNP : UnrelativizedPEqNP)
    {G : Oracle} (hG : IsGenericOracle G) {L : Word → Bool}
    (hNP : InNPRel G L) (hCoNP : InCoNPRel G L) :
    InPRel G L := by
  rcases hNP with ⟨M₀, hM₀⟩
  rcases hCoNP with ⟨M₁, hM₁⟩
  have hdisjG : ∀ x : Word, ¬ (npAccepts M₀ G x ∧ npAccepts M₁ G x) := by
    intro x ⟨h0, h1⟩
    have hL0 : L x = true := (hM₀ x).mp h0
    have hL1 : (!L x) = true := (hM₁ x).mp h1
    rw [hL0] at hL1; cases hL1
  obtain ⟨σ₀, hGσ, hdisj⟩ := generic_forces_disjoint_NP hG M₀ M₁ hdisjG
  obtain ⟨S, hSof, hSdec⟩ := hPEqNP (hasConsistentPathLang M₀) (hasConsistentPath_in_NPUnrel M₀)
  let rc := max M₀.c M₁.c
  let rd := max M₀.d M₁.d
  have hrc0 : ∀ n, M₀.clock n ≤ rc * (n + 1) ^ rd := fun n =>
    Nat.mul_le_mul (le_max_left _ _) (Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_left _ _))
  have hrc1 : ∀ n, M₁.clock n ≤ rc * (n + 1) ^ rd := fun n =>
    Nat.mul_le_mul (le_max_right _ _) (Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_right _ _))
  obtain ⟨M_hit, hHit⟩ := hittingDetMach_exists M₀ σ₀ hSof hSdec rc rd hrc0
  refine ⟨M_hit, fun x => ?_⟩
  obtain ⟨T, out, _, hout_eq, hout_iff⟩ := hHit G hGσ x
  have hbound := bi87_disjoint_path_hitting_bound
    (acceptPaths_disjoint hdisj x)
    (fun β hβ => le_trans (acceptPaths_card_le M₁ σ₀ x hβ) (hrc1 x.length)) T
  refine ⟨out, hout_eq, ?_⟩
  cases hLx : L x with
  | true =>
    have hacc0 : npAccepts M₀ G x := (hM₀ x).mpr hLx
    have hex0 := (npAccepts_iff_exists_acceptPath hGσ x).mp hacc0
    exact hout_iff.mpr (hbound.2.2.2 hex0)
  | false =>
    have hacc1 : npAccepts M₁ G x := (hM₁ x).mpr (by simp [hLx])
    have hex1 := (npAccepts_iff_exists_acceptPath hGσ x).mp hacc1
    obtain ⟨hfFalse, hnoCompat⟩ := hbound.2.2.1 hex1
    cases hne : !out.isEmpty with
    | false => rfl
    | true =>
      rcases hout_iff.mp hne with hf | ⟨α, hα, hcomp⟩
      · rw [hfFalse] at hf; cases hf
      · exact False.elim (hnoCompat α hα hcomp)

/-- **Blum–Impagliazzo (1987) Theorem 2 (`bi87_peqnp_implies_generic_up_eq_p`)**:
If unrelativized `P = NP`, then for every 1-generic oracle `G`, `UP^G = P^G`. -/
theorem bi87_peqnp_implies_generic_up_eq_p (hPEqNP : UnrelativizedPEqNP)
    {G : Oracle} (hG : IsGenericOracle G) {L : Word → Bool}
    (hUP : InUPRel G L) :
    InPRel G L := by
  rcases hUP with ⟨M₀, hunambG, hM₀⟩
  obtain ⟨σ₀, hGσ, hunamb⟩ := generic_forces_unambiguous hG M₀ hunambG
  obtain ⟨S, hSof, hSdec⟩ := hPEqNP (hasConsistentPathLang M₀) (hasConsistentPath_in_NPUnrel M₀)
  obtain ⟨M_hit, hHit⟩ := hittingDetMach_exists M₀ σ₀ hSof hSdec M₀.c M₀.d (fun _ => le_rfl)
  refine ⟨M_hit, fun x => ?_⟩
  obtain ⟨T, out, _, hout_eq, hout_iff⟩ := hHit G hGσ x
  have hbound := bi87_unique_path_hitting_bound
    (fun α₁ h1 α₂ h2 _ => acceptPaths_selfDisj hunamb x α₁ h1 α₂ h2)
    (fun α hα => acceptPaths_card_le M₀ σ₀ x hα) T
  refine ⟨out, hout_eq, ?_⟩
  cases hLx : L x with
  | true =>
    have hacc0 : npAccepts M₀ G x := (hM₀ x).mpr hLx
    have hex0 := (npAccepts_iff_exists_acceptPath hGσ x).mp hacc0
    exact hout_iff.mpr (hbound.2.2.2 hex0)
  | false =>
    have hnone : ∀ α ∈ acceptPaths M₀ σ₀ x, ¬ MatchesOracle G α := by
      intro α hα hGα
      have hacc0 : npAccepts M₀ G x := (npAccepts_iff_exists_acceptPath hGσ x).mpr ⟨α, hα, hGα⟩
      have ht := (hM₀ x).mp hacc0
      rw [hLx] at ht; cases ht
    obtain ⟨hfFalse, hnoCompat⟩ := hbound.2.2.1 hnone
    unfold NPOracleMach.clock at hfFalse hnoCompat
    cases hne : !out.isEmpty with
    | false => rfl
    | true =>
      rcases hout_iff.mp hne with hf | ⟨α, hα, hcomp⟩
      · rw [hfFalse] at hf; cases hf
      · exact False.elim (hnoCompat α hα hcomp)

/-- **Blum–Impagliazzo (1987) Corollary (`bi87_peqnp_implies_generic_zpp_eq_p`)**:
If unrelativized `P = NP`, then for every 1-generic oracle `G`, `ZPP^G = P^G`. -/
theorem bi87_peqnp_implies_generic_zpp_eq_p (hPEqNP : UnrelativizedPEqNP)
    {G : Oracle} (hG : IsGenericOracle G) {L : Word → Bool}
    (hZPP : InZPPRel G L) :
    InPRel G L := by
  have ⟨hNP, hCoNP⟩ := inZPPRel_subset_inNPRel_inter_inCoNPRel hZPP
  exact bi87_peqnp_implies_generic_np_inter_conp_eq_p hPEqNP hG hNP hCoNP

end PNP.BI87DisjointPathHittingAndCollapseCore
