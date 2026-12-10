/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.EI25TwoStiflingRandomWalkCore
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Unconditional Depth-`Ω(m log m)` DAG `Res(⊕)` Lower Bound via Amortized Closure (`EI '25` §5.3)

This module formalizes Section 5.3 (`Theorem 41`, `Claim 42`, and `Corollary 43`) of Klim Efremenko
and Dmitry Itsykson, *Amortized Closure and Its Applications in Lifting for Resolution over
Parities* (*CCC 2025*, LIPIcs Vol. 339, Art. 8, pp. 8:1–8:24,
`doi:10.4230/LIPIcs.CCC.2025.8`; full version ECCC `TR25-039`,
https://eccc.weizmann.ac.il/report/2025/039/), atop `PNP.EI25TwoStiflingRandomWalkCore` and
`PNP.EI25MSS15TowerAndKeyLemmaCore`.

## Contents

1. **Resolution Step Depth & Good-Step Union Bound (`Claim 42`, `Theorem 41`):**
   `dagResXorStepDepth`, `dagResXorDepth`, `hasResolvePath_le_stepDepth`, `IsAGood`,
   `ei25_claim42_good_step`, and `ei25_theorem41_dagResXor_size_depth_tradeoff`
   (`2 ^ c ≤ π.size ∨ t ^ 2 ≤ 4 * c * ℓ * dagResXorDepth π`).
2. **Tseitin Linearly-Described Delayer & Unconditional Depth-`Ω(m log m)` LB (`Corollary 43`):**
   Giant-component / Cheeger-expansion linearly-described Delayer (`tseitin_linearly_described_delayer`)
   with the trivial `c = n` bridge ceiling (`numComponents ≤ n`), `maj5_isTwoStifling`,
   `ei25_cor43_tseitin_maj5_bounded_depth_lb`, and `ei25_cor43_mss15_unconditional_omega_m_log_m`
   on the iterated `MSS15` `2`-lift expander tower (`d = Θ(log n)`, `m = Θ(n log n)`).
-/

set_option autoImplicit false

namespace PNP.EI25BoundedDepthResXorTseitinLB

open scoped BigOperators Matrix
open PNP.FiniteSearch PNP.PigeonholeTreeResolution PNP.DAGResolutionWidthSize
open PNP.ResXorLinearAlgebraCore PNP.ResXorStiflingBoundedDepthLB
open PNP.ExpanderRestrictionAndTseitinCore
open PNP.GraphOrderingPrincipleCore (SimpleGraphSpec)
open PNP.MSS15InterlacingRamanujanCore (signedAdjMatrix cheeger_edge_expansion_of_spectral_gap)
open PNP.EI25ClosureAndAmortizedClosureCore
open PNP.EI25OneStiflingResXorLiftingCore
open PNP.EI25MSS15TowerAndKeyLemmaCore
open PNP.EI25TwoStiflingRandomWalkCore

/-! ## Section 2: Size–Depth Tradeoff (`Theorem 41`) & Unconditional Tseitin LB (`Corollary 43`) -/

section SizeDepthAndCorollary43

/-- Depth of step `u` in `π.steps`, counting strictly `.resolve` inferences (`.weaken` adds `0`). -/
def dagResXorStepDepth {n : Nat} {cnf : CNF n} (π : DAGResXorProof cnf) : Nat → Nat
  | u =>
      match π.steps[u]? with
      | some (.weaken idx _ _) =>
          if idx < u then dagResXorStepDepth π idx else 0
      | some (.resolve _ iL iR _) =>
          if iL < u ∧ iR < u then
            1 + max (dagResXorStepDepth π iL) (dagResXorStepDepth π iR)
          else 0
      | _ => 0
termination_by u => u

/-- Resolution depth of a `DAGResXorProof` (depth of its final empty-clause step). -/
def dagResXorDepth {n : Nat} {cnf : CNF n} (π : DAGResXorProof cnf) : Nat :=
  dagResXorStepDepth π (π.steps.length - 1)

/-- Any backward `.resolve`-path of length `len` from `u` to `v` bounds
`len + dagResXorStepDepth π v ≤ dagResXorStepDepth π u`. -/
theorem hasResolvePath_le_stepDepth {n : Nat} {cnf : CNF n} {π : DAGResXorProof cnf}
    {u v len : Nat} (hp : HasResolvePath π u v len) :
    len + dagResXorStepDepth π v ≤ dagResXorStepDepth π u := by
  induction hp with
  | refl u _ => simp
  | @weaken u' idx' v' len' hu hlt C' W' hs _ ih =>
      have hget : π.steps[u']? = some (.weaken idx' C' W') := by
        rw [List.getElem?_eq_getElem hu, hs]
      conv_rhs => unfold dagResXorStepDepth
      simp [hget, hlt]
      exact ih
  | @resolveL u' iL' iR' v' len' hu hltL hltR l' C' hs _ ih =>
      have hget : π.steps[u']? = some (.resolve l' iL' iR' C') := by
        rw [List.getElem?_eq_getElem hu, hs]
      conv_rhs => unfold dagResXorStepDepth
      simp only [hget, hltL, hltR, and_self, ↓reduceIte]
      have hle := Nat.le_max_left (dagResXorStepDepth π iL') (dagResXorStepDepth π iR')
      omega
  | @resolveR u' iL' iR' v' len' hu hltL hltR l' C' hs _ ih =>
      have hget : π.steps[u']? = some (.resolve l' iL' iR' C') := by
        rw [List.getElem?_eq_getElem hu, hs]
      conv_rhs => unfold dagResXorStepDepth
      simp only [hget, hltL, hltR, and_self, ↓reduceIte]
      have hle := Nat.le_max_right (dagResXorStepDepth π iL') (dagResXorStepDepth π iR')
      omega

/-- A linear clause `C` is `A`-good if `¬C` has a solution `σ` whose gadget projection restricted
to `plainClosure (linSysSpan (C.map LinLit.neg))` belongs to `A` (*CCC '25* §5.3). -/
def IsAGood {m ℓ : Nat} (g : (Fin ℓ → Bool) → Bool) (A : PartialAssign m → Prop)
    (C : LinClause (m * ℓ)) : Prop :=
  ∃ σ : F2Vec (m * ℓ),
    linSysSat (C.map LinLit.neg) σ ∧
    A (restrictProjAssign g σ (plainClosure (linSysSpan (C.map LinLit.neg))))

/-- **Claim 42 (*CCC '25* §5.3; Good-Step Union Bound):**
If step `u₀` is `A`-good with `|Cl~(L(¬C₀))| ≤ r < t`, and every `A`-good step `u` reachable from
`u₀` via a `(t - r)`-step `.resolve` path satisfies `r + c * ℓ ≤ |Cl~(L(¬C_u))|`, then
`2 ^ c ≤ π.size`. -/
theorem ei25_claim42_good_step {m ℓ t c r : Nat}
    {g : (Fin ℓ → Bool) → Bool} (hg : IsTwoStifling g)
    {φ : CNF m} {F_lift : CNF (m * ℓ)}
    (hlift : ∀ Dcl ∈ F_lift, ∃ C ∈ φ, ∀ τ : F2Vec (m * ℓ),
      C.eval (projGadget g τ) = true → Dcl.eval τ = true)
    {A : PartialAssign m → Prop}
    (hA_closed : ∀ ρ' ρ, partialSub ρ' ρ → A ρ → A ρ')
    (hA_nofals : ∀ ρ, A ρ → ∀ C ∈ φ, ¬ partialFalsifiesClause ρ C)
    (hDelayer : ∀ ρ : PartialAssign m, A ρ → partialDomSize ρ < t →
      Nonempty (LinearlyDescribedDelayer A ρ (t - partialDomSize ρ) c))
    (π : DAGResXorProof F_lift)
    (u₀ : Nat) (hu₀ : u₀ < π.steps.length)
    (hgood₀ : IsAGood g A π.steps[u₀].clause)
    (hr_le : (amortizedClosure (linSysSpan (π.steps[u₀].clause.map LinLit.neg))).card ≤ r)
    (hr_lt : r < t)
    (hstep_big : ∀ (u : Nat) (hu : u < π.steps.length),
      HasResolvePath π u₀ u (t - r) →
      IsAGood g A π.steps[u].clause →
      r + c * ℓ ≤ (amortizedClosure (linSysSpan (π.steps[u].clause.map LinLit.neg))).card) :
    2 ^ c ≤ π.size := by
  classical
  let Φ₀ := π.steps[u₀].clause.map LinLit.neg
  obtain ⟨σ₀, hσ₀_sat, hσ₀_A⟩ := hgood₀
  let ρ₀ := restrictProjAssign g σ₀ (plainClosure (linSysSpan Φ₀))
  have hdom₀_card : partialDomSize ρ₀ = (plainClosure (linSysSpan Φ₀)).card :=
    partialDomSize_restrictProjAssign g σ₀ _
  have hdom₀_le_r : partialDomSize ρ₀ ≤ r := by
    rw [hdom₀_card]
    exact (Finset.card_le_card (ei25_lemma26_plain_subset_amortized (linSysSpan Φ₀))).trans hr_le
  obtain ⟨D⟩ := hDelayer ρ₀ hσ₀_A (by omega)
  have hdom₀_eq : plainClosure (linSysSpan Φ₀) = D.dom₀ := by
    ext i
    rw [← D.dom₀_spec i]
    dsimp only [ρ₀, restrictProjAssign]
    by_cases hi : i ∈ plainClosure (linSysSpan Φ₀) <;> simp [hi]
  have hσ₀_ρ₀ : ∀ i ∈ D.dom₀, ρ₀ i = some (projGadget g σ₀ i) := by
    intro i hi
    rw [← hdom₀_eq] at hi
    dsimp only [ρ₀, restrictProjAssign]; simp [hi]
  have hbud : (t - r) + (amortizedClosure (linSysSpan Φ₀)).card ≤
      (t - partialDomSize ρ₀) + D.dom₀.card := by
    have hr_le' : (amortizedClosure (linSysSpan Φ₀)).card ≤ r := hr_le
    rw [← hdom₀_eq, ← hdom₀_card]; omega
  -- Apply `Theorem 40` to get `Sol₀.card ≤ 2 ^ ((ℓ - 1) * c) * Good.card`.
  let Sol₀ := solSet Φ₀ σ₀
  let Good : Finset (F2Vec (m * ℓ)) := Sol₀.filter fun τ =>
    let u := dagResXorWalk π (t - r) u₀ τ
    ∃ hu : u < π.steps.length, HasResolvePath π u₀ u (t - r) ∧
      (π.steps[u].clause).eval τ = false ∧
      A (restrictProjAssign g τ (plainClosure (linSysSpan (π.steps[u].clause.map LinLit.neg))))
  have hthm40 : Sol₀.card ≤ 2 ^ ((ℓ - 1) * c) * Good.card :=
    ei25_theorem40_random_walk hg hlift hA_closed hA_nofals D π u₀ hu₀ σ₀
      hdom₀_eq hσ₀_sat hσ₀_ρ₀ (t - r) hbud
  have hSol₀_ne : Sol₀.Nonempty := ⟨σ₀, (mem_solSet_iff Φ₀ σ₀ σ₀).mpr ⟨hσ₀_sat, fun _ _ => rfl⟩⟩
  have hSol₀_pos : 0 < Sol₀.card := Finset.card_pos.mpr hSol₀_ne
  -- Collect all reached step indices `S : Finset (Fin π.steps.length)` and apply `Lemma 38` to each!
  let S : Finset (Fin π.steps.length) := Finset.univ.filter fun u =>
    HasResolvePath π u₀ u.val (t - r) ∧ IsAGood g A π.steps[u.val].clause
  have hGood_cover : Good.card ≤
      ∑ u ∈ S, (Sol₀.filter fun τ => linSysSat (π.steps[u.val].clause.map LinLit.neg) τ).card := by
    refine le_trans (Finset.card_le_card (t := S.biUnion fun u =>
        Sol₀.filter fun τ => linSysSat (π.steps[u.val].clause.map LinLit.neg) τ) ?_) Finset.card_biUnion_le
    intro τ hτ
    obtain ⟨hτSol, hu_lt, hpath, hcl_f, hA_u⟩ := Finset.mem_filter.mp hτ
    let u : Fin π.steps.length := ⟨dagResXorWalk π (t - r) u₀ τ, hu_lt⟩
    have hsat_u : linSysSat (π.steps[u.val].clause.map LinLit.neg) τ := by
      intro e he
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp he
      have hlf : l.eval τ = false := by
        cases hle : l.eval τ with
        | false => rfl
        | true =>
            have : (π.steps[u.val].clause).eval τ = true := List.any_eq_true.mpr ⟨l, hl, hle⟩
            rw [hcl_f] at this; cases this
      rw [LinLit.eval_neg, hlf]; rfl
    have hu_S : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hpath, ⟨τ, hsat_u, hA_u⟩⟩
    exact Finset.mem_biUnion.mpr ⟨u, hu_S, Finset.mem_filter.mpr ⟨hτSol, hsat_u⟩⟩
  have hper_u : ∀ u ∈ S,
      2 ^ (c * ℓ) * (Sol₀.filter fun τ => linSysSat (π.steps[u.val].clause.map LinLit.neg) τ).card ≤
        Sol₀.card := by
    intro u hu
    obtain ⟨hpath, hgood_u⟩ := (Finset.mem_filter.mp hu).2
    have hbig := hstep_big u.val u.isLt hpath hgood_u
    have hlem38 := ei25_lemma38_amortized_closure_prob Φ₀ (π.steps[u.val].clause.map LinLit.neg) σ₀ hSol₀_ne
    have hr_le' : (amortizedClosure (linSysSpan Φ₀)).card ≤ r := hr_le
    have hexp : (amortizedClosure (linSysSpan Φ₀)).card + c * ℓ ≤
        (amortizedClosure (linSysSpan (π.steps[u.val].clause.map LinLit.neg))).card := by omega
    have hpow : 2 ^ (amortizedClosure (linSysSpan Φ₀)).card * 2 ^ (c * ℓ) ≤
        2 ^ (amortizedClosure (linSysSpan (π.steps[u.val].clause.map LinLit.neg))).card := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) hexp
    have hmul : 2 ^ (amortizedClosure (linSysSpan Φ₀)).card *
        (2 ^ (c * ℓ) * (Sol₀.filter fun τ => linSysSat (π.steps[u.val].clause.map LinLit.neg) τ).card) ≤
        2 ^ (amortizedClosure (linSysSpan Φ₀)).card * Sol₀.card :=
      le_trans (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ hpow) hlem38
    exact Nat.le_of_mul_le_mul_left hmul (Nat.pos_of_ne_zero (pow_ne_zero _ (by decide)))
  have hS_le : S.card ≤ π.size := by
    have := Finset.card_le_univ S
    simpa [DAGResXorProof.size] using this
  have h2cl_Good : 2 ^ (c * ℓ) * Good.card ≤ π.size * Sol₀.card := by
    calc 2 ^ (c * ℓ) * Good.card
      ≤ 2 ^ (c * ℓ) * ∑ u ∈ S,
          (Sol₀.filter fun τ => linSysSat (π.steps[u.val].clause.map LinLit.neg) τ).card :=
        Nat.mul_le_mul_left _ hGood_cover
      _ = ∑ u ∈ S, 2 ^ (c * ℓ) *
          (Sol₀.filter fun τ => linSysSat (π.steps[u.val].clause.map LinLit.neg) τ).card :=
        Finset.mul_sum _ _ _
      _ ≤ ∑ _u ∈ S, Sol₀.card := Finset.sum_le_sum fun u hu => hper_u u hu
      _ = S.card * Sol₀.card := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ π.size * Sol₀.card := Nat.mul_le_mul_right _ hS_le
  have hℓ_pos : 1 ≤ ℓ := by have := hg.1; omega
  have hexp_eq : c * ℓ = (ℓ - 1) * c + c := by
    have : ℓ = (ℓ - 1) + 1 := by omega
    conv_lhs => rw [this]
    ring
  have hfinal : (2 ^ ((ℓ - 1) * c) * Sol₀.card) * 2 ^ c ≤ (2 ^ ((ℓ - 1) * c) * Sol₀.card) * π.size := by
    calc (2 ^ ((ℓ - 1) * c) * Sol₀.card) * 2 ^ c
      = 2 ^ (c * ℓ) * Sol₀.card := by rw [hexp_eq, pow_add]; ring
      _ ≤ 2 ^ (c * ℓ) * (2 ^ ((ℓ - 1) * c) * Good.card) := Nat.mul_le_mul_left _ hthm40
      _ = 2 ^ ((ℓ - 1) * c) * (2 ^ (c * ℓ) * Good.card) := by ring
      _ ≤ 2 ^ ((ℓ - 1) * c) * (π.size * Sol₀.card) := Nat.mul_le_mul_left _ h2cl_Good
      _ = (2 ^ ((ℓ - 1) * c) * Sol₀.card) * π.size := by ring
  have hpos_fac : 0 < 2 ^ ((ℓ - 1) * c) * Sol₀.card :=
    Nat.mul_pos (Nat.pos_of_ne_zero (pow_ne_zero _ (by decide))) hSol₀_pos
  exact Nat.le_of_mul_le_mul_left hfinal hpos_fac

/-- **Theorem 41 (*CCC '25* §5.3; Size–Depth Tradeoff for General DAG `Res(⊕)`):**
Let `g : (Fin ℓ → Bool) → Bool` be a `2`-stifling gadget, `φ : CNF m`, `F_lift` satisfy `hlift`,
`A` be a restriction-closed family of partial assignments containing `emptyAssign m` and falsifying
no clause of `φ`, and suppose from every `ρ ∈ A` with `|ρ| < t` Delayer has a linearly-described
strategy earning `t - |ρ|` white coins while paying at most `c` black coins. Then every
`DAGResXorProof F_lift` satisfies either **`2 ^ c ≤ π.size`** or
**`t ^ 2 ≤ 4 * c * ℓ * dagResXorDepth π`**. -/
theorem ei25_theorem41_dagResXor_size_depth_tradeoff {m ℓ t c : Nat}
    {g : (Fin ℓ → Bool) → Bool} (hg : IsTwoStifling g)
    {φ : CNF m} {F_lift : CNF (m * ℓ)}
    (hlift : ∀ Dcl ∈ F_lift, ∃ C ∈ φ, ∀ τ : F2Vec (m * ℓ),
      C.eval (projGadget g τ) = true → Dcl.eval τ = true)
    {A : PartialAssign m → Prop}
    (hA_empty : A (emptyAssign m))
    (hA_closed : ∀ ρ' ρ, partialSub ρ' ρ → A ρ → A ρ')
    (hA_nofals : ∀ ρ, A ρ → ∀ C ∈ φ, ¬ partialFalsifiesClause ρ C)
    (hDelayer : ∀ ρ : PartialAssign m, A ρ → partialDomSize ρ < t →
      Nonempty (LinearlyDescribedDelayer A ρ (t - partialDomSize ρ) c))
    (π : DAGResXorProof F_lift) :
    2 ^ c ≤ π.size ∨ t ^ 2 ≤ 4 * c * ℓ * dagResXorDepth π := by
  by_cases hsz : 2 ^ c ≤ π.size
  · exact Or.inl hsz
  · right
    by_cases ht0 : t = 0
    · subst ht0; simp
    have hsz_pos : 1 ≤ π.size := by
      dsimp only [DAGResXorProof.size]
      exact List.length_pos_of_ne_nil π.nonempty
    have hc_pos : 1 ≤ c := by
      by_contra h0
      have hc0 : c = 0 := by omega
      subst hc0; simp at hsz; omega
    have hℓ_pos : 1 ≤ ℓ := by have := hg.1; omega
    let M := c * ℓ
    have hM_pos : 1 ≤ M := Nat.mul_pos hc_pos hℓ_pos
    let K := t / (2 * M) + 1
    -- Construct the chain of `K` `A`-good clauses by iterating contrapositive of `Claim 42`!
    have hchain : ∀ j : Nat, j ≤ K →
        ∃ (u : Nat) (hu : u < π.steps.length),
          IsAGood g A π.steps[u].clause ∧
          (amortizedClosure (linSysSpan (π.steps[u].clause.map LinLit.neg))).card ≤ j * M ∧
          HasResolvePath π (π.steps.length - 1) u (∑ i ∈ Finset.range j, (t - i * M)) := by
      intro j
      induction j with
      | zero =>
          intro _
          have hu0 : π.steps.length - 1 < π.steps.length := by
            have := List.length_pos_of_ne_nil π.nonempty; omega
          have hnil : π.steps[π.steps.length - 1].clause = [] := by
            have h := π.last_nil
            rwa [List.getLast_eq_getElem] at h
          have hspan0 : linSysSpan (π.steps[π.steps.length - 1].clause.map LinLit.neg) = ⊥ := by
            rw [hnil, List.map_nil, linSysSpan]
            apply le_antisymm
            · rw [Submodule.span_le]; rintro _ ⟨⟨_, h⟩, _⟩; cases h
            · exact bot_le
          have ham0 : amortizedClosure (⊥ : Submodule (ZMod 2) (LinForm m ℓ)) = ∅ := by
            have hle := ei25_lemma19_amortizedClosure_size_bound (⊥ : Submodule (ZMod 2) (LinForm m ℓ))
            rw [finrank_bot] at hle
            exact Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hle)
          have hpl0 : plainClosure (⊥ : Submodule (ZMod 2) (LinForm m ℓ)) = ∅ :=
            Finset.subset_empty.mp (ham0 ▸ ei25_lemma26_plain_subset_amortized ⊥)
          refine ⟨π.steps.length - 1, hu0, ⟨f2Zero (m * ℓ), ?_, ?_⟩, ?_, .refl _ hu0⟩
          · rw [hnil]; intro e he; cases he
          · rw [hspan0, hpl0]
            have heq : restrictProjAssign g (f2Zero (m * ℓ)) ∅ = emptyAssign m := by
              funext i; simp [restrictProjAssign, emptyAssign]
            rwa [heq]
          · rw [hspan0, ham0]; simp
      | succ j ih =>
          intro hjK
          obtain ⟨u, hu, hgood_u, hcard_u, hpath_u⟩ := ih (by omega)
          have hj_le : j ≤ t / (2 * M) := by dsimp only [K] at hjK; omega
          have hjM_le : 2 * (j * M) ≤ t := by
            have h1 := Nat.mul_le_mul_left (2 * M) hj_le
            have h2 := Nat.mul_div_le t (2 * M)
            calc 2 * (j * M) = 2 * M * j := by ring
              _ ≤ 2 * M * (t / (2 * M)) := h1
              _ ≤ t := h2
          have hjM_lt : j * M < t := by omega
          have hex_next : ∃ (u' : Nat) (hu' : u' < π.steps.length),
              HasResolvePath π u u' (t - j * M) ∧
              IsAGood g A π.steps[u'].clause ∧
              (amortizedClosure (linSysSpan (π.steps[u'].clause.map LinLit.neg))).card ≤
                (j + 1) * M := by
            by_contra hall
            push Not at hall
            have hbig := ei25_claim42_good_step hg hlift hA_closed hA_nofals hDelayer π u hu
              hgood_u hcard_u hjM_lt (fun u' hu' hp' hg' => by
                have hgt := hall u' hu' hp' hg'
                have : j * M + c * ℓ = (j + 1) * M := by dsimp only [M]; ring
                omega)
            exact hsz hbig
          obtain ⟨u', hu', hp', hg', hcard'⟩ := hex_next
          refine ⟨u', hu', hg', hcard', ?_⟩
          rw [Finset.sum_range_succ]
          exact hpath_u.trans hp'
    obtain ⟨uK, _, _, _, hpathK⟩ := hchain K (le_refl K)
    have hdepth_ge : ∑ i ∈ Finset.range K, (t - i * M) ≤ dagResXorDepth π := by
      have h1 := hasResolvePath_le_stepDepth hpathK
      dsimp only [dagResXorDepth]; omega
    have h2sum : K * t ≤ 2 * ∑ i ∈ Finset.range K, (t - i * M) := by
      rw [Finset.mul_sum]
      calc K * t = ∑ _i ∈ Finset.range K, t := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
        _ ≤ ∑ i ∈ Finset.range K, 2 * (t - i * M) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hiK : i < K := Finset.mem_range.mp hi
            have hi_le : i ≤ t / (2 * M) := by dsimp only [K] at hiK; omega
            have h1 := Nat.mul_le_mul_left (2 * M) hi_le
            have h2 := Nat.mul_div_le t (2 * M)
            have h3 : 2 * (i * M) ≤ t := by
              calc 2 * (i * M) = 2 * M * i := by ring
                _ ≤ 2 * M * (t / (2 * M)) := h1
                _ ≤ t := h2
            omega
    have h2MK : t ≤ 2 * M * K := by
      dsimp only [K]
      rw [Nat.mul_add, Nat.mul_one]
      have h := Nat.div_add_mod t (2 * M)
      have hlt := Nat.mod_lt t (by omega : 0 < 2 * M)
      omega
    calc t ^ 2 = t * t := by ring
      _ ≤ (2 * M * K) * t := Nat.mul_le_mul_right t h2MK
      _ = 2 * M * (K * t) := by ring
      _ ≤ 2 * M * (2 * ∑ i ∈ Finset.range K, (t - i * M)) := Nat.mul_le_mul_left _ h2sum
      _ = 4 * c * ℓ * ∑ i ∈ Finset.range K, (t - i * M) := by dsimp only [M]; ring
      _ ≤ 4 * c * ℓ * dagResXorDepth π := Nat.mul_le_mul_left _ hdepth_ge

/-! ### Tseitin Linearly-Described Delayer Strategy & `Corollary 43` -/

/-- Congruence lemma for `xorList`: two Boolean functions agreeing on all elements of a list `L`
produce equal XOR sums. -/
theorem xorList_congr {α : Type} (f g : α → Bool) (L : List α)
    (h : ∀ x ∈ L, f x = g x) : xorList f L = xorList g L := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
      simp only [xorList, h x List.mem_cons_self,
        ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

/-- Reachability between vertices `u, v` of `G` using only edges outside deleted set `del`. -/
def tseitinReach (G : TseitinGraph) (del : Finset (Fin G.numE)) (u v : Fin G.numV) : Prop :=
  Relation.ReflTransGen
    (fun a b : Fin G.numV =>
      ∃ e : Fin G.numE, e ∉ del ∧ (G.endpoints e = (a, b) ∨ G.endpoints e = (b, a))) u v

/-- Symmetry of `tseitinReach`. -/
theorem tseitinReach_symm {G : TseitinGraph} {del : Finset (Fin G.numE)} {u v : Fin G.numV}
    (h : tseitinReach G del u v) : tseitinReach G del v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
      obtain ⟨e, he, hdir⟩ := hstep
      exact Relation.ReflTransGen.head ⟨e, he, hdir.symm⟩ ih

/-- Monotonicity of `tseitinReach` when fewer edges are deleted. -/
theorem tseitinReach_mono {G : TseitinGraph} {del₁ del₂ : Finset (Fin G.numE)}
    (hsub : del₁ ⊆ del₂) {u v : Fin G.numV} (h : tseitinReach G del₂ u v) :
    tseitinReach G del₁ u v := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
      obtain ⟨e, he, hdir⟩ := hstep
      exact Relation.ReflTransGen.tail ih ⟨e, fun hm => he (hsub hm), hdir⟩

/-- Connected component of vertex `u` in `G \ del`. -/
noncomputable def tseitinComp (G : TseitinGraph) (del : Finset (Fin G.numE)) (u : Fin G.numV) :
    Finset (Fin G.numV) := by
  classical
  exact Finset.univ.filter fun v => tseitinReach G del u v

/-- Number of connected components of `G \ del`. -/
noncomputable def tseitinNumComps (G : TseitinGraph) (del : Finset (Fin G.numE)) : Nat := by
  classical
  exact (Finset.univ.image (tseitinComp G del)).card

/-- Trivial vertex-count ceiling on connected components: `tseitinNumComps G del ≤ G.numV`. -/
theorem tseitinNumComps_le_numV (G : TseitinGraph) (del : Finset (Fin G.numE)) :
    tseitinNumComps G del ≤ G.numV := by
  classical
  dsimp only [tseitinNumComps]
  exact (Finset.card_image_le).trans (by simp)

/-- Two vertices in the same component have identical `tseitinComp`. -/
theorem tseitinComp_eq_of_reach {G : TseitinGraph} {del : Finset (Fin G.numE)} {u v : Fin G.numV}
    (h : tseitinReach G del u v) : tseitinComp G del u = tseitinComp G del v := by
  classical
  ext x
  simp only [tseitinComp, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun hux => (tseitinReach_symm h).trans hux, fun hvx => h.trans hvx⟩

/-- Deleting an edge `e` never decreases `tseitinNumComps`, and strictly increases it when `e`
is a bridge (i.e., `¬ tseitinReach G (insert e del) u v`). -/
theorem tseitinNumComps_insert_edge (G : TseitinGraph) (del : Finset (Fin G.numE))
    (e : Fin G.numE) (he : e ∉ del) :
    tseitinNumComps G del ≤ tseitinNumComps G (insert e del) ∧
    (¬ tseitinReach G (insert e del) (G.endpoints e).1 (G.endpoints e).2 →
      tseitinNumComps G del + 1 ≤ tseitinNumComps G (insert e del)) := by
  classical
  let C_old := Finset.univ.image (tseitinComp G del)
  let C_new := Finset.univ.image (tseitinComp G (insert e del))
  have hsub_comp : ∀ w : Fin G.numV, tseitinComp G (insert e del) w ⊆ tseitinComp G del w := by
    intro w x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      tseitinReach_mono (Finset.subset_insert e del) (Finset.mem_filter.mp hx).2⟩
  -- Map each old component `K ∈ C_old` to the new component of a chosen representative `w ∈ K`.
  have hrep_ex : ∀ K ∈ C_old, ∃ w : Fin G.numV, tseitinComp G del w = K := fun K hK => by
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hK; exact ⟨w, rfl⟩
  let u := (G.endpoints e).1
  let v := (G.endpoints e).2
  have huv_old : tseitinReach G del u v :=
    Relation.ReflTransGen.single ⟨e, he, Or.inl rfl⟩
  have hrep_spec : ∀ K ∈ C_old, ∃ w : Fin G.numV,
      tseitinComp G del w = K ∧ (K = tseitinComp G del u → w = u) := by
    intro K hK
    by_cases hKu : K = tseitinComp G del u
    · exact ⟨u, hKu.symm, fun _ => rfl⟩
    · obtain ⟨w, hw⟩ := hrep_ex K hK
      exact ⟨w, hw, fun h => absurd h hKu⟩
  choose rep hrep_eq hrep_u using hrep_spec
  -- Inject `C_old` into `C_new` via `K ↦ tseitinComp G (insert e del) (rep K hK)`.
  let f : Finset (Fin G.numV) → Finset (Fin G.numV) := fun K =>
    if hK : K ∈ C_old then tseitinComp G (insert e del) (rep K hK) else ∅
  have hf_mem : ∀ K ∈ C_old, f K ∈ C_new := fun K hK => by
    dsimp only [f]; rw [dite_eq_left_of_eq_true (eq_true hK)]
    exact Finset.mem_image.mpr ⟨rep K hK, Finset.mem_univ _, rfl⟩
  have hf_inj : Set.InjOn f C_old := by
    intro K₁ hK₁ K₂ hK₂ hEq
    have hK₁' : K₁ ∈ C_old := hK₁
    have hK₂' : K₂ ∈ C_old := hK₂
    dsimp only [f] at hEq
    simp only [hK₁', hK₂', ↓reduceDIte] at hEq
    have hmem : rep K₁ hK₁ ∈ tseitinComp G (insert e del) (rep K₂ hK₂) := by
      rw [← hEq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
    have hr : tseitinReach G del (rep K₂ hK₂) (rep K₁ hK₁) :=
      tseitinReach_mono (Finset.subset_insert e del) (Finset.mem_filter.mp hmem).2
    rw [← hrep_eq K₁ hK₁, ← hrep_eq K₂ hK₂]
    exact (tseitinComp_eq_of_reach hr).symm
  have hle : C_old.card ≤ C_new.card := Finset.card_le_card_of_injOn f hf_mem hf_inj
  refine ⟨hle, fun hbridge => ?_⟩
  -- `tseitinComp G (insert e del) v ∈ C_new` is NOT in `C_old.image f`!
  let Kv := tseitinComp G (insert e del) v
  have hKv_new : Kv ∈ C_new := Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩
  have hKv_not : Kv ∉ C_old.image f := by
    intro hmem
    obtain ⟨K, hK, hEq⟩ := Finset.mem_image.mp hmem
    dsimp only [f] at hEq
    rw [dite_eq_left_of_eq_true (eq_true hK)] at hEq
    have hv_in : v ∈ tseitinComp G (insert e del) (rep K hK) := by
      rw [hEq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
    have hr_old : tseitinReach G del (rep K hK) v :=
      tseitinReach_mono (Finset.subset_insert e del) (Finset.mem_filter.mp hv_in).2
    have hK_eq_u : K = tseitinComp G del u := by
      rw [← hrep_eq K hK]
      exact tseitinComp_eq_of_reach (hr_old.trans (tseitinReach_symm huv_old))
    have hru : rep K hK = u := hrep_u K hK hK_eq_u
    rw [hru] at hv_in
    exact hbridge (Finset.mem_filter.mp hv_in).2
  have hcard_img : (C_old.image f).card = C_old.card :=
    Finset.card_image_of_injOn hf_inj
  have hsub_img : insert Kv (C_old.image f) ⊆ C_new := by
    intro X hX
    rcases Finset.mem_insert.mp hX with rfl | hX'
    · exact hKv_new
    · obtain ⟨K, hK, rfl⟩ := Finset.mem_image.mp hX'
      exact hf_mem K hK
  have hlt := Finset.card_le_card hsub_img
  rw [Finset.card_insert_of_notMem hKv_not, hcard_img] at hlt
  exact hlt

/-- **Cheeger Giant-Component Lemma:**
If every vertex subset `S` with `n / 4 < |S| ≤ 3 * n / 4` has `t < (cutEdges G S.toList).length`,
and `del.card ≤ t`, then `G \ del` contains a connected component of size `> n / 2` (`n = G.numV ≥ 2`). -/
theorem tseitin_exists_giant_component (G : TseitinGraph) (t : Nat) (hn : 2 ≤ G.numV)
    (hcut : ∀ S : Finset (Fin G.numV), G.numV / 4 < S.card → S.card ≤ 3 * G.numV / 4 →
      t < (cutEdges G S.toList).length)
    (del : Finset (Fin G.numE)) (hdel : del.card ≤ t) :
    ∃ u : Fin G.numV, G.numV / 2 < (tseitinComp G del u).card := by
  classical
  by_contra hno
  push Not at hno
  let comps : List (Finset (Fin G.numV)) := (Finset.univ.image (tseitinComp G del)).toList
  have hnd : comps.Nodup := Finset.nodup_toList _
  let pref : Nat → Finset (Fin G.numV) := fun j => (comps.take j).foldr (· ∪ ·) ∅
  have hpref_full : pref comps.length = Finset.univ := by
    ext x
    simp only [Finset.mem_univ, iff_true, pref, List.take_length]
    have hx_mem : tseitinComp G del x ∈ comps :=
      Finset.mem_toList.mpr (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩)
    have hfold : ∀ (L : List (Finset (Fin G.numV))) (K : Finset (Fin G.numV)),
        K ∈ L → x ∈ K → x ∈ L.foldr (· ∪ ·) ∅ := by
      intro L K hKL hxK
      induction L with
      | nil => cases hKL
      | cons A As ih =>
          rcases List.mem_cons.mp hKL with rfl | hmem
          · exact Finset.mem_union_left _ hxK
          · exact Finset.mem_union_right _ (ih hmem)
    exact hfold comps (tseitinComp G del x) hx_mem
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩)
  have hex_big : ∃ j : Nat, G.numV / 4 < (pref j).card := by
    refine ⟨comps.length, ?_⟩
    rw [hpref_full, Finset.card_univ, Fintype.card_fin]; omega
  let j := Nat.find hex_big
  have hj_big : G.numV / 4 < (pref j).card := Nat.find_spec hex_big
  have hj_pos : 0 < j := by
    by_contra h0
    have hj0 : j = 0 := by omega
    rw [hj0] at hj_big
    simp [pref] at hj_big
  have hj_le_len : j ≤ comps.length := by
    by_contra hgt
    have hprev : pref (j - 1) = pref j := by
      dsimp only [pref]; rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
    exact Nat.find_min hex_big (by omega : j - 1 < j) (hprev ▸ hj_big)
  have hprev_le : (pref (j - 1)).card ≤ G.numV / 4 :=
    not_lt.mp (Nat.find_min hex_big (by omega : j - 1 < j))
  -- Show `pref j = pref (j - 1) ∪ comps[j - 1]`, so `(pref j).card ≤ 3 * G.numV / 4`!
  have hstep_union : pref j = comps[j - 1]'(by omega) ∪ pref (j - 1) := by
    dsimp only [pref]
    have htake : comps.take j = comps.take (j - 1) ++ [comps[j - 1]'(by omega)] := by
      have := List.take_succ_eq_append_getElem (l := comps) (i := j - 1) (by omega)
      have hj1 : j - 1 + 1 = j := by omega
      rwa [hj1] at this
    rw [htake, List.foldr_append]
    have hfold_comm : ∀ (L : List (Finset (Fin G.numV))) (A : Finset (Fin G.numV)),
        L.foldr (· ∪ ·) A = A ∪ L.foldr (· ∪ ·) ∅ := by
      intro L A
      induction L with
      | nil => simp
      | cons B Bs ih =>
          simp only [List.foldr_cons, ih]
          ext y; simp [or_left_comm]
    dsimp only [List.foldr]
    rw [Finset.union_empty, hfold_comm]
  have hcomp_le : (comps[j - 1]'(by omega)).card ≤ G.numV / 2 := by
    have hmem : comps[j - 1]'(by omega) ∈ Finset.univ.image (tseitinComp G del) :=
      Finset.mem_toList.mp (List.getElem_mem _)
    obtain ⟨w, _, hw⟩ := Finset.mem_image.mp hmem
    rw [← hw]; exact hno w
  have hj_upper : (pref j).card ≤ 3 * G.numV / 4 := by
    have h1 := Finset.card_union_le (comps[j - 1]'(by omega)) (pref (j - 1))
    rw [← hstep_union] at h1
    omega
  -- Every cut edge of `pref j` MUST lie in `del` (since `pref j` is a union of components of `G \ del`)!
  have hpref_closed : ∀ a ∈ pref j, ∀ b : Fin G.numV, tseitinReach G del a b → b ∈ pref j := by
    intro a ha b hab
    have hfold_mem : ∀ (L : List (Finset (Fin G.numV))),
        (∀ K ∈ L, ∃ w, K = tseitinComp G del w) →
        ∀ x ∈ L.foldr (· ∪ ·) ∅, ∀ y, tseitinReach G del x y → y ∈ L.foldr (· ∪ ·) ∅ := by
      intro L hL x hx y hxy
      induction L with
      | nil => simp at hx
      | cons A As ih =>
          rcases Finset.mem_union.mp hx with hxA | hxAs
          · obtain ⟨w, rfl⟩ := hL A List.mem_cons_self
            have hwx := (Finset.mem_filter.mp hxA).2
            exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwx.trans hxy⟩)
          · exact Finset.mem_union_right _
              (ih (fun K hK => hL K (List.mem_cons_of_mem _ hK)) hxAs)
    refine hfold_mem (comps.take j) (fun K hK => ?_) a ha b hab
    have hKm := Finset.mem_toList.mp (List.mem_of_mem_take hK)
    obtain ⟨w, _, hw⟩ := Finset.mem_image.mp hKm
    exact ⟨w, hw.symm⟩
  have hcut_sub : (cutEdges G (pref j).toList).toFinset ⊆ del := by
    intro e he
    have hf := (List.mem_filter.mp (List.mem_toFinset.mp he)).2
    by_contra hnot
    have h12 : tseitinReach G del (G.endpoints e).1 (G.endpoints e).2 :=
      Relation.ReflTransGen.single ⟨e, hnot, Or.inl rfl⟩
    have hmemB : ∀ v : Fin G.numV, memBool v (pref j).toList = true ↔ v ∈ pref j := fun v => by
      unfold memBool; simp
    by_cases h1 : (G.endpoints e).1 ∈ pref j
    · have h2 : (G.endpoints e).2 ∈ pref j := hpref_closed _ h1 _ h12
      rw [(hmemB _).mpr h1, (hmemB _).mpr h2] at hf; cases hf
    · have h2 : (G.endpoints e).2 ∉ pref j := fun h2 => h1 (hpref_closed _ h2 _ (tseitinReach_symm h12))
      have hm1 : memBool (G.endpoints e).1 (pref j).toList = false :=
        Bool.eq_false_iff.mpr fun h => h1 ((hmemB _).mp h)
      have hm2 : memBool (G.endpoints e).2 (pref j).toList = false :=
        Bool.eq_false_iff.mpr fun h => h2 ((hmemB _).mp h)
      rw [hm1, hm2] at hf; cases hf
  have hcut_le : (cutEdges G (pref j).toList).length ≤ t := by
    have hnd_cut : (cutEdges G (pref j).toList).Nodup := (List.nodup_finRange _).filter _
    rw [← List.toFinset_card_of_nodup hnd_cut]
    exact (Finset.card_le_card hcut_sub).trans hdel
  have hcut_gt := hcut (pref j) hj_big hj_upper
  omega

/-- Safe family `A_tseitin G χ ρ`: every connected component of `G \ Dom(ρ)` of size `≤ n / 2`
has even restricted charge (`xorList (restrictCharge G χ ρ) K.toList = false`). -/
def A_tseitin (G : TseitinGraph) (χ : Fin G.numV → Bool) (ρ : PartialAssign G.numE) : Prop := by
  classical
  let del : Finset (Fin G.numE) := Finset.univ.filter fun e => (ρ e).isSome
  exact ∀ u : Fin G.numV, (tseitinComp G del u).card ≤ G.numV / 2 →
    xorList (restrictCharge G χ ρ) (tseitinComp G del u).toList = false

/-- Key parity identity: for any vertex set `S`, `xorList (restrictCharge G χ ρ) S.toList` equals
`xor (xorList χ S.toList) (xorList (fixedValue ρ) (cutEdges G S.toList))`. -/
theorem xorList_restrictCharge_eq_cut (G : TseitinGraph) (χ : Fin G.numV → Bool)
    (ρ : PartialAssign G.numE) (S : Finset (Fin G.numV)) :
    xorList (restrictCharge G χ ρ) S.toList =
      xor (xorList χ S.toList) (xorList (fixedValue ρ) (cutEdges G S.toList)) := by
  have hxor_split : ∀ (f g : Fin G.numV → Bool) (L : List (Fin G.numV)),
      xorList (fun v => xor (f v) (g v)) L = xor (xorList f L) (xorList g L) := by
    intro f g L
    induction L with
    | nil => rfl
    | cons x xs ih =>
        simp only [xorList, ih]
        cases f x <;> cases g x <;> cases xorList f xs <;> cases xorList g xs <;> rfl
  unfold restrictCharge
  rw [hxor_split χ (fun v => parityAt G v (fixedValue ρ)) S.toList,
    xor_parityAt_eq_cutEdges G S.toList (Finset.nodup_toList S) (fixedValue ρ)]

/-- `A_tseitin G χ` is closed under sub-assignments `ρ' ⊆ ρ`! -/
theorem A_tseitin_closed (G : TseitinGraph) (χ : Fin G.numV → Bool) :
    ∀ ρ' ρ : PartialAssign G.numE, partialSub ρ' ρ → A_tseitin G χ ρ → A_tseitin G χ ρ' := by
  classical
  intro ρ' ρ hsub hA u hu_le
  let del' : Finset (Fin G.numE) := Finset.univ.filter fun e => (ρ' e).isSome
  let del : Finset (Fin G.numE) := Finset.univ.filter fun e => (ρ e).isSome
  have hdel_sub : del' ⊆ del := by
    intro e he
    have hs := (Finset.mem_filter.mp he).2
    cases h : ρ' e with
    | none => rw [h] at hs; cases hs
    | some b => exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hsub e b h]; rfl⟩
  let K' := tseitinComp G del' u
  -- Every cut edge of `K'` lies in `del'`, where `fixedValue ρ'` agrees with `fixedValue ρ`!
  have hcut_agree : ∀ e ∈ cutEdges G K'.toList, fixedValue ρ' e = fixedValue ρ e := by
    intro e he
    have hf := (List.mem_filter.mp he).2
    have he_del' : e ∈ del' := by
      by_contra hnot
      have h12 : tseitinReach G del' (G.endpoints e).1 (G.endpoints e).2 :=
        Relation.ReflTransGen.single ⟨e, hnot, Or.inl rfl⟩
      have hmemB : ∀ v : Fin G.numV, memBool v K'.toList = true ↔ v ∈ K' := fun v => by
        unfold memBool; simp
      by_cases h1 : (G.endpoints e).1 ∈ K'
      · have h2 : (G.endpoints e).2 ∈ K' :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h1).2.trans h12⟩
        rw [(hmemB _).mpr h1, (hmemB _).mpr h2] at hf; cases hf
      · have h2 : (G.endpoints e).2 ∉ K' := fun h2 => h1
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h2).2.trans (tseitinReach_symm h12)⟩)
        have hm1 : memBool (G.endpoints e).1 K'.toList = false :=
          Bool.eq_false_iff.mpr fun h => h1 ((hmemB _).mp h)
        have hm2 : memBool (G.endpoints e).2 K'.toList = false :=
          Bool.eq_false_iff.mpr fun h => h2 ((hmemB _).mp h)
        rw [hm1, hm2] at hf; cases hf
    have hs := (Finset.mem_filter.mp he_del').2
    cases h : ρ' e with
    | none => rw [h] at hs; cases hs
    | some b => simp [fixedValue, h, hsub e b h]
  have hEq_ρ : xorList (restrictCharge G χ ρ') K'.toList = xorList (restrictCharge G χ ρ) K'.toList := by
    rw [xorList_restrictCharge_eq_cut, xorList_restrictCharge_eq_cut]
    congr 1
    exact xorList_congr _ _ _ hcut_agree
  rw [hEq_ρ]
  -- Partition `K'` into disjoint `del`-components `K_i ⊆ K'`; each has size `≤ n / 2`, so charge `false`!
  let subComps : Finset (Finset (Fin G.numV)) := K'.image (tseitinComp G del)
  have hsub_of : ∀ K ∈ subComps, K ⊆ K' := by
    intro K hK
    obtain ⟨w, hwK', rfl⟩ := Finset.mem_image.mp hK
    intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp hwK').2.trans (tseitinReach_mono hdel_sub (Finset.mem_filter.mp hx).2)⟩
  have hpart_disj : Set.PairwiseDisjoint (subComps : Set (Finset (Fin G.numV))) id := by
    intro K₁ hK₁ K₂ hK₂ hne
    dsimp only [Function.onFun, id]
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨w₁, _, rfl⟩ := Finset.mem_image.mp hK₁
    obtain ⟨w₂, _, rfl⟩ := Finset.mem_image.mp hK₂
    have h12 : tseitinReach G del w₁ w₂ :=
      (Finset.mem_filter.mp hx1).2.trans (tseitinReach_symm (Finset.mem_filter.mp hx2).2)
    exact hne (tseitinComp_eq_of_reach h12)
  have hpart_eq : K' = subComps.biUnion id := by
    ext x
    simp only [Finset.mem_biUnion, id_eq, subComps, Finset.mem_image]
    constructor
    · intro hx
      exact ⟨tseitinComp G del x, ⟨x, hx, rfl⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩⟩
    · rintro ⟨K, ⟨w, hw, rfl⟩, hx⟩
      exact hsub_of (tseitinComp G del w) (Finset.mem_image.mpr ⟨w, hw, rfl⟩) hx
  -- Convert `xorList` to `ZMod 2` sum over `K'` so `Finset.sum_biUnion` kills it in 4 lines!
  have hxor_zmod : ∀ (f : Fin G.numV → Bool) (S : Finset (Fin G.numV)),
      boolToZMod2 (xorList f S.toList) = ∑ x ∈ S, boolToZMod2 (f x) := by
    intro f S
    have haux : ∀ L : List (Fin G.numV), L.Nodup →
        boolToZMod2 (xorList f L) = ∑ x ∈ L.toFinset, boolToZMod2 (f x) := by
      intro L hnd
      induction L with
      | nil => simp [xorList, boolToZMod2]
      | cons x xs ih =>
          obtain ⟨hx_not, hxs_nd⟩ := List.nodup_cons.mp hnd
          rw [xorList, boolToZMod2_xor, ih hxs_nd, List.toFinset_cons,
            Finset.sum_insert (by simpa using hx_not)]
    have h := haux S.toList (Finset.nodup_toList S)
    simpa using h
  have hzero_z : boolToZMod2 (xorList (restrictCharge G χ ρ) K'.toList) = 0 := by
    rw [hxor_zmod, hpart_eq, Finset.sum_biUnion hpart_disj]
    refine Finset.sum_eq_zero fun K hK => ?_
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hK
    have hcard_w : (tseitinComp G del w).card ≤ G.numV / 2 :=
      (Finset.card_le_card (hsub_of _ (Finset.mem_image.mpr ⟨w, hw, rfl⟩))).trans hu_le
    dsimp only [id]
    rw [← hxor_zmod]
    have hAw := hA w (by simpa [del] using hcard_w)
    change xorList (restrictCharge G χ ρ) (tseitinComp G del w).toList = false at hAw
    rw [hAw]; rfl
  have h2 := congrArg zmod2ToBool hzero_z
  rw [zmod2ToBool_boolToZMod2] at h2; exact h2

/-- Every clause of `parityClausesAux vs target` mentions every variable `e ∈ vs`. -/
private theorem parityClausesAux_mentions_all {n : Nat} :
    ∀ (vs : List (Fin n)) (target : Bool) (C : Clause n),
      C ∈ parityClausesAux vs target → ∀ e ∈ vs, ∃ s : Bool, (⟨e, s⟩ : Lit n) ∈ C
  | [], target, C, hC, e, he => by cases he
  | v :: vs, target, C, hC, e, he => by
      simp only [parityClausesAux, List.mem_append, List.mem_map] at hC
      rcases List.mem_cons.mp he with rfl | he'
      · rcases hC with ⟨C₀, _, rfl⟩ | ⟨C₀, _, rfl⟩
        · exact ⟨false, List.mem_cons_self⟩
        · exact ⟨true, List.mem_cons_self⟩
      · rcases hC with ⟨C₀, hC₀, rfl⟩ | ⟨C₀, hC₀, rfl⟩
        · obtain ⟨s, hs⟩ := parityClausesAux_mentions_all vs (!target) C₀ hC₀ e he'
          exact ⟨s, List.mem_cons_of_mem _ hs⟩
        · obtain ⟨s, hs⟩ := parityClausesAux_mentions_all vs target C₀ hC₀ e he'
          exact ⟨s, List.mem_cons_of_mem _ hs⟩

/-- No partial assignment in `A_tseitin G χ` falsifies any clause of `tseitinCNF G χ` (`n ≥ 2`). -/
theorem A_tseitin_nofals (G : TseitinGraph) (χ : Fin G.numV → Bool) (hn : 2 ≤ G.numV) :
    ∀ ρ : PartialAssign G.numE, A_tseitin G χ ρ →
      ∀ C ∈ tseitinCNF G χ, ¬ partialFalsifiesClause ρ C := by
  classical
  intro ρ hA C hC hf
  obtain ⟨v, _, hCv⟩ := List.mem_flatMap.mp hC
  let del : Finset (Fin G.numE) := Finset.univ.filter fun e => (ρ e).isSome
  -- Every incident edge of `v` is in `del`, so `tseitinComp G del v = {v}` (size `1 ≤ n / 2`)!
  have hcomp_v : tseitinComp G del v = {v} := by
    ext x
    simp only [tseitinComp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hr
      cases hr using Relation.ReflTransGen.head_induction_on with
      | refl => rfl
      | head hstep _ _ =>
          obtain ⟨e, he_not, hdir⟩ := hstep
          have he_inc : e ∈ incEdges G v := by
            refine List.mem_filter.mpr ⟨List.mem_finRange e, decide_eq_true ?_⟩
            rcases hdir with h1 | h2
            · rw [h1]; simp
            · rw [h2]; simp
          obtain ⟨s, hs⟩ := parityClausesAux_mentions_all (incEdges G v) (χ v) C hCv e he_inc
          have hρe := hf ⟨e, s⟩ hs
          exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ e, by rw [hρe]; rfl⟩) he_not
    · rintro rfl; exact Relation.ReflTransGen.refl
  have hch_even := hA v (by rw [hcomp_v, Finset.card_singleton]; omega)
  rw [hcomp_v] at hch_even
  have htoList : ({v} : Finset (Fin G.numV)).toList = [v] := Finset.toList_singleton v
  rw [htoList] at hch_even
  dsimp only [xorList] at hch_even
  rw [Bool.xor_false] at hch_even
  -- Meanwhile `C.eval (fixedValue ρ) = false`, contradicting `parityAt G v (fixedValue ρ) = χ v`!
  have hC_f : C.eval (fixedValue ρ) = false := by
    cases hce : C.eval (fixedValue ρ) with
    | false => rfl
    | true =>
        obtain ⟨l, hlC, hls⟩ := List.any_eq_true.mp hce
        have hρl := hf l hlC
        dsimp only [Lit.eval, fixedValue] at hls
        rw [hρl, Option.getD_some] at hls
        cases ls : l.sign <;> simp [ls] at hls
  have hpar_eq : parityAt G v (fixedValue ρ) = χ v := by
    dsimp only [restrictCharge] at hch_even
    cases h1 : χ v <;> cases h2 : parityAt G v (fixedValue ρ) <;>
      simp [h1, h2] at hch_even ⊢
  have hall_t := parityClausesAux_eval (incEdges G v) (χ v) (fixedValue ρ)
  have hpar_t : (parityClausesAux (incEdges G v) (χ v)).eval (fixedValue ρ) = true := by
    rw [hall_t]; dsimp only [parityAt] at hpar_eq; rw [hpar_eq]; exact beq_self_eq_true _
  have hCt := (CNF.eval_eq_true_iff _ _).mp hpar_t C hCv
  rw [hC_f] at hCt; cases hCt

/-- **Tseitin Linearly-Described Delayer Strategy (Bridge-Forcing with Trivial `c = n` Ceiling):**
On any odd-charged `TseitinGraph G` (`n = G.numV ≥ 2`) with cut-expansion `hcut` at budget `t`,
from any starting `ρ₀ ∈ A_tseitin G χ` with `|ρ₀| < t`, Delayer has a linearly-described strategy
earning `t - |ρ₀|` white coins while paying at most `n` black coins (without EML or Lemma 5.6!). -/
theorem tseitin_linearly_described_delayer (G : TseitinGraph) (χ : Fin G.numV → Bool)
    (hn : 2 ≤ G.numV) (t : Nat)
    (hcut : ∀ S : Finset (Fin G.numV), G.numV / 4 < S.card → S.card ≤ 3 * G.numV / 4 →
      t < (cutEdges G S.toList).length)
    (ρ₀ : PartialAssign G.numE) (hA₀ : A_tseitin G χ ρ₀) (hdom₀ : partialDomSize ρ₀ < t) :
    Nonempty (LinearlyDescribedDelayer (A_tseitin G χ) ρ₀ (t - partialDomSize ρ₀) G.numV) := by
  classical
  let dom₀ : Finset (Fin G.numE) := Finset.univ.filter fun e => (ρ₀ e).isSome
  have hdom₀_card : dom₀.card = partialDomSize ρ₀ := rfl
  let delOf : List (Fin G.numE) → Finset (Fin G.numE) := fun seen => dom₀ ∪ seen.toFinset
  let isBridge : List (Fin G.numE) → Fin G.numE → Bool := fun seen e =>
    decide (¬ tseitinReach G (insert e (delOf seen)) (G.endpoints e).1 (G.endpoints e).2)
  -- When `e` is a bridge of `G \ delOf seen`, pick whichever of its two new components has size `≤ n/2`.
  let smallSide : List (Fin G.numE) → Fin G.numE → Finset (Fin G.numV) := fun seen e =>
    let K₁ := tseitinComp G (insert e (delOf seen)) (G.endpoints e).1
    if K₁.card ≤ G.numV / 2 then K₁ else tseitinComp G (insert e (delOf seen)) (G.endpoints e).2
  let ruleC : List (Fin G.numE) → Fin G.numE → ZMod 2 := fun seen e =>
    boolToZMod2 (xorList χ (smallSide seen e).toList)
  let ruleW : List (Fin G.numE) → Fin G.numE → Fin G.numE → ZMod 2 := fun seen e e' =>
    if e' ≠ e ∧ e' ∈ cutEdges G (smallSide seen e).toList then 1 else 0
  -- Helper: every `e' ≠ e` in `cutEdges G (smallSide seen e)` belongs to `delOf seen`!
  have hcut_in_del : ∀ seen e e',
      e' ≠ e → e' ∈ cutEdges G (smallSide seen e).toList → e' ∈ delOf seen := by
    intro seen e e' hne he'
    have hf := (List.mem_filter.mp he').2
    let del' := insert e (delOf seen)
    let K := smallSide seen e
    have hK_comp : ∃ w, K = tseitinComp G del' w := by
      dsimp only [K, smallSide]
      split_ifs
      · exact ⟨(G.endpoints e).1, rfl⟩
      · exact ⟨(G.endpoints e).2, rfl⟩
    obtain ⟨w, hKw⟩ := hK_comp
    have he'_del' : e' ∈ del' := by
      by_contra hnot
      have h12 : tseitinReach G del' (G.endpoints e').1 (G.endpoints e').2 :=
        Relation.ReflTransGen.single ⟨e', hnot, Or.inl rfl⟩
      have hmemB : ∀ v : Fin G.numV, memBool v K.toList = true ↔ v ∈ K := fun v => by
        unfold memBool; simp
      by_cases h1 : (G.endpoints e').1 ∈ K
      · have h2 : (G.endpoints e').2 ∈ K := by
          rw [hKw] at h1 ⊢
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h1).2.trans h12⟩
        rw [(hmemB _).mpr h1, (hmemB _).mpr h2] at hf; cases hf
      · have h2 : (G.endpoints e').2 ∉ K := fun h2 => h1 (by
          rw [hKw] at h2 ⊢
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Finset.mem_filter.mp h2).2.trans (tseitinReach_symm h12)⟩)
        have hm1 : memBool (G.endpoints e').1 K.toList = false :=
          Bool.eq_false_iff.mpr fun h => h1 ((hmemB _).mp h)
        have hm2 : memBool (G.endpoints e').2 K.toList = false :=
          Bool.eq_false_iff.mpr fun h => h2 ((hmemB _).mp h)
        rw [hm1, hm2] at hf; cases hf
    exact (Finset.mem_insert.mp he'_del').resolve_left hne
  -- Helper: bridge-count telescoping via `tseitinNumComps_insert_edge` gives `≤ G.numV`!
  have hblack_bd : ∀ θ : List (Fin G.numE), θ.Nodup → (∀ x ∈ θ, x ∉ dom₀) →
      ((List.finRange θ.length).filter fun idx => isBridge (θ.take idx.val) (θ.get idx)).length ≤
        G.numV := by
    intro θ hnd hdisj
    have htele : ∀ (k : Nat) (hk : k ≤ θ.length),
        tseitinNumComps G dom₀ +
          ((List.finRange k).filter fun idx =>
            isBridge (θ.take idx.val) (θ.get ⟨idx.val, by omega⟩)).length ≤
          tseitinNumComps G (dom₀ ∪ (θ.take k).toFinset) := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
          intro hk
          have hprev := ih (by omega)
          let e := θ.get ⟨k, hk⟩
          have he_not : e ∉ dom₀ ∪ (θ.take k).toFinset := by
            intro hm
            rcases Finset.mem_union.mp hm with hd | ht
            · exact hdisj e (List.get_mem _ _) hd
            · obtain ⟨j, hjlt, hjeq⟩ := List.getElem_of_mem (List.mem_toFinset.mp ht)
              rw [List.length_take] at hjlt
              have hjk : j < k := lt_of_lt_of_le hjlt (Nat.min_le_left _ _)
              rw [List.getElem_take] at hjeq
              have heq_idx := (List.nodup_iff_injective_get.mp hnd)
                (show θ.get ⟨j, by omega⟩ = θ.get ⟨k, hk⟩ by simpa [e, List.get_eq_getElem] using hjeq)
              have := congrArg Fin.val heq_idx; dsimp at this; omega
          have htake_succ : dom₀ ∪ (θ.take (k + 1)).toFinset = insert e (dom₀ ∪ (θ.take k).toFinset) := by
            have ht := List.take_succ_eq_append_getElem (l := θ) (i := k) hk
            have hmt : ∀ x, x ∈ θ.take (k + 1) ↔ x ∈ θ.take k ∨ x = e := fun x => by
              rw [ht]; simp only [List.mem_append, List.mem_singleton, e, List.get_eq_getElem]
            ext x
            simp only [Finset.mem_union, Finset.mem_insert, List.mem_toFinset, hmt]
            tauto
          have hstep_cnt : ((List.finRange (k + 1)).filter fun idx =>
              isBridge (θ.take idx.val) (θ.get ⟨idx.val, by omega⟩)).length =
              ((List.finRange k).filter fun idx =>
                isBridge (θ.take idx.val) (θ.get ⟨idx.val, by omega⟩)).length +
              (if isBridge (θ.take k) e = true then 1 else 0) := by
            rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _),
              ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
            let S1 := ((List.finRange (k + 1)).filter fun idx =>
              isBridge (θ.take idx.val) (θ.get ⟨idx.val, by omega⟩)).toFinset
            let S0 := ((List.finRange k).filter fun idx =>
              isBridge (θ.take idx.val) (θ.get ⟨idx.val, by omega⟩)).toFinset
            have hbi : (S1.filter fun idx => idx.val < k).card = S0.card := by
              refine Finset.card_bij (fun idx h => ⟨idx.val, (Finset.mem_filter.mp h).2⟩)
                (fun idx h => by
                  have hf := (List.mem_filter.mp (List.mem_toFinset.mp (Finset.mem_filter.mp h).1)).2
                  exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_finRange _, hf⟩))
                (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
                (fun j hj => by
                  have hf := (List.mem_filter.mp (List.mem_toFinset.mp hj)).2
                  exact ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr
                    ⟨List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_finRange _, hf⟩), j.isLt⟩,
                    Fin.ext rfl⟩)
            have hlast : (S1.filter fun idx => ¬ (idx.val < k)).card =
                if isBridge (θ.take k) e = true then 1 else 0 := by
              by_cases hb : isBridge (θ.take k) e = true
              · simp only [hb, ↓reduceIte]
                have heq : S1.filter (fun idx => ¬ (idx.val < k)) = {⟨k, Nat.lt_succ_self k⟩} := by
                  ext idx
                  simp only [Finset.mem_filter, Finset.mem_singleton, S1, List.mem_toFinset,
                    List.mem_filter, List.mem_finRange, true_and]
                  constructor
                  · rintro ⟨_, hge⟩; have := idx.isLt; apply Fin.ext; change idx.val = k; omega
                  · rintro rfl; exact ⟨hb, lt_irrefl k⟩
                rw [heq, Finset.card_singleton]
              · simp only [hb, Bool.false_eq_true, ↓reduceIte]
                rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
                intro idx hidx
                have hge := (Finset.mem_filter.mp hidx).2
                have := idx.isLt
                have hik : idx.val = k := by omega
                have hf := (List.mem_filter.mp (List.mem_toFinset.mp (Finset.mem_filter.mp hidx).1)).2
                have : isBridge (θ.take k) e = true := by simpa [hik, e] using hf
                exact hb this
            change S1.card = S0.card + _
            rw [← Finset.card_filter_add_card_filter_not (s := S1) (p := fun idx => idx.val < k),
              hbi, hlast]
          rw [htake_succ, hstep_cnt]
          have ⟨hmono, hinc⟩ := tseitinNumComps_insert_edge G (dom₀ ∪ (θ.take k).toFinset) e he_not
          by_cases hb : isBridge (θ.take k) e = true
          · simp only [hb, ↓reduceIte]
            have hbr := of_decide_eq_true hb
            have hinc' := hinc hbr
            omega
          · simp only [hb, Bool.false_eq_true, ↓reduceIte, add_zero]
            omega
    have hfull := htele θ.length (le_refl _)
    have hleV := tseitinNumComps_le_numV G (dom₀ ∪ (θ.take θ.length).toFinset)
    have hlen_eq : ((List.finRange θ.length).filter fun idx =>
        isBridge (θ.take idx.val) (θ.get ⟨idx.val, idx.isLt⟩)).length =
        ((List.finRange θ.length).filter fun idx => isBridge (θ.take idx.val) (θ.get idx)).length := rfl
    rw [hlen_eq] at hfull
    omega
  refine ⟨⟨dom₀, fun i => by simp [dom₀], isBridge, ruleC, ruleW, ?_, fun θ hnd hdisj _ =>
      hblack_bd θ hnd hdisj, ?_⟩⟩
  · intro seen e e' hne0
    dsimp only [ruleW] at hne0
    split_ifs at hne0 with hc
    · exact Finset.mem_union.mp (hcut_in_del seen e e' hc.1 hc.2) |> Or.imp id List.mem_toFinset.mp
    · exact absurd rfl hne0
  · -- Prove `stays_in_A` by induction on prefix length `k ≤ θ.length`!
    intro θ vals hnd hdisj hlen hρ₀ hforced
    have hstep_A : ∀ k : Nat, k ≤ θ.length →
        A_tseitin G χ (fun i => if i ∈ dom₀ ∨ i ∈ θ.take k then some (vals i) else none) := by
      intro k
      induction k with
      | zero =>
          intro _
          have heq : (fun i => if i ∈ dom₀ ∨ i ∈ θ.take 0 then some (vals i) else none) = ρ₀ := by
            funext i
            simp only [List.take_zero, List.not_mem_nil, or_false]
            by_cases hi : i ∈ dom₀
            · simp only [hi, ↓reduceIte]; exact (hρ₀ i hi).symm
            · simp only [hi, ↓reduceIte]
              cases h : ρ₀ i with
              | none => rfl
              | some b => exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, by rw [h]; rfl⟩) hi
          rwa [heq]
      | succ k ih =>
          intro hk
          let ρPrev : PartialAssign G.numE :=
            fun i => if i ∈ dom₀ ∨ i ∈ θ.take k then some (vals i) else none
          let ρNext : PartialAssign G.numE :=
            fun i => if i ∈ dom₀ ∨ i ∈ θ.take (k + 1) then some (vals i) else none
          have hA_prev : A_tseitin G χ ρPrev := ih (by omega)
          let e := θ.get ⟨k, hk⟩
          let delPrev : Finset (Fin G.numE) := dom₀ ∪ (θ.take k).toFinset
          let delNext : Finset (Fin G.numE) := insert e delPrev
          have hdelPrev_eq : (Finset.univ.filter fun i => (ρPrev i).isSome) = delPrev := by
            ext i; simp [ρPrev, delPrev]
          have hmt : ∀ i, i ∈ θ.take (k + 1) ↔ i ∈ θ.take k ∨ i = e := fun i => by
            rw [List.take_succ_eq_append_getElem (l := θ) (i := k) hk]
            simp only [List.mem_append, List.mem_singleton, e, List.get_eq_getElem]
          have hdelNext_eq : (Finset.univ.filter fun i => (ρNext i).isSome) = delNext := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, ρNext, delNext, delPrev,
              Finset.mem_insert, Finset.mem_union, List.mem_toFinset, hmt]
            by_cases h : i ∈ dom₀ ∨ i ∈ θ.take k ∨ i = e <;> simp [h] <;> tauto
          have he_not : e ∉ delPrev := by
            intro hm
            rcases Finset.mem_union.mp hm with hd | ht
            · exact hdisj e (List.get_mem _ _) hd
            · obtain ⟨j, hjlt, hjeq⟩ := List.getElem_of_mem (List.mem_toFinset.mp ht)
              rw [List.length_take] at hjlt
              have hjk : j < k := lt_of_lt_of_le hjlt (Nat.min_le_left _ _)
              rw [List.getElem_take] at hjeq
              have heq_idx := (List.nodup_iff_injective_get.mp hnd)
                (show θ.get ⟨j, by omega⟩ = θ.get ⟨k, hk⟩ by simpa [e, List.get_eq_getElem] using hjeq)
              have := congrArg Fin.val heq_idx; dsimp at this; omega
          have hdelNext_le_t : delNext.card ≤ t := by
            have hcard : delNext.card ≤ dom₀.card + (k + 1) := by
              have h1 : delNext = dom₀ ∪ (θ.take (k + 1)).toFinset := by
                ext i
                simp only [delNext, delPrev, Finset.mem_insert, Finset.mem_union,
                  List.mem_toFinset, hmt]
                tauto
              rw [h1]
              exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left
                ((List.toFinset_card_le _).trans (by rw [List.length_take]; omega)) _)
            have hdom₀_card : dom₀.card = partialDomSize ρ₀ := by
              unfold partialDomSize; rfl
            omega
          -- Helper: on any vertex subset `S` whose `cutEdges` lie in `delNext`, `fixedValue ρNext`
          -- matches `vals` on `cutEdges G S.toList`!
          have hcut_vals : ∀ (S : Finset (Fin G.numV)),
              (∀ e' ∈ cutEdges G S.toList, e' ∈ delNext) →
              boolToZMod2 (xorList (restrictCharge G χ ρNext) S.toList) =
                boolToZMod2 (xorList χ S.toList) +
                ∑ e' ∈ (cutEdges G S.toList).toFinset, boolToZMod2 (vals e') := by
            intro S hS_cut
            rw [xorList_restrictCharge_eq_cut, boolToZMod2_xor]
            congr 1
            have hxor_z : ∀ L : List (Fin G.numE), L.Nodup →
                (∀ e' ∈ L, e' ∈ delNext) →
                boolToZMod2 (xorList (fixedValue ρNext) L) = ∑ e' ∈ L.toFinset, boolToZMod2 (vals e') := by
              intro L hLnd hLsub
              induction L with
              | nil => simp [xorList, boolToZMod2]
              | cons a as ihL =>
                  obtain ⟨ha_not, has_nd⟩ := List.nodup_cons.mp hLnd
                  rw [xorList, boolToZMod2_xor, ihL has_nd (fun x hx => hLsub x (List.mem_cons_of_mem _ hx)),
                    List.toFinset_cons, Finset.sum_insert (by simpa using ha_not)]
                  congr 1
                  have ha_in : a ∈ delNext := hLsub a List.mem_cons_self
                  have ha_or : a ∈ dom₀ ∨ a ∈ θ.take (k + 1) := by
                    have hmem := hdelNext_eq.symm ▸ ha_in
                    simpa [ρNext] using (Finset.mem_filter.mp hmem).2
                  simp [fixedValue, ρNext, ha_or]
            exact hxor_z (cutEdges G S.toList) ((List.nodup_finRange _).filter _) hS_cut
          -- Show `A_tseitin G χ ρNext` for every vertex `w` with `(tseitinComp G delNext w).card ≤ n / 2`!
          change ∀ w : Fin G.numV,
            (tseitinComp G (Finset.univ.filter fun i => (ρNext i).isSome) w).card ≤ G.numV / 2 →
            xorList (restrictCharge G χ ρNext)
              (tseitinComp G (Finset.univ.filter fun i => (ρNext i).isSome) w).toList = false
          rw [hdelNext_eq]
          intro w hw_le
          let Kw := tseitinComp G delNext w
          let Kprev := tseitinComp G delPrev w
          by_cases he_in_cut : e ∈ cutEdges G Kw.toList
          · -- `e` separates `Kw` from the other side of `Kprev`, so `e` MUST be a bridge!
            have hbridge : isBridge (θ.take k) e = true := by
              refine decide_eq_true fun hreach => ?_
              have hf := (List.mem_filter.mp he_in_cut).2
              have hmemB : ∀ v : Fin G.numV, memBool v Kw.toList = true ↔ v ∈ Kw := fun v => by
                unfold memBool; simp
              by_cases h1 : (G.endpoints e).1 ∈ Kw
              · have h2 : (G.endpoints e).2 ∈ Kw :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h1).2.trans hreach⟩
                rw [(hmemB _).mpr h1, (hmemB _).mpr h2] at hf; cases hf
              · have h2 : (G.endpoints e).2 ∉ Kw := fun h2 => h1
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    (Finset.mem_filter.mp h2).2.trans (tseitinReach_symm hreach)⟩)
                have hm1 : memBool (G.endpoints e).1 Kw.toList = false :=
                  Bool.eq_false_iff.mpr fun h => h1 ((hmemB _).mp h)
                have hm2 : memBool (G.endpoints e).2 Kw.toList = false :=
                  Bool.eq_false_iff.mpr fun h => h2 ((hmemB _).mp h)
                rw [hm1, hm2] at hf; cases hf
            -- Therefore `Kprev` splits disjointly into `K₁` and `K₂` (the two sides of `e`)!
            let K₁ := tseitinComp G delNext (G.endpoints e).1
            let K₂ := tseitinComp G delNext (G.endpoints e).2
            have hK₁K₂_disj : Disjoint K₁ K₂ := by
              rw [Finset.disjoint_left]
              intro x h1 h2
              exact (of_decide_eq_true hbridge)
                ((Finset.mem_filter.mp h1).2.trans (tseitinReach_symm (Finset.mem_filter.mp h2).2))
            -- Moreover `smallSide (θ.take k) e` has even restricted charge under `ρNext` (by `hforced`)!
            let Ksm := smallSide (θ.take k) e
            have hKsm_cut : ∀ e' ∈ cutEdges G Ksm.toList, e' ∈ delNext := fun e' he' => by
              by_cases hee : e' = e
              · rw [hee]; exact Finset.mem_insert_self e delPrev
              · exact Finset.mem_insert_of_mem (hcut_in_del (θ.take k) e e' hee he')
            have he_in_Ksm : e ∈ cutEdges G Ksm.toList := by
              refine List.mem_filter.mpr ⟨List.mem_finRange e, ?_⟩
              have hmemB : ∀ v : Fin G.numV, memBool v Ksm.toList = true ↔ v ∈ Ksm := fun v => by
                unfold memBool; simp
              dsimp only [Ksm, smallSide]
              split_ifs
              · have h1 : (G.endpoints e).1 ∈ K₁ :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
                have h2 : (G.endpoints e).2 ∉ K₁ := fun hm =>
                  Finset.disjoint_left.mp hK₁K₂_disj hm
                    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩)
                have hm1 : memBool (G.endpoints e).1 K₁.toList = true := by unfold memBool; simpa
                have hm2 : memBool (G.endpoints e).2 K₁.toList = false :=
                  Bool.eq_false_iff.mpr fun h => h2 (by unfold memBool at h; simpa using h)
                rw [hm1, hm2]; rfl
              · have h2 : (G.endpoints e).2 ∈ K₂ :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
                have h1 : (G.endpoints e).1 ∉ K₂ := fun hm =>
                  Finset.disjoint_left.mp hK₁K₂_disj
                    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩) hm
                have hm2 : memBool (G.endpoints e).2 K₂.toList = true := by unfold memBool; simpa
                have hm1 : memBool (G.endpoints e).1 K₂.toList = false :=
                  Bool.eq_false_iff.mpr fun h => h1 (by unfold memBool at h; simpa using h)
                rw [hm1, hm2]; rfl
            have hKsm_even : xorList (restrictCharge G χ ρNext) Ksm.toList = false := by
              have hfe := hforced ⟨k, hk⟩ hbridge
              have hz : boolToZMod2 (xorList (restrictCharge G χ ρNext) Ksm.toList) = 0 := by
                rw [hcut_vals Ksm hKsm_cut]
                rw [← Finset.add_sum_erase _ _ (List.mem_toFinset.mpr he_in_Ksm)]
                have hsum_eq : ∑ e' ∈ (cutEdges G Ksm.toList).toFinset.erase e, boolToZMod2 (vals e') =
                    ∑ e' : Fin G.numE, ruleW (θ.take k) e e' * boolToZMod2 (vals e') := by
                  dsimp only [ruleW]
                  rw [← Finset.sum_subset (Finset.subset_univ ((cutEdges G Ksm.toList).toFinset.erase e))]
                  · refine Finset.sum_congr rfl fun e' he' => ?_
                    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp he'
                    have hmem' : e' ∈ cutEdges G (smallSide (θ.take k) e).toList := List.mem_toFinset.mp hmem
                    simp [hne, hmem']
                  · intro e' _ hnot
                    have hc : ¬ (e' ≠ e ∧ e' ∈ cutEdges G (smallSide (θ.take k) e).toList) := fun ⟨h1, h2⟩ =>
                      hnot (Finset.mem_erase.mpr ⟨h1, List.mem_toFinset.mpr h2⟩)
                    simp [hc]
                rw [hsum_eq]
                have hfe' : boolToZMod2 (vals e) =
                    boolToZMod2 (xorList χ Ksm.toList) +
                    ∑ e' : Fin G.numE, ruleW (θ.take k) e e' * boolToZMod2 (vals e') := hfe
                rw [hfe']
                have hz2 : ∀ a : ZMod 2, a + a = 0 := by decide
                let A1 := boolToZMod2 (xorList χ Ksm.toList)
                let A2 := ∑ e' : Fin G.numE, ruleW (θ.take k) e e' * boolToZMod2 (vals e')
                change A1 + ((A1 + A2) + A2) = 0
                have : A1 + ((A1 + A2) + A2) = (A1 + A1) + (A2 + A2) := by ring
                rw [this, hz2 A1, hz2 A2, add_zero]
              have := congrArg zmod2ToBool hz
              rwa [zmod2ToBool_boolToZMod2] at this
            -- `Kw` equals either `K₁` or `K₂`!
            have hKw_side : Kw = K₁ ∨ Kw = K₂ := by
              have hf := (List.mem_filter.mp he_in_cut).2
              have hmemB : ∀ v : Fin G.numV, memBool v Kw.toList = true ↔ v ∈ Kw := fun v => by
                unfold memBool; simp
              by_cases h1 : (G.endpoints e).1 ∈ Kw
              · left; exact tseitinComp_eq_of_reach (Finset.mem_filter.mp h1).2
              · right
                have hm1 : memBool (G.endpoints e).1 Kw.toList = false :=
                  Bool.eq_false_iff.mpr fun h => h1 ((hmemB _).mp h)
                rw [hm1] at hf
                have h2 : (G.endpoints e).2 ∈ Kw := (hmemB _).mp (by simpa using hf)
                exact tseitinComp_eq_of_reach (Finset.mem_filter.mp h2).2
            -- If `Kw = Ksm`, done immediately! Otherwise `Kw` is the OTHER side of `e` (size `≤ n / 2`),
            -- so `K₁` and `K₂` BOTH have size `≤ n / 2`!
            by_cases hKw_sm : Kw = Ksm
            · change xorList (restrictCharge G χ ρNext) Kw.toList = false
              rw [hKw_sm]; exact hKsm_even
            · -- Then `Kw` and `Ksm` are `{K₁, K₂}` and BOTH have size `≤ n / 2`!
              -- Wait: could `Kprev = K₁ ∪ K₂` have size `> n / 2` while BOTH `K₁, K₂ ≤ n / 2`?
              -- Check `Ksm.card ≤ n / 2`: `smallSide` picks `K₁` if `K₁ ≤ n/2` else `K₂`!
              -- Since `Kw ≠ Ksm` and `Kw ≤ n/2`:
              -- If `K₁ ≤ n/2`, `Ksm = K₁`, so `Kw = K₂`, hence BOTH `K₁ ≤ n/2` and `K₂ ≤ n/2`!
              -- If `¬ (K₁ ≤ n/2)`, then `K₁ > n/2`, `Ksm = K₂`, so `Kw = K₁`, contradicting `Kw ≤ n/2`!
              have hboth_le : K₁.card ≤ G.numV / 2 ∧ K₂.card ≤ G.numV / 2 := by
                dsimp only [Ksm, smallSide] at hKw_sm
                split_ifs at hKw_sm with h1le
                · rcases hKw_side with h | h
                  · exact absurd h hKw_sm
                  · exact ⟨h1le, by rw [← h]; exact hw_le⟩
                · rcases hKw_side with h | h
                  · exact absurd (show K₁.card ≤ G.numV / 2 by rw [← h]; exact hw_le) h1le
                  · exact absurd h hKw_sm
              -- Could `Kprev` have size `> n / 2`? By the Giant Component Lemma, `G \ delNext` has a
              -- component `Kbig` of size `> n / 2`! Since `Kbig` is disjoint from BOTH `K₁` and `K₂`
              -- (their sizes are `≤ n / 2`), `K₁ ∪ K₂` is disjoint from `Kbig`, so
              -- `Kprev.card = (K₁ ∪ K₂).card ≤ n - Kbig.card ≤ n / 2`!!
              obtain ⟨ug, hug⟩ := tseitin_exists_giant_component G t hn hcut delNext hdelNext_le_t
              let Kbig := tseitinComp G delNext ug
              have hKprev_eq : Kprev = K₁ ∪ K₂ := by
                -- Any path in `G \ delPrev` from `w` to `x` either avoids `e` (stays in `K₁` or `K₂`)
                -- or crosses `e` (reaches the other side `K₂` or `K₁`)!
                have hpath_split : ∀ {a b : Fin G.numV}, tseitinReach G delPrev a b →
                    tseitinReach G delNext a b ∨
                    (tseitinReach G delNext a (G.endpoints e).1 ∧ tseitinReach G delNext (G.endpoints e).2 b) ∨
                    (tseitinReach G delNext a (G.endpoints e).2 ∧ tseitinReach G delNext (G.endpoints e).1 b) := by
                  intro a b hr
                  induction hr with
                  | refl => exact Or.inl Relation.ReflTransGen.refl
                  | tail _ hstep ih =>
                      obtain ⟨e', he', hdir⟩ := hstep
                      by_cases hee : e' = e
                      · subst hee
                        rcases hdir with h12 | h21
                        · have h12_1 := congrArg Prod.fst h12
                          have h12_2 := congrArg Prod.snd h12
                          dsimp only at h12_1 h12_2
                          rcases ih with h | ⟨h1, _⟩ | ⟨h1, _⟩
                          · exact Or.inr (Or.inl ⟨h12_1 ▸ h, h12_2 ▸ Relation.ReflTransGen.refl⟩)
                          · exact Or.inr (Or.inl ⟨h1, h12_2 ▸ Relation.ReflTransGen.refl⟩)
                          · exact Or.inl (h12_2 ▸ h1)
                        · have h21_1 := congrArg Prod.fst h21
                          have h21_2 := congrArg Prod.snd h21
                          dsimp only at h21_1 h21_2
                          rcases ih with h | ⟨h1, _⟩ | ⟨h1, _⟩
                          · exact Or.inr (Or.inr ⟨h21_2 ▸ h, h21_1 ▸ Relation.ReflTransGen.refl⟩)
                          · exact Or.inl (h21_1 ▸ h1)
                          · exact Or.inr (Or.inr ⟨h1, h21_1 ▸ Relation.ReflTransGen.refl⟩)
                      · have he'_next : e' ∉ delNext := fun hm =>
                          he' ((Finset.mem_insert.mp hm).resolve_left hee)
                        have hst : tseitinReach G delNext _ _ :=
                          Relation.ReflTransGen.single ⟨e', he'_next, hdir⟩
                        rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
                        · exact Or.inl (h.trans hst)
                        · exact Or.inr (Or.inl ⟨h1, h2.trans hst⟩)
                        · exact Or.inr (Or.inr ⟨h1, h2.trans hst⟩)
                have hof_K1 : Kw = K₁ → tseitinReach G delNext (G.endpoints e).1 w := fun h => by
                  have hw_in : w ∈ Kw := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
                  rw [h] at hw_in; exact (Finset.mem_filter.mp hw_in).2
                have hof_K2 : Kw = K₂ → tseitinReach G delNext (G.endpoints e).2 w := fun h => by
                  have hw_in : w ∈ Kw := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
                  rw [h] at hw_in; exact (Finset.mem_filter.mp hw_in).2
                ext x
                simp only [Finset.mem_union, Kprev, K₁, K₂, tseitinComp, Finset.mem_filter,
                  Finset.mem_univ, true_and]
                constructor
                · intro hwx
                  rcases hKw_side with hKw1 | hKw2
                  · have hw1 := hof_K1 hKw1
                    have h1x : tseitinReach G delPrev (G.endpoints e).1 x :=
                      (tseitinReach_mono (Finset.subset_insert e delPrev) hw1).trans hwx
                    rcases hpath_split h1x with h | ⟨_, h2⟩ | ⟨_, h1⟩
                    · exact Or.inl h
                    · exact Or.inr h2
                    · exact Or.inl h1
                  · have hw2 := hof_K2 hKw2
                    have h2x : tseitinReach G delPrev (G.endpoints e).2 x :=
                      (tseitinReach_mono (Finset.subset_insert e delPrev) hw2).trans hwx
                    rcases hpath_split h2x with h | ⟨_, h2⟩ | ⟨_, h1⟩
                    · exact Or.inr h
                    · exact Or.inr h2
                    · exact Or.inl h1
                · rintro (h1x | h2x)
                  · have h12_prev : tseitinReach G delPrev (G.endpoints e).1 (G.endpoints e).2 :=
                      Relation.ReflTransGen.single ⟨e, he_not, Or.inl rfl⟩
                    rcases hKw_side with hKw1 | hKw2
                    · have hw1 := hof_K1 hKw1
                      exact tseitinReach_mono (Finset.subset_insert e delPrev)
                        ((tseitinReach_symm hw1).trans h1x)
                    · have hw2 := hof_K2 hKw2
                      exact (tseitinReach_mono (Finset.subset_insert e delPrev) (tseitinReach_symm hw2)).trans
                        ((tseitinReach_symm h12_prev).trans (tseitinReach_mono (Finset.subset_insert e delPrev) h1x))
                  · have h12_prev : tseitinReach G delPrev (G.endpoints e).1 (G.endpoints e).2 :=
                      Relation.ReflTransGen.single ⟨e, he_not, Or.inl rfl⟩
                    rcases hKw_side with hKw1 | hKw2
                    · have hw1 := hof_K1 hKw1
                      exact (tseitinReach_mono (Finset.subset_insert e delPrev) (tseitinReach_symm hw1)).trans
                        (h12_prev.trans (tseitinReach_mono (Finset.subset_insert e delPrev) h2x))
                    · have hw2 := hof_K2 hKw2
                      exact tseitinReach_mono (Finset.subset_insert e delPrev)
                        ((tseitinReach_symm hw2).trans h2x)
              have hdisj_big : Disjoint Kprev Kbig := by
                have hbig_card : G.numV / 2 < Kbig.card := hug
                rw [hKprev_eq, Finset.disjoint_union_left]
                constructor
                · rw [Finset.disjoint_left]; intro x hx1 hxb
                  have heq := tseitinComp_eq_of_reach
                    ((Finset.mem_filter.mp hx1).2.trans (tseitinReach_symm (Finset.mem_filter.mp hxb).2))
                  have : K₁.card = Kbig.card := congrArg Finset.card heq
                  omega
                · rw [Finset.disjoint_left]; intro x hx2 hxb
                  have heq := tseitinComp_eq_of_reach
                    ((Finset.mem_filter.mp hx2).2.trans (tseitinReach_symm (Finset.mem_filter.mp hxb).2))
                  have : K₂.card = Kbig.card := congrArg Finset.card heq
                  omega
              have hKprev_le : Kprev.card ≤ G.numV / 2 := by
                have hbig_card : G.numV / 2 < Kbig.card := hug
                have hle_n : (Kprev ∪ Kbig).card ≤ G.numV := by
                  simpa using Finset.card_le_univ (Kprev ∪ Kbig)
                rw [Finset.card_union_of_disjoint hdisj_big] at hle_n
                omega
              -- So `Kprev` had even charge under `ρPrev`, and therefore ALSO under `ρNext`
              -- (since `e` is internal to `Kprev`)!
              have hKprev_even_prev : xorList (restrictCharge G χ ρPrev) Kprev.toList = false := by
                have := hA_prev w (by rwa [hdelPrev_eq])
                rwa [hdelPrev_eq] at this
              have hKprev_even_next : xorList (restrictCharge G χ ρNext) Kprev.toList = false := by
                rw [xorList_restrictCharge_eq_cut] at hKprev_even_prev ⊢
                rw [← hKprev_even_prev]
                congr 1
                refine xorList_congr _ _ _ fun e' he' => ?_
                have hf := (List.mem_filter.mp he').2
                have he'_prev : e' ∈ delPrev := by
                  by_contra hnot
                  have h12 : tseitinReach G delPrev (G.endpoints e').1 (G.endpoints e').2 :=
                    Relation.ReflTransGen.single ⟨e', hnot, Or.inl rfl⟩
                  have hmemB : ∀ v : Fin G.numV, memBool v Kprev.toList = true ↔ v ∈ Kprev := fun v => by
                    unfold memBool; simp
                  by_cases h1 : (G.endpoints e').1 ∈ Kprev
                  · have h2 : (G.endpoints e').2 ∈ Kprev :=
                      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h1).2.trans h12⟩
                    rw [(hmemB _).mpr h1, (hmemB _).mpr h2] at hf; cases hf
                  · have h2 : (G.endpoints e').2 ∉ Kprev := fun h2 => h1
                      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                        (Finset.mem_filter.mp h2).2.trans (tseitinReach_symm h12)⟩)
                    have hm1 : memBool (G.endpoints e').1 Kprev.toList = false :=
                      Bool.eq_false_iff.mpr fun h => h1 ((hmemB _).mp h)
                    have hm2 : memBool (G.endpoints e').2 Kprev.toList = false :=
                      Bool.eq_false_iff.mpr fun h => h2 ((hmemB _).mp h)
                    rw [hm1, hm2] at hf; cases hf
                have h1 : e' ∈ dom₀ ∨ e' ∈ θ.take k := by simpa [delPrev] using he'_prev
                have h2 : e' ∈ dom₀ ∨ e' ∈ θ.take (k + 1) := h1.imp id (fun hm => by
                  have ht := List.take_succ_eq_append_getElem (l := θ) (i := k) hk
                  rw [ht]; exact List.mem_append_left _ hm)
                simp [fixedValue, ρPrev, ρNext, h1, h2]
              -- Since `Kprev = Kw ∪ Ksm` (disjoint) and both `Kprev` and `Ksm` have even charge, `Kw` has even charge!
              have hKw_Ksm : Kprev = Kw ∪ Ksm ∧ Disjoint Kw Ksm := by
                dsimp only [Ksm, smallSide] at hKw_sm ⊢
                split_ifs at hKw_sm ⊢ with h1le
                · rcases hKw_side with h | h
                  · exact absurd h hKw_sm
                  · rw [hKprev_eq, h, Finset.union_comm]; exact ⟨rfl, hK₁K₂_disj.symm⟩
                · rcases hKw_side with h | h
                  · exact absurd (show K₁.card ≤ G.numV / 2 by rw [← h]; exact hw_le) h1le
                  · exact absurd h hKw_sm
              have hxor_z : ∀ S : Finset (Fin G.numV),
                  boolToZMod2 (xorList (restrictCharge G χ ρNext) S.toList) =
                    ∑ x ∈ S, boolToZMod2 (restrictCharge G χ ρNext x) := fun S => by
                have haux : ∀ L : List (Fin G.numV), L.Nodup →
                    boolToZMod2 (xorList (restrictCharge G χ ρNext) L) =
                      ∑ x ∈ L.toFinset, boolToZMod2 (restrictCharge G χ ρNext x) := by
                  intro L hLnd
                  induction L with
                  | nil => simp [xorList, boolToZMod2]
                  | cons x xs ihL =>
                      obtain ⟨hx_not, hxs_nd⟩ := List.nodup_cons.mp hLnd
                      rw [xorList, boolToZMod2_xor, ihL hxs_nd, List.toFinset_cons,
                        Finset.sum_insert (by simpa using hx_not)]
                simpa using haux S.toList (Finset.nodup_toList S)
              have hsum0 : boolToZMod2 (xorList (restrictCharge G χ ρNext) Kw.toList) = 0 := by
                have hp0 : boolToZMod2 (xorList (restrictCharge G χ ρNext) Kprev.toList) = 0 := by
                  rw [hKprev_even_next]; rfl
                have hsm0 : boolToZMod2 (xorList (restrictCharge G χ ρNext) Ksm.toList) = 0 := by
                  rw [hKsm_even]; rfl
                rw [hxor_z, hKw_Ksm.1, Finset.sum_union hKw_Ksm.2, ← hxor_z Kw, ← hxor_z Ksm,
                  hsm0, add_zero] at hp0
                exact hp0
              have := congrArg zmod2ToBool hsum0
              rwa [zmod2ToBool_boolToZMod2] at this
          · -- `e ∉ cutEdges G Kw.toList`: deleting `e` did not touch `Kw`'s cut, so `Kw = Kprev`!
            have hKw_eq_prev : Kw = Kprev := by
              apply Finset.Subset.antisymm
              · intro x hx
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  tseitinReach_mono (Finset.subset_insert e delPrev) (Finset.mem_filter.mp hx).2⟩
              · intro x hx
                have hreach := (Finset.mem_filter.mp hx).2
                clear hx
                induction hreach with
                | refl => exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
                | tail _ hstep ih =>
                    obtain ⟨e', he'_not, hdir⟩ := hstep
                    by_cases hee : e' = e
                    · subst hee
                      -- Since `e ∉ cutEdges G Kw.toList` and one endpoint is in `Kw`, BOTH are in `Kw`!
                      have hmemB : ∀ v : Fin G.numV, memBool v Kw.toList = true ↔ v ∈ Kw := fun v => by
                        unfold memBool; simp
                      have hnot_xor : xor (memBool (G.endpoints e).1 Kw.toList)
                          (memBool (G.endpoints e).2 Kw.toList) = false := by
                        by_contra hne
                        apply he_in_cut
                        refine List.mem_filter.mpr ⟨List.mem_finRange e, ?_⟩
                        cases h : xor (memBool (G.endpoints e).1 Kw.toList)
                          (memBool (G.endpoints e).2 Kw.toList) with
                        | true => rfl
                        | false => exact absurd h hne
                      rcases hdir with h12 | h21
                      · have h12_1 := congrArg Prod.fst h12
                        have h12_2 := congrArg Prod.snd h12
                        dsimp only at h12_1 h12_2
                        have h1 : (G.endpoints e).1 ∈ Kw := h12_1.symm ▸ ih
                        rw [(hmemB _).mpr h1] at hnot_xor
                        have h2 : (G.endpoints e).2 ∈ Kw := (hmemB _).mp (by
                          cases h : memBool (G.endpoints e).2 Kw.toList with
                          | true => rfl
                          | false => rw [h] at hnot_xor; cases hnot_xor)
                        exact h12_2 ▸ h2
                      · have h21_1 := congrArg Prod.fst h21
                        have h21_2 := congrArg Prod.snd h21
                        dsimp only at h21_1 h21_2
                        have h2 : (G.endpoints e).2 ∈ Kw := h21_2.symm ▸ ih
                        rw [(hmemB _).mpr h2] at hnot_xor
                        have h1 : (G.endpoints e).1 ∈ Kw := (hmemB _).mp (by
                          cases h : memBool (G.endpoints e).1 Kw.toList with
                          | true => rfl
                          | false => rw [h] at hnot_xor; cases hnot_xor)
                        exact h21_1 ▸ h1
                    · have he'_next : e' ∉ delNext := fun hm =>
                        he'_not ((Finset.mem_insert.mp hm).resolve_left hee)
                      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                        (Finset.mem_filter.mp ih).2.trans (Relation.ReflTransGen.single ⟨e', he'_next, hdir⟩)⟩
            have hprev_even : xorList (restrictCharge G χ ρPrev) Kw.toList = false := by
              have hle_prev : Kprev.card ≤ G.numV / 2 := by rw [← hKw_eq_prev]; exact hw_le
              have := hA_prev w (by rw [hdelPrev_eq]; exact hle_prev)
              rw [hdelPrev_eq] at this
              change xorList (restrictCharge G χ ρPrev) Kprev.toList = false at this
              rwa [← hKw_eq_prev] at this
            rw [xorList_restrictCharge_eq_cut] at hprev_even ⊢
            rw [← hprev_even]
            congr 1
            refine xorList_congr _ _ _ fun e' he' => ?_
            have hne : e' ≠ e := fun h => he_in_cut (h ▸ he')
            have hf := (List.mem_filter.mp he').2
            have he'_next : e' ∈ delNext := by
              by_contra hnot
              have h12 : tseitinReach G delNext (G.endpoints e').1 (G.endpoints e').2 :=
                Relation.ReflTransGen.single ⟨e', hnot, Or.inl rfl⟩
              have hmemB : ∀ v : Fin G.numV, memBool v Kw.toList = true ↔ v ∈ Kw := fun v => by
                unfold memBool; simp
              by_cases h1 : (G.endpoints e').1 ∈ Kw
              · have h2 : (G.endpoints e').2 ∈ Kw :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h1).2.trans h12⟩
                rw [(hmemB _).mpr h1, (hmemB _).mpr h2] at hf; cases hf
              · have h2 : (G.endpoints e').2 ∉ Kw := fun h2 => h1
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    (Finset.mem_filter.mp h2).2.trans (tseitinReach_symm h12)⟩)
                have hm1 : memBool (G.endpoints e').1 Kw.toList = false :=
                  Bool.eq_false_iff.mpr fun h => h1 ((hmemB _).mp h)
                have hm2 : memBool (G.endpoints e').2 Kw.toList = false :=
                  Bool.eq_false_iff.mpr fun h => h2 ((hmemB _).mp h)
                rw [hm1, hm2] at hf; cases hf
            have he'_prev : e' ∈ delPrev := (Finset.mem_insert.mp he'_next).resolve_left hne
            have h1 : e' ∈ dom₀ ∨ e' ∈ θ.take k := by simpa [delPrev] using he'_prev
            have h2 : e' ∈ dom₀ ∨ e' ∈ θ.take (k + 1) := h1.imp id (fun hm => by
              have ht := List.take_succ_eq_append_getElem (l := θ) (i := k) hk
              rw [ht]; exact List.mem_append_left _ hm)
            simp [fixedValue, ρPrev, ρNext, h1, h2]
    have hfull := hstep_A θ.length (le_refl _)
    simpa [List.take_length] using hfull

/-- `maj5` satisfies `IsTwoStifling` (`ℓ = 5`), bridged directly from live
`ResXorStiflingBoundedDepthLB.majOdd_k_stifle`. -/
theorem maj5_isTwoStifling : IsTwoStifling maj5 := by
  refine ⟨by decide, fun S hS b => ?_⟩
  refine ⟨fun _ => b, fun x hx => ?_⟩
  exact majOdd_k_stifle 2 x b S.toList (by rwa [Finset.length_toList])
    (fun j hj => hx j (fun hm => hj (Finset.mem_toList.mpr hm)))

/-- **Corollary 43 (*CCC '25* §5.3; General Spectral `(n, d, α)`-Expander Tseitin LB):**
Let `G : SimpleGraphSpec n` (`2 ≤ n`) be a `d`-regular spectral expander with Rayleigh quotient
`≤ α * d` on `1^⊥` (`0 ≤ α < 1`), let `TG := simpleGraphToTseitinGraph G`, and let `χ` be any
odd-total-charge function (`totalCharge TG χ = true`). For any `q : Nat` with
`8 * (q : ℝ) ≤ (d : ℝ) * (1 - α)` (in particular `q = ⌊d * (1 - α) / 8⌋`), EVERY general DAG
`Res(⊕)` refutation `π` of `liftCNF maj5 (tseitinCNF TG χ)` satisfies either:
- **`2 ^ n ≤ π.size`**, OR
- **`n * q ^ 2 ≤ 20 * dagResXorDepth π`** (i.e. `depth ≥ (n / 20) * ⌊d * (1 - α) / 8⌋ ^ 2`). -/
theorem ei25_cor43_tseitin_maj5_bounded_depth_lb {n d q : Nat} (hn : 2 ≤ n)
    (G : SimpleGraphSpec n)
    (hreg : ∀ u : Fin n, (Finset.univ.filter fun v => G.adj u v = true).card = d)
    {α : ℝ} (hα_lt : α < 1)
    (hgap : ∀ w : Fin n → ℝ, (∑ u : Fin n, w u = 0) →
      dotProduct w (signedAdjMatrix G (fun _ => true) *ᵥ w) ≤ (α * (d : ℝ)) * dotProduct w w)
    (hq : 8 * (q : ℝ) ≤ (d : ℝ) * (1 - α))
    (χ : Fin n → Bool)
    (π : DAGResXorProof (liftCNF maj5 (tseitinCNF (simpleGraphToTseitinGraph G) χ))) :
    2 ^ n ≤ π.size ∨ n * q ^ 2 ≤ 20 * dagResXorDepth π := by
  let TG := simpleGraphToTseitinGraph G
  let t := n * q
  by_cases hq0 : q = 0
  · right; subst hq0; simp
  have hq_pos : 0 < q := Nat.pos_of_ne_zero hq0
  have hd_pos : 0 < (d : ℝ) := by
    have h1 : (0 : ℝ) < 1 - α := by linarith
    have h2 : (0 : ℝ) < 8 * (q : ℝ) := by positivity
    nlinarith
  -- Cheeger edge expansion guarantees `t < (cutEdges TG S.toList).length` for `n/4 < |S| ≤ 3n/4`!
  have hcut : ∀ S : Finset (Fin n), n / 4 < S.card → S.card ≤ 3 * n / 4 →
      t < (cutEdges TG S.toList).length := by
    intro S hlo hhi
    have hch := cheeger_edge_expansion_of_spectral_gap G hreg hgap S
    have hcut_eq := simpleGraphToTseitinGraph_cutEdges_eq G S S.toList (fun v => Finset.mem_toList)
    rw [← hcut_eq] at hch
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hS_lo : (n : ℝ) / 4 < (S.card : ℝ) := by
      have hnat : n < 4 * S.card := by omega
      have hr : (n : ℝ) < 4 * (S.card : ℝ) := by exact_mod_cast hnat
      linarith
    have hS_hi : (S.card : ℝ) ≤ 3 * (n : ℝ) / 4 := by
      have hnat : 4 * S.card ≤ 3 * n := by omega
      have hr : 4 * (S.card : ℝ) ≤ 3 * (n : ℝ) := by exact_mod_cast hnat
      linarith
    have hS_le_n : S.card ≤ n := by simpa using Finset.card_le_univ S
    have hsub_cast : ((n - S.card : Nat) : ℝ) = (n : ℝ) - (S.card : ℝ) :=
      Nat.cast_sub hS_le_n
    rw [hsub_cast] at hch
    -- For `n/4 < s ≤ 3n/4`, `s * (n - s) ≥ (3 / 16) * n² > (1 / 8) * n²`!
    have hquad : (1 / 8 : ℝ) * (n : ℝ) ^ 2 < (S.card : ℝ) * ((n : ℝ) - (S.card : ℝ)) := by
      nlinarith
    have hda : (d : ℝ) - α * (d : ℝ) = (d : ℝ) * (1 - α) := by ring
    rw [hda] at hch
    have hlt_r : ((n * q : Nat) : ℝ) < ((cutEdges TG S.toList).length : ℝ) := by
      have h1 : (n : ℝ) * ((n * q : Nat) : ℝ) = (n : ℝ) ^ 2 * (q : ℝ) := by push_cast; ring
      have h2 : (n : ℝ) ^ 2 * (q : ℝ) < (d : ℝ) * (1 - α) * ((S.card : ℝ) * ((n : ℝ) - (S.card : ℝ))) := by
        have h3 : (n : ℝ) ^ 2 * (q : ℝ) ≤ (d : ℝ) * (1 - α) * ((1 / 8 : ℝ) * (n : ℝ) ^ 2) := by
          nlinarith
        have h4 : (d : ℝ) * (1 - α) * ((1 / 8 : ℝ) * (n : ℝ) ^ 2) <
            (d : ℝ) * (1 - α) * ((S.card : ℝ) * ((n : ℝ) - (S.card : ℝ))) :=
          mul_lt_mul_of_pos_left hquad (mul_pos hd_pos (by linarith))
        linarith
      have h3 : (n : ℝ) * ((n * q : Nat) : ℝ) < (n : ℝ) * ((cutEdges TG S.toList).length : ℝ) := by
        linarith
      exact lt_of_mul_lt_mul_left h3 (le_of_lt hn_pos)
    exact_mod_cast hlt_r
  -- Verify `A_tseitin TG χ (emptyAssign TG.numE)`: since `0 < t`, `G` is connected (every component > n/2)!
  have hA_empty : A_tseitin TG χ (emptyAssign TG.numE) := by
    classical
    intro u hu_le
    exfalso
    have hdel0 : (Finset.univ.filter fun e : Fin TG.numE => (emptyAssign TG.numE e).isSome) = ∅ := by
      ext e; simp [emptyAssign]
    rw [hdel0] at hu_le
    obtain ⟨ug, hug⟩ := tseitin_exists_giant_component TG t hn hcut ∅ (by simp)
    have hTGn : TG.numV = n := rfl
    have hS_le : (tseitinComp TG ∅ u).card ≤ 3 * n / 4 := by omega
    by_cases hgt4 : n / 4 < (tseitinComp TG ∅ u).card
    · have hcut0 := hcut (tseitinComp TG ∅ u) hgt4 hS_le
      have hempty : cutEdges TG (tseitinComp TG ∅ u).toList = [] := by
        refine List.filter_eq_nil_iff.mpr fun e _ => ?_
        have h12 : tseitinReach TG ∅ (TG.endpoints e).1 (TG.endpoints e).2 :=
          Relation.ReflTransGen.single ⟨e, Finset.notMem_empty e, Or.inl rfl⟩
        have hmemB : ∀ v : Fin n, memBool v (tseitinComp TG ∅ u).toList = true ↔ v ∈ tseitinComp TG ∅ u :=
          fun v => by unfold memBool; simp
        by_cases h1 : (TG.endpoints e).1 ∈ tseitinComp TG ∅ u
        · have h2 : (TG.endpoints e).2 ∈ tseitinComp TG ∅ u :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h1).2.trans h12⟩
          rw [(hmemB _).mpr h1, (hmemB _).mpr h2]; decide
        · have h2 : (TG.endpoints e).2 ∉ tseitinComp TG ∅ u := fun h2 => h1
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (Finset.mem_filter.mp h2).2.trans (tseitinReach_symm h12)⟩)
          have hm1 : memBool (TG.endpoints e).1 (tseitinComp TG ∅ u).toList = false :=
            Bool.eq_false_iff.mpr fun h => h1 ((hmemB _).mp h)
          have hm2 : memBool (TG.endpoints e).2 (tseitinComp TG ∅ u).toList = false :=
            Bool.eq_false_iff.mpr fun h => h2 ((hmemB _).mp h)
          rw [hm1, hm2]; decide
      rw [hempty] at hcut0; simp at hcut0
    · -- Even for `|comp u| ≤ n / 4`: `comp u` has ZERO cut edges in `G`, contradicting Cheeger!
      have hch := cheeger_edge_expansion_of_spectral_gap G hreg hgap (tseitinComp TG ∅ u)
      have hcut_eq := simpleGraphToTseitinGraph_cutEdges_eq G (tseitinComp TG ∅ u)
        (tseitinComp TG ∅ u).toList (fun v => Finset.mem_toList)
      have hempty : cutEdges TG (tseitinComp TG ∅ u).toList = [] := by
        refine List.filter_eq_nil_iff.mpr fun e _ => ?_
        have h12 : tseitinReach TG ∅ (TG.endpoints e).1 (TG.endpoints e).2 :=
          Relation.ReflTransGen.single ⟨e, Finset.notMem_empty e, Or.inl rfl⟩
        have hmemB : ∀ v : Fin n, memBool v (tseitinComp TG ∅ u).toList = true ↔ v ∈ tseitinComp TG ∅ u :=
          fun v => by unfold memBool; simp
        by_cases h1 : (TG.endpoints e).1 ∈ tseitinComp TG ∅ u
        · have h2 : (TG.endpoints e).2 ∈ tseitinComp TG ∅ u :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h1).2.trans h12⟩
          rw [(hmemB _).mpr h1, (hmemB _).mpr h2]; decide
        · have h2 : (TG.endpoints e).2 ∉ tseitinComp TG ∅ u := fun h2 => h1
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (Finset.mem_filter.mp h2).2.trans (tseitinReach_symm h12)⟩)
          have hm1 : memBool (TG.endpoints e).1 (tseitinComp TG ∅ u).toList = false :=
            Bool.eq_false_iff.mpr fun h => h1 ((hmemB _).mp h)
          have hm2 : memBool (TG.endpoints e).2 (tseitinComp TG ∅ u).toList = false :=
            Bool.eq_false_iff.mpr fun h => h2 ((hmemB _).mp h)
          rw [hm1, hm2]; decide
      rw [← hcut_eq, hempty] at hch
      simp only [List.length_nil, Nat.cast_zero, mul_zero] at hch
      have hpos_card : 0 < (tseitinComp TG ∅ u).card :=
        Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩⟩
      have hpos_rem : 0 < n - (tseitinComp TG ∅ u).card := by omega
      have hda_pos : 0 < (d : ℝ) - α * (d : ℝ) := by
        have : (d : ℝ) - α * (d : ℝ) = (d : ℝ) * (1 - α) := by ring
        rw [this]; exact mul_pos hd_pos (by linarith)
      have hprod_pos : 0 < ((d : ℝ) - α * (d : ℝ)) * ((tseitinComp TG ∅ u).card : ℝ) *
          ((n - (tseitinComp TG ∅ u).card : Nat) : ℝ) := by
        have h1 : (0 : ℝ) < ((tseitinComp TG ∅ u).card : ℝ) := by exact_mod_cast hpos_card
        have h2 : (0 : ℝ) < ((n - (tseitinComp TG ∅ u).card : Nat) : ℝ) := by exact_mod_cast hpos_rem
        exact mul_pos (mul_pos hda_pos h1) h2
      linarith
  have hlift : ∀ Dcl ∈ liftCNF maj5 (tseitinCNF TG χ),
      ∃ C ∈ tseitinCNF TG χ, ∀ τ : F2Vec (TG.numE * 5),
        C.eval (projGadget maj5 τ) = true → Dcl.eval τ = true := by
    intro Dcl hDcl
    obtain ⟨C, hC, hDC⟩ := List.mem_flatMap.mp hDcl
    exact ⟨C, hC, fun τ hCτ => (liftClause_eval_iff maj5 C τ).mpr hCτ Dcl hDC⟩
  have hthm := ei25_theorem41_dagResXor_size_depth_tradeoff maj5_isTwoStifling hlift
    hA_empty (A_tseitin_closed TG χ) (A_tseitin_nofals TG χ hn)
    (fun ρ hA hlt => tseitin_linearly_described_delayer TG χ hn t hcut ρ hA hlt) π
  rcases hthm with hsz | hdp
  · exact Or.inl hsz
  · right
    have hmul : n * (n * q ^ 2) ≤ n * (20 * dagResXorDepth π) := by
      calc n * (n * q ^ 2) = t ^ 2 := by dsimp only [t]; ring
        _ ≤ 4 * n * 5 * dagResXorDepth π := hdp
        _ = n * (20 * dagResXorDepth π) := by ring
    exact Nat.le_of_mul_le_mul_left hmul (by omega : 0 < n)

/-- Clause-count upper bound for `parityClausesAux`: `(parityClausesAux vs target).length ≤ 2 ^ vs.length`. -/
private theorem parityClausesAux_length_le {n : Nat} :
    ∀ (vs : List (Fin n)) (target : Bool), (parityClausesAux vs target).length ≤ 2 ^ vs.length
  | [], false => by simp [parityClausesAux]
  | [], true => by simp [parityClausesAux]
  | v :: vs, target => by
      simp only [parityClausesAux, List.length_append, List.length_map, List.length_cons, Nat.pow_succ]
      have h1 := parityClausesAux_length_le vs (!target)
      have h2 := parityClausesAux_length_le vs target
      omega

/-- Clause-count upper bound for `liftClause maj5`: `(liftClause maj5 C).length ≤ 16 ^ C.length`. -/
private theorem liftClause_maj5_length_le {m : Nat} :
    ∀ (C : Clause m), (liftClause maj5 C).length ≤ 16 ^ C.length
  | [] => by simp [liftClause]
  | l :: rest => by
      have hlit : (liftLit maj5 l).length ≤ 16 := by
        dsimp only [liftLit]
        rw [List.length_map]
        have hdec : ∀ s : Bool, ((allBoolTuples 5).filter fun a => maj5 a != s).length = 16 := by decide
        exact le_of_eq (hdec l.sign)
      have hrec := liftClause_maj5_length_le rest
      have hflat : ∀ (A : List (Clause (m * 5))) (B : List (Clause (m * 5))),
          (A.flatMap fun D₁ => B.map fun D₂ => D₁ ++ D₂).length = A.length * B.length := by
        intro A B
        induction A with
        | nil => simp
        | cons x xs ih =>
            simp only [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons]
            ring
      dsimp only [liftClause]
      rw [hflat, List.length_cons, Nat.pow_succ, Nat.mul_comm (16 ^ rest.length) 16]
      exact Nat.mul_le_mul hlit hrec

/-- **Unconditional `EI '25` Corollary 43 on the Iterated `MSS15` `2`-Lift Tower (`Ω(m log m)` Depth):**
For every `k ≥ 16`, setting degree `d = k` on the `k`-th iterated `MSS15` `2`-lift Ramanujan graph
`G` with `n = 2 ^ k * (k + k)` vertices (`2 ^ k < n`, so `d = Θ(log n)`), `TG := simpleGraphToTseitinGraph G`
(`2 * TG.numE = k * n`, lifted variables `m = 5 * TG.numE`), and odd charge `χ`:
1. `liftCNF maj5 (tseitinCNF TG χ)` is unsatisfiable with polynomial clause count `< n ^ 6` (`poly(m)`),
2. Every general DAG `Res(⊕)` refutation `π` has either
   - **`2 ^ n ≤ π.size`** (`2 ^ Ω(m / log m)`), OR
   - **`n * (k / 16) ^ 2 ≤ 20 * dagResXorDepth π`** (`Ω(m log m)` since `m = 5 k n / 2` and `k = Θ(log n)`). -/
theorem ei25_cor43_mss15_unconditional_omega_m_log_m (k : Nat) (hk : 16 ≤ k) :
    ∃ (G : SimpleGraphSpec (2 ^ k * (k + k))) (χ : Fin (2 ^ k * (k + k)) → Bool),
      2 * (simpleGraphToTseitinGraph G).numE = k * (2 ^ k * (k + k)) ∧
      (liftCNF maj5 (tseitinCNF (simpleGraphToTseitinGraph G) χ)).Unsatisfiable ∧
      (liftCNF maj5 (tseitinCNF (simpleGraphToTseitinGraph G) χ)).length ≤ (2 ^ k * (k + k)) ^ 6 ∧
      ∀ π : DAGResXorProof (liftCNF maj5 (tseitinCNF (simpleGraphToTseitinGraph G) χ)),
        2 ^ (2 ^ k * (k + k)) ≤ π.size ∨ (2 ^ k * (k + k)) * (k / 16) ^ 2 ≤ 20 * dagResXorDepth π := by
  let n := 2 ^ k * (k + k)
  obtain ⟨G, hreg, hray, _⟩ := mss15_iterated_twoLift_tower k k (by omega)
  let TG := simpleGraphToTseitinGraph G
  have hn_ge2 : 2 ≤ n := by
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    dsimp only [n]
    have : 1 * (k + k) ≤ 2 ^ k * (k + k) := Nat.mul_le_mul_right _ hpow
    omega
  -- Choose single odd vertex `0` so `totalCharge TG χ = true`.
  let χ : Fin n → Bool := fun v => decide (v.val = 0)
  have hodd : totalCharge TG χ = true := by
    unfold totalCharge
    have haux : ∀ (L : List (Fin n)), L.Nodup →
        xorList χ L = decide ((⟨0, by omega⟩ : Fin n) ∈ L) := by
      intro L hnd
      induction L with
      | nil => simp [xorList]
      | cons x xs ih =>
          obtain ⟨hx_not, hxs_nd⟩ := List.nodup_cons.mp hnd
          rw [xorList, ih hxs_nd]
          by_cases hx0 : x = ⟨0, by omega⟩
          · subst hx0
            have hx_val : χ ⟨0, by omega⟩ = true := rfl
            simp [hx_val, hx_not]
          · have hx_val : χ x = false := by
              dsimp only [χ]; exact decide_eq_false (fun h => hx0 (Fin.ext h))
            simp [hx_val, Ne.symm hx0]
    rw [haux (List.finRange n) (List.nodup_finRange n)]
    simp
  have hunsat : (liftCNF maj5 (tseitinCNF TG χ)).Unsatisfiable :=
    liftCNF_unsat_of_unsat _ (tseitinCNF_unsat TG χ hodd)
  -- Polynomial clause-count bound `≤ n * 32 ^ k ≤ n ^ 6` (since `2 ^ k < n`)!
  have hsize_poly : (liftCNF maj5 (tseitinCNF TG χ)).length ≤ n ^ 6 := by
    have hflat_le : ∀ {α β : Type} (L : List α) (f : α → List β) (B : Nat),
        (∀ x ∈ L, (f x).length ≤ B) → (L.flatMap f).length ≤ L.length * B := by
      intro α β L f B hB
      induction L with
      | nil => simp
      | cons x xs ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
          rw [Nat.add_comm (xs.length * B) B]
          exact Nat.add_le_add (hB x List.mem_cons_self)
            (ih fun y hy => hB y (List.mem_cons_of_mem _ hy))
    have hbase_len : (tseitinCNF TG χ).length ≤ n * 2 ^ k := by
      dsimp only [tseitinCNF]
      have h1 := hflat_le (List.finRange n) (fun v => parityClausesAux (incEdges TG v) (χ v)) (2 ^ k)
        (fun v _ => by
          have hd := simpleGraphToTseitinGraph_degree G hreg v
          exact (parityClausesAux_length_le _ _).trans (by rw [hd]))
      simpa using h1
    have hbase_w : ∀ C ∈ tseitinCNF TG χ, C.length ≤ k := by
      intro C hC
      obtain ⟨v, _, hCv⟩ := List.mem_flatMap.mp hC
      have hd := simpleGraphToTseitinGraph_degree G hreg v
      have haux : ∀ (vs : List (Fin TG.numE)) (b : Bool) (cl : Clause TG.numE),
          cl ∈ parityClausesAux vs b → cl.length ≤ vs.length := by
        intro vs
        induction vs with
        | nil =>
            intro b cl hcl; cases b with
            | false => cases hcl
            | true => simp [parityClausesAux] at hcl; subst hcl; simp
        | cons e es ih =>
            intro b cl hcl
            simp only [parityClausesAux, List.mem_append, List.mem_map] at hcl
            rcases hcl with ⟨c0, hc0, rfl⟩ | ⟨c0, hc0, rfl⟩
            · exact Nat.succ_le_succ (ih (!b) c0 hc0)
            · exact Nat.succ_le_succ (ih b c0 hc0)
      exact (haux _ _ C hCv).trans (le_of_eq hd)
    have hlift_len : (liftCNF maj5 (tseitinCNF TG χ)).length ≤ n * 2 ^ k * 16 ^ k := by
      dsimp only [liftCNF]
      have h1 := hflat_le (tseitinCNF TG χ) (liftClause maj5) (16 ^ k) (fun C hC =>
        (liftClause_maj5_length_le C).trans (Nat.pow_le_pow_right (by decide) (hbase_w C hC)))
      exact h1.trans (Nat.mul_le_mul_right _ hbase_len)
    have h2k_le_n : 2 ^ k ≤ n := by
      dsimp only [n]
      exact Nat.le_mul_of_pos_right (2 ^ k) (by omega)
    have h32 : 2 ^ k * 16 ^ k = (2 ^ k) ^ 5 := by
      have h16 : 16 ^ k = (2 ^ k) ^ 4 := by
        rw [show (16 : Nat) = 2 ^ 4 by decide, ← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]
      rw [h16]; ring
    calc (liftCNF maj5 (tseitinCNF TG χ)).length
      ≤ n * 2 ^ k * 16 ^ k := hlift_len
      _ = n * (2 ^ k * 16 ^ k) := by ring
      _ = n * (2 ^ k) ^ 5 := by rw [h32]
      _ ≤ n * n ^ 5 := Nat.mul_le_mul_left n (Nat.pow_le_pow_left h2k_le_n 5)
      _ = n ^ 6 := by ring
  refine ⟨G, χ, simpleGraphToTseitinGraph_two_mul_numE G hreg, hunsat, hsize_poly, fun π => ?_⟩
  have hgap : ∀ w : Fin n → ℝ, (∑ u : Fin n, w u = 0) →
      dotProduct w (signedAdjMatrix G (fun _ => true) *ᵥ w) ≤ ((1 / 2 : ℝ) * (k : ℝ)) * dotProduct w w := by
    intro w hw0
    have h := hray w hw0
    linarith
  have hq : 8 * ((k / 16 : Nat) : ℝ) ≤ (k : ℝ) * (1 - (1 / 2 : ℝ)) := by
    have hnat : 16 * (k / 16) ≤ k := Nat.mul_div_le k 16
    have hr : (16 : ℝ) * ((k / 16 : Nat) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hnat
    linarith
  exact ei25_cor43_tseitin_maj5_bounded_depth_lb hn_ge2 G hreg (by norm_num : (1 / 2 : ℝ) < 1)
    hgap hq χ π

end SizeDepthAndCorollary43

end PNP.EI25BoundedDepthResXorTseitinLB
