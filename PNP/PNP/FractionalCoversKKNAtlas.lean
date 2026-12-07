/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.FractionalRectangleCoverCore
import PNP.KKNDirectSumAndIntegralityGapCore
import PNP.KKNFormulaSizeDualityAndBounds
import PNP.MonotoneKWAndRazborovBarrier
import PNP.KRWMonotoneVsNonMonotoneBarrier
import PNP.GPWQueryToCommLiftingTheorem

/-!
# Fractional Rectangle Covers (Karchmer–Kushilevitz–Nisan 1995) Grand Atlas

This module integrates the complete formalization of **Mauricio Karchmer, Eyal Kushilevitz, and
Noam Nisan** (*"Fractional Covers and Communication Complexity"*, *SIAM J. Discrete Math.*
**8**(1):76–92, 1995, `doi:10.1137/s0895480192238482`; preliminary *Structures 1992* version,
`doi:10.1109/sct.1992.215401`) together with its bridges to monotone Karchmer–Wigderson
separations, the KRW direct-sum frontier, and deterministic query-to-communication lifting:

1. **Exact LP Strong Duality & Formula-Size Sandwich (`PNP.FractionalRectangleCoverCore`):**
   - Proves `fracCover R = fracDual R` (`kkn_lp_duality_fracCover`), the fundamental inequality
     chain `fracCover R ≤ coverNum R ≤ leafSize R` (`fracCover_le_coverNum_le_leafSize`), and
     the non-monotone / monotone Karchmer–Wigderson specializations (`KW_f`, `MonoKW_f`).
2. **Exact Direct-Sum Multiplicativity, Lovász Gap, & Theorem 3.1
   (`PNP.KKNDirectSumAndIntegralityGapCore`):**
   - Proves exact tensor multiplicativity `fracCover (relProd R₁ R₂) = fracCover R₁ * fracCover R₂`
     (`kkn_fracCover_directSum_mul`) and `fracCover (relPow R k) = fracCover R ^ k`.
   - Proves Lovász's greedy set-cover integrality gap
     `coverNum R ≤ fracCover R * (1 + Real.log (|X| * |Y|))` (`kkn_coverNum_le_log_mul_fracCover`)
     and KKN Theorem 3.1 (`kkn_amortized_nondet_eq_log_fracCover`): amortized nondeterministic
     communication `nondetCommBits (relPow R k) / k → Real.logb 2 (fracCover R)`.
3. **The `2n` Barrier, Khrapchenko Separation, & Exact Bounds
   (`PNP.KKNFormulaSizeDualityAndBounds`):**
   - Proves KKN's `2n` non-monotone cover barrier (`coverNum (kwCommRel f) ≤ 2 * n`) and monotone
     `n` cover ceiling (`coverNum (monoKWCommRel f hf) ≤ n`).
   - Proves Khrapchenko's disjoint-partition bound (`kkn_khrapchenko_partition_lb`) and exact
     quadratic separation for `parityFn n` (`n ≥ 2`): `fracCover (kwCommRel (parityFn n)) = 2 * n`
     and `coverNum = 2 * n`, while `minDeMorganLeafSize (parityFn n) ≥ n ^ 2` (exact `(2^k)^2` at
     powers of `2`).
   - Proves exact `fracCover = coverNum = 2 ^ n` for one-sided `1`-covers of `EQ_n` and `DISJ_n`
     (via fooling-set duality) and `fracCover (neqOneCoverRel n) = 4 * (1 - 2⁻¹ ^ n) < 4` vs.
     `n ≤ coverNum (neqOneCoverRel n) ≤ 2 * n` (`n ≥ 1`), showing tightness of Lovász's gap.
4. **Published Bridges & Scope Boundaries:**
   - **Razborov Clique-vs-Coloring Barrier (`PNP.MonotoneKWAndRazborovBarrier`):**
     For any monotone separator `f` on `n * n` bits (`2 ≤ t`, `256 * t ^ 8 ≤ n`),
     `coverNum (monoKWCommRel f hf) ≤ n * n` (KKN cover ceiling), yet any monotone KW protocol
     has depth `≥ t` (`kw_clique_depth_lower_bound`), highlighting why rectangle cover alone
     misses monotone formula lower bounds.
   - **KRW Frontier (`PNP.KRWMonotoneVsNonMonotoneBarrier`):**
     Links the verified KKN direct-sum equality for fractional covers (`C_frac`) and the `2n`
     cover barrier with `krw_direct_sum_and_nc1_frontier_atlas` (noting explicitly that
     `KRWConjecture` within `KRWFrontierAtlas` is an unproved hypothesis for `P ⊄ NC¹`).
   - **GPW Lifting (`PNP.GPWQueryToCommLiftingTheorem`):**
     Pairs `gpw_lifting_bool_fn_tight` / `gpw_lifting_rel` (deterministic lifted communication vs.
     query depth) alongside KKN Theorem 3.1 (amortized nondeterministic communication vs.
     `log₂ C_frac`).
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.FractionalCoversKKNAtlas

open Classical
open PNP.FiniteSearch (Assignment)
open PNP.MonotoneKWAndRazborovBarrier
  (parityFn cliqueAssign coloringAssign kw_clique_depth_lower_bound)
open PNP.KRWBlockCompositionCore (CommProtocol minDeMorganLeafSize)
open PNP.KRWMonotoneVsNonMonotoneBarrier
  (IsMonotone KRWFrontierAtlas krw_direct_sum_and_nc1_frontier_atlas)
open PNP.SemiMonotoneKRWComposition (minMonoLeafSize)
open PNP.DeterministicQueryLiftingCore
  (HasDTDepth HasCCCost HasRelDTDepth HasRelCCCost liftedFn liftedRel)
open PNP.GPWQueryToCommLiftingTheorem
  (gpw_lifting_bool_fn_tight gpw_lifting_rel)
open PNP.FractionalRectangleCoverCore
open PNP.KKNDirectSumAndIntegralityGapCore
open PNP.KKNFormulaSizeDualityAndBounds

/-- **Razborov Clique-vs-Coloring Bridge (`kkn_razborov_clique_cover_vs_depth`):**
Contrasts the polynomial `≤ n * n` monotone rectangle cover ceiling of `monoKWCommRel f hf`
against the unconditional `t ≤ π.depth` monotone Karchmer–Wigderson depth lower bound
(`kw_clique_depth_lower_bound`) for monotone clique-coloring separators (`256 * t ^ 8 ≤ n`). -/
theorem kkn_razborov_clique_cover_vs_depth {t n : Nat} (ht : 2 ≤ t) (hn : 256 * t ^ 8 ≤ n)
    {f : Assignment (n * n) → Bool} (hf : IsMonotone f)
    (hpos : ∀ S : Finset (Fin n), S.card = t ^ 2 + 1 → f (cliqueAssign S) = true)
    (hneg : ∀ col : Fin n → Fin (t ^ 2), f (coloringAssign col) = false) :
    (fracCover (monoKWCommRel f hf) ≤ (coverNum (monoKWCommRel f hf) : ℝ) ∧
      coverNum (monoKWCommRel f hf) ≤ n * n) ∧
    ∀ {π : MonotoneKWAndRazborovBarrier.KWProtocol (n * n)},
      π.SolvesMonoKW f → t ≤ π.depth := by
  refine ⟨⟨fracCover_le_coverNum (monoKWCommRel f hf),
    (kkn_monotone_fracCover_le_n f hf).1⟩, fun hsol =>
      kw_clique_depth_lower_bound ht hn hpos hneg hsol⟩

/-- **GPW Lifting Bridge (`kkn_gpw_lifting_bridge`):**
Packages tight deterministic query-to-communication lifting (`gpw_lifting_bool_fn_tight`,
`gpw_lifting_rel`) alongside KKN's amortized nondeterministic communication theorem. -/
theorem kkn_gpw_lifting_bridge :
    (∀ {n M : Nat} {α : Type}, 1 ≤ n → 256 * n ≤ M → ∀ f : Assignment n → α,
      (∀ d : Nat, HasDTDepth f d →
        HasCCCost (liftedFn f (M ^ 5)) (d * (Nat.log 2 (M ^ 5) + 2)) ∧
        d * (Nat.log 2 (M ^ 5) + 2) ≤ 2 * (d * Nat.log 2 (M ^ 5))) ∧
      (∀ c : Nat, HasCCCost (liftedFn f (M ^ 5)) c →
        ∃ d : Nat, HasDTDepth f d ∧ d * Nat.log 2 (M ^ 5) ≤ 12 * c)) ∧
    (∀ {n M c : Nat} {α : Type}, 1 ≤ n → 256 * n ≤ M →
        ∀ {R : Assignment n → α → Prop},
      HasRelCCCost (liftedRel R (M ^ 5)) c →
      ∃ d : Nat, HasRelDTDepth R d ∧ d * Nat.log 2 (M ^ 5) ≤ 12 * c) := by
  refine ⟨fun hn hM f => gpw_lifting_bool_fn_tight hn hM f, ?_⟩
  intro n M c α hn hM R hcc
  obtain ⟨d, hdt, _, hmul5⟩ := gpw_lifting_rel hn hM hcc
  exact ⟨d, hdt, hmul5⟩

/-- **Grand KKN 1995 Fractional Cover & Communication Complexity Atlas
(`FractionalCoversKKN95Atlas`):**
Unifies all verified KKN results (LP strong duality, direct-sum multiplicativity, Lovász
integrality gap, Theorem 3.1 amortized nondeterministic communication, the `2n` cover barrier,
Khrapchenko's quadratic parity separation, and exact `EQ_n` / `DISJ_n` / `NEQ_n` bounds) with
the monotone clique, KRW frontier, and GPW lifting bridges. -/
structure FractionalCoversKKN95Atlas : Prop where
  -- Exact LP strong duality `fracCover R = fracDual R`.
  lp_duality_fracCover :
    ∀ {X Y O : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
      (R : CommRel X Y O), fracCover R = fracDual R
  -- Fundamental chain `fracCover R ≤ coverNum R ≤ leafSize R`.
  fracCover_le_coverNum_le_leafSize :
    ∀ {X Y O : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
      (R : CommRel X Y O), R.IsTotal → (∃ π : CommProtocol X Y O, π.SolvesRel R.dom R.rel) →
      fracCover R ≤ (coverNum R : ℝ) ∧ coverNum R ≤ leafSize R
  -- Formula-size and monotone-formula-size lower bounds via `KW_f` and `MonoKW_f`.
  kw_and_monoKW_formula_duality :
    (∀ {n : Nat} (f : Assignment n → Bool),
      fracCover (kwCommRel f) ≤ (coverNum (kwCommRel f) : ℝ) ∧
      coverNum (kwCommRel f) ≤ minDeMorganLeafSize f) ∧
    (∀ {n : Nat} (f : Assignment n → Bool) (hf : IsMonotone f),
      fracCover (monoKWCommRel f hf) ≤ (coverNum (monoKWCommRel f hf) : ℝ) ∧
      coverNum (monoKWCommRel f hf) ≤ minMonoLeafSize f)
  -- Exact KKN direct-sum multiplicativity `C_frac(R₁ ⊗ R₂) = C_frac(R₁) · C_frac(R₂)` and powers.
  direct_sum_multiplicativity :
    (∀ {X₁ Y₁ O₁ X₂ Y₂ O₂ : Type} [Fintype X₁] [DecidableEq X₁] [Fintype Y₁] [DecidableEq Y₁]
        [Fintype X₂] [DecidableEq X₂] [Fintype Y₂] [DecidableEq Y₂]
        (R₁ : CommRel X₁ Y₁ O₁) (R₂ : CommRel X₂ Y₂ O₂),
      fracCover (relProd R₁ R₂) = fracCover R₁ * fracCover R₂) ∧
    (∀ {X Y O : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
        (R : CommRel X Y O) (k : Nat),
      fracCover (relPow R k) = (fracCover R) ^ k)
  -- Lovász / KKN greedy set-cover integrality gap `C(R) ≤ C_frac(R) · (1 + ⌈ln |X||Y|⌉)`.
  lovasz_integrality_gap :
    ∀ {X Y O : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
      (R : CommRel X Y O),
      (coverNum R : ℝ) ≤ fracCover R * (1 + Real.log (Fintype.card X * Fintype.card Y)) ∧
      (coverNum R : ℝ) ≤
        fracCover R * (1 + (Nat.ceil (Real.log (Fintype.card X * Fintype.card Y)) : ℝ))
  -- KKN Theorem 3.1: `lim_{k → ∞} (1/k) N(R^{⊗ k}) = log₂ C_frac(R)`.
  amortized_nondet_comm_thm31 :
    ∀ {X Y O : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
      (R : CommRel X Y O), (∃ x y, R.dom x y) →
      Filter.Tendsto (fun k : Nat => (nondetCommBits (relPow R k) : ℝ) / (k : ℝ))
        Filter.atTop (nhds (Real.logb 2 (fracCover R)))
  -- Exact `2n` non-monotone and `n` monotone fractional-cover ceilings.
  nonmonotone_2n_cover_barrier :
    (∀ {n : Nat} (f : Assignment n → Bool),
      coverNum (kwCommRel f) ≤ 2 * n ∧ fracCover (kwCommRel f) ≤ (2 * n : ℝ)) ∧
    (∀ {n : Nat} (f : Assignment n → Bool) (hf : IsMonotone f),
      coverNum (monoKWCommRel f hf) ≤ n ∧ fracCover (monoKWCommRel f hf) ≤ (n : ℝ))
  -- Khrapchenko disjoint-partition bound and exact quadratic separation on `Parity_n`.
  khrapchenko_partition_and_parity_sep :
    (∀ {n : Nat} (f : Assignment n → Bool) (S : Finset (Rect (KWAlice f) (KWBob f))),
      (∀ q ∈ S, (kwCommRel f).IsMonoRect q) →
      (∀ q₁ ∈ S, ∀ q₂ ∈ S, q₁ ≠ q₂ → Disjoint (q₁.A ×ˢ q₁.B) (q₂.A ×ˢ q₂.B)) →
      (∀ x : KWAlice f, ∀ y : KWBob f, ∃ q ∈ S, x ∈ q.A ∧ y ∈ q.B) →
      ∀ (E : Finset (KWAlice f × Fin n)),
      (∀ p ∈ E, f (Function.update p.1.1 p.2 (!p.1.1 p.2)) = false) →
      (E.card : ℝ) ^ 2 ≤
        (S.card : ℝ) * (Fintype.card (KWAlice f) : ℝ) * (Fintype.card (KWBob f) : ℝ)) ∧
    (∀ n : Nat, 2 ≤ n →
      fracCover (kwCommRel (parityFn n)) = 2 * (n : ℝ) ∧
      coverNum (kwCommRel (parityFn n)) = 2 * n ∧
      (fracCover (kwCommRel (parityFn n))) ^ 2 ≤ 4 * (minDeMorganLeafSize (parityFn n) : ℝ)) ∧
    (∀ k : Nat, 1 ≤ k →
      fracCover (kwCommRel (parityFn (2 ^ k))) = 2 * ((2 ^ k : Nat) : ℝ) ∧
      minDeMorganLeafSize (parityFn (2 ^ k)) = (2 ^ k) ^ 2)
  -- Exact `EQ_n`, `DISJ_n`, and `NEQ_n` fractional/combinatorial covers and tight gap.
  exact_eq_disj_neq_bounds :
    (∀ n : Nat,
      fracCover (eqOneCoverRel n) = (2 : ℝ) ^ n ∧ coverNum (eqOneCoverRel n) = 2 ^ n) ∧
    (∀ n : Nat,
      fracCover (disjOneCoverRel n) = (2 : ℝ) ^ n ∧ coverNum (disjOneCoverRel n) = 2 ^ n) ∧
    (∀ n : Nat, 1 ≤ n →
      fracCover (neqOneCoverRel n) = 4 * (1 - (2 : ℝ)⁻¹ ^ n) ∧
      fracCover (neqOneCoverRel n) < 4 ∧
      (n : ℝ) / 4 < (coverNum (neqOneCoverRel n) : ℝ) / fracCover (neqOneCoverRel n) ∧
      Nat.clog 2 n ≤ nondetCommBits (neqOneCoverRel n))
  -- Razborov monotone `CLIQUE` depth bound vs. polynomial monotone cover ceiling.
  razborov_clique_vs_mono_cover_ceiling :
    ∀ {t n : Nat}, 2 ≤ t → 256 * t ^ 8 ≤ n →
      ∀ {f : Assignment (n * n) → Bool} (hf : IsMonotone f),
      (∀ S : Finset (Fin n), S.card = t ^ 2 + 1 → f (cliqueAssign S) = true) →
      (∀ col : Fin n → Fin (t ^ 2), f (coloringAssign col) = false) →
      (fracCover (monoKWCommRel f hf) ≤ (coverNum (monoKWCommRel f hf) : ℝ) ∧
        coverNum (monoKWCommRel f hf) ≤ n * n) ∧
      ∀ {π : MonotoneKWAndRazborovBarrier.KWProtocol (n * n)},
        π.SolvesMonoKW f → t ≤ π.depth
  -- KRW direct-sum & `NC¹` frontier synthesis (with conditional `KRWConjecture → P ⊄ NC¹`).
  krw_frontier_atlas : KRWFrontierAtlas
  -- GPW deterministic query-to-communication lifting bridge.
  gpw_query_to_comm_lifting :
    (∀ {n M : Nat} {α : Type}, 1 ≤ n → 256 * n ≤ M → ∀ f : Assignment n → α,
      (∀ d : Nat, HasDTDepth f d →
        HasCCCost (liftedFn f (M ^ 5)) (d * (Nat.log 2 (M ^ 5) + 2)) ∧
        d * (Nat.log 2 (M ^ 5) + 2) ≤ 2 * (d * Nat.log 2 (M ^ 5))) ∧
      (∀ c : Nat, HasCCCost (liftedFn f (M ^ 5)) c →
        ∃ d : Nat, HasDTDepth f d ∧ d * Nat.log 2 (M ^ 5) ≤ 12 * c)) ∧
    (∀ {n M c : Nat} {α : Type}, 1 ≤ n → 256 * n ≤ M →
        ∀ {R : Assignment n → α → Prop},
      HasRelCCCost (liftedRel R (M ^ 5)) c →
      ∃ d : Nat, HasRelDTDepth R d ∧ d * Nat.log 2 (M ^ 5) ≤ 12 * c)

/-- **Master Theorem (`fractional_covers_kkn95_grand_atlas`):**
All pillars of the Karchmer–Kushilevitz–Nisan fractional cover framework and its monotone,
KRW, and GPW bridges hold unconditionally in `PNP`. -/
theorem fractional_covers_kkn95_grand_atlas : FractionalCoversKKN95Atlas where
  lp_duality_fracCover := kkn_lp_duality_fracCover
  fracCover_le_coverNum_le_leafSize := by
    intro X Y O _ _ _ _ R hTot hex
    exact FractionalRectangleCoverCore.fracCover_le_coverNum_le_leafSize hTot hex
  kw_and_monoKW_formula_duality :=
    ⟨fun f => ⟨(kkn_formula_size_ge_fracCover f).1, (kkn_formula_size_ge_fracCover f).2.1⟩,
     fun f hf => ⟨(kkn_mono_formula_size_ge_fracCover f hf).1,
       (kkn_mono_formula_size_ge_fracCover f hf).2.1⟩⟩
  direct_sum_multiplicativity :=
    ⟨fun R₁ R₂ => kkn_fracCover_directSum_mul R₁ R₂, fun R k => kkn_fracCover_pow R k⟩
  lovasz_integrality_gap := kkn_coverNum_le_log_mul_fracCover
  amortized_nondet_comm_thm31 := fun R hne => (kkn_amortized_nondet_eq_log_fracCover R hne).1
  nonmonotone_2n_cover_barrier :=
    ⟨fun f => kkn_nonmonotone_fracCover_le_2n f,
     fun f hf => kkn_monotone_fracCover_le_n f hf⟩
  khrapchenko_partition_and_parity_sep :=
    ⟨fun f S hmono hdisj hcov E hE => kkn_khrapchenko_partition_lb f S hmono hdisj hcov E hE,
     (kkn_parity_quadratic_separation).2.1,
     (kkn_parity_quadratic_separation).2.2⟩
  exact_eq_disj_neq_bounds :=
    ⟨fun n => ⟨(kkn_eq_fracCover_exact n).1, (kkn_eq_fracCover_exact n).2.1⟩,
     fun n => ⟨(kkn_disj_fracCover_exact n).1, (kkn_disj_fracCover_exact n).2.1⟩,
     fun n hn =>
       let h1 := kkn_neq_fracCover_exact hn
       let h2 := kkn_neq_tight_integrality_gap hn
       ⟨h1.1, h1.2, h2.1, h2.2.1⟩⟩
  razborov_clique_vs_mono_cover_ceiling := by
    intro t n ht hn f hf hpos hneg
    exact kkn_razborov_clique_cover_vs_depth ht hn hf hpos hneg
  krw_frontier_atlas := krw_direct_sum_and_nc1_frontier_atlas
  gpw_query_to_comm_lifting := kkn_gpw_lifting_bridge

end PNP.FractionalCoversKKNAtlas
