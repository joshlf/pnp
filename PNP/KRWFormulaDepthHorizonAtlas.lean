/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PredictabilityAndDeficiencyCore
import PNP.SemiMonotoneKRWComposition
import PNP.DinurMeirTopDownFormulaDepth
import PNP.KRWBlockCompositionCore
import PNP.UniversalRelationKRWLowerBound
import PNP.MultiplexorAndKRWToPNotInNC1
import PNP.KRWMonotoneVsNonMonotoneBarrier
import PNP.MonotoneKWAndRazborovBarrier
import PNP.SpiraFormulaBalancing
import PNP.MonotoneNCHierarchyCore
import PNP.MonotoneNCHierarchySeparations
import PNP.RazMcKenzieLiftingTheorem

/-!
# Grand `NC¹` / `KRW` / `mNC` Formula-Depth Horizon Atlas

This module synthesizes our complete formula-depth, communication-lifting, top-down potential, and
composition-hardness stack into a single kernel-checked atlas (`krw_gmww_monotone_depth_horizon_atlas`)
contrasting the unconditionally proved monotone, semi-monotone, universal-relation, and compositional
Khrapchenko regimes against the remaining non-monotone `f ⋄ g` frontier separating `P` from `NC¹`.

## Related Mechanizations

Standalone Boolean Karchmer–Wigderson duality, Khrapchenko's theorem, Spira balancing, and Andreev's
method have independent mechanizations in `cslib-frontier` (`KarchmerWigderson.lean`,
`Khrapchenko.lean`, `KhrapchenkoDepth.lean`, `Spira.lean`, and `Andreev.lean`). The present atlas
unifies our repository's monotone `NC` hierarchy separations, Raz–McKenzie query-to-KW lifting,
Gavinsky–Meir–Weinstein–Wigderson (*SICOMP* 2018) deficiency-based universal-relation and
semi-monotone composition theorems, Dinur–Meir (*ToC* 2018) top-down potential and arbitrary-`(f, g)`
compositional Khrapchenko / noise-resilient parity bounds, and conditional `KRWConjecture → P ⊄ NC¹`
with exact non-monotone cancellation barriers.

## Main Structures and Theorems

1. **`MonotoneVsNonMonotoneKWHorizon` / `monotone_vs_nonmonotone_kw_horizon_bridge`:**
   Bridges monotone and non-monotone KW leaf-size and depth dualities, Spira balancing in both
   regimes (`MonoFormula`, `DeMorganFormula`, `BForm`), Raz–McKenzie structured query-to-KW lifting
   for `PyrGen(h, M^5)`, strict `mNC` hierarchy separations (`mNC^i ⊊ mNC^{i+1}`, `mNC ⊊ mP`,
   `mNL ⊊ mP`), Razborov–Alon–Boppana exponential monotone lower bounds, and parity monotone
   inapproximability.
2. **`GMWWSemiMonotoneCompositionPackage` / `gmww_semi_monotone_composition_package`:**
   Collects the finite-domain rectangular deficiency calculus (`exists_leafRect_depth_deficiency`,
   `commProtocol_depth_ge_of_rectangle_density`, predictability conditioning, product subadditivity),
   semi-monotone `mKW(f) ⋄ U_k` upper/lower bounds (`semiMono_gmww_leafCount_lower_bound`,
   `semiMono_gmww_depth_lower_bound`, `semiMono_clique_univRel_depth_lb`,
   `semiMono_pyrGen_univRel_depth_lb`), and deficiency-based GMWW bounds for `KW(f) ⋄ U_k` and
   `U_m ⋄ U_n`.
3. **`TopDownKRWFormulaComplexityPackage` / `top_down_krw_formula_complexity_package`:**
   Packages the Dinur–Meir top-down subadditive potential master theorems, weighted bipartite
   edge-mass potentials, arbitrary-`(f, g)` compositional Khrapchenko leaf-size and depth bounds
   (`khrapchenko_blockComp_leafSize_lb`, `khrapchenko_blockComp_depth_lb`), exact `f ⋄ PARITY_k`
   bounds (including sharp `or2Fn ⋄ xor2Fn` tightness), and variable-restriction shrinkage plus
   noise-resilient `f ⋄ PARITY_k` formula lower bounds (`blockComp_parity_noise_resilient_lb`).
4. **`KRWGMWWHorizonAtlas` / `krw_gmww_monotone_depth_horizon_atlas` &
   `monotone_vs_nonmonotone_composition_dichotomy`:**
   Unifies all three packages with `KRWFrontierAtlas` (`muxLanguage ∈ NC¹`, `KW(f ⋄ g) ≤ KW(f ⋄ MUX)`,
   `KRWConjecture → P ⊄ NC¹` and super-polynomial formula size, monotone `0`-bit composition
   reduction) and the exact non-monotone off-promise conflicting-block, `0`-bit padding, and negation
   cancellation obstructions (`strong_kw_comp_reduction_blocked`, `nonmonotone_zeroBit_padding_fails`,
   `krw_negation_cancellation_barrier`).
-/

namespace PNP.KRWFormulaDepthHorizonAtlas

open PNP.FiniteSearch (Assignment)
open PNP.BoundedDepthFregeAndInterpolation (MonotoneCircuit)
open PNP.FregeTreeAndDepth (BForm)
open PNP.MonotoneKWAndRazborovBarrier
  (MonoFormula KWProtocol cliqueAssign coloringAssign parityFn SeparatesCliqueColoring
    parityInterpCircuit kw_monotone_depth_iff)
open PNP.SpiraFormulaBalancing (spiraBalance)
open PNP.TreeCPDensityCore (tri tri_mono pebPyrCNF hasDTBool)
open PNP.SecondOrderBoundedArith (InNC1 InBM_P)
open PNP.ConstructiveKarpLipton (Word)
open PNP.MonotoneNCHierarchyCore
  (BoolFamily IsMonotoneFamily InMonotoneNCLevel InMonotoneP InMonotoneNC InMonotoneNL
    ComputesMonoFn circuitDepth pyrGenVars pyrGenEval pyrGenCircuit)
open PNP.RazMcKenzieLiftingTheorem (razMcKenzie_lifted_kw_lifting)
open PNP.MonotoneNCHierarchySeparations
  (monotone_nc_strict_hierarchy monotone_p_not_subseteq_monotone_nc
    monotone_nl_strict_subset_monotone_p monotone_vs_nonmonotone_nc_barrier_atlas)
open PNP.KRWBlockCompositionCore
open PNP.UniversalRelationKRWLowerBound
open PNP.MultiplexorAndKRWToPNotInNC1
open PNP.KRWMonotoneVsNonMonotoneBarrier
open PNP.PredictabilityAndDeficiencyCore
open PNP.SemiMonotoneKRWComposition
open PNP.DinurMeirTopDownFormulaDepth

/-! ## Section 1: Monotone vs. Non-Monotone KW & `mNC` Formula-Depth Bridge -/

/-- **Monotone vs. Non-Monotone KW & Formula-Depth Horizon (`MonotoneVsNonMonotoneKWHorizon`):**
Bundles the verified duality, balancing, Raz–McKenzie lifting, strict `mNC` hierarchy, and
Razborov–Alon–Boppana / parity monotone inapproximability theorems. -/
structure MonotoneVsNonMonotoneKWHorizon : Prop where
  -- Exact monotone KW leaf-count / `monoLeafSize` duality.
  mono_kw_leafCount_duality : ∀ {n : Nat}, 0 < n → ∀ (f : Assignment n → Bool) (s : Nat),
    (∃ π : CommProtocol (Assignment n) (Assignment n) (Fin n),
      π.leafCount ≤ s ∧ π.SolvesRel (fun x y => f x = true ∧ f y = false) kwMonoRel) ↔
      ∃ φ : MonoFormula n, monoLeafSize φ ≤ s ∧ ∀ x : Assignment n, φ.eval x = f x
  -- Monotone KW minimum leaf-count equivalence (`minMonoLeafSize`).
  mono_kw_min_leafCount_eq : ∀ {n : Nat}, 0 < n → ∀ (f : Assignment n → Bool), IsMonotone f →
    (∃ π : CommProtocol (Assignment n) (Assignment n) (Fin n),
      π.leafCount ≤ minMonoLeafSize f ∧
        π.SolvesRel (fun x y => f x = true ∧ f y = false) kwMonoRel) ∧
    (∀ π : CommProtocol (Assignment n) (Assignment n) (Fin n),
      π.SolvesRel (fun x y => f x = true ∧ f y = false) kwMonoRel →
        minMonoLeafSize f ≤ π.leafCount)
  -- Monotone Spira depth balancing: `minMonoDepth f ≤ 4 * log2 (minMonoLeafSize f) + 5`.
  mono_spira_depth_balance : ∀ {n : Nat} {f : Assignment n → Bool}, IsMonotone f →
    minMonoDepth f ≤ 4 * Nat.log2 (minMonoLeafSize f) + 5
  -- Exact non-monotone KW depth duality (`minKWDepth = minDeMorganDepth`).
  nonmono_kw_depth_duality : ∀ {n : Nat}, 0 < n → ∀ (f : Assignment n → Bool),
    (∃ π, π.depth ≤ minDeMorganDepth f ∧ SolvesKW π f) ∧
    (∀ π : CommProtocol (Assignment n) (Assignment n) (Fin n),
      SolvesKW π f → minDeMorganDepth f ≤ π.depth)
  -- Exact non-monotone KW leaf-size duality (`minKWLeafCount = minDeMorganLeafSize`).
  nonmono_kw_leafSize_duality : ∀ {n : Nat}, 0 < n → ∀ (f : Assignment n → Bool),
    (∃ π, π.leafCount ≤ minDeMorganLeafSize f ∧ SolvesKW π f) ∧
    (∀ π : CommProtocol (Assignment n) (Assignment n) (Fin n),
      SolvesKW π f → minDeMorganLeafSize f ≤ π.leafCount)
  -- Non-monotone Spira depth balancing on `DeMorganFormula`.
  nonmono_spira_depth_balance : ∀ {n : Nat} (f : Assignment n → Bool),
    minDeMorganDepth f ≤ 6 * Nat.log2 (3 * minDeMorganLeafSize f + 2) + 4
  -- General Spira (`1971`) balancing on `BForm` (`O(log S)` depth, polynomial size).
  bform_spira_balance : ∀ (φ : BForm) (ρ : Nat → Bool),
    (spiraBalance φ).bEval ρ = φ.bEval ρ ∧
    (spiraBalance φ).bDepth ≤ 6 * Nat.log2 (φ.bSize + 2) + 4 ∧
    (spiraBalance φ).bSize ≤ 6 * (φ.bSize + 1) ^ 4
  -- Strict monotone `NC` hierarchy (`mNC^i ⊊ mNC^{i+1}` for all `i ≥ 1`).
  mnc_strict_hierarchy : ∀ i : Nat, 1 ≤ i →
    ∃ F : BoolFamily, IsMonotoneFamily F ∧
      InMonotoneNCLevel (i + 1) F ∧ ¬ InMonotoneNCLevel i F
  -- Strict separation `mNC ⊊ mP`.
  mp_not_subset_mnc :
    ∃ F : BoolFamily, IsMonotoneFamily F ∧ InMonotoneP F ∧ ¬ InMonotoneNC F
  -- Strict separation `mNL ⊊ mP`.
  mnl_strict_subset_mp :
    (∀ F : BoolFamily, InMonotoneNL F → InMonotoneP F) ∧
    (∃ F : BoolFamily, IsMonotoneFamily F ∧ InMonotoneP F ∧ ¬ InMonotoneNL F)
  -- Raz–McKenzie structured query-to-KW lifting for `PyrGen(h, M^5)`.
  raz_mckenzie_lifting : ∀ (h M : Nat) (_hh : 4 ≤ h) (_hM : 256 * tri h ≤ M),
    let m := M ^ 5
    have hm : 1 ≤ m := Nat.pow_pos (by
      have htri : 1 ≤ tri h := Nat.le_trans (by decide : 1 ≤ tri 1) (tri_mono (by omega))
      omega)
    let C0 := pyrGenCircuit h m (by omega) hm
    hasDTBool (pebPyrCNF h (by omega)) (fun _ => none) (h - 2) = false ∧
    ComputesMonoFn C0 (pyrGenEval h m (by omega) hm) ∧
    C0.size ≤ 3 * tri (h - 1) * m ^ 3 + 2 * m ∧
    circuitDepth C0 ≤
      (h - 1) * (Nat.log 2 (m ^ 2 + 1) + 3) + (Nat.log 2 (m + 1) + 2) ∧
    (∀ π : KWProtocol (pyrGenVars h m),
      π.SolvesMonoKW (pyrGenEval h m (by omega) hm) →
      (h - 1) * Nat.log 2 M ≤ 2 * π.depth) ∧
    (∀ φ : MonoFormula (pyrGenVars h m),
      (∀ z, φ.eval z = pyrGenEval h m (by omega) hm z) →
      (h - 1) * Nat.log 2 M ≤ 2 * φ.depth) ∧
    (∀ C : MonotoneCircuit (pyrGenVars h m),
      ComputesMonoFn C (pyrGenEval h m (by omega) hm) →
      (h - 1) * Nat.log 2 M ≤ 2 * circuitDepth C)
  -- Razborov–Alon–Boppana exponential monotone lower bound on `CLIQUE`.
  razborov_clique_exp_lb : ∀ (t n : Nat), 2 ≤ t → 256 * t ^ 8 ≤ n →
    ∀ C : MonotoneCircuit (n * n), SeparatesCliqueColoring n (t ^ 2 + 1) C → 2 ^ t ≤ C.size
  -- Linear non-monotone parity circuit vs. exponential monotone inapproximability.
  parity_linear_vs_monotone_inapprox : ∀ (m : Nat), 2 ≤ m →
    ((parityInterpCircuit m).WellFormed ∧
     (parityInterpCircuit m).size = 4 * m ∧
     ∀ x : Assignment m, (parityInterpCircuit m).eval x = parityFn m x) ∧
    (∀ C : MonotoneCircuit m,
      2 ^ (m - 2) ≤
        (Finset.univ.filter (fun x : Assignment m => C.eval x ≠ parityFn m x)).card)

/-- **Monotone vs. Non-Monotone KW Bridge Theorem (`monotone_vs_nonmonotone_kw_horizon_bridge`):**
All thirteen components of `MonotoneVsNonMonotoneKWHorizon` hold unconditionally. -/
theorem monotone_vs_nonmonotone_kw_horizon_bridge : MonotoneVsNonMonotoneKWHorizon := by
  have hatlas := monotone_vs_nonmonotone_nc_barrier_atlas
  refine
    { mono_kw_leafCount_duality := fun hn f s => kw_monotone_leafCount_iff hn f s
      mono_kw_min_leafCount_eq := fun hn f hf => kw_min_leafCount_eq_monoLeafSize hn f hf
      mono_spira_depth_balance := fun hf => monoDepth_le_spira_log_leafSize hf
      nonmono_kw_depth_duality := fun hn f => kw_min_depth_eq_deMorganDepth hn f
      nonmono_kw_leafSize_duality := fun hn f => kw_min_leafCount_eq_deMorganLeafSize hn f
      nonmono_spira_depth_balance := fun f => deMorganDepth_le_spira_log_leafSize f
      bform_spira_balance := hatlas.2.2.2.2.2.2
      mnc_strict_hierarchy := monotone_nc_strict_hierarchy
      mp_not_subset_mnc := monotone_p_not_subseteq_monotone_nc
      mnl_strict_subset_mp := monotone_nl_strict_subset_monotone_p
      raz_mckenzie_lifting := fun h M hh hM => razMcKenzie_lifted_kw_lifting h M hh hM
      razborov_clique_exp_lb := fun t n ht hn C hsep => hatlas.2.2.2.2.1 t n ht hn C hsep
      parity_linear_vs_monotone_inapprox := fun m hm => hatlas.2.2.2.2.2.1 m hm }

/-! ## Section 2: Deficiency Calculus & GMWW / Semi-Monotone KRW Composition Package -/

/-- **Deficiency Calculus & GMWW / Semi-Monotone Composition Package
(`GMWWSemiMonotoneCompositionPackage`):**
Collects our rectangular min-entropy deficiency conservation laws, predictability conditioning,
semi-monotone `mKW(f) ⋄ R` and `mKW(f) ⋄ U_k` upper and lower bounds (including explicit
`mKW(CLIQUE) ⋄ U_k` and `mKW(PyrGen) ⋄ U_k` separations), and deficiency-based GMWW lower bounds
for `KW(f) ⋄ U_k` and `U_m ⋄ U_n`. -/
structure GMWWSemiMonotoneCompositionPackage : Prop where
  -- Protocol split / deficiency conservation: there exists a leaf losing at most `p.depth` bits.
  leaf_rect_depth_deficiency : ∀ {X Y Out : Type} (p : CommProtocol X Y Out)
    (A : Finset X) (B : Finset Y), A.Nonempty → B.Nonempty →
    ∃ r ∈ leafRects p A B,
      r.2.1.Nonempty ∧ r.2.2.Nonempty ∧
      A.card * B.card ≤ 2 ^ p.depth * (r.2.1.card * r.2.2.card) ∧
      (∀ UX UY d, HasRectDeficiencyAtMost UX UY A B d →
        HasRectDeficiencyAtMost UX UY r.2.1 r.2.2 (d + p.depth))
  -- General rectangle-density / fooling-distribution protocol depth lower bound.
  rectangle_density_depth_lb : ∀ {X Y Out : Type} (p : CommProtocol X Y Out)
    (A UX : Finset X) (B UY : Finset Y) (d K : Nat),
    A.Nonempty → B.Nonempty →
    HasRectDeficiencyAtMost UX UY A B d →
    (∀ r ∈ leafRects p A B, r.2.1.Nonempty → r.2.2.Nonempty →
      2 ^ K * (r.2.1.card * r.2.2.card) ≤ UX.card * UY.card) →
    K ≤ d + p.depth
  -- Balanced bit unpredictability: determining a balanced bit forces `≥ 1` bit of deficiency.
  balanced_bit_unpredictable : ∀ {α : Type} {U A : Finset α} (bit : α → Bool),
    A ⊆ U →
    (2 * (U.filter (fun x => bit x = true)).card = U.card ∧
      2 * (U.filter (fun x => bit x = false)).card = U.card) →
    (∃ b : Bool, ∀ x ∈ A, bit x = b) →
    2 * A.card ≤ U.card
  -- Conditioning on a `c`-predictable block drops residual deficiency by `c` bits.
  conditioning_reduces_deficiency : ∀ {m k d c : Nat}
    [DecidableEq (Fin m → Assignment k)] [DecidableEq (Assignment k)], 1 ≤ m → c ≤ k →
    ∀ (S : Finset (Fin m → Assignment k)) (i : Fin m) (u : Assignment k),
    HasDeficiencyAtMost Finset.univ S d →
    S.card ≤ 2 ^ (k - c) * (rowFiber S i u).card →
    ((rowFiber S i u).image (maskRow i)).card = (rowFiber S i u).card ∧
      2 ^ c * 2 ^ ((m - 1) * k) ≤ 2 ^ d * ((rowFiber S i u).image (maskRow i)).card
  -- Product-domain deficiency subadditivity across block-composed spaces.
  product_deficiency_subadd : ∀ {m k d₁ d₂ : Nat}
    [DecidableEq (Fin m → Assignment k)] [DecidableEq (Assignment k)], 1 ≤ m →
    ∀ (S : Finset (Fin m → Assignment k)) (i : Fin m),
    2 ^ d₁ * (dropBlockProj S i).card ≤ 2 ^ ((m - 1) * k) →
    (∀ M ∈ dropBlockProj S i, 2 ^ d₂ * (colFiber S i M).card ≤ 2 ^ k) →
    2 ^ (d₁ + d₂) * S.card ≤ 2 ^ (m * k)
  -- Protocol composition for `mKW(f) ⋄ R` (`semiMonoRelComp`).
  semiMono_relComp_compose : ∀ {m : Nat} {XDom YDom Out : Type}
    (f : Assignment m → Bool) (DomR : XDom → YDom → Prop) (R : XDom → YDom → Out → Prop)
    (π_f : CommProtocol (Assignment m) (Assignment m) (Fin m))
    (p_R : CommProtocol XDom YDom Out),
    π_f.SolvesRel (fun a b => f a = true ∧ f b = false) kwMonoRel →
    p_R.SolvesRel DomR R →
    SolvesSemiMonoRelComp f DomR R (relCompProtocol π_f p_R)
  -- `KW(f ⋄ g)` reduces in `0` bits to `mKW(f) ⋄ KW(g)`.
  kw_blockComp_to_semiMono : ∀ {m k : Nat} (f : Assignment m → Bool) (g : Assignment k → Bool)
    (p : CommProtocol (Assignment m × (Fin m → Assignment k))
      (Assignment m × (Fin m → Assignment k)) (Fin m × Fin k)),
    SolvesSemiMonoRelComp f (fun _ _ => True) (kwRel g) p →
    ∃ p' : CommProtocol (Assignment (m * k)) (Assignment (m * k)) (Fin (m * k)),
      p'.depth = p.depth ∧ p'.leafCount = p.leafCount ∧ SolvesKW p' (blockComp f g)
  -- Zero-bit outer and inner projections of `mKW(f) ⋄ U_k`.
  semiMono_univ_projections : ∀ {m k : Nat}, 0 < m → 0 < k →
    ∀ (f : Assignment m → Bool), IsMonotone f → NonConstant f →
    ∀ (p : CommProtocol ((Fin m → Assignment k) × Assignment m)
      ((Fin m → Assignment k) × Assignment m) (Option (Fin m × Fin k))),
    SolvesSemiMonoUniv f k p →
    (minMonoDepth f ≤ p.depth ∧ minMonoLeafSize f ≤ p.leafCount) ∧
    (k ≤ p.depth ∧ 2 ^ k ≤ p.leafCount)
  -- Tight upper bound for `mKW(f) ⋄ U_k` from any monotone KW protocol for `f`.
  semiMono_univ_ub : ∀ {m k : Nat} (f : Assignment m → Bool)
    (π_f : CommProtocol (Assignment m) (Assignment m) (Fin m)),
    π_f.SolvesRel (fun a b => f a = true ∧ f b = false) kwMonoRel →
    ∃ p : CommProtocol ((Fin m → Assignment k) × Assignment m)
      ((Fin m → Assignment k) × Assignment m) (Option (Fin m × Fin k)),
      SolvesSemiMonoUniv f k p ∧ p.depth ≤ π_f.depth + 2 * k ∧
      p.leafCount ≤ π_f.leafCount * 2 ^ (k + 2)
  -- Unconditional semi-monotone GMWW leaf-count and depth lower bounds for `mKW(f) ⋄ U_k`.
  semiMono_gmww_lb : ∀ {m k : Nat}, 0 < m → 0 < k →
    ∀ (f : Assignment m → Bool), IsMonotone f → NonConstant f →
    ∀ (p : CommProtocol ((Fin m → Assignment k) × Assignment m)
      ((Fin m → Assignment k) × Assignment m) (Option (Fin m × Fin k))),
    SolvesSemiMonoUniv f k p →
    minMonoLeafSize f * 2 ^ k ≤
      p.leafCount * 2 ^ ((8 * (m / k) + 8) * (Nat.clog 2 m + 3)) ∧
    minMonoDepth f + 4 * k ≤
      4 * p.depth + 4 * ((8 * (m / k) + 8) * (Nat.clog 2 m + 3)) + 5
  -- Explicit `mKW(CLIQUE) ⋄ U_k` additive lower bound.
  semiMono_clique_univ_lb : ∀ {t n k : Nat}, 2 ≤ t → 256 * t ^ 8 ≤ n → 0 < k →
    ∀ (f : Assignment (n * n) → Bool), IsMonotone f →
    (∀ S : Finset (Fin n), S.card = t ^ 2 + 1 → f (cliqueAssign S) = true) →
    (∀ col : Fin n → Fin (t ^ 2), f (coloringAssign col) = false) →
    ∀ (p : CommProtocol ((Fin (n * n) → Assignment k) × Assignment (n * n))
      ((Fin (n * n) → Assignment k) × Assignment (n * n)) (Option (Fin (n * n) × Fin k))),
    SolvesSemiMonoUniv f k p →
    t + 4 * k ≤
      4 * p.depth + 4 * ((8 * (n * n / k) + 8) * (Nat.clog 2 (n * n) + 3)) + 5
  -- Explicit `mKW(PyrGen) ⋄ U_k` additive lower bound via Raz–McKenzie lifting.
  semiMono_pyrGen_univ_lb : ∀ {h M k : Nat} (hh : 4 ≤ h) (hM : 256 * tri h ≤ M) (_hk : 0 < k)
    (p : CommProtocol ((Fin (pyrGenVars h (M ^ 5)) → Assignment k) ×
        Assignment (pyrGenVars h (M ^ 5)))
      ((Fin (pyrGenVars h (M ^ 5)) → Assignment k) × Assignment (pyrGenVars h (M ^ 5)))
      (Option (Fin (pyrGenVars h (M ^ 5)) × Fin k))),
    SolvesSemiMonoUniv (pyrGenEval h (M ^ 5) (by omega)
      (Nat.pow_pos (by
        have htri1 : 1 ≤ tri h := Nat.le_trans (by decide : 1 ≤ tri 1) (tri_mono (by omega))
        omega))) k p →
    (h - 1) * Nat.log 2 M + 8 * k ≤
      8 * p.depth +
        8 * ((8 * (pyrGenVars h (M ^ 5) / k) + 8) *
          (Nat.clog 2 (pyrGenVars h (M ^ 5)) + 3)) + 10
  -- Deficiency-based non-monotone GMWW leaf-count and depth bounds for `KW(f) ⋄ U_k`.
  gmww_deficiency_lb : ∀ {m k : Nat}, 0 < m → 0 < k →
    ∀ (f : Assignment m → Bool), NonConstant f →
    ∀ (p : CommProtocol ((Fin m → Assignment k) × Assignment m)
      ((Fin m → Assignment k) × Assignment m) (Option (Fin m × Fin k))),
    SolvesCompUnivRel f k p →
    minDeMorganLeafSize f * 2 ^ k ≤
      p.leafCount * 2 ^ ((8 * (m / k) + 8) * (Nat.clog 2 m + 3)) ∧
    minDeMorganDepth f + 6 * k ≤
      6 * p.depth + 6 * ((8 * (m / k) + 8) * (Nat.clog 2 m + 3)) + 28
  -- Unconditional GMWW lower bound for `U_m ⋄ U_n`.
  gmww_univ_comp_univ_lb : ∀ {m n : Nat}, 3 ≤ m → 1 ≤ n →
    ∀ (p : CommProtocol ((Fin m → Assignment n) × Assignment m)
      ((Fin m → Assignment n) × Assignment m) (Option (Fin m × Fin n))),
    (∀ ax by_, univCompRel n ax by_ (p.run ax by_)) →
    m + n ≤ p.depth + (3 * (m / n) + 3) * (Nat.clog 2 m + 6) +
      Nat.clog 2 (Nat.clog 2 (m + 1) + 6) + 2

/-- **Deficiency & GMWW Semi-Monotone Synthesis (`gmww_semi_monotone_composition_package`):**
All fourteen components of `GMWWSemiMonotoneCompositionPackage` hold unconditionally. -/
theorem gmww_semi_monotone_composition_package : GMWWSemiMonotoneCompositionPackage where
  leaf_rect_depth_deficiency := fun p A B hA hB => exists_leafRect_depth_deficiency p A B hA hB
  rectangle_density_depth_lb := fun p A UX B UY d K hA hB hinit hleaf =>
    commProtocol_depth_ge_of_rectangle_density p A UX B UY d K hA hB hinit hleaf
  balanced_bit_unpredictable := fun bit hAU hbal hconst =>
    balanced_bit_unpredictable_of_deficiency bit hAU hbal hconst
  conditioning_reduces_deficiency := fun {_ _ _ _} _ _ hm hck S i u hdef hpred =>
    conditioning_reduces_deficiency_of_predictable_block hm hck S i u hdef hpred
  product_deficiency_subadd := fun {_ _ _ _} _ _ hm S i h1 h2 =>
    product_domain_deficiency_subadditive hm S i h1 h2
  semiMono_relComp_compose := fun f DomR R π_f p_R hf hR =>
    semiMonoRelComp_protocol_compose f DomR R π_f p_R hf hR
  kw_blockComp_to_semiMono := fun f g p hsol =>
    kw_blockComp_reduces_to_semiMonoRelComp f g p hsol
  semiMono_univ_projections := fun hm hk f hf hnc p hsol =>
    ⟨semiMonoUnivRel_outer_proj hm hk f hf p hsol, semiMonoUnivRel_inner_proj f hf hnc p hsol⟩
  semiMono_univ_ub := fun f π_f hf => semiMonoUniv_upper_bound f π_f hf
  semiMono_gmww_lb := fun hm hk f hf hnc p hsol =>
    ⟨semiMono_gmww_leafCount_lower_bound hm hk f hf hnc p hsol,
     semiMono_gmww_depth_lower_bound hm hk f hf hnc p hsol⟩
  semiMono_clique_univ_lb := fun ht hn hk f hf hcl hco p hsol =>
    semiMono_clique_univRel_depth_lb ht hn hk f hf hcl hco p hsol
  semiMono_pyrGen_univ_lb := fun hh hM hk p hsol =>
    semiMono_pyrGen_univRel_depth_lb hh hM hk p hsol
  gmww_deficiency_lb := fun hm hk f hnc p hsol =>
    ⟨gmww_deficiency_leafCount_lb hm hk f hnc p hsol,
     gmww_deficiency_depth_lb hm hk f hnc p hsol⟩
  gmww_univ_comp_univ_lb := fun hm hn p hp => univCompRel_depth_lb hm hn p hp

/-! ## Section 3: Dinur–Meir Top-Down Potential & Compositional Formula Bounds -/

section TopDownSection
open Classical

/-- **Dinur–Meir Top-Down Potential & Compositional Khrapchenko Package
(`TopDownKRWFormulaComplexityPackage`):**
Bundles the abstract top-down subadditive potential master theorems, weighted bipartite edge-mass
instantiation, arbitrary-`(f, g)` compositional Khrapchenko leaf-size and depth bounds, exact
`f ⋄ PARITY_k` multiplicative/additive bounds (plus sharp `OR₂ ⋄ XOR₂`), and variable-restriction
shrinkage with noise-resilient `f ⋄ PARITY_k` lower bounds. -/
structure TopDownKRWFormulaComplexityPackage : Prop where
  -- Top-down leaf-rectangle sum inequality for every `TopDownPotential`.
  topDown_leaf_sum_le : ∀ {X Y Out : Type} (P : TopDownPotential X Y)
    (p : CommProtocol X Y Out) (A : Finset X) (B : Finset Y),
    P.Φ A B ≤ ((leafRects p A B).map (fun r => P.Φ r.2.1 r.2.2)).sum
  -- Top-down leaf-count lower bound (`Φ(A, B) ≤ p.leafCount * C`).
  topDown_leafSize_lb : ∀ {X Y Out : Type} (P : TopDownPotential X Y)
    (p : CommProtocol X Y Out) (A : Finset X) (B : Finset Y) (C : ℚ),
    (∀ r ∈ leafRects p A B, P.Φ r.2.1 r.2.2 ≤ C) →
    P.Φ A B ≤ (p.leafCount : ℚ) * C
  -- Top-down depth lower bound (`Nat.clog 2 K ≤ p.depth`).
  topDown_depth_lb : ∀ {X Y Out : Type} (P : TopDownPotential X Y)
    (p : CommProtocol X Y Out) (A : Finset X) (B : Finset Y) (C : ℚ), 0 < C →
    ∀ K : Nat, (K : ℚ) * C ≤ P.Φ A B →
    (∀ r ∈ leafRects p A B, P.Φ r.2.1 r.2.2 ≤ C) →
    Nat.clog 2 K ≤ p.depth
  -- Multiplicative shrinkage depth bound (`Φ(A, B) ≤ α ^ p.depth * C`).
  topDown_shrinkage_lb : ∀ {X Y Out : Type} (P : TopDownPotential X Y)
    (α C : ℚ), 1 ≤ α → 0 ≤ C →
    (∀ (A₀ A₁ : Finset X) (B : Finset Y),
      Disjoint A₀ A₁ → P.Φ (A₀ ∪ A₁) B ≤ α * max (P.Φ A₀ B) (P.Φ A₁ B)) →
    (∀ (A : Finset X) (B₀ B₁ : Finset Y),
      Disjoint B₀ B₁ → P.Φ A (B₀ ∪ B₁) ≤ α * max (P.Φ A B₀) (P.Φ A B₁)) →
    ∀ (p : CommProtocol X Y Out) (A : Finset X) (B : Finset Y),
      (∀ r ∈ leafRects p A B, P.Φ r.2.1 r.2.2 ≤ C) →
      P.Φ A B ≤ α ^ p.depth * C
  -- Top-down Khrapchenko KW leaf-count and De Morgan formula depth bounds.
  topDown_khrapchenko_lb : ∀ {n : Nat}, 0 < n → ∀ (f : Assignment n → Bool)
    (A B : Finset (Assignment n)), (∀ x ∈ A, f x = true) → (∀ y ∈ B, f y = false) →
    (∀ (π : CommProtocol (Assignment n) (Assignment n) (Fin n)),
      SolvesKW π f → khrapchenkoPotential A B ≤ (π.leafCount : ℚ)) ∧
    (∀ K : Nat, (K : ℚ) ≤ khrapchenkoPotential A B → Nat.clog 2 K ≤ minDeMorganDepth f)
  -- Arbitrary-`(f, g)` compositional Khrapchenko KW leaf-count, formula leaf-size, and depth bounds.
  compositional_khrapchenko_lb : ∀ {m k : Nat}, 0 < m → 0 < k →
    ∀ (f : Assignment m → Bool) (g : Assignment k → Bool)
      (A_f B_f : Finset (Assignment m)) (G₁ G₀ : Finset (Assignment k)),
    (∀ a ∈ A_f, f a = true) → (∀ b ∈ B_f, f b = false) →
    (∀ u ∈ G₁, g u = true) → (∀ v ∈ G₀, g v = false) →
    khrapchenkoPotential A_f B_f * khrapchenkoPotential G₁ G₀ ≤
      (minDeMorganLeafSize (blockComp f g) : ℚ) ∧
    (∀ K : Nat, (K : ℚ) ≤ khrapchenkoPotential A_f B_f * khrapchenkoPotential G₁ G₀ →
      Nat.clog 2 K ≤ minDeMorganDepth (blockComp f g))
  -- Exact integer `f ⋄ PARITY_k` Khrapchenko leaf-size and depth composition bounds.
  parity_comp_khrapchenko_lb : ∀ {m k : Nat}, 0 < k →
    ∀ (f : Assignment m → Bool) (A₀ B₀ : Finset (Assignment m)),
    (∀ a ∈ A₀, f a = true) → (∀ b ∈ B₀, f b = false) →
    (khrapchenkoEdges A₀ B₀).card ^ 2 * k ^ 2 ≤
      minDeMorganLeafSize (blockComp f (parityFn k)) * A₀.card * B₀.card ∧
    (∀ K : Nat, A₀.Nonempty → B₀.Nonempty →
      K * A₀.card * B₀.card ≤ (khrapchenkoEdges A₀ B₀).card ^ 2 →
      Nat.clog 2 (K * k ^ 2) ≤ minDeMorganDepth (blockComp f (parityFn k)))
  -- Sharp `OR₂ ⋄ XOR₂` witness (`leafSize ≥ 8`, `depth ≥ 3`).
  or2_xor2_sharp :
    8 ≤ minDeMorganLeafSize (blockComp or2Fn xor2Fn) ∧
    3 ≤ minDeMorganDepth (blockComp or2Fn xor2Fn)
  -- Variable-restriction active-leaf shrinkage by factor `(n - 1) / n`.
  var_restriction_shrink : ∀ {n : Nat}, 0 < n → ∀ (φ : DeMorganFormula n) (b : Bool),
    ∃ v : Fin n, n * formulaActiveLeaves (formulaRestrictVar v b φ) ≤
      (n - 1) * formulaActiveLeaves φ
  -- Noise-resilient `f ⋄ PARITY_k` lower bound surviving `s < k` fixed coordinates per block.
  parity_noise_resilient_lb : ∀ {m k s : Nat}, s < k →
    ∀ (f : Assignment m → Bool) (A₀ B₀ : Finset (Assignment m)),
    (∀ a ∈ A₀, f a = true) → (∀ b ∈ B₀, f b = false) →
    ∀ (S : Fin m → Finset (Fin k)), (∀ j : Fin m, (S j).card = s) →
    ∀ (ρ : Fin m → Fin k → Bool) (φ : DeMorganFormula (m * k)),
    (∀ z, (∀ j : Fin m, ∀ i ∈ S j, z (blockCoord j i) = ρ j i) →
      φ.eval z = blockComp f (parityFn k) z) →
    (khrapchenkoEdges A₀ B₀).card ^ 2 * (k - s) ^ 2 ≤ φ.leafSize * A₀.card * B₀.card

/-- **Top-Down KRW Formula Complexity Synthesis (`top_down_krw_formula_complexity_package`):**
All ten components of `TopDownKRWFormulaComplexityPackage` hold unconditionally. -/
theorem top_down_krw_formula_complexity_package : TopDownKRWFormulaComplexityPackage where
  topDown_leaf_sum_le := fun P p A B => topDown_sum_leafRects_le P p A B
  topDown_leafSize_lb := fun P p A B C hcap => dinur_meir_top_down_leafSize_lb P p A B C hcap
  topDown_depth_lb := fun P p A B C hC K hroot hcap =>
    dinur_meir_top_down_depth_lb P p A B C hC K hroot hcap
  topDown_shrinkage_lb := fun P α C hα hC hA hB p A B hcap =>
    dinur_meir_depth_shrinkage_lb P α C hα hC hA hB p A B hcap
  topDown_khrapchenko_lb := fun hn f A B hA hB =>
    ⟨fun π hsol => topDown_khrapchenko_kw_leafCount_lb f A B hA hB π hsol,
     fun K hK => topDown_khrapchenko_formula_depth_lb hn f A B hA hB K hK⟩
  compositional_khrapchenko_lb := fun hm hk f g A_f B_f G₁ G₀ hAf hBf hG₁ hG₀ =>
    ⟨khrapchenko_blockComp_leafSize_lb hm hk f g A_f B_f G₁ G₀ hAf hBf hG₁ hG₀,
     fun K hK => khrapchenko_blockComp_depth_lb hm hk f g A_f B_f G₁ G₀ hAf hBf hG₁ hG₀ K hK⟩
  parity_comp_khrapchenko_lb := fun hk f A₀ B₀ hA₀ hB₀ =>
    ⟨khrapchenko_blockComp_parity_leafSize_lb hk f A₀ B₀ hA₀ hB₀,
     fun _ hAne hBne hK => khrapchenko_blockComp_parity_depth_lb hk f A₀ B₀ hAne hBne hA₀ hB₀ hK⟩
  or2_xor2_sharp := or2_xor2_khrapchenko_sharp_lb
  var_restriction_shrink := fun hn φ b => exists_var_restrict_shrink hn φ b
  parity_noise_resilient_lb := fun hs f A₀ B₀ hA₀ hB₀ S hScard ρ φ hφ =>
    blockComp_parity_noise_resilient_lb hs f A₀ B₀ hA₀ hB₀ S hScard ρ φ hφ

end TopDownSection

/-! ## Section 4: Grand `NC¹` / `KRW` / `mNC` Formula-Depth Horizon Atlas -/

/-- **Grand `NC¹` / `KRW` / `mNC` Formula-Depth Horizon Atlas (`KRWGMWWHorizonAtlas`):**
Unifies the five pillars separating unconditionally proved circuit/formula-depth lower bounds from
the remaining non-monotone `f ⋄ g` composition frontier (`KRWConjecture → P ⊄ NC¹`):
1. Monotone `NC` strict hierarchy, Raz–McKenzie lifting, KW duality, and Spira balancing;
2. Deficiency calculus, semi-monotone `mKW(f) ⋄ U_k` (`CLIQUE`, `PyrGen`), and GMWW `KW(f) ⋄ U_k`;
3. Dinur–Meir top-down potential, arbitrary-`(f, g)` compositional Khrapchenko, `f ⋄ PARITY_k`,
   and noise-resilient parity lifting;
4. Multiplexor reduction (`muxLanguage ∈ NC¹`), conditional `KRWConjecture → P ⊄ NC¹` and
   super-polynomial De Morgan formula size (`KRWFrontierAtlas`);
5. Exact non-monotone `0`-bit padding and negation-cancellation obstructions blocking naive lifting
   of monotone composition proofs to arbitrary non-monotone `f ⋄ g`. -/
structure KRWGMWWHorizonAtlas : Prop where
  -- Pillar 1: Monotone vs. non-monotone KW duality, Spira balancing, lifting, and `mNC` hierarchy.
  monotone_horizon : MonotoneVsNonMonotoneKWHorizon
  -- Pillar 2: Deficiency calculus and GMWW / semi-monotone universal-relation composition bounds.
  gmww_semi_monotone : GMWWSemiMonotoneCompositionPackage
  -- Pillar 3: Dinur–Meir top-down potential, compositional Khrapchenko, and noise-resilient parity.
  top_down_formula : TopDownKRWFormulaComplexityPackage
  -- Pillar 4: Universal multiplexor, conditional `KRWConjecture → P ⊄ NC¹`, and `KRWFrontierAtlas`.
  krw_frontier : KRWFrontierAtlas
  -- Pillar 5a: Breakdown of `0`-bit padding in non-monotone `KW` across inactive blocks.
  nonmono_zeroBit_padding_barrier : ∀ {k : Nat} (hk : 0 < k) (g : Assignment k → Bool),
    NonConstant g → ∀ (padA0 padB1 : Assignment k), g padA0 = false → g padB1 = true →
    let a : Assignment 2 := fun i => i.1 == 0
    let b : Assignment 2 := fun i => i.1 == 1
    let X : Assignment (2 * k) := blockJoin hk (fun i => if a i then padB1 else padA0)
    let Y : Assignment (2 * k) := blockJoin hk (fun i => if b i then padB1 else padA0)
    blockComp or2Fn g X = true ∧ blockComp or2Fn g Y = false ∨
    (∃ j : Fin k,
      X (blockCoord ⟨1, by decide⟩ j) ≠ Y (blockCoord ⟨1, by decide⟩ j) ∧
      ¬ (a ⟨1, by decide⟩ = true ∧ b ⟨1, by decide⟩ = false))
  -- Pillar 5b: Negation-closure and monotone-approximator obstruction with `D(¬g) = D(g)`.
  negation_cancellation_barrier : ∀ {m : Nat} (g : Assignment m → Bool) {x y : Assignment m},
    (∀ i : Fin m, x i = true → y i = true) → g x = false → g y = true →
    (∀ C : MonotoneCircuit m, C.eval x ≠ !g x ∨ C.eval y ≠ !g y) ∧
    ¬ IsMonotone (blockComp (fun a : Assignment 1 => a 0) (fun z => !g z)) ∧
    minDeMorganDepth (fun z => !g z) = minDeMorganDepth g

/-- **Master Horizon Atlas Theorem (`krw_gmww_monotone_depth_horizon_atlas`):**
All five pillars of the `NC¹` / `KRW` / `mNC` / GMWW / Dinur–Meir formula-depth horizon atlas hold
unconditionally. -/
theorem krw_gmww_monotone_depth_horizon_atlas : KRWGMWWHorizonAtlas where
  monotone_horizon := monotone_vs_nonmonotone_kw_horizon_bridge
  gmww_semi_monotone := gmww_semi_monotone_composition_package
  top_down_formula := top_down_krw_formula_complexity_package
  krw_frontier := krw_direct_sum_and_nc1_frontier_atlas
  nonmono_zeroBit_padding_barrier := fun hk g hg padA0 padB1 hp0 hp1 =>
    nonmonotone_zeroBit_padding_fails hk g hg padA0 padB1 hp0 hp1
  negation_cancellation_barrier := fun {_} g {_ _} hxy hgx hgy =>
    krw_negation_cancellation_barrier g hxy hgx hgy

/-- **Monotone vs. Non-Monotone Composition Dichotomy Corollary
(`monotone_vs_nonmonotone_composition_dichotomy`):**
Directly juxtaposes what is unconditionally proved (`mNC^i ⊊ mNC^{i+1}`, `mNC ⊊ mP`,
`mKW(f) ⋄ U_k` additive GMWW depth lower bounds, arbitrary-`(f, g)` compositional Khrapchenko
bounds, and sharp `OR₂ ⋄ XOR₂` depth `≥ 3` / leaf-size `≥ 8`) against the exact non-monotone
off-promise conflicting-block obstruction on `OR₂ ⋄ XOR₂` and the conditional separation
`KRWConjecture → P ⊄ NC¹`. -/
theorem monotone_vs_nonmonotone_composition_dichotomy :
    (∀ i : Nat, 1 ≤ i →
      ∃ F : BoolFamily, IsMonotoneFamily F ∧
        InMonotoneNCLevel (i + 1) F ∧ ¬ InMonotoneNCLevel i F) ∧
    (∃ F : BoolFamily, IsMonotoneFamily F ∧ InMonotoneP F ∧ ¬ InMonotoneNC F) ∧
    (∀ {m k : Nat}, 0 < m → 0 < k → ∀ (f : Assignment m → Bool), IsMonotone f → NonConstant f →
      ∀ (p : CommProtocol ((Fin m → Assignment k) × Assignment m)
        ((Fin m → Assignment k) × Assignment m) (Option (Fin m × Fin k))),
      SolvesSemiMonoUniv f k p →
      minMonoDepth f + 4 * k ≤
        4 * p.depth + 4 * ((8 * (m / k) + 8) * (Nat.clog 2 m + 3)) + 5) ∧
    (∀ {m k : Nat}, 0 < m → 0 < k → ∀ (f : Assignment m → Bool) (g : Assignment k → Bool)
      (A_f B_f : Finset (Assignment m)) (G₁ G₀ : Finset (Assignment k)),
      (∀ a ∈ A_f, f a = true) → (∀ b ∈ B_f, f b = false) →
      (∀ u ∈ G₁, g u = true) → (∀ v ∈ G₀, g v = false) →
      khrapchenkoPotential A_f B_f * khrapchenkoPotential G₁ G₀ ≤
        (minDeMorganLeafSize (blockComp f g) : ℚ)) ∧
    (8 ≤ minDeMorganLeafSize (blockComp or2Fn xor2Fn) ∧
      3 ≤ minDeMorganDepth (blockComp or2Fn xor2Fn)) ∧
    (∃ (π : CommProtocol (Assignment (2 * 2)) (Assignment (2 * 2)) (Fin (2 * 2))),
      SolvesKW π (blockComp or2Fn xor2Fn) ∧
      blockComp or2Fn xor2Fn witnessX = true ∧
      blockComp or2Fn xor2Fn witnessY = false ∧
      let e := π.run witnessX witnessY
      let ans := (blockIdx (by decide : 0 < 2) e, blockOff (by decide : 0 < 2) e)
      witnessX e ≠ witnessY e ∧ ¬ strongKWCompRel xor2Fn witnessX witnessY ans) ∧
    (KRWConjecture → ∃ L : Word → Bool, InBM_P L ∧ ¬ InNC1 L) := by
  have h := krw_gmww_monotone_depth_horizon_atlas
  refine ⟨h.monotone_horizon.mnc_strict_hierarchy,
    h.monotone_horizon.mp_not_subset_mnc,
    fun hm hk f hf hnc p hsol => (h.gmww_semi_monotone.semiMono_gmww_lb hm hk f hf hnc p hsol).2,
    fun hm hk f g A_f B_f G₁ G₀ hAf hBf hG₁ hG₀ =>
      (h.top_down_formula.compositional_khrapchenko_lb hm hk f g A_f B_f G₁ G₀
        hAf hBf hG₁ hG₀).1,
    h.top_down_formula.or2_xor2_sharp,
    h.krw_frontier.nonmonotone_cancellation_barrier,
    h.krw_frontier.krw_to_p_not_nc1⟩

end PNP.KRWFormulaDepthHorizonAtlas
