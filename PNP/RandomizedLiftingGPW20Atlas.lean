/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CommunicationLiftingGrandAtlas
import PNP.CriticalBlockSensitivityAtlas
import PNP.DeterministicLiftingAndPartitionAtlas
import PNP.GPWRandomizedSeparationsAndBounds

/-!
# Göös–Pitassi–Watson (2020) Randomized Query-to-Communication Lifting Grand Atlas

This grand atlas unifies the complete four-module formalization of the Göös–Pitassi–Watson
bounded-error randomized query-to-communication lifting theorem (*FOCS 2017*, pp. 132–143,
`doi:10.1109/focs.2017.21`; *SIAM J. Comput.* 49(4):FOCS17-441–FOCS17-461, 2020,
`doi:10.1137/17m115339x`) together with live bridges to the repository's deterministic lifting,
critical block sensitivity, and communication lifting grand atlases:

1. **Yao Minimax, Amplification, and Generalized Moment Foundations
   (`RandomizedQueryAndCommCore`):**
   - Finite zero-sum Yao minimax for decision trees (`minimax_randDT_iff_distDT`,
     `minimax_randRelDT_iff_distRelDT`) and public-coin communication protocols
     (`minimax_randCC_iff_distCC`, `minimax_randRelCC_iff_distRelCC`),
   - Exact majority-vote amplification (`randDT_majority_amplify`, `randDT_amplify_to_third`,
     `randDT_amplify_any_delta`),
   - Randomized lifting upper bounds (`randCC_lifting_upper_bound`,
     `randRelCC_lifting_upper_bound`), monochromatic-rectangle distributional error identity
     (`detComm_dist_rectPartition_err`), uniform-fiber disintegration (`liftedInputDist_expect_eq`),
     and the generalized pure-integer `r`-th central moment uniform-deviation theorem
     (`gpw_moment_uniform_deviation_bound`).
2. **GPW 2020 Uniform-Fiber Subcube Coupling & Randomized Lifting
   (`GPWRandomizedRectSimulationCore`):**
   - Two-sided uniform-fiber theorem (`gpw_dense_rect_uniform_fiber`) and subcube total-variation
     bound (`gpw_dense_rect_tv_close_subcube`),
   - Complete greedy density carving (`densityCarveFull_spec`) and bad-Bob-piece mass bound
     (`gpw_carved_pieces_bad_bob_bound`),
   - Top-down deterministic-protocol-to-randomized-decision-tree simulation
     (`gpw_det_protocol_to_randDT_sim`), distributional lifting
     (`gpw_dist_query_to_comm_lifting`, `gpw_dist_rel_query_to_comm_lifting`), general bounded-error
     randomized lifting (`gpw_randomized_query_to_comm_lifting`,
     `gpw_randomized_rel_query_to_comm_lifting`), error-preserving `BPP` lifting
     (`gpw_bpp_lifting_third`), and the tight two-sided characterization
     `R_{1/3}^{cc}(f ∘ Ind_m^n) = Θ(R_{1/3}^{dt}(f) · log m)` (`gpw_bpp_lifting_tight`).
3. **Unconditional Lifted Lower Bounds and Complexity-Class Separations
   (`GPWRandomizedSeparationsAndBounds`):**
   - Tight `Ω(n log m)` / `O(n log m)` randomized communication bounds for `OR_n ∘ Ind_m^n`
     (`randCC_lifted_or_lb`, `randCC_lifted_or_ub`) and `Ω(n log m)` for `PARITY_n ∘ Ind_m^n`
     (`randCC_lifted_parity_lb`),
   - Unconditional exponential separation between nondeterministic communication complexity `N^1`
     (`NP^{cc}`) and bounded-error / one-sided randomized communication complexity (`BPP^{cc}` /
     `RP^{cc}`) via `OR_n ∘ Ind_m^n` (`exponential_np_vs_bpp_cc_separation`),
   - Unconditional polynomial separation between deterministic (`P^{cc}`) and bounded-error
     randomized (`BPP^{cc}`) communication complexity on total Boolean functions via iterated
     3-bit majority `iterMaj3 t ∘ Ind_m^n` (`total_fn_p_vs_bpp_cc_poly_separation`:
     `D^{cc}(F) = Ω((R_{1/3}^{cc}(F))^{10/9})`).
4. **Live Bridges to Published Communication-Lifting Atlases:**
   - Bundles `GPWDeterministicLiftingAtlasPackage`, `CriticalBlockSensitivityGP18Atlas`, and
     `CommunicationLiftingGrandAtlasPackage`.

## References

- Mika Göös, Toniann Pitassi, and Thomas Watson (2017 / 2020), *Query-to-communication lifting
  for BPP*, 58th IEEE FOCS (2017), pp. 132–143, `doi:10.1109/focs.2017.21`; *SIAM J. Comput.*
  49(4):FOCS17-441–FOCS17-461 (2020), `doi:10.1137/17m115339x`.
- Mika Göös, Toniann Pitassi, and Thomas Watson (2015 / 2018), *Deterministic communication vs.
  partition number*, 56th IEEE FOCS (2015), pp. 1077–1088; *SIAM J. Comput.* 47(6):2435–2459.
- Mika Göös and Toniann Pitassi (2018), *Communication lower bounds via critical block
  sensitivity*, *SIAM J. Comput.* 47(5):1778–1806.
- Andrew Chi-Chih Yao (1977), *Probabilistic computations: Toward a unified measure of
  complexity*, 18th IEEE FOCS (1977), pp. 222–227, `doi:10.1109/SFCS.1977.24`.
-/

namespace PNP.RandomizedLiftingGPW20Atlas

open scoped BigOperators
open PNP.FiniteSearch (Assignment)
open PNP.TreeCPDensityCore (XDom YDom yFiber MDense CarvedPiece TaggedX iSum)
open PNP.DeterministicQueryLiftingCore (QueryDT dtDepth dtComputeFn DetCommProtocol HasCCCost
  liftedFn liftedRel)
open PNP.RandomizedQueryAndCommCore (InputDist RandDT HasRandDTDepth HasDistDTDepth
  HasRandRelDTDepth HasDistRelDTDepth RandCommProtocol HasRandCCCost HasDistCCCost
  HasRandRelCCCost HasDistRelCCCost minimax_randDT_iff_distDT minimax_randRelDT_iff_distRelDT
  randDT_majority_amplify randDT_amplify_to_third randDT_amplify_any_delta
  minimax_randCC_iff_distCC minimax_randRelCC_iff_distRelCC
  randCC_lifting_upper_bound randRelCC_lifting_upper_bound
  detComm_dist_rectPartition_err liftedInputDist unifFiberExpect liftedInputDist_expect_eq
  gpw_moment_uniform_deviation_bound)
open PNP.GPWRandomizedRectSimulationCore (rectFiberCount gpw_dense_rect_uniform_fiber
  gpw_dense_rect_tv_close_subcube densityCarveFull densityCarveFull_spec pieceBobUniformB
  gpw_carved_pieces_bad_bob_bound gpw_det_protocol_to_randDT_sim
  gpw_dist_rel_query_to_comm_lifting gpw_dist_query_to_comm_lifting
  gpw_randomized_rel_query_to_comm_lifting gpw_randomized_query_to_comm_lifting
  gpw_bpp_lifting_third gpw_bpp_lifting_tight)
open PNP.GPWRandomizedSeparationsAndBounds (orFn parityFn iterMaj3 iterMaj3LasVegas
  HasNondetOneCover HasOneSidedRandCCCost
  randDT_or_lb randCC_lifted_or_lb randCC_lifted_or_ub
  parityFn_det_uniform_err randDT_parity_lb randCC_lifted_parity_lb
  lifted_or_nondetOneCover exponential_np_vs_bpp_cc_separation
  iterMaj3_dt_lb iterMaj3LasVegas_spec iterMaj3_randDT_ub total_fn_p_vs_bpp_cc_poly_separation)
open PNP.DeterministicLiftingAndPartitionAtlas (GPWDeterministicLiftingAtlasPackage
  gpw_deterministic_lifting_grand_atlas)
open PNP.CriticalBlockSensitivityAtlas (CriticalBlockSensitivityGP18Atlas
  critical_block_sensitivity_gp18_grand_atlas)
open PNP.CommunicationLiftingGrandAtlas (CommunicationLiftingGrandAtlasPackage
  communication_lifting_grand_atlas)

/-- Bundled Yao minimax, majority amplification, and randomized lifting upper-bound foundations. -/
structure RandomizedQueryCommFoundationsPackage : Prop where
  -- Yao's minimax principle for decision trees on total functions.
  yao_dt_fn : ∀ {n : Nat} {α : Type} [Fintype α] [Nonempty α] (f : Assignment n → α)
    (ε : ℝ) (d : Nat), HasRandDTDepth f ε d ↔ ∀ μ : InputDist (Assignment n), HasDistDTDepth f μ ε d
  -- Yao's minimax principle for decision trees on relations.
  yao_dt_rel : ∀ {n : Nat} {α : Type} [Fintype α] [Nonempty α] (R : Assignment n → α → Prop)
    (ε : ℝ) (d : Nat), HasRandRelDTDepth R ε d ↔ ∀ μ : InputDist (Assignment n), HasDistRelDTDepth R μ ε d
  -- Yao's minimax principle for communication protocols on total functions.
  yao_cc_fn : ∀ {X Y α : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    [Fintype α] [Nonempty α] (F : X → Y → α) (ε : ℝ) (c : Nat),
    HasRandCCCost F ε c ↔ ∀ ν : InputDist (X × Y), HasDistCCCost F ν ε c
  -- Yao's minimax principle for communication protocols on relations.
  yao_cc_rel : ∀ {X Y α : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    [Fintype α] [Nonempty α] (R : X → Y → α → Prop) (ε : ℝ) (c : Nat),
    HasRandRelCCCost R ε c ↔ ∀ ν : InputDist (X × Y), HasDistRelCCCost R ν ε c
  -- Majority-vote amplification `ε → (4 ε (1 - ε))^k` in `(2k + 1) · d` depth.
  majority_amplify : ∀ {n d : Nat} {f : Assignment n → Bool} {ε : ℝ},
    0 ≤ ε → ε < 1 / 2 → HasRandDTDepth f ε d →
    ∀ k : Nat, HasRandDTDepth f ((4 * ε * (1 - ε)) ^ k) ((2 * k + 1) * d)
  -- Error amplification from `5/12` to `1/3` in `81 · d` depth.
  amplify_to_third : ∀ {n d : Nat} {f : Assignment n → Bool},
    HasRandDTDepth f (5 / 12) d → HasRandDTDepth f (1 / 3) (81 * d)
  -- Arbitrary target error amplification `ε → δ` in `O(d · log(1/δ) / (1 - 2ε)^2)` depth.
  amplify_any_delta : ∀ {n d : Nat} {f : Assignment n → Bool} {ε δ : ℝ},
    0 ≤ ε → ε < 1 / 2 → 0 < δ → HasRandDTDepth f ε d →
    let k := Nat.ceil (Real.log (1 / δ) / (1 - 2 * ε) ^ 2)
    HasRandDTDepth f δ ((2 * k + 1) * d)
  -- Randomized lifting upper bound for total functions.
  lifting_upper_fn : ∀ {n m d : Nat} {α : Type} {f : Assignment n → α} {ε : ℝ},
    0 < m → HasRandDTDepth f ε d → HasRandCCCost (liftedFn f m) ε (d * (Nat.log 2 m + 2))
  -- Randomized lifting upper bound for relations.
  lifting_upper_rel : ∀ {n m d : Nat} {α : Type} {R : Assignment n → α → Prop} {ε : ℝ},
    0 < m → HasRandRelDTDepth R ε d → HasRandRelCCCost (liftedRel R m) ε (d * (Nat.log 2 m + 2))
  -- Uniform-preimage lifted input distribution disintegration identity.
  lifted_dist_disintegrate : ∀ {n m : Nat} (hm : 0 < m) (μ : InputDist (Assignment n))
    (g : XDom n m → YDom n m → ℝ),
    (liftedInputDist hm μ).expect (fun p => g p.1 p.2) =
      μ.expect (fun z => unifFiberExpect g z)

/-- Bundled GPW 2020 dense-rectangle subcube coupling and `BPP` lifting theorems. -/
structure GPWRandomizedLiftingCorePackage : Prop where
  -- Dense-rectangle to subcube pointwise density ratio and total-variation bound.
  dense_rect_tv_subcube : ∀ {N m : Nat} (I J : List (Fin N)) (M S E : Nat)
    (α : XDom N m) (ρ : Fin N → Bool) (A : List (XDom N m)) (B : List (YDom N m)),
    1 ≤ M → 1 ≤ E → I.Nodup → J.Nodup → (∀ v ∈ J, v ∉ I) → (∀ v : Fin N, v ∉ I → v ∈ J) →
    A.Nodup → A ≠ [] → (∀ x ∈ A, ∀ v ∈ I, x v = α v) → MDense A J M →
    B.Nodup → (∀ y ∈ B, y ∈ yFiber I α ρ) → (yFiber I α ρ).length ≤ B.length * 2 ^ S →
    (let r := 2 * (S / 2 + 2); 2 * r * 2 * (r * N) * (32 * E ^ 2) ≤ M ^ 4) →
    let induced : Assignment N → ℝ := fun z =>
      (rectFiberCount A B z : ℝ) / ((A.length : ℝ) * (B.length : ℝ))
    let subcubeUnif : Assignment N → ℝ := fun z =>
      if ∀ v ∈ I, z v = ρ v then ((2 : ℝ) ^ J.length)⁻¹ else 0
    (∀ z : Assignment N, |induced z - subcubeUnif z| ≤ subcubeUnif z / (E : ℝ)) ∧
    (1 / 2 : ℝ) * ∑ z : Assignment N, |induced z - subcubeUnif z| ≤ 1 / (E : ℝ)
  -- Top-down deterministic-protocol-to-randomized-decision-tree simulation.
  det_protocol_sim : ∀ {n M D : Nat} {α : Type},
    1 ≤ n → 1 ≤ D → 2 ^ 24 * n ^ 2 * D ^ 2 ≤ M →
    ∀ P : DetCommProtocol (XDom n (M ^ 5)) (YDom n (M ^ 5)) α,
      ∃ T : RandDT n α,
        (P.ccCost = 0 → T.depth = 0) ∧
        T.depth * Nat.log 2 M ≤ 4 * P.ccCost + 2 * Nat.clog 2 (6 * D) ∧
        ∀ (z : Assignment n) (F : α → Bool),
          |T.eventProb F z -
            unifFiberExpect (fun x y => if F (P.eval x y) then (1 : ℝ) else 0) z| ≤ 1 / (D : ℝ)
  -- Distributional lifting for total functions under `liftedInputDist`.
  dist_lifting_fn : ∀ {n M c D : Nat} {α : Type} [Nonempty α]
    {f : Assignment n → α} {μ : InputDist (Assignment n)} {ε : ℝ},
    1 ≤ n → 1 ≤ D → 2 ^ 24 * n ^ 2 * D ^ 2 ≤ M → (hm : 0 < M ^ 5) →
    HasDistCCCost (liftedFn f (M ^ 5)) (liftedInputDist hm μ) ε c →
    ∃ d : Nat, HasDistDTDepth f μ (ε + 1 / (D : ℝ)) d ∧ (c = 0 → d = 0) ∧
      d * Nat.log 2 M ≤ 4 * c + 2 * Nat.clog 2 (6 * D)
  -- General bounded-error randomized lifting for total search relations.
  rand_lifting_rel : ∀ {n M c D : Nat} {α : Type} {R : Assignment n → α → Prop} {ε : ℝ},
    1 ≤ n → 1 ≤ D → 2 ^ 24 * n ^ 2 * D ^ 2 ≤ M →
    HasRandRelCCCost (liftedRel R (M ^ 5)) ε c →
    ∃ d : Nat, HasRandRelDTDepth R (ε + 1 / (D : ℝ)) d ∧ (c = 0 → d = 0) ∧
      d * Nat.log 2 M ≤ 4 * c + 2 * Nat.clog 2 (6 * D)
  -- General bounded-error randomized lifting for total functions.
  rand_lifting_fn : ∀ {n M c D : Nat} {α : Type} {f : Assignment n → α} {ε : ℝ},
    1 ≤ n → 1 ≤ D → 2 ^ 24 * n ^ 2 * D ^ 2 ≤ M →
    HasRandCCCost (liftedFn f (M ^ 5)) ε c →
    ∃ d : Nat, HasRandDTDepth f (ε + 1 / (D : ℝ)) d ∧ (c = 0 → d = 0) ∧
      d * Nat.log 2 M ≤ 4 * c + 2 * Nat.clog 2 (6 * D)
  -- Error-preserving `BPP` lifting at `ε = 1 / 3` (`d · log₂(M^5) ≤ 8748 · c`).
  bpp_lifting_third : ∀ {n M c : Nat} {f : Assignment n → Bool},
    1 ≤ n → 2 ^ 24 * n ^ 2 * 144 ≤ M →
    HasRandCCCost (liftedFn f (M ^ 5)) (1 / 3) c →
    ∃ d : Nat, HasRandDTDepth f (1 / 3) d ∧ d * Nat.log 2 (M ^ 5) ≤ 8748 * c
  -- Two-sided tight `BPP` lifting characterization `R_{1/3}^{cc} = Θ(R_{1/3}^{dt} · log m)`.
  bpp_lifting_tight : ∀ {n M : Nat}, 1 ≤ n → 2 ^ 24 * n ^ 2 * 144 ≤ M →
    ∀ (f : Assignment n → Bool),
      (∀ d : Nat, HasRandDTDepth f (1 / 3) d →
        HasRandCCCost (liftedFn f (M ^ 5)) (1 / 3) (d * (Nat.log 2 (M ^ 5) + 2)) ∧
        d * (Nat.log 2 (M ^ 5) + 2) ≤ 2 * (d * Nat.log 2 (M ^ 5))) ∧
      (∀ c : Nat, HasRandCCCost (liftedFn f (M ^ 5)) (1 / 3) c →
        ∃ d : Nat, HasRandDTDepth f (1 / 3) d ∧ d * Nat.log 2 (M ^ 5) ≤ 8748 * c)

/-- Bundled unconditional lifted randomized communication lower bounds and class separations. -/
structure GPWRandomizedSeparationsPackage : Prop where
  -- `R_ε^{dt}(OR_n) ≥ (1 - 2 ε) · n`.
  or_dt_lb : ∀ {n d : Nat} {ε : ℝ}, 1 ≤ n → HasRandDTDepth (orFn n) ε d →
    (1 - 2 * ε) * (n : ℝ) ≤ (d : ℝ)
  -- `R_{1/3}^{cc}(OR_n ∘ Ind_m^n) = Ω(n log m)` (`n · log₂ m ≤ 26244 · c`).
  or_cc_lb : ∀ {n M c : Nat}, 1 ≤ n → 2 ^ 24 * n ^ 2 * 144 ≤ M →
    HasRandCCCost (liftedFn (orFn n) (M ^ 5)) (1 / 3) c → n * Nat.log 2 (M ^ 5) ≤ 26244 * c
  -- Matching `O(n log m)` upper bound for `OR_n ∘ Ind_m^n`.
  or_cc_ub : ∀ {n m : Nat}, 0 < m → HasRandCCCost (liftedFn (orFn n) m) (1 / 3) (n * (Nat.log 2 m + 2))
  -- `R_ε^{dt}(PARITY_n) ≥ n` for every `ε < 1 / 2`.
  parity_dt_lb : ∀ {n d : Nat} {ε : ℝ}, ε < 1 / 2 → HasRandDTDepth (parityFn n) ε d → n ≤ d
  -- `R_{1/3}^{cc}(PARITY_n ∘ Ind_m^n) = Ω(n log m)` (`n · log₂ m ≤ 108 · c`).
  parity_cc_lb : ∀ {n M c : Nat}, 1 ≤ n → 2 ^ 24 * n ^ 2 * 144 ≤ M →
    HasRandCCCost (liftedFn (parityFn n) (M ^ 5)) (1 / 3) c → n * Nat.log 2 (M ^ 5) ≤ 108 * c
  -- Unconditional exponential `NP^{cc}` (`N^1`) vs. `BPP^{cc}` / `RP^{cc}` separation.
  exp_np_vs_bpp_cc : ∀ p C : Nat, ∃ (n m k : Nat),
    HasNondetOneCover (liftedFn (orFn n) m) k ∧
    (∀ c : Nat, HasRandCCCost (liftedFn (orFn n) m) (1 / 3) c → C * (Nat.log 2 k + 1) ^ p < c) ∧
    (∀ c : Nat, HasOneSidedRandCCCost (liftedFn (orFn n) m) (1 / 3) c → C * (Nat.log 2 k + 1) ^ p < c)
  -- Iterated `MAJ_3` deterministic query lower bound `3 ^ (t + 1) ≤ D^{dt}(iterMaj3 t)`.
  iterMaj3_det_lb : ∀ (t : Nat) (T : QueryDT (3 ^ (t + 1)) Bool),
    dtComputeFn T (iterMaj3 t) → 3 ^ (t + 1) ≤ dtDepth T
  -- Iterated `MAJ_3` bounded-error `1/3` query upper bound `O((8/3)^{t+1})`.
  iterMaj3_rand_ub : ∀ t : Nat,
    HasRandDTDepth (iterMaj3 t) (1 / 3) (3 * 8 ^ (t + 1) / 3 ^ (t + 1) + 1)
  -- Unconditional total-function polynomial `P^{cc}` vs. `BPP^{cc}` separation (`10/9` exponent).
  poly_p_vs_bpp_cc : ∀ C : Nat,
    ∃ (n m c_rand : Nat) (f : Assignment n → Bool),
      HasRandCCCost (liftedFn f m) (1 / 3) c_rand ∧
      ∀ (π : DetCommProtocol (XDom n m) (YDom n m) Bool),
        π.ComputesFn (liftedFn f m) → (C * (c_rand + 1)) ^ 10 < π.ccCost ^ 9

/-- Master **Göös–Pitassi–Watson (2020) Randomized Lifting Grand Atlas Package**, unifying
the Yao/amplification foundations, the GPW 2020 bounded-error lifting theorem, unconditional
lifted randomized lower bounds and separations (`OR_n`, `PARITY_n`, exponential `NP^{cc}` vs.
`BPP^{cc}`/`RP^{cc}`, polynomial total-function `P^{cc}` vs. `BPP^{cc}`), and live bridges to
the repository's deterministic lifting, critical block sensitivity, and communication lifting
grand atlases. -/
structure RandomizedLiftingGPW20AtlasPackage : Prop where
  -- Yao minimax, majority amplification, lifting upper bounds, and lifted input disintegration.
  foundations : RandomizedQueryCommFoundationsPackage
  -- Dense-rectangle subcube TV theorem, top-down simulation, and tight `BPP` lifting.
  gpw20_lifting : GPWRandomizedLiftingCorePackage
  -- Concrete `OR_n`, `PARITY_n`, exponential `NP^{cc}` vs. `BPP^{cc}`, and polynomial `P^{cc}` vs. `BPP^{cc}` bounds.
  separations : GPWRandomizedSeparationsPackage
  -- Live bridge to the GPW 2015/2018 deterministic lifting and partition-number atlas.
  det_lifting_atlas : GPWDeterministicLiftingAtlasPackage
  -- Live bridge to the Göös–Pitassi (2018) critical block sensitivity atlas.
  cbs_gp18_atlas : CriticalBlockSensitivityGP18Atlas
  -- Live bridge to the tree-like, DAG-like GGKS, Cutting Planes, and KRW communication lifting atlas.
  comm_lifting_atlas : CommunicationLiftingGrandAtlasPackage

/-- Constructive instantiation of `RandomizedQueryCommFoundationsPackage`. -/
theorem randomized_query_comm_foundations_package : RandomizedQueryCommFoundationsPackage where
  yao_dt_fn := fun f ε d => minimax_randDT_iff_distDT f ε d
  yao_dt_rel := fun R ε d => minimax_randRelDT_iff_distRelDT R ε d
  yao_cc_fn := fun F ε c => minimax_randCC_iff_distCC F ε c
  yao_cc_rel := fun R ε c => minimax_randRelCC_iff_distRelCC R ε c
  majority_amplify := fun h0 hhalf h k => randDT_majority_amplify h0 hhalf h k
  amplify_to_third := fun h => randDT_amplify_to_third h
  amplify_any_delta := fun h0 hlt hδ h => randDT_amplify_any_delta h0 hlt hδ h
  lifting_upper_fn := fun hm h => (randCC_lifting_upper_bound hm h).2
  lifting_upper_rel := fun hm h => (randRelCC_lifting_upper_bound hm h).2
  lifted_dist_disintegrate := fun hm μ g => liftedInputDist_expect_eq hm μ g

/-- Constructive instantiation of `GPWRandomizedLiftingCorePackage`. -/
theorem gpw_randomized_lifting_core_package : GPWRandomizedLiftingCorePackage where
  dense_rect_tv_subcube := fun I J M S E α ρ A B hM1 hE1 hInd hJnd hJdisj hJcov
    hAnd hAne hAfix hAdense hBnd hBsub hBbig hMb =>
    gpw_dense_rect_tv_close_subcube I J M S E α ρ A B hM1 hE1 hInd hJnd hJdisj hJcov
      hAnd hAne hAfix hAdense hBnd hBsub hBbig hMb
  det_protocol_sim := fun hn hD hM P => gpw_det_protocol_to_randDT_sim hn hD hM P
  dist_lifting_fn := fun hn hD hM hm hcc => gpw_dist_query_to_comm_lifting hn hD hM hm hcc
  rand_lifting_rel := fun hn hD hM hcc => gpw_randomized_rel_query_to_comm_lifting hn hD hM hcc
  rand_lifting_fn := fun hn hD hM hcc => gpw_randomized_query_to_comm_lifting hn hD hM hcc
  bpp_lifting_third := fun hn hM hcc => by
    obtain ⟨d, hdt, _, hmul5⟩ := gpw_bpp_lifting_third hn (by rw [Nat.mul_right_comm]; exact hM) hcc
    exact ⟨d, hdt, hmul5⟩
  bpp_lifting_tight := fun hn hM f =>
    gpw_bpp_lifting_tight hn (by rw [Nat.mul_right_comm]; exact hM) f

/-- Constructive instantiation of `GPWRandomizedSeparationsPackage`. -/
theorem gpw_randomized_separations_package : GPWRandomizedSeparationsPackage where
  or_dt_lb := fun hn h => randDT_or_lb hn h
  or_cc_lb := fun hn hM hcc => randCC_lifted_or_lb hn hM hcc
  or_cc_ub := fun hm => randCC_lifted_or_ub hm
  parity_dt_lb := fun hε h => randDT_parity_lb hε h
  parity_cc_lb := fun hn hM hcc => randCC_lifted_parity_lb hn hM hcc
  exp_np_vs_bpp_cc := exponential_np_vs_bpp_cc_separation
  iterMaj3_det_lb := iterMaj3_dt_lb
  iterMaj3_rand_ub := iterMaj3_randDT_ub
  poly_p_vs_bpp_cc := total_fn_p_vs_bpp_cc_poly_separation

/-- **Göös–Pitassi–Watson (2020) Randomized Lifting Grand Atlas
(`randomized_lifting_gpw20_grand_atlas`):**
Master constructive witness of `RandomizedLiftingGPW20AtlasPackage`, connecting Yao minimax,
majority amplification, dense-rectangle subcube total-variation coupling, bounded-error randomized
query-to-communication lifting `R_{1/3}^{cc}(f ∘ Ind_m^n) = Θ(R_{1/3}^{dt}(f) · log m)`, lifted
`OR_n` and `PARITY_n` lower bounds, exponential `NP^{cc}` vs. `BPP^{cc}`/`RP^{cc}` separation,
total-function polynomial `P^{cc}` vs. `BPP^{cc}` separation, and the published deterministic,
critical-block-sensitivity, and general communication lifting grand atlases. -/
theorem randomized_lifting_gpw20_grand_atlas : RandomizedLiftingGPW20AtlasPackage where
  foundations := randomized_query_comm_foundations_package
  gpw20_lifting := gpw_randomized_lifting_core_package
  separations := gpw_randomized_separations_package
  det_lifting_atlas := gpw_deterministic_lifting_grand_atlas
  cbs_gp18_atlas := critical_block_sensitivity_gp18_grand_atlas
  comm_lifting_atlas := communication_lifting_grand_atlas

end PNP.RandomizedLiftingGPW20Atlas
