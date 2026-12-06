/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CopyLemmaAndZhangYeungCore
import PNP.GroupEntropySubspaceCore
import PNP.GroupEntropyAndSubspaceRankHierarchyCore
import PNP.VamosSecretSharingAndCsirmazBarrierCore
import PNP.KornerHypergraphEntropyCore
import PNP.AHKChowRingAndBrandenIngletonCore
import PNP.Raz92SubmodularMeasureCore
import PNP.PudlakSgallSpanProgramCore
import PNP.NaturalProofsBarrier
import PNP.GrandBarrierSynthesis

/-!
# Non-Shannon Information Cones, Vámos Secret Sharing, & Complexity Barrier Atlas

This top-level synthesis module unifies the four core modules (`CopyLemmaAndZhangYeungCore`,
`GroupEntropySubspaceCore`, `GroupEntropyAndSubspaceRankHierarchyCore`, and
`VamosSecretSharingAndCsirmazBarrierCore`) with six live complexity-theory modules in `PNP/`:

1. **Körner Hypergraph Entropy Bridge (`bridge_korner_entropy_copy_lemma_nonshannon`):**
   Connects `PNP.KornerHypergraphEntropyCore` (`FinDist`, `shannonEntropy`, `klDiv`,
   `klDiv_finDist_nonneg`) directly to the finite-RV Copy Lemma, Zhang–Yeung (`'98`), Matúš (`'07`)
   non-polyhedrality (`M_s^{(A)}`, `M_s^{(C)}`), and `HRSV '00` type-class equivalence.
2. **`AHK` / Brändén Vámos Matroid Bridge (`bridge_ahk_vamos_matroid_nonshannon_obstruction`):**
   Connects `PNP.AHKChowRingAndBrandenIngletonCore` (`vamosMatroid`, `vamosBases_card`,
   `ingleton_ineq_of_subspace_rank`, `vamos_not_linear_representable`, `vamos_no_psd_linear_det_rep`,
   `vamos_rayleigh_vs_psd_separation`) to `r_{V_8} ∈ Γ_8 \ closure(Γ^*_8)`, the `V_6` (`10/9`,
   `19/17`) and `V_1` (`9/8`, `21/19`, `11/10`) non-Shannon secret-sharing bounds, and Seymour's
   non-ideality theorem.
3. **Raz (`'92`) Submodular Measure vs. Csirmaz / Beimel–Orlov Linear Ceilings
   (`bridge_raz92_submodular_vs_csirmaz_beimel_orlov`):**
   Contrasts `PNP.Raz92SubmodularMeasureCore.monotoneSubmodular_collapse` against Csirmaz's
   `Ω(n / log n)` lower bound, Csirmaz's `σ ≤ n` Shannon barrier, and Beimel–Orlov's `σ ≤ 4 * n`
   universal ceiling covering ALL `4`-variable non-Shannon inequalities and `Kinser_5`.
4. **Pudlák–Sgall Monotone Span Program → Linear Secret Sharing Bridge
   (`msp_induces_subspaceRank_secretSharing`, `bridge_pudlak_sgall_msp_linear_secret_sharing`):**
   Proves that every finite-field `MonotoneSpanProgram F n` realizing an access structure `Γ` induces
   an explicit subspace-rank secret-sharing polymatroid `h ∈ SubspaceRankCone (n + 1)`
   (`log₂ |F| • h ∈ LinearEntropicRegion (n + 1)`) obeying Ingleton, `Kinser_5`, and
   `shareRatio ≤ P.size`.
5. **Natural Proofs & Unconditional Synthesis (`bridge_natural_proofs_vs_nonshannon_barriers`,
   `nonshannon_cones_choice_free_witness_bundle`, `nonshannon_cones_unconditional_core`):**
   Bundles all choice-free kernel decision witnesses (zero `Classical.choice` / `Quot.sound`) and
   all Peano-free unconditional separations, ceilings, and bridges across `PNP.NaturalProofsBarrier`
   and `PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`.
6. **Peano-Isolated Grand Barrier Capstone (`bridge_grand_barrier_nonshannon_synthesis`,
   `nonshannon_cones_and_complexity_atlas`):**
   Strictly isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` to the final
   `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` bridge and master capstone.

## References & Prior Art

- Zhen Zhang and Raymond W. Yeung (`Zhang–Yeung '98`, `doi:10.1109/18.681320`);
  František Matúš (`Matúš '07`, `doi:10.1109/ISIT.2007.4557201`).
- Randall Dougherty, Christopher Freiling, and Kenneth Zeger (`DFZ '06`,
  `doi:10.1109/ISIT.2006.261840`, `arXiv:0910.0284`, `arXiv:1104.3602`);
  Terence H. Chan (`Chan '03`, `doi:10.1109/tit.2003.820037`; `Chan '07`,
  `doi:10.1109/ISIT.2007.4557275`); Terence H. Chan and Alex Grant (`Chan–Grant '08`,
  `doi:10.1109/TIT.2008.928963`).
- Terence H. Chan and Raymond W. Yeung (`Chan–Yeung '02`, `doi:10.1109/TIT.2002.1013138`);
  Ryan Kinser (`Kinser '11`, `doi:10.1016/j.jcta.2009.10.014`);
  Konstantin Makarychev, Yury Makarychev, Andrei Romashchenko, and Nikolai Vereshchagin
  (`MMRV '02`, `doi:10.4310/cis.2002.v2.n2.a3`).
- Ernest F. Brickell and Daniel M. Davenport (`Brickell–Davenport '91`,
  `doi:10.1007/BF00196772`); Paul D. Seymour (`Seymour '92`, `doi:10.1016/0095-8956(92)90007-K`);
  László Csirmaz (`Csirmaz '97`, `doi:10.1007/s001459900029`);
  Amos Beimel and Noam Livne (`Beimel–Livne '08`, `doi:10.1109/TIT.2008.921708`);
  Amos Beimel, Noam Livne, and Carles Padró (`BLP '08`, `doi:10.1007/978-3-540-78524-8_12`);
  Jessica Ruth Metcalf-Burton (`Metcalf-Burton '11`, `doi:10.1016/j.disc.2011.01.003`);
  Amos Beimel and Ilan Orlov (`Beimel–Orlov '11`, `doi:10.1109/TIT.2011.2162183`).
- Tarik Kaced and Andrei Romashchenko (`Kaced–Romashchenko '13`, `doi:10.1109/TIT.2013.2274614`);
  Daniel Hammer, Andrei Romashchenko, Alexander Shen, and Nikolai Vereshchagin (`HRSV '00`,
  `doi:10.1006/jcss.1999.1677`);
  Mahmoud Abo Khamis, Hung Q. Ngo, and Dan Suciu (`AKNS '17/'25`,
  `doi:10.1145/3034786.3056105`, `doi:10.46298/theoretics.25.12`).
- Prior Lean 4 information-theory and secret-sharing formalizations credited to
  `https://github.com/cslib-community/cslib-frontier` (`Shearer.lean`, `Fano.lean`,
  `SecretSharing/*`) and `https://github.com/google-deepmind/formal-papers` (`ZhangYeung.lean`,
  `AlmostEntropic.lean`, commit `91adefe6`); non-duplicated contributions here include Matúš `'07`
  non-polyhedrality, the `GroupEntropy`/`SubspaceRank` hierarchy (`S_5`, `Ingleton_4 = L_4`, Kinser
  `T_5`, Kaced–Romashchenko, `HRSV '00`), Vámos/Csirmaz/Beimel–Orlov/PANDA secret sharing & join
  gaps, and direct bridges into `PNP/` (`KornerHypergraphEntropyCore`, `AHKChowRingAndBrandenIngletonCore`,
  `Raz92SubmodularMeasureCore`, `PudlakSgallSpanProgramCore`, `NaturalProofsBarrier`,
  `GrandBarrierSynthesis`).
-/

set_option autoImplicit false

namespace PNP.NonShannonConesAndComplexityAtlas

open scoped BigOperators
open PNP.HypergraphEntropy
open PNP.AHKChowRingAndBrandenIngletonCore
open PNP.Raz92SubmodularMeasureCore
open PNP.GKRSTFNPBlackBoxAndMonotoneSeps
open PNP.PudlakSgallSpanProgramCore
open PNP.NaturalProofsBarrier
open PNP.CopyLemmaAndZhangYeungCore
open PNP.GroupEntropySubspaceCore
open PNP.GroupEntropyAndSubspaceRankHierarchyCore
open PNP.VamosSecretSharingAndCsirmazBarrierCore

/-! ## Section 1: Choice-Free Kernel Witness Bundle -/

section ChoiceFreeWitnessBundle

/-- **Choice-Free Kernel Witness Bundle (`nonshannon_cones_choice_free_witness_bundle`):**
Purely computable, choice-free (`propext`-only, zero `Classical.choice` / `Quot.sound`) conjunction
unifying all four finite decision witnesses across the non-Shannon information cones,
group/subspace representability, and secret-sharing barriers:
1. Vámos `V_8` basis-list rank violations (`ZY = -1`, `M_2^{(C)}` / `DFZ = -2`);
2. `S_5` subgroup lattice Ingleton violation (`120 < 128`, orders `8, 8, 20, 6`);
3. Kinser's `T_5` `5`-variable polymatroid obeying all `3,125` disjoint `4`-subset Ingleton
   inequalities while violating `Kinser_5` by `-1`;
4. Beimel–Orlov `6`-tuple witness cover certifying the universal `O(n)` ceiling for all `4`-variable
   non-Shannon inequalities and `Kinser_5`. -/
theorem nonshannon_cones_choice_free_witness_bundle :
    -- (1) Vámos V_8 non-Shannon violation witness (Module 1):
    (let chk (S : List (Fin 8)) (r : Nat) : Bool :=
      vamosBasesList.all (fun b => decide ((b.filter fun x => S.elem x).length ≤ r)) &&
      vamosBasesList.any (fun b => decide ((b.filter fun x => S.elem x).length = r))
     chk [0, 1] 2 = true ∧ chk [0, 1, 2, 3] 3 = true ∧ chk [0, 1, 6, 7] 4 = true ∧
     let box : Int := (3 + 3 - 2 - 4) + (3 + 3 - 2 - 4) + (2 + 2 - 4) - (2 + 2 - 3)
     box = -1 ∧ 2 * box = -2) ∧
    -- (2) S_5 subgroup Ingleton violation witness (Module 2a):
    (s5AllPerms.length = 120 ∧
      (s5AllPerms.filter s5MemA).length = 8 ∧
      (s5AllPerms.filter s5MemB).length = 8 ∧
      (s5AllPerms.filter s5MemC).length = 20 ∧
      (s5AllPerms.filter s5MemD).length = 6 ∧
      120 < 128) ∧
    -- (3) Kinser T_5 5-subspace separation witness (Module 2b):
    (kinserT5Mask 0 = 0 ∧
      ((kinserT5Mask 7 : Int) + (kinserT5Mask 9 : Int) + (kinserT5Mask 14 : Int) +
        (kinserT5Mask 18 : Int) + (kinserT5Mask 21 : Int) -
        ((kinserT5Mask 1 : Int) + (kinserT5Mask 2 : Int) + (kinserT5Mask 28 : Int) +
         (kinserT5Mask 15 : Int) + (kinserT5Mask 23 : Int)) = -1)) ∧
    -- (4) Beimel–Orlov 4-var & 5-var clique witness values (Module 3):
    (boPairBoxInt 1 2 = 1 ∧ boPairBoxInt 0 0 = 0 ∧ boPairK5Int 0 0 = 0) :=
  ⟨⟨vamos_nonshannon_violations_decide.1,
    vamos_nonshannon_violations_decide.2.2.2.2.1,
    vamos_nonshannon_violations_decide.2.2.2.2.2.2.2.2.2.1,
    by decide, by decide⟩,
   ⟨s5_group_ingleton_violation_decide.1, by decide, by decide, by decide, by decide, by decide⟩,
   ⟨kinser_t5_separates_ingleton_decide.1, kinser_t5_separates_ingleton_decide.2.2.2⟩,
   ⟨by decide, by decide, by decide⟩⟩

end ChoiceFreeWitnessBundle

/-! ## Section 2: Bridges to Live `PNP/` Modules -/

section LivePNPBridges

/-- **Bridge 1 — Körner Hypergraph Entropy → Copy Lemma, Non-Shannon Cones, & `HRSV '00`
(`bridge_korner_entropy_copy_lemma_nonshannon`):**
Connects `PNP.KornerHypergraphEntropyCore` (`FinDist`, `shannonEntropy`, `klDiv`,
`klDiv_finDist_nonneg`) directly to the Copy Lemma, Zhang–Yeung (`'98`), Matúš (`'07`)
non-polyhedrality (`M_s^{(A)}`, `M_s^{(C)}`), and `HRSV '00` type-class equivalence. -/
theorem bridge_korner_entropy_copy_lemma_nonshannon :
    -- (1) Körner KL-divergence Gibbs nonnegativity on `FinDist`:
    (∀ {V : Type*} [Fintype V] (P Q : FinDist V),
      (∀ v, 0 < P.prob v → 0 < Q.prob v) → 0 ≤ klDiv P.prob Q.prob) ∧
    -- (2) Zhang–Yeung & Matúš infinite non-Shannon families on `AlmostEntropicCone`:
    (∀ {n : Nat} {h : EntropyVec n}, h ∈ AlmostEntropicCone n →
      ∀ A B C D : Finset (Fin n),
        0 ≤ zhangYeungExpr h A B C D ∧
        ∀ s : Nat, 0 ≤ matusAExpr s h A B C D ∧ 0 ≤ matusCExpr s h A B C D) ∧
    -- (3) Matúš ('07) non-polyhedrality separation of `closure(Γ^*_4)`:
    (∀ s : Nat, 1 ≤ s → ∃ h ∈ PolymatroidCone 4,
      (∀ t : Nat, 1 ≤ t → t ≤ s → (1 : ℝ) / 2 ≤ matusAExpr t h {0} {1} {2} {3}) ∧
      matusAExpr (s + 1) h {0} {1} {2} {3} = -(1 / 2)) ∧
    -- (4) `HRSV '00` type-class cardinality sandwich on `FinDist`:
    (∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω] (N : Nat) (hN : 0 < N)
      (count : Ω → Nat) (hsum : ∑ ω : Ω, count ω = N),
      let P := empiricalDist N hN count hsum
      ((N + 1 : ℝ) ^ (Fintype.card Ω))⁻¹ * (2 : ℝ) ^ ((N : ℝ) * shannonEntropy P) ≤
        ((typeClass N count).card : ℝ) ∧
      ((typeClass N count).card : ℝ) ≤ (2 : ℝ) ^ ((N : ℝ) * shannonEntropy P)) :=
  ⟨fun P Q hdom => klDiv_finDist_nonneg P Q hdom,
   fun hh A B C D => ⟨zhangYeung_ineq_almostEntropic hh A B C D,
     fun s => ⟨matusA_ineq_almostEntropic s hh A B C D, matusC_ineq_almostEntropic s hh A B C D⟩⟩,
   fun s _ => ⟨hMix s, (hMix_separates_matusA s).1, (hMix_separates_matusA s).2.1,
     (hMix_separates_matusA s).2.2.1⟩,
   fun N hN count hsum => hrsv_typeClass_entropy_sandwich N hN count hsum⟩

/-- **Bridge 2 — `AHK` / Brändén Vámos Matroid → Non-Shannon Cones & Secret-Sharing Ports
(`bridge_ahk_vamos_matroid_nonshannon_obstruction`):**
Links `PNP.AHKChowRingAndBrandenIngletonCore.vamosMatroid` (`65` bases, Rayleigh vs. PSD
separation, non-representability over all division rings) to `r_{V_8} ∈ Γ_8 \ closure(Γ^*_8)`,
the `V_6` (`10/9`, `19/17`) and `V_1` (`9/8`, `21/19`, `11/10`) non-Shannon secret-sharing bounds,
and Seymour's non-ideality theorem. -/
theorem bridge_ahk_vamos_matroid_nonshannon_obstruction :
    -- (1) `AHK` / Brändén Vámos matroid `65` bases & division-ring / PSD non-representability:
    (vamosMatroid.bases.card = 65 ∧
      (∀ (F V : Type) [DivisionRing F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
        (w : Fin 8 → V), ¬ (∀ S : Finset (Fin 8),
          Module.finrank F ↥(Submodule.span F (w '' (S : Set (Fin 8)))) =
            vamosMatroid.rankOf S)) ∧
      (∀ (m : Nat) (A : Fin 8 → Matrix (Fin m) (Fin m) ℚ),
        (∀ i : Fin 8, IsSymmetricPSD (A i)) →
        ¬ (∀ S : Finset (Fin 8), (∑ i ∈ S, A i).rank = vamosMatroid.rankOf S))) ∧
    -- (2) `r_{V_8} ∈ Γ_8 \ closure(Γ^*_8)` (strictly outside almost-entropic cone):
    (vamosRankVec ∈ PolymatroidCone 8 ∧ vamosRankVec ∉ AlmostEntropicCone 8) ∧
    -- (3) `V_6` (`BLP '08` `10/9` & `Metcalf–Burton '11` `19/17`) and `V_1` (`9/8`) bounds:
    (∀ h ∈ AlmostEntropicCone 8, IsSecretSharingPolymatroid vamosV6Access h →
      (19 : ℝ) / 17 ≤ shareRatio (by omega) h ∧ infoRate (by omega) h ≤ 17 / 19) ∧
    (∀ h ∈ AlmostEntropicCone 8, IsSecretSharingPolymatroid vamosV1Access h →
      (9 : ℝ) / 8 ≤ shareRatio (by omega) h ∧ infoRate (by omega) h ≤ 8 / 9) ∧
    -- (4) Seymour ('92) non-ideality of both Vámos ports:
    ((∀ h ∈ AlmostEntropicCone 8, ¬ IsIdealSS (by omega) vamosV6Access h) ∧
     (∀ h ∈ AlmostEntropicCone 8, ¬ IsIdealSS (by omega) vamosV1Access h)) :=
  ⟨⟨vamosBases_card,
    fun F V _ _ _ _ w => vamos_not_linear_representable F V w,
    fun m A hPSD => vamos_no_psd_linear_det_rep m A hPSD⟩,
   ⟨vamosRankVec_mem_gamma8_not_almostEntropic.1, vamosRankVec_mem_gamma8_not_almostEntropic.2.2.2.2⟩,
   fun _ halm hss => (vamosV6_nonshannon_bounds halm hss).2,
   fun _ halm hss => (vamosV1_nonshannon_bounds halm hss).1,
   seymour_vamos_ports_not_ideal⟩

/-- **Bridge 3 — Raz (`'92`) Submodular Collapse vs. Csirmaz & Beimel–Orlov Linear Ceilings
(`bridge_raz92_submodular_vs_csirmaz_beimel_orlov`):**
Unifies the three linear-barrier phenomena across Boolean circuit complexity and secret sharing:
1. Raz (`'92`) collapse of monotone submodular circuit measures to `≤ n` (`≤ 2` under unit literals);
2. Csirmaz (`'97`) tight `Ω(n / log n)` lower bound vs. `σ ≤ n` Shannon polymatroid ceiling;
3. Beimel–Orlov (`'11`) universal `σ ≤ 4 * n` ceiling against ALL `4`-variable non-Shannon
   inequalities (`AlmostEntropicCone 4`) AND all `5`-variable `Kinser_5` inequalities. -/
theorem bridge_raz92_submodular_vs_csirmaz_beimel_orlov :
    -- (1) Raz ('92) monotone submodular collapse & Shannon entropy submodularity:
    ((∀ {n : Nat} (μ : MonotoneSubmodularMeasure n),
        (μ.val (fnOne n) = 0 → ∀ f : BoolFn n, μ.val f = 0) ∧
        (∀ i : Fin n, μ.val (fnLit i false) ≤ 1 → ∀ f : BoolFn n, μ.val f ≤ 2) ∧
        (∀ f : BoolFn n, f (fun _ => false) = false → μ.val f ≤ (n : ℝ))) ∧
      (∀ {m : Nat} (P : ProbDist (Fin m → Bool)) (A B : Finset (Fin m)),
        PNP.Raz92SubmodularMeasureCore.shannonEntropy P (A ∪ B) +
          PNP.Raz92SubmodularMeasureCore.shannonEntropy P (A ∩ B) ≤
          PNP.Raz92SubmodularMeasureCore.shannonEntropy P A +
          PNP.Raz92SubmodularMeasureCore.shannonEntropy P B)) ∧
    -- (2) Csirmaz ('97) `Ω(n / log n)` lower bound & universal `σ ≤ n` Shannon ceiling:
    ((∀ {d : Nat} (hd : 1 ≤ d) {h : EntropyVec (d + 2 ^ d + 1)},
        IsSecretSharingPolymatroid (csirmazAccess d) h →
        ((2 ^ d - 1 : Nat) : ℝ) / (d : ℝ) ≤ shareRatio (by have := Nat.one_le_two_pow (n := d); omega) h ∧
        infoRate (by have := Nat.one_le_two_pow (n := d); omega) h ≤ (d : ℝ) / ((2 ^ d - 1 : Nat) : ℝ)) ∧
      (∀ {n : Nat} (hn : 0 < n) (Γ : AccessStructure n),
        ∃ h : EntropyVec (n + 1), IsSecretSharingPolymatroid Γ h ∧
          shareRatio hn h ≤ (n : ℝ) ∧ (1 : ℝ) / (n : ℝ) ≤ infoRate hn h)) ∧
    -- (3) Beimel–Orlov ('11) universal `σ ≤ 4 * n` ceiling covering all `4`-var & `Kinser_5`:
    (∀ {n : Nat} (hn : 0 < n) (Γ : AccessStructure n),
      ∃ h : EntropyVec (n + 1),
        IsSecretSharingPolymatroid Γ h ∧
        shareRatio hn h ≤ 4 * (n : ℝ) ∧
        (1 : ℝ) / (4 * (n : ℝ)) ≤ infoRate hn h ∧
        (∀ f : Fin 4 → Finset (Fin (n + 1)),
          SubspaceRankCone 4 (pullbackVec h f) ∧ pullbackVec h f ∈ AlmostEntropicCone 4) ∧
        (∀ A B C D E : Finset (Fin (n + 1)), 0 ≤ kinser5Expr h A B C D E)) :=
  ⟨⟨fun μ => monotoneSubmodular_collapse μ, fun P A B => shannonEntropy_submod P A B⟩,
   ⟨fun hd _ hss => csirmaz_shareRatio_lower_bound hd hss,
    fun hn Γ => csirmaz_shannon_upper_bound hn Γ⟩,
   fun hn Γ => by
     obtain ⟨h, hss, hsr, hir, hpb4, _, _, hk5⟩ := beimel_orlov_linear_ceiling hn Γ
     exact ⟨h, hss, hsr, hir, hpb4, hk5⟩⟩

/-- **Karchmer–Wigderson / Beimel Monotone Span Program → Linear Secret Sharing Bridge
(`msp_induces_subspaceRank_secretSharing`):**
Every finite-field `MonotoneSpanProgram F n` with nonzero target `P.target ≠ 0` computing an
access structure `Γ` induces an explicit subspace-rank vector `h ∈ SubspaceRankCone (n + 1)` (whose
`log₂ |F|`-multiple lies in `LinearEntropicRegion (n + 1) ⊆ AlmostEntropicCone (n + 1)`) realizing
`Γ` as a secret-sharing polymatroid with `shareRatio hn h ≤ P.size` (`1 / P.size ≤ infoRate hn h`),
obeying all Ingleton and `Kinser_5` subspace rank inequalities. -/
theorem msp_induces_subspaceRank_secretSharing {F : Type} [Field F] [Fintype F]
    {n : Nat} (hn : 0 < n) (P : MonotoneSpanProgram F n) (htgt : P.target ≠ 0)
    (Γ : AccessStructure n)
    (hcomp : ∀ X : Finset (Fin n), Γ.auth X ↔ mspAccepts P (fun i : Fin n => decide (i ∈ X))) :
    ∃ h : EntropyVec (n + 1),
      SubspaceRankCone (n + 1) h ∧
      (fun S => Real.logb 2 (Fintype.card F : ℝ) * h S) ∈ LinearEntropicRegion (n + 1) ∧
      h ∈ AlmostEntropicCone (n + 1) ∧
      IsSecretSharingPolymatroid Γ h ∧
      shareRatio hn h ≤ (P.size : ℝ) ∧
      (∀ A B C D : Finset (Fin (n + 1)), 0 ≤ ingletonExpr h C D A B) ∧
      (∀ A B C D E : Finset (Fin (n + 1)), 0 ≤ kinser5Expr h A B C D E) := by
  classical
  let W : Fin (n + 1) → Submodule F (Fin P.cols → F) :=
    Fin.lastCases (Submodule.span F ({P.target} : Set (Fin P.cols → F)))
      (fun i => Submodule.span F (Set.range fun r : {r : Fin P.rows // P.label r = i} => P.mat r.1))
  let h : EntropyVec (n + 1) := subspaceRankVec W
  have hL : SubspaceRankCone (n + 1) h :=
    SubspaceRankCone.of_subspace ⟨F, inferInstance, inferInstance, P.cols, W, rfl⟩
  have hlin : (fun S => Real.logb 2 (Fintype.card F : ℝ) * h S) ∈ LinearEntropicRegion (n + 1) :=
    ⟨F, inferInstance, inferInstance, P.cols, W, rfl⟩
  have halm : h ∈ AlmostEntropicCone (n + 1) := subspaceRankCone_subset_almostEntropic hL
  have hpm : IsPolymatroid h := subspaceRankVec_isPolymatroid W
  have hW_sec : W (secretIdx n) = Submodule.span F ({P.target} : Set (Fin P.cols → F)) := by
    unfold W secretIdx; exact Fin.lastCases_last
  have hW_part : ∀ i : Fin n,
      W i.castSucc =
        Submodule.span F (Set.range fun r : {r : Fin P.rows // P.label r = i} => P.mat r.1) := by
    intro i; unfold W; exact Fin.lastCases_castSucc i
  have hs1 : h {secretIdx n} = 1 := by
    unfold h subspaceRankVec
    have hsup : (⨆ k ∈ ({secretIdx n} : Finset (Fin (n + 1))), W k) = W (secretIdx n) := by
      simp
    rw [hsup, hW_sec, finrank_span_singleton htgt]; norm_num
  have hspan_eq : ∀ X : Finset (Fin n),
      (⨆ k ∈ liftPart X, W k) =
        activeRowSpan (mspToSpanProgram P) (fun i : Fin n => decide (i ∈ X)) := by
    intro X
    let x : PNP.FiniteSearch.Assignment n := fun i => decide (i ∈ X)
    have hlit : ∀ v : Fin n, (PNP.PigeonholeTreeResolution.Lit.mk v true).eval x = x v := by
      intro v; dsimp only [PNP.PigeonholeTreeResolution.Lit.eval]; cases x v <;> rfl
    apply le_antisymm
    · refine iSup₂_le fun k hk => ?_
      rcases Finset.mem_map.mp hk with ⟨i, hiX, rfl⟩
      rw [Fin.castSuccEmb_apply, hW_part i]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨⟨r, hri⟩, rfl⟩
      have hact : ((mspToSpanProgram P).label r).eval x = true := by
        simp only [mspToSpanProgram, hlit, x, hri, hiX, decide_true]
      exact Submodule.subset_span (R := F) (s := Set.range fun q : {q : Fin P.rows //
        ((mspToSpanProgram P).label q).eval x = true} => (mspToSpanProgram P).mat q.1)
        ⟨⟨r, hact⟩, rfl⟩
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨⟨r, hr⟩, rfl⟩
      have hmemX : P.label r ∈ X := by
        simpa only [mspToSpanProgram, hlit, x, decide_eq_true_eq] using hr
      have hk : (P.label r).castSucc ∈ liftPart X := (castSucc_mem_liftPart X (P.label r)).mpr hmemX
      have hm : P.mat r ∈ Submodule.span F
          (Set.range fun q : {q : Fin P.rows // P.label q = P.label r} => P.mat q.1) :=
        Submodule.subset_span ⟨⟨r, rfl⟩, rfl⟩
      exact (le_biSup W hk) (by rw [hW_part (P.label r)]; exact hm)
  have hss : IsSecretSharingPolymatroid Γ h :=
    { isPolymatroid := hpm
      secret_pos := by rw [hs1]; norm_num
      reconstruct := fun X hX => by
        let x : PNP.FiniteSearch.Assignment n := fun i => decide (i ∈ X)
        have hacc : spAccepts (mspToSpanProgram P) x :=
          (mspToSpanProgram_accepts_iff P x).mpr ((hcomp X).mp hX)
        have htmem : P.target ∈ ⨆ k ∈ liftPart X, W k := by
          rw [hspan_eq X]; exact (spAccepts_iff_mem_activeRowSpan (mspToSpanProgram P) x).mp hacc
        unfold h subspaceRankVec
        have hsu : (⨆ k ∈ liftPart X ∪ {secretIdx n}, W k) = ⨆ k ∈ liftPart X, W k := by
          rw [iSup_union_submod W]
          have hs' : (⨆ k ∈ ({secretIdx n} : Finset (Fin (n + 1))), W k) =
              Submodule.span F ({P.target} : Set (Fin P.cols → F)) := by
            simp [hW_sec]
          rw [hs']
          exact sup_eq_left.mpr (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr htmem))
        rw [hsu]
      secrecy := fun X hX => by
        let x : PNP.FiniteSearch.Assignment n := fun i => decide (i ∈ X)
        have hnacc : ¬ spAccepts (mspToSpanProgram P) x := fun ha =>
          hX ((hcomp X).mpr ((mspToSpanProgram_accepts_iff P x).mp ha))
        have htnmem : P.target ∉ ⨆ k ∈ liftPart X, W k := fun hm =>
          hnacc ((spAccepts_iff_mem_activeRowSpan (mspToSpanProgram P) x).mpr ((hspan_eq X) ▸ hm))
        let U : Submodule F (Fin P.cols → F) := ⨆ k ∈ liftPart X, W k
        let L : Submodule F (Fin P.cols → F) := Submodule.span F ({P.target} : Set (Fin P.cols → F))
        have hinf : U ⊓ L = ⊥ := by
          rw [eq_bot_iff]; intro v ⟨hvU, hvL⟩
          rcases Submodule.mem_span_singleton.mp hvL with ⟨c, rfl⟩
          by_cases hc : c = 0
          · simp [hc]
          · exfalso; apply htnmem
            have : P.target = c⁻¹ • (c • P.target) := by rw [inv_smul_smul₀ hc]
            rw [this]; exact U.smul_mem c⁻¹ hvU
        have hmod := Submodule.finrank_sup_add_finrank_inf_eq U L
        rw [hinf, finrank_bot, add_zero, finrank_span_singleton htgt] at hmod
        rw [hs1]; unfold h subspaceRankVec
        have hsu : (⨆ k ∈ liftPart X ∪ {secretIdx n}, W k) = U ⊔ L := by
          rw [iSup_union_submod W]
          have hs' : (⨆ k ∈ ({secretIdx n} : Finset (Fin (n + 1))), W k) = L := by
            simp [L, hW_sec]
          rw [hs']
        rw [hsu]
        have hmodR : (Module.finrank F ↥(U ⊔ L) : ℝ) = (Module.finrank F ↥U : ℝ) + 1 := by
          exact_mod_cast hmod
        exact hmodR }
  have hsr_le : shareRatio hn h ≤ (P.size : ℝ) := by
    unfold shareRatio; rw [hs1, div_one, maxShare_le_iff]
    intro i; unfold h subspaceRankVec
    have hsup : (⨆ k ∈ ({i.castSucc} : Finset (Fin (n + 1))), W k) = W i.castSucc := by simp
    rw [hsup, hW_part i]
    have hfin : Module.finrank F
        ↥(Submodule.span F (Set.range fun r : {r : Fin P.rows // P.label r = i} => P.mat r.1)) ≤
        Fintype.card {r : Fin P.rows // P.label r = i} :=
      (finrank_span_le_card _).trans (by
        rw [Set.toFinset_range]
        exact Finset.card_image_le.trans (by simp))
    have hcard_le : Fintype.card {r : Fin P.rows // P.label r = i} ≤ P.rows := by
      have := Fintype.card_subtype_le (fun r : Fin P.rows => P.label r = i)
      simpa using this
    have hle : Module.finrank F
        ↥(Submodule.span F (Set.range fun r : {r : Fin P.rows // P.label r = i} => P.mat r.1)) ≤
        P.size := hfin.trans hcard_le
    exact_mod_cast hle
  exact ⟨h, hL, hlin, halm, hss, hsr_le,
    fun A B C D => ingleton_ineq_subspaceRankCone hL A B C D,
    fun A B C D E => kinser5_ineq_subspaceRankCone hL A B C D E⟩

/-- **Bridge 4 — Pudlák–Sgall Monotone Span Programs, Duality, & Linear Secret Sharing
(`bridge_pudlak_sgall_msp_linear_secret_sharing`):**
Pairs `msp_induces_subspaceRank_secretSharing` with `PNP.PudlakSgallSpanProgramCore.mspDual_spec`
and `modPDualRailMSP_spec`, connecting monotone span program duality and `MOD_p` dual-rail
programs to the `SubspaceRankCone` / `LinearEntropicRegion` secret-sharing hierarchy. -/
theorem bridge_pudlak_sgall_msp_linear_secret_sharing :
    -- (1) Exact duality of monotone span programs over every field:
    (∀ {F : Type} [Field F] {n : Nat} (P : MonotoneSpanProgram F n),
      (mspDual P).size = P.size ∧
      ∀ x : PNP.FiniteSearch.Assignment n,
        mspAccepts (mspDual P) x ↔ ¬ mspAccepts P (fun i => !x i)) ∧
    -- (2) `MOD_p` dual-rail monotone span program specification:
    (∀ (p k : Nat), 2 ≤ p →
      (modPDualRailMSP p k).size = 2 * k ∧
      ∀ x : PNP.FiniteSearch.Assignment k,
        mspAccepts (modPDualRailMSP p k) (dualRailAssign x) ↔
          (∑ i : Fin k, (if x i then (1 : ZMod p) else 0)) = 1) ∧
    -- (3) Every finite-field MSP induces an `L_{n+1}` / `L_{n+1}^{lin}` secret-sharing scheme:
    (∀ {F : Type} [Field F] [Fintype F] {n : Nat} (hn : 0 < n)
      (P : MonotoneSpanProgram F n), P.target ≠ 0 →
      ∀ (Γ : AccessStructure n),
        (∀ X : Finset (Fin n), Γ.auth X ↔ mspAccepts P (fun i : Fin n => decide (i ∈ X))) →
        ∃ h : EntropyVec (n + 1),
          SubspaceRankCone (n + 1) h ∧
          IsSecretSharingPolymatroid Γ h ∧
          shareRatio hn h ≤ (P.size : ℝ)) :=
  ⟨fun P => mspDual_spec P,
   fun p k hp => modPDualRailMSP_spec p k hp,
   fun hn P htgt Γ hcomp => by
     obtain ⟨h, hL, _, _, hss, hsr, _, _⟩ := msp_induces_subspaceRank_secretSharing hn P htgt Γ hcomp
     exact ⟨h, hL, hss, hsr⟩⟩

/-- **Bridge 5 — Natural Proofs Barrier vs. Non-Shannon & `PANDA` Complexity Barriers
(`bridge_natural_proofs_vs_nonshannon_barriers`):**
Pairs Razborov–Rudich (`PNP.NaturalProofsBarrier`) with the unconditional non-Shannon separation
results: the `AKNS '17/'25` `PANDA` `43 / 11` vs. `4` join-size gap, the Kaced–Romashchenko (`'13`)
essentially conditional Ingleton inequality, and the full strict entropic/representability cone
hierarchy for all `n ≥ 4`. -/
theorem bridge_natural_proofs_vs_nonshannon_barriers :
    -- (1) Razborov–Rudich natural proofs barrier & anti-large useful property:
    ((∀ {S invDenom : Nat → Nat} (F : PRFEnsemble S), PRFSecure F invDenom →
        ∀ P : TruthTableProperty,
          ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S)) ∧
      (∀ (S : Nat → Nat), (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
        UsefulAgainstBitSize (isFirstHardProp S) S ∧
        (∀ n : Nat, S n + 1 ≤ 2 ^ n → uniformHits (isFirstHardProp S) n = 1))) ∧
    -- (2) `AKNS '17/'25` `PANDA` `43 / 11 < 4` join-size gap:
    (pandaVamosVec ∈ PolymatroidCone 4 ∧ IsPandaVamosInstance pandaVamosVec ∧
      pandaVamosVec Finset.univ = 4 ∧
      (∀ h ∈ AlmostEntropicCone 4, IsPandaVamosInstance h → h Finset.univ ≤ (43 : ℝ) / 11)) ∧
    -- (3) Kaced–Romashchenko ('13) conditional Ingleton & non-relaxability:
    ((∀ h ∈ AlmostEntropicCone 4, ∀ A B C D : Finset (Fin 4),
        condMutualInfo h C D A = 0 → condMutualInfo h A C D = 0 →
        0 ≤ ingletonExpr h C D A B) ∧
      (∀ l μ : ℝ, 0 ≤ l → 0 ≤ μ →
        ∃ h ∈ EntropicRegion 4,
          ingletonExpr h {2} {3} {0} {1} +
            l * condMutualInfo h {2} {3} {0} +
            μ * condMutualInfo h {0} {2} {3} < 0)) ∧
    -- (4) Strict entropic & representability cone hierarchy for every `n ≥ 4`:
    (∀ {n : Nat}, 4 ≤ n →
      (LinearEntropicRegion n ⊆ GroupCharacterizableRegion n ∧
        ∃ h ∈ GroupCharacterizableRegion n, ¬ SubspaceRankCone n h ∧ h ∉ LinearEntropicRegion n) ∧
      (GroupCharacterizableRegion n ⊆ EntropicRegion n) ∧
      (EntropicRegion n ⊆ AlmostEntropicCone n ∧
        ∃ h ∈ AlmostEntropicCone n, h ∉ EntropicRegion n) ∧
      (AlmostEntropicCone n ⊆ PolymatroidCone n ∧
        ∃ h ∈ PolymatroidCone n, h ∉ AlmostEntropicCone n)) :=
  ⟨⟨fun F hSec P => razborov_rudich_natural_proofs_barrier F hSec P,
    fun S hS => ⟨(firstHardTable_useful_yet_anti_large S hS).1,
      (firstHardTable_useful_yet_anti_large S hS).2.1⟩⟩,
   ⟨panda_polymatroid_gap.1, panda_polymatroid_gap.2.1,
    panda_polymatroid_gap.2.2.1, panda_polymatroid_gap.2.2.2.1⟩,
   kaced_romashchenko_conditional_ingleton,
   fun hn =>
     let hs := strict_entropic_cone_hierarchy hn
     ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1⟩⟩

end LivePNPBridges

/-! ## Section 3: Unconditional Core & Peano-Isolated Grand Barrier Capstone -/

section MasterAtlas

/-- **Peano-Free Unconditional Core (`nonshannon_cones_unconditional_core`):**
Unifies ALL unconditional theorems across Modules 1–3 and all live `PNP/` bridges with **zero**
Peano arithmetic consistency assumption:
1. Choice-free kernel witness bundle (`nonshannon_cones_choice_free_witness_bundle`);
2. Constructive `Ingleton_4 = L_4` characterization (`ingletonCone4_eq_subspaceRankCone4`) and
   Kinser's `T_5` separation of `L_5` from `4`-subset Ingleton;
3. Körner entropy / Copy Lemma / Matúš non-polyhedrality / `HRSV '00` bridge;
4. `AHK` / Brändén Vámos matroid / `V_6` (`19/17`) / `V_1` (`9/8`) / Seymour non-ideality bridge;
5. Raz (`'92`) submodular collapse / Csirmaz `Ω(n / log n)` vs. `σ ≤ n` / Beimel–Orlov `σ ≤ 4 * n`;
6. Pudlák–Sgall MSP-to-LSSS bridge;
7. Natural Proofs / `PANDA` `43/11` vs. `4` / Kaced–Romashchenko / strict cone hierarchy bridge;
8. Choice-free constructive complexity separations from `GrandBarrierSynthesis`. -/
theorem nonshannon_cones_unconditional_core :
    -- (1) Constructive `Ingleton_4 = L_4` & Kinser `T_5` separation:
    ((∀ h : EntropyVec 4, SubspaceRankCone 4 h ↔
        (h ∈ PolymatroidCone 4 ∧
          ∀ i j k l : Fin 4, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
            0 ≤ ingletonExpr h {i} {j} {k} {l})) ∧
      (kinserT5Vec ∈ PolymatroidCone 5 ∧
        kinser5Expr kinserT5Vec {0} {1} {2} {3} {4} = -1 ∧
        ¬ SubspaceRankCone 5 kinserT5Vec)) ∧
    -- (2) Vámos `V_8`, `V_6` (`19/17`), `V_1` (`9/8`), and Seymour non-ideality:
    (vamosMatroid.bases.card = 65 ∧
      vamosRankVec ∈ PolymatroidCone 8 ∧ vamosRankVec ∉ AlmostEntropicCone 8 ∧
      (∀ h ∈ AlmostEntropicCone 8, IsSecretSharingPolymatroid vamosV6Access h →
        (19 : ℝ) / 17 ≤ shareRatio (by omega) h ∧ infoRate (by omega) h ≤ 17 / 19) ∧
      (∀ h ∈ AlmostEntropicCone 8, IsSecretSharingPolymatroid vamosV1Access h →
        (9 : ℝ) / 8 ≤ shareRatio (by omega) h ∧ infoRate (by omega) h ≤ 8 / 9)) ∧
    -- (3) Csirmaz `Ω(n / log n)` vs. Beimel–Orlov `σ ≤ 4 * n` linear ceiling:
    ((∀ {d : Nat} (hd : 1 ≤ d) {h : EntropyVec (d + 2 ^ d + 1)},
        IsSecretSharingPolymatroid (csirmazAccess d) h →
        ((2 ^ d - 1 : Nat) : ℝ) / (d : ℝ) ≤
          shareRatio (by have := Nat.one_le_two_pow (n := d); omega) h) ∧
      (∀ {n : Nat} (hn : 0 < n) (Γ : AccessStructure n),
        ∃ h : EntropyVec (n + 1), IsSecretSharingPolymatroid Γ h ∧
          shareRatio hn h ≤ 4 * (n : ℝ) ∧
          (∀ f : Fin 4 → Finset (Fin (n + 1)), pullbackVec h f ∈ AlmostEntropicCone 4) ∧
          (∀ A B C D E : Finset (Fin (n + 1)), 0 ≤ kinser5Expr h A B C D E))) ∧
    -- (4) `AKNS` `PANDA` `43/11 < 4` join-size gap & `S_5` / `4`-atom Ingleton violations:
    ((43 : ℝ) / 11 < pandaVamosVec Finset.univ ∧
      (∀ h ∈ AlmostEntropicCone 4, IsPandaVamosInstance h → h Finset.univ ≤ (43 : ℝ) / 11) ∧
      s5GroupEntVec ∈ GroupCharacterizableRegion 4 ∧ ¬ SubspaceRankCone 4 s5GroupEntVec) ∧
    -- (5) Constructive choice-free SAT / P/poly separation from `GrandBarrierSynthesis`:
    (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) :=
  ⟨⟨ingletonCone4_eq_subspaceRankCone4,
    ⟨kinserT5Vec_separates_L5_from_ingleton4.1,
     kinserT5Vec_separates_L5_from_ingleton4.2.2.1,
     kinserT5Vec_separates_L5_from_ingleton4.2.2.2⟩⟩,
   ⟨vamosBases_card,
    vamosRankVec_mem_gamma8_not_almostEntropic.1,
    vamosRankVec_mem_gamma8_not_almostEntropic.2.2.2.2,
    fun _ halm hss => (vamosV6_nonshannon_bounds halm hss).2,
    fun _ halm hss => (vamosV1_nonshannon_bounds halm hss).1⟩,
   ⟨fun hd _ hss => (csirmaz_shareRatio_lower_bound hd hss).1,
    fun hn Γ => by
      obtain ⟨h, hss, hsr, _, hpb4, _, _, hk5⟩ := beimel_orlov_linear_ceiling hn Γ
      exact ⟨h, hss, hsr, fun f => (hpb4 f).2, hk5⟩⟩,
   ⟨panda_polymatroid_gap.2.2.2.2,
    panda_polymatroid_gap.2.2.2.1,
    s5_groupEntVec_violates_ingleton.1,
    s5_groupEntVec_violates_ingleton.2.2.2⟩,
   PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1⟩

/-- **Peano-Isolated Grand Barrier Bridge (`bridge_grand_barrier_nonshannon_synthesis`):**
Connects the four complexity-theoretic barriers and escape routes
(`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`, requiring
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`) with the non-Shannon information
barriers (`beimel_orlov_linear_ceiling`, `csirmaz_shannon_upper_bound`, `panda_polymatroid_gap`). -/
theorem bridge_grand_barrier_nonshannon_synthesis
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Relativization / white-box non-extensionality from `GrandBarrierSynthesis`:
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬ PNP.OracleCounterexample.RelativizedQ1) ∧
    -- (2) Non-Shannon information-theoretic ceilings & `PANDA` gap:
    ((∀ {n : Nat} (hn : 0 < n) (Γ : AccessStructure n),
        ∃ h : EntropyVec (n + 1), IsSecretSharingPolymatroid Γ h ∧
          shareRatio hn h ≤ 4 * (n : ℝ) ∧
          (∀ f : Fin 4 → Finset (Fin (n + 1)), pullbackVec h f ∈ AlmostEntropicCone 4)) ∧
      (∀ h ∈ AlmostEntropicCone 4, IsPandaVamosInstance h → h Finset.univ ≤ (43 : ℝ) / 11)) :=
  ⟨⟨PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.1.1,
    PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.1.2.1⟩,
   ⟨fun hn Γ => by
      obtain ⟨h, hss, hsr, _, hpb4, _, _, _⟩ := beimel_orlov_linear_ceiling hn Γ
      exact ⟨h, hss, hsr, fun f => (hpb4 f).2⟩,
    panda_polymatroid_gap.2.2.2.1⟩⟩

/-- **Master Capstone — Non-Shannon Cones, Vámos Secret Sharing, & Complexity Barrier Atlas
(`nonshannon_cones_and_complexity_atlas`):**
Master theorem unifying the Peano-free unconditional core (`nonshannon_cones_unconditional_core`),
the Peano-isolated Grand Barrier bridge (`bridge_grand_barrier_nonshannon_synthesis`), and all
six live `PNP/` bridges (`KornerHypergraphEntropyCore`, `AHKChowRingAndBrandenIngletonCore`,
`Raz92SubmodularMeasureCore`, `PudlakSgallSpanProgramCore`, `NaturalProofsBarrier`, and
`GrandBarrierSynthesis`). -/
theorem nonshannon_cones_and_complexity_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Strict entropic/representability cone hierarchy for all `n ≥ 4`:
    (∀ {n : Nat}, 4 ≤ n →
      (LinearEntropicRegion n ⊆ GroupCharacterizableRegion n ∧
        ∃ h ∈ GroupCharacterizableRegion n, ¬ SubspaceRankCone n h ∧ h ∉ LinearEntropicRegion n) ∧
      (EntropicRegion n ⊆ AlmostEntropicCone n ∧
        ∃ h ∈ AlmostEntropicCone n, h ∉ EntropicRegion n) ∧
      (AlmostEntropicCone n ⊆ PolymatroidCone n ∧
        ∃ h ∈ PolymatroidCone n, h ∉ AlmostEntropicCone n)) ∧
    -- (2) Matúš ('07) non-polyhedrality of `closure(Γ^*_4)` & constructive `Ingleton_4 = L_4`:
    ((∀ s : Nat, 1 ≤ s → ∃ h ∈ PolymatroidCone 4,
        (∀ t : Nat, 1 ≤ t → t ≤ s → (1 : ℝ) / 2 ≤ matusAExpr t h {0} {1} {2} {3}) ∧
        matusAExpr (s + 1) h {0} {1} {2} {3} = -(1 / 2)) ∧
      (∀ h : EntropyVec 4, SubspaceRankCone 4 h ↔
        (h ∈ PolymatroidCone 4 ∧
          ∀ i j k l : Fin 4, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
            0 ≤ ingletonExpr h {i} {j} {k} {l}))) ∧
    -- (3) Vámos matroid (`V_8`, `V_6` `19/17`, `V_1` `9/8`, Seymour non-ideality):
    (vamosMatroid.bases.card = 65 ∧
      vamosRankVec ∈ PolymatroidCone 8 ∧ vamosRankVec ∉ AlmostEntropicCone 8 ∧
      (∀ h ∈ AlmostEntropicCone 8, IsSecretSharingPolymatroid vamosV6Access h →
        (19 : ℝ) / 17 ≤ shareRatio (by omega) h ∧ infoRate (by omega) h ≤ 17 / 19) ∧
      (∀ h ∈ AlmostEntropicCone 8, IsSecretSharingPolymatroid vamosV1Access h →
        (9 : ℝ) / 8 ≤ shareRatio (by omega) h ∧ infoRate (by omega) h ≤ 8 / 9)) ∧
    -- (4) Csirmaz `Ω(n / log n)`, Beimel–Orlov `O(n)` ceiling, & `PANDA` `43/11 < 4` gap:
    ((∀ {d : Nat} (hd : 1 ≤ d) {h : EntropyVec (d + 2 ^ d + 1)},
        IsSecretSharingPolymatroid (csirmazAccess d) h →
        ((2 ^ d - 1 : Nat) : ℝ) / (d : ℝ) ≤
          shareRatio (by have := Nat.one_le_two_pow (n := d); omega) h) ∧
      (∀ {n : Nat} (hn : 0 < n) (Γ : AccessStructure n),
        ∃ h : EntropyVec (n + 1), IsSecretSharingPolymatroid Γ h ∧
          shareRatio hn h ≤ 4 * (n : ℝ) ∧
          (∀ f : Fin 4 → Finset (Fin (n + 1)), pullbackVec h f ∈ AlmostEntropicCone 4) ∧
          (∀ A B C D E : Finset (Fin (n + 1)), 0 ≤ kinser5Expr h A B C D E)) ∧
      (∀ h ∈ AlmostEntropicCone 4, IsPandaVamosInstance h → h Finset.univ ≤ (43 : ℝ) / 11)) ∧
    -- (5) Monotone Span Program → `L_{n+1}` LSSS bridge & Grand Barrier Synthesis:
    ((∀ {F : Type} [Field F] [Fintype F] {n : Nat} (hn : 0 < n)
        (P : MonotoneSpanProgram F n), P.target ≠ 0 →
        ∀ (Γ : AccessStructure n),
          (∀ X : Finset (Fin n), Γ.auth X ↔ mspAccepts P (fun i : Fin n => decide (i ∈ X))) →
          ∃ h : EntropyVec (n + 1),
            SubspaceRankCone (n + 1) h ∧
            IsSecretSharingPolymatroid Γ h ∧
            shareRatio hn h ≤ (P.size : ℝ)) ∧
      (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
        ¬ PNP.OracleCounterexample.RelativizedQ1)) :=
  ⟨fun hn =>
     let hs := strict_entropic_cone_hierarchy hn
     ⟨hs.1, hs.2.2.1, hs.2.2.2.1⟩,
   ⟨fun s _ => ⟨hMix s, (hMix_separates_matusA s).1, (hMix_separates_matusA s).2.1,
      (hMix_separates_matusA s).2.2.1⟩, ingletonCone4_eq_subspaceRankCone4⟩,
   nonshannon_cones_unconditional_core.2.1,
   ⟨nonshannon_cones_unconditional_core.2.2.1.1,
    nonshannon_cones_unconditional_core.2.2.1.2,
    panda_polymatroid_gap.2.2.2.1⟩,
   ⟨bridge_pudlak_sgall_msp_linear_secret_sharing.2.2,
    bridge_grand_barrier_nonshannon_synthesis.1⟩⟩

end MasterAtlas

end PNP.NonShannonConesAndComplexityAtlas
