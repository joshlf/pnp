/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import PNP.Zuck07DisperserAndFGLSSCore
import PNP.Zuck07LinearDegreeCondenserCore
import PNP.Zuck07MaxCliqueInapproxTheorem
import PNP.NisanZuckermanExtractorCore
import PNP.SpaceBoundedPRGNisanZuckermanAtlas
import PNP.HardnessVsRandomnessNW
import PNP.FS11CoNPPolyCollapseAndPCPTheorem
import PNP.BISRandomGraphIndSetConcentration

/-!
# Atlas: Linear-Degree Extractors and `|V| ^ (1 - ε)` Inapproximability (Zuckerman 2007)

This capstone atlas unifies the four-module formalization of David Zuckerman's paper
*"Linear Degree Extractors and the Inapproximability of Max Clique and Chromatic Number"*
(*Theory of Computing* 3(6):103–128, 2007, `doi:10.4086/toc.2007.v003a006`; preliminary version in
*STOC 2006*, pp. 681–690, `doi:10.1145/1132516.1132612`) and establishes verified bridges into
five published repository modules.

## Pillars

1. **Bipartite Dispersers, Graph Invariants, & FGLSS Gap Reduction (`PNP.Zuck07DisperserAndFGLSSCore`):**
   - `IsDisperser`, avoiding-set duality (`isDisperser_iff_avoiding`), exact equivalence with
     one-sided `Dist`-extractors (`isDisperser_iff_isOneSidedExtractor`), and
     `extractor_isDisperser` (`(k, ε)`-extractor ⇒ `(2 ^ k, ε)`-disperser).
   - Simple undirected graph invariants (`ω`, `α`, `χ`), complement duality, `ω ≤ χ`,
     `|V| ≤ α · χ`, Feige–Kilian probabilistic clique covering
     (`exists_cliqueCover_of_uniform_transcripts`), and exact completeness/soundness gap
     amplification for both `zuckermanFGLSSGraph` (`zuck07_disperser_fglss_clique_gap`) and
     `zuckermanColoringGraph` (`zuck07_disperser_chromatic_graph_gap`).
2. **Somewhere-Random Sources, Condensers, & Linear-Degree Dispersers
   (`PNP.Zuck07LinearDegreeCondenserCore`):**
   - `IsSomewhereRandomSource` mixture hitting (`sr_source_mix_hits_event`,
     `sr_source_mix_support_ge`), `IsCondenser`, `condenser_compose`, and multi-step composition
     (`condenser_compose_iter`, `condenser_uniform_step_iter`).
   - Probabilistic existence of optimal linear-degree dispersers
     (`zuck07_exists_linear_degree_disperser` with `D = O((log N) / ε)` and
     `zuck07_exists_high_error_linear_degree_disperser` with `D = O((log N) / u)`).
   - Explicit constructive high-rate algebraic disperser `explicitAffineDisperserFin` over `ZMod p`
     via the exact point-line incidence variance identity (`affineDisperser_incidence_variance`,
     `zuck07_explicit_high_rate_disperser`, `zuck07_explicit_const_seed_disperser`,
     `zuck07_explicit_half_plus_gamma_disperser`, and
     `zuck07_condenser_chain_to_explicit_disperser`).
3. **Max-Clique & Chromatic-Number `|V| ^ (1 - 2γ)` Inapproximability Gaps & Sharpness
   (`PNP.Zuck07MaxCliqueInapproxTheorem`):**
   - `zuck07_max_clique_gap_amplification`, `zuck07_max_clique_inapprox`, and concrete non-vacuous
     witness `zuck07_max_clique_concrete_witness`.
   - `pcpGap_to_chromaticGap`, `zuck07_chromatic_number_gap_amplification`, and
     `zuck07_chromatic_number_inapprox`.
   - `zuck07_trivial_approx_sharpness`: trivial `|V|`-approximation always succeeds and is
     attained at `⊥` and `⊤`.
4. **Published Repository Bridges (`Section 1` – `Section 4` below):**
   - `PNP.NisanZuckermanExtractorCore`: Toeplitz Leftover Hash Lemma yields an explicit
     `(2 ^ k, ε)`-disperser (`toeplitzHash_isDisperser`).
   - `PNP.SpaceBoundedPRGNisanZuckermanAtlas`: synthesis contrasting Nisan–Zuckerman (`1996`)
     space-bounded PRGs with Zuckerman (`2007`) linear-degree dispersers.
   - `PNP.HardnessVsRandomnessNW`: any `(K, ε)`-disperser with `ε < 1 / 2` yields a hitting set
     extracting hard truth tables outside `HasB2Size` (`disperser_yields_hard_truth_table`).
   - `PNP.FS11CoNPPolyCollapseAndPCPTheorem`: any `SuccinctPCP` compiles directly to a
     `PCPGapInstance` with soundness `1 / 2` (`succinctPCP_to_pcpGapInstance`) and amplifies via
     any `(K, ε)`-disperser with `ε < 1 / 2` (`succinctPCP_disperser_fglss_clique_gap`).
   - `PNP.BISRandomGraphIndSetConcentration`: worst-case disperser-amplified `|V| ^ (1 - 2γ)`
     inapproximability contrasted with average-case random-graph independent-set concentration and
     `2 ^ Ω(n)` Resolution lower bounds (`zuck07_worstcase_vs_bis_random_indset_contrast`).

## Scope & Honest Caveats

* **Existential vs. explicit linear-degree dispersers.** Optimal linear-degree dispersers for all
  constant min-entropy rates `δ > 0` (`D = O((log N) / ε)` and `D = O((log N) / u)`) are proved
  existentially by exact finite counting (`Section 2` of `Zuck07LinearDegreeCondenserCore`). The
  explicit constructive finite-field algebraic disperser (`Section 3`) covers high min-entropy
  rates (`p ^ 2 ≤ ε · K · D`, including constant deficiency with `O(1 / ε)` degree and rate
  `> 1 / 2`) and composes with arbitrary condenser chains; the Bourgain–Katz–Tao sum-product
  bootstrap for explicit `δ → 1` rate-`0.01` single-step condensers is cleanly factored behind
  `CondenserChain` rather than re-formalized here.
* **`NP`-hardness of base `PCP`s.** Full `NP`-completeness of amortized-free-bit `PCP` verifiers
  (Håstad 1999 / Dinur 2007) and Feige–Kilian zero-knowledge coloring `PCP`s are parameterized via
  `PCPGapInstance` and `ChromaticGapInstance` (while also bridged directly to `SuccinctPCP` in
  `FS11CoNPPolyCollapseAndPCPTheorem` and instantiated with concrete non-vacuous witnesses).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.DisperserInapproxZuckerman07Atlas

open scoped BigOperators
open PNP.Zuck07DisperserAndFGLSSCore
open PNP.Zuck07LinearDegreeCondenserCore
open PNP.Zuck07MaxCliqueInapproxTheorem
open PNP.NisanZuckermanExtractorCore
open PNP.NearMaxCircuitAndLinearBounds (B2Circuit HasB2Size b2TruthTableGen SolvesAvoid)

attribute [local instance 2000] Fintype.decidablePiFintype

/-! ## Section 1: Bridge to `NisanZuckermanExtractorCore` (Toeplitz LHL ⇒ Disperser) -/

section ToeplitzDisperserBridge

private noncomputable def toeplitzEqX (n : ℕ) : Fin (2 ^ n) ≃ (Fin n → Bool) :=
  (finCongr (by simp [Fintype.card_pi, Fintype.card_bool])).trans
    (Fintype.equivFin (Fin n → Bool)).symm

private noncomputable def toeplitzEqS (m n : ℕ) :
    Fin (2 ^ (m + n + m)) ≃ ((Fin (m + n) → Bool) × (Fin m → Bool)) :=
  (finCongr (by
      simp [Fintype.card_prod, Fintype.card_pi, Fintype.card_bool, Nat.pow_add])).trans
    (Fintype.equivFin ((Fin (m + n) → Bool) × (Fin m → Bool))).symm

private noncomputable def toeplitzEqY (m n : ℕ) :
    (((Fin (m + n) → Bool) × (Fin m → Bool)) × (Fin m → Bool)) ≃
      Fin (2 ^ (m + n + m + m)) :=
  (Fintype.equivFin _).trans
    (finCongr (by
      simp [Fintype.card_prod, Fintype.card_pi, Fintype.card_bool, Nat.pow_add]))

/-- `Fin`-indexed packaging of the strong Toeplitz `2`-universal hash extractor
`(seed, x) ↦ (seed, toeplitzHash seed x)` from `PNP.NisanZuckermanExtractorCore`. -/
noncomputable def toeplitzStrongBipartite (m n : ℕ) :
    Fin (2 ^ n) → Fin (2 ^ (m + n + m)) → Fin (2 ^ (m + n + m + m)) :=
  fun x s =>
    let seed := toeplitzEqS m n s
    toeplitzEqY m n (seed, toeplitzHash (m := m) (n := n) seed (toeplitzEqX n x))

private theorem mapDist_equiv_apply {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) (D : NisanZuckermanExtractorCore.Dist α) (y : β) :
    (mapDist e D).p y = D.p (e.symm y) := by
  dsimp only [mapDist]
  rw [Finset.sum_eq_single (e.symm y)]
  · simp
  · intro a _ hne
    have hneq : e a ≠ y := fun h => hne (by rw [← h, Equiv.symm_apply_apply])
    simp [hneq]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

/-- **Bridge 1 (`toeplitzHash_isDisperser`):**
The explicit Toeplitz `2`-universal hash extractor from `PNP.NisanZuckermanExtractorCore` is a
`(2 ^ k, ε)`-disperser whenever `2 ^ m / 2 ^ k ≤ 4 · ε ^ 2` (`0 ≤ ε`). -/
theorem toeplitzHash_isDisperser {m n k : ℕ} {ε : ℚ} (hε : 0 ≤ ε)
    (hbound : (2 : ℚ) ^ m * (1 / (2 : ℚ) ^ k) ≤ 4 * ε ^ 2) :
    IsDisperser (toeplitzStrongBipartite m n) (2 ^ k) ε := by
  have : NeZero (2 ^ (m + n + m)) := ⟨Nat.ne_of_gt Nat.one_le_two_pow⟩
  have : NeZero (2 ^ (m + n + m + m)) := ⟨Nat.ne_of_gt Nat.one_le_two_pow⟩
  refine extractor_isDisperser (Γ := toeplitzStrongBipartite m n) (k := k) (ε := ε) ?_
  intro X hX
  let eqX := toeplitzEqX n
  let eqS := toeplitzEqS m n
  let eqY := toeplitzEqY m n
  let Xbits : NisanZuckermanExtractorCore.Dist (Fin n → Bool) := mapDist eqX X
  have hXbits_min : HasMinEntropy Xbits k := by
    intro v
    rw [mapDist_equiv_apply eqX X v]
    exact hX (eqX.symm v)
  have hcol : (2 : ℚ) ^ m * colProb Xbits ≤ 4 * ε ^ 2 := by
    have hle := colProb_le_of_hasMinEntropy Xbits hXbits_min
    have hstep : (2 : ℚ) ^ m * colProb Xbits ≤ (2 : ℚ) ^ m * (1 / (2 : ℚ) ^ k) :=
      mul_le_mul_of_nonneg_left hle (by positivity)
    exact le_trans hstep hbound
  have hlhl := toeplitzHash_lhl (m := m) (n := n) Xbits hε hcol
  have hpush_out :
      extractorOutDist (toeplitzStrongBipartite m n) X =
        mapDist eqY (lhlJointDist (toeplitzHash (m := m) (n := n)) Xbits) := by
    ext y
    have hcardS : (Fintype.card ((Fin (m + n) → Bool) × (Fin m → Bool)) : ℚ) =
        ((2 ^ (m + n + m) : ℕ) : ℚ) := by
      exact_mod_cast (Fintype.card_congr eqS.symm).trans (Fintype.card_fin _)
    rw [extractorOutDist_apply, mapDist_equiv_apply eqY _ y]
    set z := eqY.symm y
    rw [lhlJointDist_apply, Fintype.sum_prod_type]
    have hinner : ∀ x : Fin (2 ^ n),
        (∑ s : Fin (2 ^ (m + n + m)),
          if toeplitzStrongBipartite m n x s = y
          then X.p x * (1 / ((2 ^ (m + n + m) : ℕ) : ℚ)) else 0) =
        (if toeplitzHash z.1 (eqX x) = z.2 then X.p x * (1 / ((2 ^ (m + n + m) : ℕ) : ℚ)) else 0) := by
      intro x
      rw [Finset.sum_eq_single (eqS.symm z.1)]
      · have hiff : eqY (z.1, toeplitzHash z.1 (eqX x)) = y ↔ toeplitzHash z.1 (eqX x) = z.2 := by
          constructor
          · intro h
            have h1 : (z.1, toeplitzHash z.1 (eqX x)) = z := by
              dsimp only [z]; rw [← h, Equiv.symm_apply_apply]
            exact congrArg Prod.snd h1
          · intro h
            have h1 : (z.1, toeplitzHash z.1 (eqX x)) = z := Prod.ext rfl h
            rw [h1]; exact Equiv.apply_symm_apply eqY y
        change (if eqY (eqS (eqS.symm z.1), toeplitzHash (eqS (eqS.symm z.1)) (eqX x)) = y
          then X.p x * (1 / ((2 ^ (m + n + m) : ℕ) : ℚ)) else 0) = _
        simp only [Equiv.apply_symm_apply, hiff]
      · intro s _ hsne
        have hneq : toeplitzStrongBipartite m n x s ≠ y := by
          intro h
          have h1 : (eqS s, toeplitzHash (eqS s) (eqX x)) = z := by
            dsimp only [z]; rw [← h, toeplitzStrongBipartite]; exact (Equiv.symm_apply_apply eqY _).symm
          have h2 : eqS s = z.1 := congrArg Prod.fst h1
          exact hsne (by rw [← h2, Equiv.symm_apply_apply])
        simp [hneq]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    simp_rw [hinner]
    calc (∑ x : Fin (2 ^ n),
            if toeplitzHash z.1 (eqX x) = z.2
            then X.p x * (1 / ((2 ^ (m + n + m) : ℕ) : ℚ)) else 0)
        = ∑ v : Fin n → Bool,
            if toeplitzHash z.1 v = z.2
            then Xbits.p v * (1 / ((2 ^ (m + n + m) : ℕ) : ℚ)) else 0 := by
            refine Fintype.sum_equiv eqX _ _ fun x => ?_
            rw [mapDist_equiv_apply eqX X (eqX x), Equiv.symm_apply_apply]
      _ = (∑ v : Fin n → Bool, if toeplitzHash z.1 v = z.2 then Xbits.p v else 0) *
            ((2 ^ (m + n + m) : ℕ) : ℚ)⁻¹ := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun v _ => by split_ifs <;> simp [one_div]
      _ = (Fintype.card ((Fin (m + n) → Bool) × (Fin m → Bool)) : ℚ)⁻¹ *
            ∑ v : Fin n → Bool, if toeplitzHash z.1 v = z.2 then Xbits.p v else 0 := by
            rw [hcardS, mul_comm]
  have hpush_unif :
      unifDist (Fin (2 ^ (m + n + m + m))) =
        mapDist eqY (unifDist (((Fin (m + n) → Bool) × (Fin m → Bool)) × (Fin m → Bool))) :=
    (mapDist_unif_of_bijective eqY eqY.bijective).symm
  rw [hpush_out, hpush_unif]
  exact le_trans (tvDist_mapDist_le eqY _ _) hlhl

end ToeplitzDisperserBridge

/-! ## Section 2: Bridge to `HardnessVsRandomnessNW` (Disperser ⇒ Hitting Set ⇒ Hard Truth Table) -/

section NWDisperserBridge

/-- **Bridge 2 (`disperser_yields_hard_truth_table`):**
For any `(K, ε)`-disperser `Γ : Fin N → Fin D → Fin (2 ^ (2 ^ n))` with `ε < 1 / 2` and any left
subset `S` of cardinality `|S| ≥ K`, the word-encoded right neighborhood `disperserImage Γ S`
forms a hitting set for all `1 / 2`-dense `B2Circuit`s, and hence immediately invokes
`HardnessVsRandomnessNW.hittingSet_yields_hard_truth_table` to extract a hard truth table outside
`HasB2Size _ n G`. -/
theorem disperser_yields_hard_truth_table {n G s N D K : ℕ} {ε : ℚ}
    (hn : 2 ≤ n) (hG : G ≤ 2 ^ n / (8 * n)) (hε : ε < 1 / 2)
    (Γ : Fin N → Fin D → Fin (2 ^ (2 ^ n))) (hdisp : IsDisperser Γ K ε)
    (S : Finset (Fin N)) (hS : K ≤ S.card)
    (D_avoid : B2Circuit)
    (hDwf : D_avoid.WellFormed) (hDvc : D_avoid.varCount = 2 ^ n) (hDsz : D_avoid.size ≤ s)
    (hDsound : ∀ y : HardnessVsRandomnessNW.Word, y.length = 2 ^ n → D_avoid.eval y = true →
      ∀ seed : HardnessVsRandomnessNW.Word, seed.length = 2 ^ n - 1 →
        b2TruthTableGen n G seed ≠ y)
    (hDdense : 2 ^ (2 ^ n - 1) ≤
      ((ConstructiveKarpLipton.wordsOfLen (2 ^ n)).filter D_avoid.eval).length) :
    let eqW : Fin (2 ^ (2 ^ n)) ≃ (Fin (2 ^ n) → Bool) :=
      (finCongr (by simp [Fintype.card_pi, Fintype.card_bool])).trans
        (Fintype.equivFin (Fin (2 ^ n) → Bool)).symm
    let H : List HardnessVsRandomnessNW.Word :=
      (disperserImage Γ S).toList.map fun y => HardnessVsRandomnessNW.finVecToWord (eqW y)
    ∃ y ∈ H,
      SolvesAvoid (fun _ => y) (b2TruthTableGen n G) (2 ^ n - 1) (2 ^ n) ∧
      ¬ HasB2Size (ConstructiveKarpLipton.evalTable n y) n G := by
  intro eqW H
  have hH_len : ∀ w ∈ H, w.length = 2 ^ n := by
    intro w hw
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hw
    exact HardnessVsRandomnessNW.finVecToWord_length _
  have hHit : ∀ C : B2Circuit, C.WellFormed → C.varCount = 2 ^ n →
      C.size ≤ s →
      2 ^ (2 ^ n - 1) ≤ ((ConstructiveKarpLipton.wordsOfLen (2 ^ n)).filter C.eval).length →
      ∃ y ∈ H, C.eval y = true := by
    intro C _ _ _ hCdense
    -- Count accepting inputs in `Fin (2 ^ (2 ^ n))` via `acceptCount_eq_wordsOfLen_filter`.
    let accSet : Finset (Fin (2 ^ (2 ^ n))) :=
      Finset.univ.filter fun y => C.eval (HardnessVsRandomnessNW.finVecToWord (eqW y)) = true
    have hacc_card : 2 ^ (2 ^ n - 1) ≤ accSet.card := by
      have h1 := HardnessVsRandomnessNW.acceptCount_eq_wordsOfLen_filter (2 ^ n) C.eval
      have heq : accSet.card =
          HardnessVsRandomnessNW.acceptCount (2 ^ n)
            (fun v => C.eval (HardnessVsRandomnessNW.finVecToWord v)) := by
        unfold HardnessVsRandomnessNW.acceptCount
        have hall_univ : (HardnessVsRandomnessNW.allFinVecs (2 ^ n)).toFinset = Finset.univ := by
          refine Finset.eq_univ_of_card _ ?_
          rw [List.toFinset_card_of_nodup (HardnessVsRandomnessNW.allFinVecs_nodup _),
            HardnessVsRandomnessNW.allFinVecs_length]
          simp [Fintype.card_pi, Fintype.card_bool]
        have hnd : ((HardnessVsRandomnessNW.allFinVecs (2 ^ n)).filter
            (fun v => C.eval (HardnessVsRandomnessNW.finVecToWord v))).Nodup :=
          (HardnessVsRandomnessNW.allFinVecs_nodup _).filter _
        rw [← List.toFinset_card_of_nodup hnd]
        refine Finset.card_bij (fun y _ => eqW y) ?_ ?_ ?_
        · intro y hy
          have hmem_all : eqW y ∈ HardnessVsRandomnessNW.allFinVecs (2 ^ n) := by
            rw [← List.mem_toFinset, hall_univ]; exact Finset.mem_univ _
          exact List.mem_toFinset.mpr
            (List.mem_filter.mpr ⟨hmem_all, (Finset.mem_filter.mp hy).2⟩)
        · intro y₁ _ y₂ _ h; exact eqW.injective h
        · intro v hv
          have hv' := List.mem_filter.mp (List.mem_toFinset.mp hv)
          refine ⟨eqW.symm v, ?_, eqW.apply_symm_apply v⟩
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by simpa [eqW.apply_symm_apply] using hv'.2⟩
      omega
    have hpow_half : 2 ^ (2 ^ n - 1) * 2 = 2 ^ (2 ^ n) := by
      have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      rw [← pow_succ, Nat.sub_add_cancel h1]
    have himg_gt : 2 ^ (2 ^ n - 1) < (disperserImage Γ S).card := by
      have hd := hdisp S hS
      have hpow_pos : (0 : ℚ) < ((2 ^ (2 ^ n) : ℕ) : ℚ) := by positivity
      have hhalf : ((2 ^ (2 ^ n - 1) : ℕ) : ℚ) * 2 = ((2 ^ (2 ^ n) : ℕ) : ℚ) := by
        exact_mod_cast hpow_half
      have hgt : ((2 ^ (2 ^ n - 1) : ℕ) : ℚ) < (1 - ε) * ((2 ^ (2 ^ n) : ℕ) : ℚ) := by
        have : (1 / 2 : ℚ) < 1 - ε := by linarith
        nlinarith
      have hltQ : ((2 ^ (2 ^ n - 1) : ℕ) : ℚ) < ((disperserImage Γ S).card : ℚ) :=
        lt_of_lt_of_le hgt hd
      exact_mod_cast hltQ
    -- Since `|disperserImage Γ S| + |accSet| > 2 ^ (2 ^ n)`, their intersection is nonempty.
    have hinter_nonempty : (disperserImage Γ S ∩ accSet).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hdisj : Disjoint (disperserImage Γ S) accSet := Finset.disjoint_iff_inter_eq_empty.mpr hempty
      have hsum : (disperserImage Γ S).card + accSet.card ≤ 2 ^ (2 ^ n) := by
        have hu := Finset.card_union_of_disjoint hdisj
        have hle : (disperserImage Γ S ∪ accSet).card ≤ Fintype.card (Fin (2 ^ (2 ^ n))) :=
          Finset.card_le_univ _
        rw [Fintype.card_fin] at hle
        omega
      omega
    obtain ⟨y, hy⟩ := hinter_nonempty
    have hyImg : y ∈ disperserImage Γ S := (Finset.mem_inter.mp hy).1
    have hyAcc : C.eval (HardnessVsRandomnessNW.finVecToWord (eqW y)) = true :=
      (Finset.mem_filter.mp (Finset.mem_inter.mp hy).2).2
    refine ⟨HardnessVsRandomnessNW.finVecToWord (eqW y), ?_, hyAcc⟩
    exact List.mem_map.mpr ⟨y, Finset.mem_toList.mpr hyImg, rfl⟩
  exact HardnessVsRandomnessNW.hittingSet_yields_hard_truth_table hn hG H hH_len hHit
    D_avoid hDwf hDvc hDsz hDsound hDdense

end NWDisperserBridge

/-! ## Section 3: Bridge to `FS11CoNPPolyCollapseAndPCPTheorem` (`SuccinctPCP` ⇒ `PCPGapInstance`) -/

section FS11PCPBridge

/-- Convert any `FS11CoNPPolyCollapseAndPCPTheorem.SuccinctPCP` on input `x` into a
`Zuck07DisperserAndFGLSSCore.PCPVerifier` with `M = 2 ^ P.rand x`, `A = 2 ^ q`, and proof length
`ℓ (wit x)`. -/
noncomputable def succinctPCP_to_pcpVerifier {L : FS11InstanceCompressionCore.Word → Bool}
    {wit : FS11InstanceCompressionCore.Word → ℕ} {q : ℕ} {ℓ : ℕ → ℕ}
    (P : FS11CoNPPolyCollapseAndPCPTheorem.SuccinctPCP L wit q ℓ)
    (x : FS11InstanceCompressionCore.Word) :
    PCPVerifier (2 ^ P.rand x) (2 ^ q) (ℓ (wit x)) :=
  let eqAns : Fin (2 ^ q) ≃ (Fin q → Bool) :=
    (finCongr (by simp [Fintype.card_pi, Fintype.card_bool])).trans
      (Fintype.equivFin (Fin q → Bool)).symm
  { accept := fun r a =>
      let c := P.query x r
      let ans := eqAns a
      -- Require `ans` to be self-consistent across repeated queries and accepted by `c.2`.
      decide (∀ j₁ j₂ : Fin q, c.1 j₁ = c.1 j₂ → ans j₁ = ans j₂) && c.2 ans
    reads := fun r a i =>
      let c := P.query x r
      let ans := eqAns a
      match (List.finRange q).find? (fun j => decide (c.1 j = i)) with
      | some j => some (ans j)
      | none => none
    view := fun π r => eqAns.symm (fun j => π ((P.query x r).1 j))
    view_reads := fun π r i b hread => by
      dsimp only at hread
      cases hfind : (List.finRange q).find? (fun j => decide ((P.query x r).1 j = i)) with
      | none => rw [hfind] at hread; cases hread
      | some j =>
          rw [hfind] at hread
          have hpred := List.find?_some hfind
          have hj : (P.query x r).1 j = i := by simpa using hpred
          have hb : eqAns (eqAns.symm (fun k => π ((P.query x r).1 k))) j = b := by
            simpa using hread
          rw [Equiv.apply_symm_apply] at hb
          rw [← hj, hb]
    accept_of_agrees := fun π r a hacc hagree => by
      dsimp only at hacc ⊢
      rw [Bool.and_eq_true] at hacc ⊢
      rcases hacc with ⟨hself, hc2⟩
      have hself' : ∀ j₁ j₂ : Fin q, (P.query x r).1 j₁ = (P.query x r).1 j₂ →
          eqAns a j₁ = eqAns a j₂ := by simpa using hself
      have hvec : (fun j : Fin q => π ((P.query x r).1 j)) = eqAns a := by
        funext j
        -- Find the first query position hitting `(P.query x r).1 j`.
        have hex : ∃ k ∈ List.finRange q, decide ((P.query x r).1 k = (P.query x r).1 j) = true :=
          ⟨j, List.mem_finRange j, by simp⟩
        cases hfind : (List.finRange q).find?
            (fun k => decide ((P.query x r).1 k = (P.query x r).1 j)) with
        | none =>
            obtain ⟨k, hkmem, hkpred⟩ := hex
            exact absurd hkpred (by simpa using List.find?_eq_none.mp hfind k hkmem)
        | some k =>
            have hkpred := List.find?_some hfind
            have hkeq : (P.query x r).1 k = (P.query x r).1 j := by simpa using hkpred
            have hread_k :
                (match (List.finRange q).find?
                    (fun t => decide ((P.query x r).1 t = (P.query x r).1 j)) with
                 | some t => some (eqAns a t)
                 | none => none) = some (eqAns a k) := by rw [hfind]
            have hπk := hagree ((P.query x r).1 j) (eqAns a k) hread_k
            rw [hπk, hself' k j hkeq]
      constructor
      · simp only [Equiv.apply_symm_apply, decide_eq_true_eq]
        intro j₁ j₂ heq
        rw [heq]
      · simpa [Equiv.apply_symm_apply, hvec] using hc2 }

/-- **Bridge 3 (`succinctPCP_to_pcpGapInstance`):**
Every `FS11CoNPPolyCollapseAndPCPTheorem.SuccinctPCP` on input `x` directly instantiates a
`PCPGapInstance` with soundness `1 / 2`, where `IsYes ↔ L x = true` and `IsNo ↔ L x = false`. -/
noncomputable def succinctPCP_to_pcpGapInstance {L : FS11InstanceCompressionCore.Word → Bool}
    {wit : FS11InstanceCompressionCore.Word → ℕ} {q : ℕ} {ℓ : ℕ → ℕ}
    (P : FS11CoNPPolyCollapseAndPCPTheorem.SuccinctPCP L wit q ℓ)
    (x : FS11InstanceCompressionCore.Word) : PCPGapInstance where
  M := 2 ^ P.rand x
  A := 2 ^ q
  P := ℓ (wit x)
  hM := Nat.one_le_two_pow
  hA := Nat.one_le_two_pow
  verifier := succinctPCP_to_pcpVerifier P x
  soundness := 1 / 2
  hs_pos := by norm_num
  hs_lt_one := by norm_num
  isPromise := by
    cases hx : L x with
    | true =>
        left
        obtain ⟨π, hπ⟩ := P.complete x hx
        refine ⟨π, fun r => ?_⟩
        dsimp only [succinctPCP_to_pcpVerifier]
        rw [Bool.and_eq_true]
        refine ⟨by simp only [Equiv.apply_symm_apply, decide_eq_true_eq]; intro j₁ j₂ h; rw [h],
          ?_⟩
        simpa [Equiv.apply_symm_apply, FS11CoNPPolyCollapseAndPCPTheorem.Constraint.holds] using hπ r
    | false =>
        right
        intro π
        have hrej := P.sound x hx π
        have heq_filt :
            (Finset.univ.filter fun r : Fin (2 ^ P.rand x) =>
              (succinctPCP_to_pcpVerifier P x).accept r
                ((succinctPCP_to_pcpVerifier P x).view π r) = true) =
            (Finset.univ.filter fun r : Fin (2 ^ P.rand x) => (P.query x r).holds π = true) := by
          ext r
          rw [Finset.mem_filter, Finset.mem_filter]
          simp only [Finset.mem_univ, true_and]
          dsimp only [succinctPCP_to_pcpVerifier, FS11CoNPPolyCollapseAndPCPTheorem.Constraint.holds]
          simp only [Bool.and_eq_true, Equiv.apply_symm_apply, decide_eq_true_eq]
          constructor
          · exact fun h => h.2
          · intro h; exact ⟨fun _ _ heq => by rw [heq], h⟩
        rw [heq_filt]
        have hpart :
            (Finset.univ.filter fun r : Fin (2 ^ P.rand x) => (P.query x r).holds π = true).card +
            (Finset.univ.filter fun r : Fin (2 ^ P.rand x) => (P.query x r).holds π = false).card =
            2 ^ P.rand x := by
          have hdisj : Disjoint
              (Finset.univ.filter fun r : Fin (2 ^ P.rand x) => (P.query x r).holds π = true)
              (Finset.univ.filter fun r : Fin (2 ^ P.rand x) => (P.query x r).holds π = false) := by
            rw [Finset.disjoint_left]
            intro r h1 h2
            have ht := (Finset.mem_filter.mp h1).2
            have hf := (Finset.mem_filter.mp h2).2
            rw [ht] at hf; cases hf
          have hunion :
              (Finset.univ.filter fun r : Fin (2 ^ P.rand x) => (P.query x r).holds π = true) ∪
              (Finset.univ.filter fun r : Fin (2 ^ P.rand x) => (P.query x r).holds π = false) =
              Finset.univ := by
            ext r
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            cases (P.query x r).holds π <;> simp
          rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
        have hacc_le : 2 * (Finset.univ.filter fun r : Fin (2 ^ P.rand x) =>
            (P.query x r).holds π = true).card ≤ 2 ^ P.rand x := by omega
        have hacc_leQ : (2 : ℚ) * ((Finset.univ.filter fun r : Fin (2 ^ P.rand x) =>
            (P.query x r).holds π = true).card : ℚ) ≤ ((2 ^ P.rand x : ℕ) : ℚ) := by
          exact_mod_cast hacc_le
        linarith

/-- **Succinct `PCP` + Disperser Clique-Gap Amplification (`succinctPCP_disperser_fglss_clique_gap`):**
Combining any `SuccinctPCP` from `FS11CoNPPolyCollapseAndPCPTheorem` with any `(K, ε)`-disperser
(`2 ≤ K`, `ε < 1 / 2`) yields an FGLSS graph with `ω(G) = N` when `L x = true` and `ω(G) < K`
when `L x = false`. -/
theorem succinctPCP_disperser_fglss_clique_gap {L : FS11InstanceCompressionCore.Word → Bool}
    {wit : FS11InstanceCompressionCore.Word → ℕ} {q : ℕ} {ℓ : ℕ → ℕ}
    (P : FS11CoNPPolyCollapseAndPCPTheorem.SuccinctPCP L wit q ℓ)
    (x : FS11InstanceCompressionCore.Word) {N D K : ℕ} {ε : ℚ}
    (Γ : Fin N → Fin D → Fin (2 ^ P.rand x)) (hK : 2 ≤ K) (hdisp : IsDisperser Γ K ε)
    (hε : ε < 1 / 2) :
    let I := succinctPCP_to_pcpGapInstance P x
    (L x = true → (zuckermanFGLSSGraph I.verifier Γ).cliqueNum = N) ∧
    (L x = false → (zuckermanFGLSSGraph I.verifier Γ).cliqueNum < K) := by
  intro I
  have hs_lt : I.soundness < 1 - ε := by
    change (1 / 2 : ℚ) < 1 - ε
    linarith
  have hgap := zuck07_max_clique_inapprox_of_disperser I Γ hK hdisp hs_lt
  constructor
  · intro hx
    apply hgap.1
    obtain ⟨π, hπ⟩ := P.complete x hx
    refine ⟨π, fun r => ?_⟩
    dsimp only [I, succinctPCP_to_pcpGapInstance, succinctPCP_to_pcpVerifier]
    rw [Bool.and_eq_true]
    refine ⟨by simp only [Equiv.apply_symm_apply, decide_eq_true_eq]; intro j₁ j₂ h; rw [h], ?_⟩
    simpa [Equiv.apply_symm_apply, FS11CoNPPolyCollapseAndPCPTheorem.Constraint.holds] using hπ r
  · intro hx
    apply hgap.2
    rcases I.isPromise with hYes | hNo
    · exfalso
      obtain ⟨π, hπ⟩ := hYes
      have hsat : FS11CoNPPolyCollapseAndPCPTheorem.CSPSat
          (FS11CoNPPolyCollapseAndPCPTheorem.constraintSet P x) := by
        refine ⟨π, fun c hc => ?_⟩
        obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hc
        have hr := hπ r
        dsimp only [I, succinctPCP_to_pcpGapInstance, succinctPCP_to_pcpVerifier] at hr
        rw [Bool.and_eq_true] at hr
        simpa [Equiv.apply_symm_apply, FS11CoNPPolyCollapseAndPCPTheorem.Constraint.holds] using hr.2
      have htrue := (FS11CoNPPolyCollapseAndPCPTheorem.sat_iff_cspSat P x).mpr hsat
      rw [hx] at htrue
      cases htrue
    · exact hNo

end FS11PCPBridge

/-! ## Section 4: Unified Zuckerman (2007) Capstone Atlas & Cross-Module Synthesis -/

section CapstoneAtlas

/-- **Worst-Case Disperser `|V| ^ (1 - 2γ)` Inapproximability vs. BIS Random-Graph Concentration
(`zuck07_worstcase_vs_bis_random_indset_contrast`):**
Unites Zuckerman (2007) worst-case `|V| ^ (1 - 2γ)` Max-Clique / Chromatic-Number gaps with
Beame–Impagliazzo–Sabharwal (2007) average-case random-graph independent-set concentration and
`2 ^ Ω(n)` Resolution lower bounds (`PNP.BISRandomGraphIndSetConcentration`). -/
theorem zuck07_worstcase_vs_bis_random_indset_contrast :
    (∀ {γ : ℝ}, 0 < γ → γ < 1 / 2 →
      ∃ (Iyes Ino : PCPGapInstance) (n D : ℕ)
        (Γyes : Fin (2 ^ n) → Fin D → Fin Iyes.M)
        (Γno : Fin (2 ^ n) → Fin D → Fin Ino.M),
        Iyes.IsYes ∧ Ino.IsNo ∧
        (Fintype.card (Fin (2 ^ n) × (Fin D → Fin Iyes.A)) : ℝ) ^ (1 - γ) ≤
          ((zuckermanFGLSSGraph Iyes.verifier Γyes).cliqueNum : ℝ) ∧
        ((zuckermanFGLSSGraph Ino.verifier Γno).cliqueNum : ℝ) ≤
          (Fintype.card (Fin (2 ^ n) × (Fin D → Fin Ino.A)) : ℝ) ^ γ) ∧
    (∀ {n Δ : ℕ}, 64 ≤ Δ → 8192 * Δ ≤ n →
      let k := BISRandomGraphIndSetConcentration.bisAlphaK n Δ
      k ≤ n / 2 + 2 ∧
      (Finset.univ \ BISRandomGraphIndSetConcentration.goodBISRandomGraphs n k Δ).card *
          2 ^ (n / (512 * Δ) - 1) ≤
        Fintype.card (BCMMRandomGraphKColorLB.EdgeSeq n (Δ * n)) ∧
      (BISRandomGraphIndSetConcentration.goodBISRandomGraphs n k Δ).Nonempty ∧
      ∀ E ∈ BISRandomGraphIndSetConcentration.goodBISRandomGraphs n k Δ,
        IndependentSetAndVertexCoverCNFCore.indNumber E.toGraph < k ∧
        (IndependentSetAndVertexCoverCNFCore.indSetCNF E.toGraph k).Unsatisfiable) := by
  refine ⟨fun hγ0 hγhalf => zuck07_max_clique_concrete_witness hγ0 hγhalf, fun hΔ hn => ?_⟩
  have hbis := BISRandomGraphIndSetConcentration.bis_random_vs_cliqueCover_and_turan_contrast.2.2.2
    hΔ hn
  exact ⟨hbis.1, hbis.2.1, hbis.2.2.1, fun E hE => ⟨(hbis.2.2.2 E hE).1, (hbis.2.2.2 E hE).2.1⟩⟩

/-- **Zuckerman (2007) Grand Capstone Atlas (`disperser_inapprox_zuckerman07_atlas`):**
Master synthesis bundling:
1. Bipartite disperser ↔ one-sided extractor equivalence and `(k, ε)`-extractor ⇒ `(2 ^ k, ε)`-disperser;
2. Optimal probabilistic linear-degree dispersers (`D = O((log N) / ε)` and `D = O((log N) / u)`),
   explicit finite-field high-rate algebraic dispersers over `ZMod p`, and iterative condenser
   composition;
3. `|V| ^ (1 - 2γ)` Max-Clique and Chromatic-Number gap amplification theorems with concrete
   non-vacuous witnesses and trivial `|V|`-approximation sharpness;
4. Verified bridges to `NisanZuckermanExtractorCore` (Toeplitz LHL ⇒ disperser),
   `SpaceBoundedPRGNisanZuckermanAtlas` (Nisan–Zuckerman 1996 polynomial-stretch PRG synthesis),
   `HardnessVsRandomnessNW` (disperser hitting set ⇒ hard truth table),
   `FS11CoNPPolyCollapseAndPCPTheorem` (`SuccinctPCP` ⇒ `PCPGapInstance` & FGLSS amplification),
   and `BISRandomGraphIndSetConcentration` (worst-case vs. average-case independent-set hardness). -/
theorem disperser_inapprox_zuckerman07_atlas :
    -- Pillar 1: Dispersers, extractor equivalence, & graph invariants
    ((∀ {N D M K : ℕ} [NeZero D] (Γ : Fin N → Fin D → Fin M), 1 ≤ K → ∀ ε : ℚ,
        IsDisperser Γ K ε ↔ IsOneSidedExtractor Γ K ε) ∧
      (∀ {N D M k : ℕ} [NeZero D] [NeZero M] {Γ : Fin N → Fin D → Fin M} {ε : ℚ},
        IsExtractor Γ k ε → IsDisperser Γ (2 ^ k) ε)) ∧
    -- Pillar 2: Optimal linear-degree dispersers, explicit algebraic dispersers, & condensers
    ((∀ {n k M D : ℕ} {ε : ℚ}, 1 ≤ n → k ≤ n → 1 ≤ M → M ≤ 2 ^ k * n → 0 < ε → ε < 1 →
        (2 * (n : ℝ) + 1) ≤ (ε : ℝ) * (D : ℝ) →
        ∃ Γ : Fin (2 ^ n) → Fin D → Fin M, IsDisperser Γ (2 ^ k) ε) ∧
      (∀ (p D K : ℕ) [Fact p.Prime] {ε : ℚ}, 1 ≤ D → D ≤ p → 1 ≤ K →
        (p : ℚ) ^ 2 ≤ ε * (K : ℚ) * (D : ℚ) →
        IsDisperser (explicitAffineDisperserFin p D) K ε) ∧
      (∀ {N₀ D₁ N₁ D₂ N₂ K₀ K₁ K₂ : ℕ} [NeZero D₁] [NeZero D₂]
        {C₁ : Fin N₀ → Fin D₁ → Fin N₁} {C₂ : Fin N₁ → Fin D₂ → Fin N₂} {ε₁ ε₂ : ℚ},
        IsCondenser C₁ K₀ K₁ ε₁ → IsCondenser C₂ K₁ K₂ ε₂ →
        IsCondenser (composeBipartite C₁ C₂) K₀ K₂ (ε₁ + ε₂))) ∧
    -- Pillar 3: `|V| ^ (1 - 2γ)` Max-Clique & Chromatic-Number gaps + sharpness
    ((∀ {γ : ℝ}, 0 < γ → γ < 1 / 2 →
        ∃ (Iyes Ino : PCPGapInstance) (n D : ℕ)
          (Γyes : Fin (2 ^ n) → Fin D → Fin Iyes.M)
          (Γno : Fin (2 ^ n) → Fin D → Fin Ino.M),
          Iyes.IsYes ∧ Ino.IsNo ∧
          (Fintype.card (Fin (2 ^ n) × (Fin D → Fin Iyes.A)) : ℝ) ^ (1 - γ) ≤
            ((zuckermanFGLSSGraph Iyes.verifier Γyes).cliqueNum : ℝ) ∧
          ((zuckermanFGLSSGraph Ino.verifier Γno).cliqueNum : ℝ) ≤
            (Fintype.card (Fin (2 ^ n) × (Fin D → Fin Ino.A)) : ℝ) ^ γ) ∧
      (∀ {γ : ℝ}, 0 < γ → γ < 1 / 2 →
        ∃ (Iyes Ino : ChromaticGapInstance) (n D : ℕ)
          (Γyes : Fin (2 ^ n) → Fin D → Fin Iyes.M)
          (Γno : Fin (2 ^ n) → Fin D → Fin Ino.M),
          Iyes.IsYes ∧ Ino.IsNo ∧
          (chromaticNum (zuckermanColoringGraph Iyes.graph Γyes) : ℝ) ≤
            (Fintype.card (Fin (2 ^ n)) : ℝ) ^ γ ∧
          (Fintype.card (Fin (2 ^ n)) : ℝ) ^ (1 - γ) ≤
            (chromaticNum (zuckermanColoringGraph Ino.graph Γno) : ℝ)) ∧
      (∀ {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V),
        (1 ≤ G.cliqueNum ∧ G.cliqueNum ≤ Fintype.card V) ∧
        (1 ≤ chromaticNum G ∧ chromaticNum G ≤ Fintype.card V))) ∧
    -- Pillar 4: Bridges to published `PNP` modules (NZ96, NW, FS11, BIS07)
    ((∀ {m n k : ℕ} {ε : ℚ}, 0 ≤ ε → (2 : ℚ) ^ m * (1 / (2 : ℚ) ^ k) ≤ 4 * ε ^ 2 →
        IsDisperser (toeplitzStrongBipartite m n) (2 ^ k) ε) ∧
      (∀ c : ℕ, 1 ≤ c →
        ∃ C S₀ : ℕ, 1 ≤ C ∧ 1 ≤ S₀ ∧ ∀ S : ℕ, S₀ ≤ S →
          NisanZuckermanRLVsSpacePRG.nzPRGSeedLen c S ≤ C * S ∧
          NisanZuckermanBlockSourcePRG.robpFools (2 ^ S) (S ^ c)
            (NisanZuckermanRLVsSpacePRG.nzPRG c S) ((1 : ℚ) / (S : ℚ) ^ c)) ∧
      (∀ {L : FS11InstanceCompressionCore.Word → Bool}
        {wit : FS11InstanceCompressionCore.Word → ℕ} {q : ℕ} {ℓ : ℕ → ℕ}
        (P : FS11CoNPPolyCollapseAndPCPTheorem.SuccinctPCP L wit q ℓ)
        (x : FS11InstanceCompressionCore.Word) {N D K : ℕ} {ε : ℚ}
        (Γ : Fin N → Fin D → Fin (2 ^ P.rand x)),
        2 ≤ K → IsDisperser Γ K ε → ε < 1 / 2 →
        let I := succinctPCP_to_pcpGapInstance P x
        (L x = true → (zuckermanFGLSSGraph I.verifier Γ).cliqueNum = N) ∧
        (L x = false → (zuckermanFGLSSGraph I.verifier Γ).cliqueNum < K))) := by
  refine ⟨⟨fun Γ hK ε => isDisperser_iff_isOneSidedExtractor Γ hK ε,
      fun hext => extractor_isDisperser hext⟩,
    ⟨fun hn hkn hM hMle hε0 hε1 hD =>
        zuck07_exists_linear_degree_disperser hn hkn hM hMle hε0 hε1 hD,
      fun p D K _ {_} hD hDp hK hb => zuck07_explicit_high_rate_disperser p D K hD hDp hK hb,
      fun h₁ h₂ => condenser_compose h₁ h₂⟩,
    ⟨fun hγ0 hγhalf => zuck07_max_clique_concrete_witness hγ0 hγhalf,
      fun hγ0 hγhalf => zuck07_chromatic_number_inapprox hγ0 hγhalf,
      fun G => ⟨(zuck07_trivial_approx_sharpness G).1, (zuck07_trivial_approx_sharpness G).2.1⟩⟩,
    ⟨fun hε hb => toeplitzHash_isDisperser hε hb,
      fun c hc => by
        obtain ⟨C, S₀, hC, hS₀, h⟩ :=
          SpaceBoundedPRGNisanZuckermanAtlas.space_bounded_prg_nisan_zuckerman_grand_atlas.2.1 c hc
        exact ⟨C, S₀, hC, hS₀, fun S hS => ⟨(h S hS).1, (h S hS).2.1⟩⟩,
      fun {_ _ _ _} P x {_ _ _ _} Γ hK hdisp hε =>
        succinctPCP_disperser_fglss_clique_gap P x Γ hK hdisp hε⟩⟩

end CapstoneAtlas

end PNP.DisperserInapproxZuckerman07Atlas
