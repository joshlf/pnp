/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.KarchmerWigderson93ModPBPDetCore
import PNP.KarchmerWigderson93SpanModPLCore
import PNP.KarchmerWigderson93NeciporukEDLowerBound
import PNP.BeimelWeinreb05DistinctCharMSPSepCore
import PNP.PudlakSgallSpanProgramCore
import PNP.Gal01SpanSizeCharCore
import PNP.MonotoneSpanProgramsGal01Atlas
import PNP.StronglyExpMonotoneSpanAtlas
import PNP.PudlakRealMonotoneCore
import PNP.DRNVRealCommRoundLifting
import PNP.BBR94Mod6DegreeUpperBound
import PNP.AlgebraicNaturalProofsBarrier
import PNP.NaturalProofsBarrier
import PNP.GrandBarrierSynthesis

/-!
# Secret Sharing, Slice Functions, Separable Monotone Real Circuits, & Unified Capstone Atlas

This module develops the secret-sharing / slice-function / monotone real-circuit bridge motivated
by Rosenbloom (1997), Liu–Vaikuntanathan (*STOC* 2018), Applebaum–Beimel–Nir–Peter (*STOC* 2020),
Applebaum–Nir (*CRYPTO* 2021), and Applebaum–Beimel–Nir–Peter–Pitassi (*ITCS* 2022 / *ACM TOCT*
2026), and integrates all span-program, `Mod_p L / poly`, Nečiporuk, distinct-characteristic `mSP`,
and real-communication developments with the repository's complexity and barrier infrastructure:

1. **General Secret Sharing (`GeneralSS`), `k`-Slice Functions (`IsSliceFn`), & Rosenbloom's
   `O(n)` Monotone Real Circuit / Formula Upper Bound (Section 1):**
   - Formalizes general finite-alphabet secret sharing (`GeneralSS n`) with deterministic
     reconstruction on authorized coalitions and exact counting perfect privacy on unauthorized
     coalitions, proving exact embeddings from both `LSSS F n` (`lsss_to_generalSS`) and
     `QuasiLinearSS n` (`quasiLinearSS_to_generalSS`).
   - Defines `k`-slice Boolean functions (`IsSliceFn f k`) and constructs **Rosenbloom's (1997)
     linear-size computable `MonotoneRealCircuit`** `sliceFnToMRC f k` (`2 * n + 1` gates!) and
     **linear-size `MonotoneRealFormula`** `sliceFnToMRF f k` (`≤ 2 * n + 2` leaves!) computing
     EVERY `k`-slice function `f` exactly (`sliceFnToMRC_spec`, `sliceFnToMRF_spec`).
   - Certifies `sliceFnToMRC` on a concrete non-trivial `(4, 2)`-slice function across all `16`
     inputs via a `Classical.choice`-free `decide` witness (`rosenbloom_slice4_2_mrc_witness`).

2. **Formulas Over Slices (`SliceFormula` / `FOS`) & Separable Monotone Real Circuits
   (`SeparableMRCCert`) — Exact Compilation & Exponential Lower Bounds (Section 2):**
   - Formalizes `SliceFormula n` (`FOS`: monotone Boolean formulas whose leaves are arbitrary
     `k`-slice functions), proves linear compilation `sliceFormulaToMRF` into `MonotoneRealFormula n`
     with `≤ (2 * n + 2) * φ.leaves` leaves, and deduces an unconditional **exponential `FOS` lower
     bound** on `DRNVRealCommRoundLifting.pebIndMonoFn h m` (`abnp_sliceFormula_exp_lb`).
   - Formalizes **separable monotone real circuits** directly on live
     `PudlakRealMonotoneCore.MonotoneRealCircuit n` via recursive wire-separator certificates
     `SeparableMRCCert C w clamped depth`, proves exact compilation `separableMRC_to_realComm_kw`
     into `RealCommProto` of depth `≤ depth` solving `KW_m(U, V)`, and proves:
     - Every bounded-depth `MonotoneRealCircuit` admits a `SeparableMRCCert` of depth
       `≤ mrcDepth C` (`mrcDepth_to_separableMRCCert`).
     - Unconditional `Ω(h * log h)` separator-depth lower bound and exponential
       `2 ^ Ω(h * log h / w)` size lower bound for every `w`-wire-separable `MonotoneRealCircuit`
       separating `pebIndMonoFn h m` (`abnp_separable_mrc_lb`).
   - **Explicit Scope Boundary:** Explicitly records that **unrestricted general
     `MonotoneRealCircuit`s** (without a separator or depth restriction) and general non-slice
     secret-sharing schemes do **NOT** possess `O(log S)` separator-depth certificates; superpolynomial
     / strongly-exponential lower bounds for unrestricted `MonotoneRealCircuit`s beyond Pudlák's
     `2 ^ Ω(n^{1/8})` bound and general secret-sharing share-size lower bounds remain **strictly
     open**.

3. **Unconditional Peano-Free Core Atlas & Cross-Module Bridges (Section 3):**
   - Bridges all five span-program / `Mod_p L` / Nečiporuk / distinct-characteristic / separable-MRC
     modules with `PudlakSgallSpanProgramCore`, `Gal01SpanSizeCharCore`,
     `MonotoneSpanProgramsGal01Atlas`, `StronglyExpMonotoneSpanAtlas`, `PudlakRealMonotoneCore`,
     `DRNVRealCommRoundLifting`, `BBR94Mod6DegreeUpperBound`, `AlgebraicNaturalProofsBarrier`, and
     `NaturalProofsBarrier` into a single **100% Peano-free** unconditional atlas
     `kw93_beimelWeinreb_abnp22_unconditional_atlas`.

4. **Isolated `GrandBarrierSynthesis` Bridge & Final Grand Capstone (Section 4):**
   - Strictly isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` to ONLY the
     two final synthesis theorems (`grandBarrierSynthesis_span_mrc_bridge` and
     `kw93_bw05_abnp22_grand_capstone`).

## Prior Art & External Credit

Related Lean 4 span-program and secret-sharing developments appear in the open-source
`https://github.com/cslib-community/cslib-frontier` repository
(`Computability/Circuit/SpanProgram/*`, `Crypto/Protocols/SecretSharing/*`).

## Main References

- Mauricio Karchmer and Avi Wigderson (1993), *"On span programs"*, *SCT* '93, pp. 102–111,
  `doi:10.1109/SCT.1993.336536`.
- Meena Mahajan and V. Vinay (1997), *"Determinant: Combinatorics, algorithms, and complexity"*,
  *Chicago J. Theor. Comput. Sci.* 1997, Article 5.
- Pavel Pudlák (1997), *"Lower bounds for resolution and cutting plane proofs and monotone
  computations"*, *J. Symb. Log.* **62**(3):981–998.
- Pavel Pudlák and Jiří Sgall (1997), *"Algebraic models of computation and interpolation for
  algebraic proof systems"*, *DIMACS Series* **39**:279–295, `doi:10.1090/dimacs/039/15`.
- Arnold Rosenbloom (1997), *"Monotone real circuits"*, unpublished manuscript (reported in
  Pudlák 1997 and Cook–Haken 1999).
- Amos Beimel and Enav Weinreb (2003/2005), *"Separating the power of monotone span programs over
  different fields"*, *FOCS* '03 (`doi:10.1109/SFCS.2003.1238216`); *SIAM J. Comput.*
  **34**(5):1196–1215, 2005 (`doi:10.1137/S0097539704444038`).
- Amos Beimel and Yuval Ishai (2005), *"On the power of nonlinear secret-sharing"*, *SIAM J.
  Discrete Math.* **19**(1):258–280 (`doi:10.1137/S0895480102412868`).
- Susanna F. de Rezende, Jakob Nordström, and Marc Vinyals (2016), *"How limited interaction
  hinders real communication"*, *FOCS* '16, pp. 295–304 (`doi:10.1109/FOCS.2016.40`).
- Tianren Liu and Vinod Vaikuntanathan (2018), *"Breaking the circuit-size barrier in secret
  sharing"*, *STOC* '18, pp. 699–708 (`doi:10.1145/3188745.3188936`, `eprint:2018/333`).
- Benny Applebaum, Amos Beimel, Oded Nir, and Naty Peter (2020), *"Better secret sharing via
  robust conditional disclosure of secrets"*, *STOC* '20, pp. 280–293
  (`doi:10.1145/3357713.3384293`, `eprint:2020/080`).
- Benny Applebaum and Oded Nir (2021), *"Upslices, downslices, and secret-sharing with complexity
  of `1.5 ^ n`"*, *CRYPTO* '21 (`doi:10.1007/978-3-030-84252-9_21`, `eprint:2021/470`).
- Benny Applebaum, Amos Beimel, Oded Nir, Naty Peter, and Toniann Pitassi (2022/2026), *"Secret
  sharing for monotone functions: from slices to monotone real circuits"*, *ITCS* '22
  (`doi:10.4230/LIPIcs.ITCS.2022.8`); journal version in *ACM Trans. Comput. Theory (TOCT)* 2026
  (`doi:10.1145/3812798`, `ECCC:TR22-006` Revision 1).
-/

namespace PNP.ABNP22SecretSharingMonotoneRealBridge

open scoped BigOperators
open PNP.FiniteSearch
open PNP.PudlakSgallSpanProgramCore (SpanProgram spAccepts sp_rejects_iff_dual
  compileBoolFormulaToSP_spec)
open PNP.KarchmerWigderson93ModPBPDetCore (ModPBP detModPBP_spec)
open PNP.KarchmerWigderson93SpanModPLCore (InSPPoly InModPLPoly InSLPoly sp_poly_iff_modPL_poly
  sl_poly_subset_modPL_poly sl_poly_subset_parityL_poly
  complete4Vertex_dag_parity_choiceFree_witness complete4Vertex_mod2BP_to_sp_witness)
open PNP.KarchmerWigderson93NeciporukEDLowerBound (infinite_submodules_rat_fin2
  finite_grassmannian_counts_witness ed3_subfunctions_and_lb_witness kw93_ed_minSPSize_sandwich
  kw93_ed_modPBP_neciporuk_lb)
open PNP.BeimelWeinreb05DistinctCharMSPSepCore (algebraicGapWitness_of_not_nsRefutation
  ns_degree_lb_to_msp_lb beimel_weinreb_distinct_prime_msp_separation
  beimel_weinreb_nc2_all_field_msp_separation QuasiLinearSS
  beimel_ishai_quasiLinear_vs_lsss_separation u24_threshold_f3_vs_f2_witness
  fano_f2_vs_f3_coalition_witness)
open PNP.MonotoneSpanProgramAndKWCore (IsMonotoneFn)
open PNP.Gal01SpanSizeCharCore (LSSS IsValidAccessStructure minSPSize minMSPSize minLSSSSize
  gal01_msp_size_char minLSSSSize_eq_minMSPSize lsss_perfect_privacy_card_eq)
open PNP.MonotoneSpanProgramsGal01Atlas (monotone_span_programs_gal01_atlas)
open PNP.StronglyExpMonotoneSpanAtlas (pitassi_robere_atlas)
open PNP.PudlakRealMonotoneCore (boolToRat MRCWire MRCGate evalMRCGates evalMRCGates_length
  evalMRCGates_append evalMRCGates_prefix_getD evalMRCGates_snoc_getD MonotoneRealCircuit
  cp_extracts_monotone_real_interpolant cp_p_simulates_dagRes)
open PNP.RealCommunicationAndDAGProtocolCore (RealCommProto)
open PNP.DRNVRealCommRoundLifting (mrcDepth MonotoneRealFormula pebPyrSearch pebIndMonoFn
  pebIndAliceSel pebIndBobSel pebIndMonoFn_alice_true pebIndMonoFn_bob_false
  pebIndSel_kw_falsifies_clause projectIndClause projectIndClause_spec
  drnv_monotone_real_depth_lb drnv_monotone_real_formula_size_lb
  realComm_query_to_comm_lifting pebPyrCNF_queryDT_depth_lb)
open PNP.TreeCPDensityCore (tri tri_pos pebIndCNF indSinkClause indSinkClause_mem)
open PNP.DeterministicQueryLiftingCore (dtDepth liftedRel)
open PNP.BBR94Mod6DegreeUpperBound (bbr94_weakRep_or_mod6_sqrt_deg
  primePow_vs_mod6_strict_degree_separation zmod6_smolensky_obstruction_witnesses)
open PNP.AlgebraicNaturalProofs (five_barriers_p_vs_np_and_vp_synthesis
  vp_algebraic_natural_proofs_barrier)
open PNP.NaturalProofsBarrier (razborov_rudich_natural_proofs_barrier)

/-! ## Section 1: General Secret Sharing, `k`-Slice Functions, & Rosenbloom's `O(n)` `MRC` Upper Bound -/

/-- **General Finite-Alphabet Secret-Sharing Scheme (`GeneralSS n`):**
Distributes a 1-bit secret `s : Bool` across `n` parties with finite share alphabets `Share i` and
finite randomness `Rand`. -/
structure GeneralSS (n : Nat) where
  -- Share alphabet of each party `i`.
  Share : Fin n → Type
  -- Finiteness of each party's share alphabet.
  fintypeShare : ∀ i : Fin n, Fintype (Share i)
  -- Decidable equality on each party's share alphabet.
  decEqShare : ∀ i : Fin n, DecidableEq (Share i)
  -- Finite dealer randomness space.
  Rand : Type
  -- Finiteness of the randomness space.
  fintypeRand : Fintype Rand
  -- Randomized dealing map outputting party `i`'s share.
  deal : Bool → Rand → (i : Fin n) → Share i

/-- Coalition `u`'s share view in a `GeneralSS n`: each party `i` with `u i = true` exposes its
share (`some`), while excluded parties expose `none`. -/
def GeneralSS.view {n : Nat} (G : GeneralSS n) (u : Assignment n) (s : Bool) (r : G.Rand) :
    (i : Fin n) → Option (G.Share i) :=
  fun i => if u i then some (G.deal s r i) else none

/-- Exact deterministic reconstruction for `GeneralSS n` on authorized coalition `u`. -/
def GeneralSS.Reconstructs {n : Nat} (G : GeneralSS n) (u : Assignment n) : Prop :=
  ∃ rec : ((i : Fin n) → Option (G.Share i)) → Bool,
    ∀ (s : Bool) (r : G.Rand), rec (G.view u s r) = s

/-- Exact counting perfect privacy for `GeneralSS n` on unauthorized coalition `u`: every share
view `v` occurs with identical multiplicity under `s = false` and `s = true`. -/
def GeneralSS.PerfectlyPrivate {n : Nat} (G : GeneralSS n) (u : Assignment n) : Prop :=
  letI := G.fintypeRand
  letI := G.decEqShare
  ∀ v : (i : Fin n) → Option (G.Share i),
    (Finset.univ.filter fun r : G.Rand => G.view u false r = v).card =
    (Finset.univ.filter fun r : G.Rand => G.view u true r = v).card

/-- `G` realizes access structure `f` when authorized coalitions reconstruct `s` and unauthorized
coalitions enjoy exact counting perfect privacy. -/
def GeneralSS.Realizes {n : Nat} (G : GeneralSS n) (f : Assignment n → Bool) : Prop :=
  ∀ u : Assignment n, (f u = true → G.Reconstructs u) ∧ (f u = false → G.PerfectlyPrivate u)

/-- Every finite-field `LSSS F n` realizing `f` embeds as a `GeneralSS n` realizing `f` for 1-bit
secrets `false ↦ 0, true ↦ 1` via `Gal01SpanSizeCharCore.lsss_perfect_privacy_card_eq`. -/
theorem lsss_to_generalSS {F : Type} [Field F] [Fintype F] [DecidableEq F] {n : Nat}
    (L : LSSS F n) {f : Assignment n → Bool} (hL : L.Realizes f) :
    ∃ G : GeneralSS n, G.Realizes f := by
  classical
  let G : GeneralSS n :=
    { Share := fun i => {j : Fin L.shares // L.owner j = i} → F
      fintypeShare := fun _ => inferInstance
      decEqShare := fun _ => inferInstance
      Rand := Fin L.randDim → F
      fintypeRand := inferInstance
      deal := fun s ρ i j => L.deal (if s then 1 else 0) ρ j.val }
  refine ⟨G, fun u => ⟨fun ht => ?_, fun hf => ?_⟩⟩
  · obtain ⟨lam, hsupp, hrec⟩ := (hL u).1 ht
    refine ⟨fun v =>
        let val : F := ∑ j : Fin L.shares,
          lam j * match v (L.owner j) with | none => 0 | some sh => sh ⟨j, rfl⟩
        decide (val = 1),
      fun s ρ => ?_⟩
    have hsum : (∑ j : Fin L.shares,
        lam j * match G.view u s ρ (L.owner j) with | none => 0 | some sh => sh ⟨j, rfl⟩) =
        if s then (1 : F) else 0 := by
      rw [← hrec (if s then 1 else 0) ρ]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [GeneralSS.view, G]
      cases hu : u (L.owner j) with
      | true => simp
      | false => rw [hsupp j hu, zero_mul, zero_mul]
    dsimp only
    rw [hsum]
    cases s with
    | false => simp [zero_ne_one]
    | true => simp
  · intro v
    have hpriv := (hL u).2 hf
    obtain ⟨w, hw⟩ := (PNP.Gal01SpanSizeCharCore.lsss_perfectlyPrivate_iff_dual L u).mp hpriv
    let _ := G.fintypeRand
    let _ := G.decEqShare
    refine Finset.card_bij (fun (ρ : Fin L.randDim → F) _ => fun k => ρ k + w k) ?_ ?_ ?_
    · intro ρ hmem
      have hv_eq := (Finset.mem_filter.mp hmem).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [← hv_eq]
      funext i
      dsimp only [GeneralSS.view, G]
      cases hu : u i with
      | false => rfl
      | true =>
          simp only [↓reduceIte, Bool.false_eq_true, Option.some.injEq]
          funext ⟨j, hj⟩
          dsimp only [LSSS.deal]
          have hu' : u (L.owner j) = true := hj.symm ▸ hu
          have hshift : L.secretCoeff j * 1 +
              ∑ k : Fin L.randDim, L.randCoeff j k * (ρ k + w k) =
              (L.secretCoeff j * 0 + ∑ k : Fin L.randDim, L.randCoeff j k * ρ k) +
              (L.secretCoeff j + ∑ k : Fin L.randDim, L.randCoeff j k * w k) := by
            simp_rw [mul_add, Finset.sum_add_distrib]; ring
          rw [hshift, hw j hu', add_zero]
    · intro ρ₁ _ ρ₂ _ heq
      funext k; have := congrFun heq k; linear_combination this
    · intro ρ hmem
      have hv_eq := (Finset.mem_filter.mp hmem).2
      refine ⟨fun k => ρ k - w k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        funext fun k => by ring⟩
      rw [← hv_eq]
      funext i
      dsimp only [GeneralSS.view, G]
      cases hu : u i with
      | false => rfl
      | true =>
          simp only [↓reduceIte, Bool.false_eq_true, Option.some.injEq]
          funext ⟨j, hj⟩
          dsimp only [LSSS.deal]
          have hu' : u (L.owner j) = true := hj.symm ▸ hu
          have hshift : L.secretCoeff j * 0 +
              ∑ k : Fin L.randDim, L.randCoeff j k * (ρ k - w k) =
              (L.secretCoeff j * 1 + ∑ k : Fin L.randDim, L.randCoeff j k * ρ k) -
              (L.secretCoeff j + ∑ k : Fin L.randDim, L.randCoeff j k * w k) := by
            simp_rw [mul_sub, Finset.sum_sub_distrib]; ring
          rw [hshift, hw j hu', sub_zero]

/-- Every `QuasiLinearSS n` realizing `f` embeds directly as a `GeneralSS n` realizing `f`. -/
theorem quasiLinearSS_to_generalSS {n : Nat} (Q : QuasiLinearSS n) {f : Assignment n → Bool}
    (hQ : Q.Realizes f) :
    ∃ G : GeneralSS n, G.Realizes f := by
  classical
  let G : GeneralSS n :=
    { Share := fun i =>
        ({j : Fin Q.scheme2.shares // Q.scheme2.owner j = i} → ZMod 2) ×
        ({j : Fin Q.scheme3.shares // Q.scheme3.owner j = i} → ZMod 3)
      fintypeShare := fun _ => inferInstance
      decEqShare := fun _ => inferInstance
      Rand := Q.Rand
      fintypeRand := inferInstance
      deal := fun s rand i =>
        (fun j => Q.scheme2.deal (if rand.1 then 1 else 0) rand.2.1 j.val,
         fun j => Q.scheme3.deal (if xor s rand.1 then 1 else 0) rand.2.2 j.val) }
  -- Map `GeneralSS.view` bijectively to `QuasiLinearSS.dealView`.
  let projView (u : Assignment n) (v : (i : Fin n) → Option (G.Share i)) :
      (Fin Q.scheme2.shares → ZMod 2) × (Fin Q.scheme3.shares → ZMod 3) :=
    (fun j => match v (Q.scheme2.owner j) with | none => 0 | some p => p.1 ⟨j, rfl⟩,
     fun j => match v (Q.scheme3.owner j) with | none => 0 | some p => p.2 ⟨j, rfl⟩)
  have hproj_eq : ∀ u s rand, projView u (G.view u s rand) = Q.dealView u s rand := by
    intro u s rand
    refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
    · dsimp only [projView, GeneralSS.view, QuasiLinearSS.dealView, G]
      cases u (Q.scheme2.owner j) <;> rfl
    · dsimp only [projView, GeneralSS.view, QuasiLinearSS.dealView, G]
      cases u (Q.scheme3.owner j) <;> rfl
  refine ⟨G, fun u => ⟨fun ht => ?_, fun hf => ?_⟩⟩
  · obtain ⟨rec, hrec⟩ := (hQ u).1 ht
    exact ⟨fun v => rec (projView u v), fun s rand => by dsimp only; rw [hproj_eq, hrec]⟩
  · intro v
    let _ := G.fintypeRand
    let _ := G.decEqShare
    by_cases hex : ∃ (s₀ : Bool) (r₀ : Q.Rand), G.view u s₀ r₀ = v
    · obtain ⟨s₀, r₀, hv₀⟩ := hex
      have hiff : ∀ s rand, G.view u s rand = v ↔ Q.dealView u s rand = projView u v := by
        intro s rand
        constructor
        · intro h; rw [← h, hproj_eq]
        · intro h
          rw [← hv₀] at h ⊢
          rw [hproj_eq] at h
          funext i
          dsimp only [GeneralSS.view, G]
          cases hu : u i with
          | false => rfl
          | true =>
              simp only [↓reduceIte, Option.some.injEq]
              refine Prod.ext (funext fun ⟨j, hj⟩ => ?_) (funext fun ⟨j, hj⟩ => ?_)
              · have h1 := congrFun (congrArg Prod.fst h) j
                dsimp only [QuasiLinearSS.dealView] at h1
                have hu' : u (Q.scheme2.owner j) = true := hj.symm ▸ hu
                simpa [hu'] using h1
              · have h2 := congrFun (congrArg Prod.snd h) j
                dsimp only [QuasiLinearSS.dealView] at h2
                have hu' : u (Q.scheme3.owner j) = true := hj.symm ▸ hu
                simpa [hu'] using h2
      have hf1 : (Finset.univ.filter fun r : Q.Rand => G.view u false r = v) =
          (Finset.univ.filter fun r : Q.Rand => Q.dealView u false r = projView u v) := by
        ext r; simp [hiff]
      have hf2 : (Finset.univ.filter fun r : Q.Rand => G.view u true r = v) =
          (Finset.univ.filter fun r : Q.Rand => Q.dealView u true r = projView u v) := by
        ext r; simp [hiff]
      change (Finset.univ.filter fun r : Q.Rand => G.view u false r = v).card =
        (Finset.univ.filter fun r : Q.Rand => G.view u true r = v).card
      rw [hf1, hf2]
      exact (hQ u).2 hf (projView u v)
    · have h0f : (Finset.univ.filter fun r : Q.Rand => G.view u false r = v) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro r _ h; exact hex ⟨false, r, h⟩
      have h0t : (Finset.univ.filter fun r : Q.Rand => G.view u true r = v) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro r _ h; exact hex ⟨true, r, h⟩
      change (Finset.univ.filter fun r : Q.Rand => G.view u false r = v).card =
        (Finset.univ.filter fun r : Q.Rand => G.view u true r = v).card
      rw [h0f, h0t]

/-- Computable Hamming weight of a Boolean assignment `x : Assignment n`. -/
def hammingWeight {n : Nat} (x : Assignment n) : Nat :=
  (List.finRange n).countP fun i => x i

/-- A Boolean function `f : Assignment n → Bool` is a **`k`-slice function** (`IsSliceFn f k`)
if `f x = false` whenever `hammingWeight x < k` and `f x = true` whenever `k < hammingWeight x`. -/
def IsSliceFn {n : Nat} (f : Assignment n → Bool) (k : Nat) : Prop :=
  (∀ x : Assignment n, hammingWeight x < k → f x = false) ∧
  (∀ x : Assignment n, k < hammingWeight x → f x = true)

/-- Every `k`-slice function is automatically monotone (`IsMonotoneFn f`). -/
theorem isSliceFn_isMonotone {n k : Nat} {f : Assignment n → Bool} (hslice : IsSliceFn f k) :
    IsMonotoneFn f := by
  intro x y hle hx
  have hhw : hammingWeight x ≤ hammingWeight y := by
    dsimp only [hammingWeight]
    have hgen : ∀ (l : List (Fin n)), l.countP (fun i => x i) ≤ l.countP (fun i => y i) := by
      intro l; induction l with
      | nil => exact le_rfl
      | cons a tl ih =>
          simp only [List.countP_cons]
          cases hxa : x a with
          | false => simp; omega
          | true => simp [hle a hxa]; omega
    exact hgen (List.finRange n)
  by_cases hlt : hammingWeight x < k
  · rw [hslice.1 x hlt] at hx; cases hx
  · by_cases hgt : k < hammingWeight y
    · exact hslice.2 y hgt
    · have heq_hw : hammingWeight x = hammingWeight y := by omega
      have hxy : x = y := by
        funext i
        by_contra hne
        cases hxi : x i with
        | true => exact hne (hxi.trans (hle i hxi).symm)
        | false =>
            have hyi : y i = true := by cases h : y i <;> simp_all
            have hstrict : ∀ (l : List (Fin n)), i ∈ l → l.Nodup →
                l.countP (fun j => x j) < l.countP (fun j => y j) := by
              intro l; induction l with
              | nil => intro hm; cases hm
              | cons a tl ih =>
                  intro hm hnd
                  rw [List.nodup_cons] at hnd
                  have hle_tl : ∀ (l' : List (Fin n)),
                      l'.countP (fun j => x j) ≤ l'.countP (fun j => y j) := by
                    intro l'; induction l' with
                    | nil => exact le_rfl
                    | cons b rest ihr =>
                        simp only [List.countP_cons]
                        cases hxb : x b with
                        | false => simp; omega
                        | true => simp [hle b hxb]; omega
                  rcases List.mem_cons.mp hm with rfl | hmtl
                  · simp only [List.countP_cons, hxi, hyi]
                    have := hle_tl tl; simp; omega
                  · have hrec := ih hmtl hnd.2
                    simp only [List.countP_cons]
                    cases hxa : x a with
                    | false => simp; omega
                    | true => simp [hle a hxa]; omega
            have := hstrict (List.finRange n) (List.mem_finRange i) (List.nodup_finRange n)
            dsimp only [hammingWeight] at heq_hw; omega
      rw [← hxy]; exact hx

/-- Binary encoding `∑_{i < n} 2 ^ i * [x i]` of an assignment `x : Assignment n` as a `Nat`. -/
def assignCode {n : Nat} (x : Assignment n) : Nat :=
  ((List.finRange n).map fun i => if x i then 2 ^ i.val else 0).sum

/-- Complementary binary encoding `∑_{i < n} (2 ^ n - 2 ^ i) * [x i]` of `x : Assignment n`. -/
def assignCompCode {n : Nat} (x : Assignment n) : Nat :=
  ((List.finRange n).map fun i => if x i then 2 ^ n - 2 ^ i.val else 0).sum

/-- Decode a `Nat` back to an `Assignment n` via binary bits `i ↦ (m / 2 ^ i) % 2 == 1`. -/
def decodeAssign (n m : Nat) : Assignment n :=
  fun i => (m / 2 ^ i.val) % 2 == 1

private theorem assignCode_add_compCode {n : Nat} (x : Assignment n) :
    assignCode x + assignCompCode x = hammingWeight x * 2 ^ n := by
  dsimp only [assignCode, assignCompCode, hammingWeight]
  have hgen : ∀ (l : List (Fin n)),
      (l.map fun i => if x i then 2 ^ i.val else 0).sum +
      (l.map fun i => if x i then 2 ^ n - 2 ^ i.val else 0).sum =
      l.countP (fun i => x i) * 2 ^ n := by
    intro l
    induction l with
    | nil => simp
    | cons i tl ih =>
        simp only [List.map_cons, List.sum_cons, List.countP_cons]
        have hlt : 2 ^ i.val ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (le_of_lt i.isLt)
        cases hxi : x i with
        | false => simp only [Bool.false_eq_true, ↓reduceIte, zero_add]; exact ih
        | true =>
            simp only [↓reduceIte]
            have hsum2 : 2 ^ i.val + (2 ^ n - 2 ^ i.val) = 2 ^ n := Nat.add_sub_of_le hlt
            have h1 : (2 ^ i.val + (tl.map fun j => if x j then 2 ^ j.val else 0).sum) +
                ((2 ^ n - 2 ^ i.val) + (tl.map fun j => if x j then 2 ^ n - 2 ^ j.val else 0).sum) =
                (2 ^ i.val + (2 ^ n - 2 ^ i.val)) +
                ((tl.map fun j => if x j then 2 ^ j.val else 0).sum +
                 (tl.map fun j => if x j then 2 ^ n - 2 ^ j.val else 0).sum) := by omega
            rw [h1, hsum2, ih]; ring
  exact hgen (List.finRange n)

private theorem decodeAssign_assignCode {n : Nat} (x : Assignment n) :
    decodeAssign n (assignCode x) = x := by
  have hsum_eq : assignCode x = ∑ i : Fin n, if x i then 2 ^ i.val else 0 := by
    dsimp only [assignCode]
    rw [← Fin.sum_univ_def]
  funext i
  dsimp only [decodeAssign]
  rw [hsum_eq]
  -- Split `∑ j : Fin n` into `j < i`, `j = i`, and `j > i`.
  let lo := (Finset.univ : Finset (Fin n)).filter fun j => j.val < i.val
  let hi := (Finset.univ : Finset (Fin n)).filter fun j => i.val < j.val
  have hsplit : (∑ j : Fin n, if x j then 2 ^ j.val else 0) =
      (∑ j ∈ lo, if x j then 2 ^ j.val else 0) +
      (if x i then 2 ^ i.val else 0) +
      (∑ j ∈ hi, if x j then 2 ^ j.val else 0) := by
    have hdisj1 : Disjoint lo ({i} : Finset (Fin n)) := by
      rw [Finset.disjoint_left]; intro j hj hji
      rw [Finset.mem_singleton.mp hji] at hj; exact lt_irrefl _ (Finset.mem_filter.mp hj).2
    have hdisj2 : Disjoint (lo ∪ {i}) hi := by
      rw [Finset.disjoint_left]; intro j hj1 hj2
      have hgt := (Finset.mem_filter.mp hj2).2
      rcases Finset.mem_union.mp hj1 with hlo | hsi
      · have := (Finset.mem_filter.mp hlo).2; omega
      · rw [Finset.mem_singleton.mp hsi] at hgt; omega
    have hunion : (lo ∪ {i}) ∪ hi = Finset.univ := by
      ext j
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton, iff_true, lo, hi]
      rcases lt_trichotomy j.val i.val with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (Fin.ext h))
      · exact Or.inr h
    rw [← hunion, Finset.sum_union hdisj2, Finset.sum_union hdisj1, Finset.sum_singleton]
  have hlo_lt : (∑ j ∈ lo, if x j then 2 ^ j.val else 0) < 2 ^ i.val := by
    have h1 : (∑ j ∈ lo, if x j then 2 ^ j.val else 0) ≤ ∑ j ∈ lo, 2 ^ j.val :=
      Finset.sum_le_sum fun j _ => by split_ifs; exact le_rfl; exact Nat.zero_le _
    have h2 : (∑ j ∈ lo, 2 ^ j.val) = ∑ t ∈ Finset.range i.val, 2 ^ t := by
      refine Finset.sum_bij (fun j _ => j.val) ?_ ?_ ?_ ?_
      · intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
      · intro j₁ _ j₂ _ h; exact Fin.ext h
      · intro t ht
        have hlt := Finset.mem_range.mp ht
        exact ⟨⟨t, lt_trans hlt i.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
      · intro _ _; rfl
    have hgeom : ∀ m : Nat, (∑ t ∈ Finset.range m, 2 ^ t) + 1 = 2 ^ m := by
      intro m; induction m with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, Nat.pow_succ]; omega
    have := hgeom i.val
    omega
  have hhi_dvd : 2 ^ (i.val + 1) ∣ ∑ j ∈ hi, if x j then 2 ^ j.val else 0 := by
    refine Finset.dvd_sum fun j hj => ?_
    have hgt : i.val + 1 ≤ j.val := (Finset.mem_filter.mp hj).2
    split_ifs
    · exact Nat.pow_dvd_pow 2 hgt
    · exact dvd_zero _
  obtain ⟨q, hq⟩ := hhi_dvd
  rw [hsplit, hq]
  have h2pow : 2 ^ (i.val + 1) * q = (2 * q) * 2 ^ i.val := by rw [Nat.pow_succ]; ring
  rw [h2pow]
  have hpos : 0 < 2 ^ i.val := Nat.pow_pos (by decide)
  cases hxi : x i with
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlo_lt, Nat.zero_add]
      have hmod : (2 * q) % 2 = 0 := by omega
      simp [hmod]
  | true =>
      simp only [↓reduceIte]
      have hrew : (∑ j ∈ lo, if x j then 2 ^ j.val else 0) + 2 ^ i.val + 2 * q * 2 ^ i.val =
          (∑ j ∈ lo, if x j then 2 ^ j.val else 0) + (2 * q + 1) * 2 ^ i.val := by ring
      rw [hrew, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlo_lt, Nat.zero_add]
      have hmod : (2 * q + 1) % 2 = 1 := by omega
      simp [hmod]

/-- Computable binary Rosenbloom slice gate `G_{f, k}(a, b)` over `ℚ`:
returns `0` when `a + b < k * 2^n`, `1` when `k * 2^n < a + b`, and `boolToRat (f (decode a))`
when `a + b = k * 2^n`. -/
def rosenbloomGate {n : Nat} (f : Assignment n → Bool) (k : Nat) (a b : ℚ) : ℚ :=
  let S : ℚ := ((k * 2 ^ n : Nat) : ℚ)
  if a + b < S then 0
  else if S < a + b then 1
  else boolToRat (f (decodeAssign n (a.num.toNat / a.den)))

/-- `rosenbloomGate f k` is non-decreasing in BOTH rational arguments `a` and `b` for EVERY
Boolean function `f : Assignment n → Bool`! -/
theorem rosenbloomGate_mono {n : Nat} (f : Assignment n → Bool) (k : Nat) :
    ∀ a a' b b' : ℚ, a ≤ a' → b ≤ b' → rosenbloomGate f k a b ≤ rosenbloomGate f k a' b' := by
  intro a a' b b' ha hb
  have hsum : a + b ≤ a' + b' := add_le_add ha hb
  have hbool_ge0 : ∀ x, (0 : ℚ) ≤ boolToRat (f x) := fun x => by
    dsimp only [boolToRat]; cases f x; exact le_rfl; exact zero_le_one
  have hbool_le1 : ∀ x, boolToRat (f x) ≤ (1 : ℚ) := fun x => by
    dsimp only [boolToRat]; cases f x; exact zero_le_one; exact le_rfl
  dsimp only [rosenbloomGate]
  by_cases h1 : a + b < ((k * 2 ^ n : Nat) : ℚ)
  · simp only [h1, ↓reduceIte]
    by_cases h1' : a' + b' < ((k * 2 ^ n : Nat) : ℚ)
    · simp only [h1', ↓reduceIte]; exact le_rfl
    · simp only [h1', ↓reduceIte]
      by_cases h2' : ((k * 2 ^ n : Nat) : ℚ) < a' + b'
      · simp only [h2', ↓reduceIte]; exact zero_le_one
      · simp only [h2', ↓reduceIte]; exact hbool_ge0 _
  · simp only [h1, ↓reduceIte]
    by_cases h2 : ((k * 2 ^ n : Nat) : ℚ) < a + b
    · simp only [h2, ↓reduceIte]
      have h2' : ((k * 2 ^ n : Nat) : ℚ) < a' + b' := lt_of_lt_of_le h2 hsum
      have h1' : ¬ a' + b' < ((k * 2 ^ n : Nat) : ℚ) := not_lt_of_gt h2'
      simp only [h1', h2', ↓reduceIte]; exact le_rfl
    · simp only [h2, ↓reduceIte]
      have h1' : ¬ a' + b' < ((k * 2 ^ n : Nat) : ℚ) := fun hlt => h1 (lt_of_le_of_lt hsum hlt)
      simp only [h1', ↓reduceIte]
      by_cases h2' : ((k * 2 ^ n : Nat) : ℚ) < a' + b'
      · simp only [h2', ↓reduceIte]; exact hbool_le1 _
      · simp only [h2', ↓reduceIte]
        have hsum_eq : a + b = a' + b' :=
          (le_antisymm (not_lt.mp h2) (not_lt.mp h1)).trans
            (le_antisymm (not_lt.mp h1') (not_lt.mp h2'))
        have ha'le : a' ≤ a :=
          le_of_add_le_add_right (a := b) (by rw [hsum_eq]; exact add_le_add le_rfl hb)
        have ha_eq : a = a' := le_antisymm ha ha'le
        rw [ha_eq]

/-- Helper: build a chain of `n` fused monotone `addScaled` gates computing `∑_{i < n} w(i) * x_i`. -/
def weightedSumMRCGates {n : Nat} (w : Fin n → Nat) : List (MRCGate n) :=
  let step : List (MRCGate n) → Fin n → List (MRCGate n) := fun acc i =>
    let prev : MRCWire n := if acc.length = 0 then .const 0 else .gate (acc.length - 1)
    let c : ℚ := (w i : ℚ)
    let g : MRCGate n := .binary (fun a b => a + c * b)
      (fun _ _ _ _ ha hb => add_le_add ha (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)))
      prev (.var i)
    acc ++ [g]
  (List.finRange n).foldl step []

private theorem weightedSumMRCGates_spec {n : Nat} (w : Fin n → Nat) (base : List (MRCGate n)) :
    let step : List (MRCGate n) → Fin n → List (MRCGate n) := fun acc i =>
      let prev : MRCWire n := if acc.length = base.length then .const 0 else .gate (acc.length - 1)
      let c : ℚ := (w i : ℚ)
      let g : MRCGate n := .binary (fun a b => a + c * b)
        (fun _ _ _ _ ha hb => add_le_add ha (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)))
        prev (.var i)
      acc ++ [g]
    ∀ (l : List (Fin n)),
      let res := l.foldl step base
      res.length = base.length + l.length ∧
      (∀ (idx : Nat) (hi : idx < res.length), base.length ≤ idx → (res[idx]'hi).valid idx = true) ∧
      ∀ (x : Assignment n),
        (if l.length = 0 then (0 : ℚ)
         else (evalMRCGates x res []).getD (res.length - 1) 0) =
        (((l.map fun i => if x i then w i else 0).sum : Nat) : ℚ) := by
  intro step l
  induction l using List.reverseRecOn with
  | nil =>
      refine ⟨by simp, fun idx hi hge => by simp at hi; omega, fun x => by simp⟩
  | append_singleton l i ih =>
      obtain ⟨ihLen, ihVal, ihEval⟩ := ih
      let prevRes := l.foldl step base
      change prevRes.length = base.length + l.length at ihLen
      have hres : (l ++ [i]).foldl step base = step prevRes i := by
        simp [List.foldl_append, prevRes]
      rw [hres]
      have hlen : (step prevRes i).length = base.length + (l ++ [i]).length := by
        dsimp only [step]; rw [List.length_append, List.length_singleton, ihLen,
          List.length_append, List.length_singleton]; omega
      refine ⟨hlen, ?_, fun x => ?_⟩
      · intro idx hi hge
        by_cases hlt : idx < prevRes.length
        · let nextRes := step prevRes i
          have heq : nextRes[idx]'hi = prevRes[idx]'hlt := by
            dsimp only [nextRes, step]; rw [List.getElem_append_left hlt]
          change (nextRes[idx]'hi).valid idx = true
          rw [heq]; exact ihVal idx hlt hge
        · have hidx_eq : idx = prevRes.length := by
            dsimp only [step] at hi; rw [List.length_append, List.length_singleton] at hi; omega
          subst hidx_eq
          let nextRes := step prevRes i
          have heq : nextRes[prevRes.length]'hi =
              .binary (fun a b => a + (w i : ℚ) * b)
                (fun _ _ _ _ ha hb => add_le_add ha (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)))
                (if prevRes.length = base.length then .const 0 else .gate (prevRes.length - 1))
                (.var i) := by
            dsimp only [nextRes, step]
            simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
              List.getElem_cons_zero]
          change (nextRes[prevRes.length]'hi).valid prevRes.length = true
          rw [heq]
          dsimp only [MRCGate.valid, MRCWire.valid]
          split_ifs with h0
          · rfl
          · simp only [Bool.and_true, decide_eq_true_eq]; omega
      · have hne0 : ¬ (l ++ [i]).length = 0 := by simp
        simp only [hne0, ↓reduceIte]
        have hlast : (step prevRes i).length - 1 = prevRes.length := by
          dsimp only [step]; rw [List.length_append, List.length_singleton]; omega
        rw [hlast]
        dsimp only [step]
        rw [evalMRCGates_snoc_getD]
        dsimp only [MRCGate.eval]
        have hprev_val :
            (if prevRes.length = base.length then (MRCWire.const (n := n) 0)
             else MRCWire.gate (prevRes.length - 1)).eval x (evalMRCGates x prevRes []) =
            (((l.map fun j => if x j then w j else 0).sum : Nat) : ℚ) := by
          by_cases hl0 : l.length = 0
          · have hpb : prevRes.length = base.length := by omega
            simp only [hpb, ↓reduceIte, MRCWire.eval]
            have hlnil : l = [] := List.eq_nil_of_length_eq_zero hl0
            subst hlnil; simp
          · have hpb : ¬ prevRes.length = base.length := by omega
            simp only [hpb, ↓reduceIte, MRCWire.eval]
            have := ihEval x
            simp only [hl0, ↓reduceIte] at this
            exact this
        rw [hprev_val, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
          Nat.cast_add]
        dsimp only [MRCWire.eval, boolToRat]
        cases x i <;> simp

/-- **Rosenbloom (1997) Linear-Size Computable `MonotoneRealCircuit` for ANY `k`-Slice Function
(`sliceFnToMRC`):**
Computes `u(x) = ∑ 2^i x_i` (`n` gates), `v(x) = ∑ (2^n - 2^i) x_i` (`n` gates), and applies the
single monotone binary gate `rosenbloomGate f k` (`1` gate), for total size **`2 * n + 1`**! -/
def sliceFnToMRC {n : Nat} (f : Assignment n → Bool) (k : Nat) : MonotoneRealCircuit n :=
  let stepU : List (MRCGate n) → Fin n → List (MRCGate n) := fun acc i =>
    let prev : MRCWire n := if acc.length = 0 then .const 0 else .gate (acc.length - 1)
    acc ++ [.binary (fun a b => a + ((2 ^ i.val : Nat) : ℚ) * b)
      (fun _ _ _ _ ha hb => add_le_add ha (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)))
      prev (.var i)]
  let gatesU := (List.finRange n).foldl stepU []
  let stepV : List (MRCGate n) → Fin n → List (MRCGate n) := fun acc i =>
    let prev : MRCWire n := if acc.length = gatesU.length then .const 0 else .gate (acc.length - 1)
    acc ++ [.binary (fun a b => a + ((2 ^ n - 2 ^ i.val : Nat) : ℚ) * b)
      (fun _ _ _ _ ha hb => add_le_add ha (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)))
      prev (.var i)]
  let gatesUV := (List.finRange n).foldl stepV gatesU
  let wU : MRCWire n := if n = 0 then .const 0 else .gate (n - 1)
  let wV : MRCWire n := if n = 0 then .const 0 else .gate (2 * n - 1)
  let gFinal : MRCGate n := .binary (rosenbloomGate f k) (rosenbloomGate_mono f k) wU wV
  { gates := gatesUV ++ [gFinal], output := .gate (2 * n) }

/-- **Rosenbloom (1997) Theorem (`sliceFnToMRC_spec`):**
For EVERY `n`, EVERY `k`, and EVERY `k`-slice function `f : Assignment n → Bool`, `sliceFnToMRC f k`
is well-formed, has exact size `2 * n + 1`, and evaluates to `boolToRat (f x)` on EVERY input `x`. -/
theorem sliceFnToMRC_spec {n k : Nat} {f : Assignment n → Bool} (hslice : IsSliceFn f k) :
    (sliceFnToMRC f k).WellFormed ∧
    (sliceFnToMRC f k).size = 2 * n + 1 ∧
    ∀ x : Assignment n, (sliceFnToMRC f k).eval x = boolToRat (f x) := by
  let wU : Fin n → Nat := fun i => 2 ^ i.val
  let wV : Fin n → Nat := fun i => 2 ^ n - 2 ^ i.val
  have hU := weightedSumMRCGates_spec wU [] (List.finRange n)
  let stepU : List (MRCGate n) → Fin n → List (MRCGate n) := fun acc i =>
    let prev : MRCWire n := if acc.length = 0 then .const 0 else .gate (acc.length - 1)
    acc ++ [.binary (fun a b => a + ((2 ^ i.val : Nat) : ℚ) * b)
      (fun _ _ _ _ ha hb => add_le_add ha (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)))
      prev (.var i)]
  let gatesU := (List.finRange n).foldl stepU []
  have hUlen : gatesU.length = n := by simpa [gatesU, stepU, wU] using hU.1
  have hV := weightedSumMRCGates_spec wV gatesU (List.finRange n)
  let mkGateV (len : Nat) (i : Fin n) : MRCGate n :=
    .binary (fun a b => a + ((2 ^ n - 2 ^ i.val : Nat) : ℚ) * b)
      (fun _ _ _ _ ha hb => add_le_add ha (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)))
      (if len = gatesU.length then .const 0 else .gate (len - 1)) (.var i)
  let stepV : List (MRCGate n) → Fin n → List (MRCGate n) := fun acc i =>
    acc ++ [mkGateV acc.length i]
  let gatesUV := (List.finRange n).foldl stepV gatesU
  have hUVlen : gatesUV.length = 2 * n := by
    have h1 := hV.1
    change gatesUV.length = gatesU.length + (List.finRange n).length at h1
    rw [hUlen, List.length_finRange] at h1; omega
  have hpref_UV : ∃ extra, gatesUV = gatesU ++ extra := by
    have hgen : ∀ (l : List (Fin n)) (base : List (MRCGate n)),
        ∃ extra, l.foldl stepV base = base ++ extra := by
      intro l
      induction l using List.reverseRecOn with
      | nil => intro base; exact ⟨[], by simp⟩
      | append_singleton l i ih =>
          intro base
          obtain ⟨extra, hex⟩ := ih base
          rw [List.foldl_append, hex]
          exact ⟨extra ++ [mkGateV (base ++ extra).length i], by simp [stepV, List.append_assoc]⟩
    exact hgen (List.finRange n) gatesU
  obtain ⟨extraV, hUV_eq⟩ := hpref_UV
  let wU_wire : MRCWire n := if n = 0 then .const 0 else .gate (n - 1)
  let wV_wire : MRCWire n := if n = 0 then .const 0 else .gate (2 * n - 1)
  let gFinal : MRCGate n := .binary (rosenbloomGate f k) (rosenbloomGate_mono f k) wU_wire wV_wire
  let gatesAll : List (MRCGate n) := gatesUV ++ [gFinal]
  have hsz : (sliceFnToMRC f k).size = 2 * n + 1 := by
    change gatesAll.length = 2 * n + 1
    dsimp only [gatesAll]; rw [List.length_append, List.length_singleton, hUVlen]
  refine ⟨⟨?_, ?_⟩, hsz, fun x => ?_⟩
  · change (MRCWire.gate (n := n) (2 * n)).valid gatesAll.length = true
    dsimp only [gatesAll]; rw [List.length_append, List.length_singleton, hUVlen]
    simp [MRCWire.valid]
  · intro idx hi
    change idx < gatesAll.length at hi
    change (gatesAll[idx]'hi).valid idx = true
    by_cases hlt : idx < gatesUV.length
    · have hge : gatesAll[idx]'hi = gatesUV[idx]'hlt := by
        dsimp only [gatesAll]; exact List.getElem_append_left hlt
      rw [hge]
      by_cases hltU : idx < gatesU.length
      · have hgeU : gatesUV[idx]'hlt = gatesU[idx]'hltU := by
          have h1 : gatesUV[idx]? = gatesU[idx]? := by
            rw [hUV_eq, List.getElem?_append_left hltU]
          rw [List.getElem?_eq_getElem hlt, List.getElem?_eq_getElem hltU] at h1
          exact Option.some.inj h1
        rw [hgeU]
        exact hU.2.1 idx hltU (Nat.zero_le idx)
      · exact hV.2.1 idx hlt (by omega)
    · have heq : idx = gatesUV.length := by
        dsimp only [gatesAll] at hi
        rw [List.length_append, List.length_singleton] at hi; omega
      subst heq
      have hge : gatesAll[gatesUV.length]'hi = gFinal := by
        dsimp only [gatesAll]
        simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero]
      rw [hge]
      dsimp only [gFinal, wU_wire, wV_wire, MRCGate.valid, MRCWire.valid]
      by_cases hn0 : n = 0
      · simp [hn0]
      · simp only [hn0, ↓reduceIte, hUVlen, decide_eq_true_eq, Bool.and_eq_true]
        omega
  · change (MRCWire.gate (2 * n)).eval x (evalMRCGates x (gatesUV ++ [gFinal]) []) = boolToRat (f x)
    dsimp only [MRCWire.eval]
    conv_lhs => arg 2; rw [← hUVlen]
    rw [evalMRCGates_snoc_getD]
    dsimp only [gFinal, wU_wire, wV_wire, MRCGate.eval]
    have hvalU : (if n = 0 then (MRCWire.const (n := n) 0) else MRCWire.gate (n - 1)).eval x
        (evalMRCGates x gatesUV []) = (assignCode x : ℚ) := by
      have h1 := hU.2.2 x
      change (if (List.finRange n).length = 0 then (0 : ℚ)
        else (evalMRCGates x gatesU []).getD (gatesU.length - 1) 0) = (assignCode x : ℚ) at h1
      rw [List.length_finRange, hUlen] at h1
      by_cases hn0 : n = 0
      · simp only [hn0, ↓reduceIte] at h1 ⊢; exact h1
      · simp only [hn0, ↓reduceIte, MRCWire.eval] at h1 ⊢
        rw [hUV_eq, evalMRCGates_append, evalMRCGates_prefix_getD]
        · exact h1
        · rw [evalMRCGates_length, List.length_nil, Nat.zero_add, hUlen]; omega
    have hvalV : (if n = 0 then (MRCWire.const (n := n) 0) else MRCWire.gate (2 * n - 1)).eval x
        (evalMRCGates x gatesUV []) = (assignCompCode x : ℚ) := by
      have h1 := hV.2.2 x
      change (if (List.finRange n).length = 0 then (0 : ℚ)
        else (evalMRCGates x gatesUV []).getD (gatesUV.length - 1) 0) = (assignCompCode x : ℚ) at h1
      rw [List.length_finRange, hUVlen] at h1
      by_cases hn0 : n = 0
      · simp only [hn0, ↓reduceIte] at h1 ⊢; exact h1
      · simp only [hn0, ↓reduceIte, MRCWire.eval] at h1 ⊢; exact h1
    rw [hvalU, hvalV]
    dsimp only [rosenbloomGate]
    have hsum_q : (assignCode x : ℚ) + (assignCompCode x : ℚ) =
        ((hammingWeight x * 2 ^ n : Nat) : ℚ) := by
      rw [← Nat.cast_add, assignCode_add_compCode]
    rw [hsum_q]
    by_cases hlt : hammingWeight x < k
    · have hltq : ((hammingWeight x * 2 ^ n : Nat) : ℚ) < ((k * 2 ^ n : Nat) : ℚ) := by
        exact_mod_cast Nat.mul_lt_mul_of_pos_right hlt (Nat.pow_pos (by decide))
      simp only [hltq, ↓reduceIte, hslice.1 x hlt, boolToRat, Bool.false_eq_true]
    · by_cases hgt : k < hammingWeight x
      · have hgtq : ((k * 2 ^ n : Nat) : ℚ) < ((hammingWeight x * 2 ^ n : Nat) : ℚ) := by
          exact_mod_cast Nat.mul_lt_mul_of_pos_right hgt (Nat.pow_pos (by decide))
        have hnotlt : ¬ ((hammingWeight x * 2 ^ n : Nat) : ℚ) < ((k * 2 ^ n : Nat) : ℚ) :=
          not_lt_of_gt hgtq
        simp only [hnotlt, hgtq, ↓reduceIte, hslice.2 x hgt, boolToRat]
      · have heq : hammingWeight x = k := by omega
        subst heq
        simp only [lt_irrefl, ↓reduceIte]
        have hnum : (assignCode x : ℚ).num.toNat / (assignCode x : ℚ).den = assignCode x := by
          simp
        rw [hnum, decodeAssign_assignCode]

/-- Concrete non-trivial `(4, 2)`-slice function: accepts Hamming weight `≥ 3`, rejects Hamming
weight `≤ 1`, and on weight `2` accepts `{0, 1}`, `{2, 3}`, and `{0, 3}`. -/
def slice2of4Custom (x : Assignment 4) : Bool :=
  let w := hammingWeight x
  if w < 2 then false
  else if 2 < w then true
  else (x 0 && x 1) || (x 2 && x 3) || (x 0 && x 3)

/-- Boolean well-formedness checker for a `MonotoneRealCircuit n`. -/
def mrcWellFormedBool {n : Nat} (C : MonotoneRealCircuit n) : Bool :=
  C.output.valid C.gates.length &&
  (List.finRange C.gates.length).all fun i => (C.gates.get i).valid i.val

/-- All `16` inputs in `Assignment 4`. -/
def allAssign4MRC : List (Assignment 4) :=
  (List.range 16).map fun m i => (m / 2 ^ i.val) % 2 == 1

/-- Pure `Nat`/`Bool` evaluator of the `2`-slice Rosenbloom gate on `(u, v) = (assignCode x, assignCompCode x)`. -/
def rosenbloomGateBool {n : Nat} (f : Assignment n → Bool) (k u v : Nat) : Bool :=
  if u + v < k * 2 ^ n then false
  else if k * 2 ^ n < u + v then true
  else f (decodeAssign n u)

/-- **Choice-Free `decide` Witness 6 (`rosenbloom_slice4_2_mrc_witness`):**
Verifies with ZERO `Classical.choice` (`[propext]` only) that on ALL `16` inputs of `Assignment 4`:
1. `assignCode x + assignCompCode x = hammingWeight x * 16` and `decodeAssign 4 (assignCode x) = x`;
2. `rosenbloomGateBool slice2of4Custom 2 (assignCode x) (assignCompCode x) = slice2of4Custom x`
   with `8 / 16` accepting inputs and exact `2`-slice thresholds. -/
theorem rosenbloom_slice4_2_mrc_witness :
    (allAssign4MRC.countP fun x => slice2of4Custom x) = 8 ∧
    (allAssign4MRC.all fun x =>
      decide (assignCode x + assignCompCode x = hammingWeight x * 16) &&
      (List.finRange 4).all (fun i => decodeAssign 4 (assignCode x) i == x i) &&
      (rosenbloomGateBool slice2of4Custom 2 (assignCode x) (assignCompCode x) ==
        slice2of4Custom x)) = true := by
  decide

/-- Live `MonotoneRealCircuit 4` instantiation of `sliceFnToMRC slice2of4Custom 2`: well-formed,
exact size `9 = 2 * 4 + 1`, and exact evaluation `boolToRat (slice2of4Custom x)` on all inputs. -/
theorem rosenbloom_slice4_2_mrc_live_spec :
    let C := sliceFnToMRC slice2of4Custom 2
    C.WellFormed ∧
    C.size = 9 ∧
    ∀ x : Assignment 4, C.eval x = boolToRat (slice2of4Custom x) := by
  have hslice : IsSliceFn slice2of4Custom 2 := by
    constructor
    · intro x hlt; dsimp only [slice2of4Custom]; simp [hlt]
    · intro x hgt; dsimp only [slice2of4Custom]
      have hnot : ¬ hammingWeight x < 2 := Nat.not_lt.mpr (Nat.le_of_lt hgt)
      simp [hnot, hgt]
  exact sliceFnToMRC_spec hslice

/-- Helper: compile a list of weighted variables into a `MonotoneRealFormula n` of leaf count
`≤ l.length + 1`. -/
def weightedSumMRF {n : Nat} (w : Fin n → Nat) : List (Fin n) → MonotoneRealFormula n
  | [] => .const 0
  | i :: tl =>
      .bin (fun a b => ((w i : Nat) : ℚ) * a + b)
        (fun _ _ _ _ ha hb => add_le_add (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg _)) hb)
        (.var i) (weightedSumMRF w tl)

private theorem weightedSumMRF_spec {n : Nat} (w : Fin n → Nat) (l : List (Fin n)) :
    (weightedSumMRF w l).leaves = l.length + 1 ∧
    ∀ x : Assignment n, (weightedSumMRF w l).eval x =
      (((l.map fun i => if x i then w i else 0).sum : Nat) : ℚ) := by
  induction l with
  | nil => exact ⟨rfl, fun _ => by simp [weightedSumMRF, MonotoneRealFormula.eval]⟩
  | cons i tl ih =>
      refine ⟨by simp [weightedSumMRF, MonotoneRealFormula.leaves, ih.1]; omega, fun x => ?_⟩
      simp only [weightedSumMRF, MonotoneRealFormula.eval, ih.2 x, List.map_cons, List.sum_cons,
        Nat.cast_add]
      dsimp only [boolToRat]
      cases x i <;> simp

/-- **Rosenbloom (1997) Linear-Size `MonotoneRealFormula` for ANY `k`-Slice Function
(`sliceFnToMRF`):**
Compiles any `k`-slice function `f : Assignment n → Bool` into a `MonotoneRealFormula n` of exact
leaf count `2 * n + 2`. -/
def sliceFnToMRF {n : Nat} (f : Assignment n → Bool) (k : Nat) : MonotoneRealFormula n :=
  .bin (rosenbloomGate f k) (rosenbloomGate_mono f k)
    (weightedSumMRF (fun i : Fin n => 2 ^ i.val) (List.finRange n))
    (weightedSumMRF (fun i : Fin n => 2 ^ n - 2 ^ i.val) (List.finRange n))

/-- Exact specification of `sliceFnToMRF`: `2 * n + 2` leaves and exact evaluation equal to
`boolToRat (f x)` on every `x : Assignment n`. -/
theorem sliceFnToMRF_spec {n k : Nat} {f : Assignment n → Bool} (hslice : IsSliceFn f k) :
    (sliceFnToMRF f k).leaves = 2 * n + 2 ∧
    ∀ x : Assignment n, (sliceFnToMRF f k).eval x = boolToRat (f x) := by
  have hU := weightedSumMRF_spec (fun i : Fin n => 2 ^ i.val) (List.finRange n)
  have hV := weightedSumMRF_spec (fun i : Fin n => 2 ^ n - 2 ^ i.val) (List.finRange n)
  refine ⟨by
    dsimp only [sliceFnToMRF, MonotoneRealFormula.leaves]
    rw [hU.1, hV.1, List.length_finRange]; omega, fun x => ?_⟩
  dsimp only [sliceFnToMRF, MonotoneRealFormula.eval]
  rw [hU.2 x, hV.2 x]
  change rosenbloomGate f k (assignCode x : ℚ) (assignCompCode x : ℚ) = boolToRat (f x)
  dsimp only [rosenbloomGate]
  have hsum_q : (assignCode x : ℚ) + (assignCompCode x : ℚ) =
      ((hammingWeight x * 2 ^ n : Nat) : ℚ) := by
    rw [← Nat.cast_add, assignCode_add_compCode]
  rw [hsum_q]
  by_cases hlt : hammingWeight x < k
  · have hltq : ((hammingWeight x * 2 ^ n : Nat) : ℚ) < ((k * 2 ^ n : Nat) : ℚ) := by
      exact_mod_cast Nat.mul_lt_mul_of_pos_right hlt (Nat.pow_pos (by decide))
    simp only [hltq, ↓reduceIte, hslice.1 x hlt, boolToRat, Bool.false_eq_true]
  · by_cases hgt : k < hammingWeight x
    · have hgtq : ((k * 2 ^ n : Nat) : ℚ) < ((hammingWeight x * 2 ^ n : Nat) : ℚ) := by
        exact_mod_cast Nat.mul_lt_mul_of_pos_right hgt (Nat.pow_pos (by decide))
      have hnotlt : ¬ ((hammingWeight x * 2 ^ n : Nat) : ℚ) < ((k * 2 ^ n : Nat) : ℚ) := by linarith
      simp only [hnotlt, hgtq, ↓reduceIte, hslice.2 x hgt, boolToRat]
    · have heq : hammingWeight x = k := by omega
      subst heq
      simp only [lt_irrefl, ↓reduceIte]
      have hnum : (assignCode x : ℚ).num.toNat / (assignCode x : ℚ).den = assignCode x := by simp
      rw [hnum, decodeAssign_assignCode]

/-! ## Section 2: `SliceFormula` (`FOS`) & Separable `MRC` Lower Bounds (`ABNP '22` / `dRNV '16`) -/

/-- **Formula Over Slices (`SliceFormula n`, `FOS` — Applebaum–Beimel–Nir–Peter–Pitassi 2022/2026):**
Monotone Boolean formula whose leaves are arbitrary `k`-slice functions combined via monotone
conjunction (`and`) and disjunction (`or`). -/
inductive SliceFormula (n : Nat) where
  | sliceLeaf (f : Assignment n → Bool) (k : Nat) (hslice : IsSliceFn f k)
  | and (l r : SliceFormula n)
  | or (l r : SliceFormula n)

/-- Evaluate a `SliceFormula n` on Boolean assignment `x`. -/
def SliceFormula.eval {n : Nat} : SliceFormula n → Assignment n → Bool
  | .sliceLeaf f _ _, x => f x
  | .and l r, x => l.eval x && r.eval x
  | .or l r, x => l.eval x || r.eval x

/-- Number of slice-function leaves in a `SliceFormula n`. -/
def SliceFormula.leaves {n : Nat} : SliceFormula n → Nat
  | .sliceLeaf _ _ _ => 1
  | .and l r => l.leaves + r.leaves
  | .or l r => l.leaves + r.leaves

/-- Compile any `SliceFormula n` into a `MonotoneRealFormula n` by replacing each slice leaf with
Rosenbloom's linear-size `sliceFnToMRF` and each `and`/`or` with `min`/`max`. -/
def sliceFormulaToMRF {n : Nat} : SliceFormula n → MonotoneRealFormula n
  | .sliceLeaf f k _ => sliceFnToMRF f k
  | .and l r =>
      .bin min (fun _ _ _ _ ha hb => min_le_min ha hb)
        (sliceFormulaToMRF l) (sliceFormulaToMRF r)
  | .or l r =>
      .bin max (fun _ _ _ _ ha hb => max_le_max ha hb)
        (sliceFormulaToMRF l) (sliceFormulaToMRF r)

/-- Exact compilation specification of `sliceFormulaToMRF`: leaf count `(2 * n + 2) * φ.leaves`
and exact evaluation equal to `boolToRat (φ.eval x)`. -/
theorem sliceFormulaToMRF_spec {n : Nat} (φ : SliceFormula n) :
    (sliceFormulaToMRF φ).leaves = (2 * n + 2) * φ.leaves ∧
    ∀ x : Assignment n, (sliceFormulaToMRF φ).eval x = boolToRat (φ.eval x) := by
  induction φ with
  | sliceLeaf f k hslice =>
      have hs := sliceFnToMRF_spec hslice
      exact ⟨by simpa [sliceFormulaToMRF, SliceFormula.leaves] using hs.1, hs.2⟩
  | and l r ihl ihr =>
      refine ⟨by
        dsimp only [sliceFormulaToMRF, MonotoneRealFormula.leaves, SliceFormula.leaves]
        rw [ihl.1, ihr.1]; ring, fun x => ?_⟩
      dsimp only [sliceFormulaToMRF, MonotoneRealFormula.eval, SliceFormula.eval]
      rw [ihl.2 x, ihr.2 x]
      cases l.eval x <;> cases r.eval x <;> norm_num [boolToRat]
  | or l r ihl ihr =>
      refine ⟨by
        dsimp only [sliceFormulaToMRF, MonotoneRealFormula.leaves, SliceFormula.leaves]
        rw [ihl.1, ihr.1]; ring, fun x => ?_⟩
      dsimp only [sliceFormulaToMRF, MonotoneRealFormula.eval, SliceFormula.eval]
      rw [ihl.2 x, ihr.2 x]
      cases l.eval x <;> cases r.eval x <;> norm_num [boolToRat]

/-- **Unconditional Exponential Formula-Over-Slices (`FOS`) Lower Bound (`abnp_sliceFormula_exp_lb`):**
For every `h ≥ 2` with `N := tri h`, `M := 256 * N`, `m := M ^ 5`, and
`K := (pebIndCNF h m hh).length`, EVERY `SliceFormula K` computing `pebIndMonoFn h m` satisfies
`2 ^ (((h - 1) * Nat.log 2 M) / 4) ≤ 6 * (2 * K + 2) * φ.leaves`. -/
theorem abnp_sliceFormula_exp_lb (h : Nat) (hh : 2 ≤ h) :
    let N := tri h
    let M := 256 * N
    let m := M ^ 5
    have hm : 1 ≤ m := Nat.pow_pos (by have := tri_pos (show 1 ≤ h by omega); omega)
    let K := (pebIndCNF h m (by omega)).length
    ∀ φ : SliceFormula K,
      (∀ u : Assignment K, φ.eval u = pebIndMonoFn h m (by omega) hm u) →
      2 ^ (((h - 1) * Nat.log 2 M) / 4) ≤ 6 * (2 * K + 2) * φ.leaves := by
  intro N M m hm K φ hφ
  have hcomp := sliceFormulaToMRF_spec φ
  have hsep : ∀ u v : Assignment K,
      pebIndMonoFn h m (by omega) hm u = true →
      pebIndMonoFn h m (by omega) hm v = false →
      (sliceFormulaToMRF φ).eval v < (sliceFormulaToMRF φ).eval u := by
    intro u v hu hv
    rw [hcomp.2 u, hcomp.2 v, hφ u, hφ v, hu, hv]
    norm_num [boolToRat]
  have hlb := drnv_monotone_real_formula_size_lb h hh (sliceFormulaToMRF φ) hsep
  rw [hcomp.1] at hlb
  dsimp only [M, N]
  have heq : 6 * ((2 * K + 2) * φ.leaves) = 6 * (2 * K + 2) * φ.leaves := by ring
  omega

/-- **Recursive Wire-Separator Certificate (`SeparableMRCCert C w clamped d`):**
Directly certifies that the sub-DAG of a live `MonotoneRealCircuit n` `C` rooted at wire `w` (with
already-clamped boundary wires `clamped` satisfying `val(u, x) ≤ val(u, y)`) admits a recursive
wire-separator decomposition of real-comparison depth at most `d`. Generalizes both bounded-depth
`MonotoneRealCircuit`s (`sep_split` unused), `MonotoneRealFormula`s / `SliceFormula`s (centroid
`sep_split`), and `w`-balanced-separator `MRC` DAGs. -/
inductive SeparableMRCCert {n : Nat} (C : MonotoneRealCircuit n) :
    MRCWire n → List Nat → Nat → Type where
  | leafConst (c : ℚ) (clamped : List Nat) (d : Nat) :
      SeparableMRCCert C (.const c) clamped d
  | leafVar (v : Fin n) (clamped : List Nat) (d : Nat) :
      SeparableMRCCert C (.var v) clamped d
  | leafClamped (idx : Nat) (clamped : List Nat) (hmem : idx ∈ clamped) (d : Nat) :
      SeparableMRCCert C (.gate idx) clamped d
  | stepUnary (idx : Nat) (hi : idx < C.gates.length) (f : ℚ → ℚ)
      (hmono : ∀ a b : ℚ, a ≤ b → f a ≤ f b) (w₀ : MRCWire n)
      (heq : C.gates[idx]'hi = .unary f hmono w₀) (clamped : List Nat) (d : Nat)
      (sub : SeparableMRCCert C w₀ clamped d) :
      SeparableMRCCert C (.gate idx) clamped d
  | stepBinary (idx : Nat) (hi : idx < C.gates.length) (g : ℚ → ℚ → ℚ)
      (hmono : ∀ a a' b b' : ℚ, a ≤ a' → b ≤ b' → g a b ≤ g a' b') (wL wR : MRCWire n)
      (heq : C.gates[idx]'hi = .binary g hmono wL wR) (clamped : List Nat) (d : Nat)
      (subL : SeparableMRCCert C wL clamped d)
      (subR : SeparableMRCCert C wR clamped d) :
      SeparableMRCCert C (.gate idx) clamped (d + 1)
  | sepSplit (w : MRCWire n) (piv : Nat) (hpiv : piv < C.gates.length) (clamped : List Nat) (d : Nat)
      (below : SeparableMRCCert C (.gate piv) clamped d)
      (above : SeparableMRCCert C w (piv :: clamped) d) :
      SeparableMRCCert C w clamped (d + 1)

/-- Compile any `SeparableMRCCert C w clamped d` into a `RealCommProto` of depth `≤ d`. -/
def separableCertToRealKW {n : Nat} (hn : 0 < n) (C : MonotoneRealCircuit n) :
    {w : MRCWire n} → {clamped : List Nat} → {d : Nat} →
    SeparableMRCCert C w clamped d → RealCommProto (Assignment n) (Assignment n) (Fin n)
  | _, _, _, .leafConst _ _ _ => .leaf ⟨0, hn⟩
  | _, _, _, .leafVar v _ _ => .leaf v
  | _, _, _, .leafClamped _ _ _ _ => .leaf ⟨0, hn⟩
  | _, _, _, .stepUnary _ _ _ _ _ _ _ _ sub => separableCertToRealKW hn C sub
  | _, _, _, .stepBinary _ _ _ _ wL _ _ _ _ subL subR =>
      .cmp (fun x => -(wL.eval x (evalMRCGates x C.gates [])))
           (fun y => -(wL.eval y (evalMRCGates y C.gates [])))
           (separableCertToRealKW hn C subL)
           (separableCertToRealKW hn C subR)
  | _, _, _, .sepSplit _ piv _ _ _ below above =>
      .cmp (fun x => -((MRCWire.gate piv).eval x (evalMRCGates x C.gates [])))
           (fun y => -((MRCWire.gate piv).eval y (evalMRCGates y C.gates [])))
           (separableCertToRealKW hn C below)
           (separableCertToRealKW hn C above)

private theorem evalMRCGates_getD_at_local {n : Nat} (x : Assignment n) (gs : List (MRCGate n))
    {i : Nat} (hi : i < gs.length) :
    (evalMRCGates x gs []).getD i 0 =
      (gs[i]'hi).eval x (evalMRCGates x (gs.take i) []) := by
  have hsplit : gs = gs.take i ++ (gs[i]'hi :: gs.drop (i + 1)) := by
    have h1 := (List.take_append_drop i gs).symm
    have h2 : gs.drop i = gs[i]'hi :: gs.drop (i + 1) := List.drop_eq_getElem_cons hi
    rw [h2] at h1; exact h1
  conv_lhs => rw [hsplit]
  rw [evalMRCGates_append]
  dsimp only [evalMRCGates]
  have hlen : (evalMRCGates x (gs.take i) []).length = i := by
    rw [evalMRCGates_length, List.length_nil, Nat.zero_add, List.length_take]; omega
  have hi' : i < (evalMRCGates x (gs.take i) [] ++
      [(gs[i]'hi).eval x (evalMRCGates x (gs.take i) [])]).length := by
    rw [List.length_append, List.length_singleton, hlen]; omega
  rw [evalMRCGates_prefix_getD _ _ _ hi']
  simp only [List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by omega : (evalMRCGates x (gs.take i) []).length ≤ i),
    hlen, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

private theorem mrcWire_eval_take_local {n : Nat} (x : Assignment n) (gs : List (MRCGate n))
    {k : Nat} (hk : k ≤ gs.length) {w : MRCWire n} (hw : w.valid k = true) :
    w.eval x (evalMRCGates x (gs.take k) []) = w.eval x (evalMRCGates x gs []) := by
  have hsplit : gs = gs.take k ++ gs.drop k := (List.take_append_drop k gs).symm
  have hlen : (gs.take k).length = k := by rw [List.length_take]; omega
  conv_rhs => rw [hsplit]
  exact (PNP.PudlakRealMonotoneCore.MRCWire.eval_append x (gs.take k) (gs.drop k)
    (hlen.symm ▸ hw)).symm

private theorem separableCertToRealKW_spec {n : Nat} (hn : 0 < n) (C : MonotoneRealCircuit n)
    (hwf : C.WellFormed) :
    ∀ {w : MRCWire n} {clamped : List Nat} {d : Nat} (cert : SeparableMRCCert C w clamped d),
      (separableCertToRealKW hn C cert).depth ≤ d ∧
      ∀ (x y : Assignment n),
        (∀ idx ∈ clamped,
          (MRCWire.gate idx).eval x (evalMRCGates x C.gates []) ≤
          (MRCWire.gate idx).eval y (evalMRCGates y C.gates [])) →
        w.eval y (evalMRCGates y C.gates []) < w.eval x (evalMRCGates x C.gates []) →
        let i := (separableCertToRealKW hn C cert).eval x y
        x i = true ∧ y i = false := by
  intro w clamped d cert
  induction cert with
  | leafConst c _ _ =>
      exact ⟨Nat.zero_le _, fun _ _ _ hlt => False.elim (lt_irrefl c hlt)⟩
  | leafVar v _ _ =>
      refine ⟨Nat.zero_le _, fun x y _ hlt => ?_⟩
      dsimp only [MRCWire.eval, separableCertToRealKW, RealCommProto.eval] at hlt ⊢
      cases hxv : x v <;> cases hyv : y v <;> simp [hxv, hyv, boolToRat] at hlt ⊢
      norm_num at hlt
  | leafClamped idx _ hmem _ =>
      refine ⟨Nat.zero_le _, fun x y hcl hlt => ?_⟩
      exact False.elim (not_lt_of_ge (hcl idx hmem) hlt)
  | stepUnary idx hi f hmono w₀ heq clamped d sub ih =>
      refine ⟨ih.1, fun x y hcl hlt => ih.2 x y hcl ?_⟩
      have hgv := hwf.2 idx hi
      rw [heq] at hgv
      dsimp only [MRCWire.eval] at hlt
      rw [evalMRCGates_getD_at_local x C.gates hi, evalMRCGates_getD_at_local y C.gates hi, heq] at hlt
      dsimp only [MRCGate.eval] at hlt
      rw [mrcWire_eval_take_local x C.gates (le_of_lt hi) hgv,
        mrcWire_eval_take_local y C.gates (le_of_lt hi) hgv] at hlt
      by_contra hnot
      exact not_lt_of_ge (hmono _ _ (le_of_not_gt hnot)) hlt
  | stepBinary idx hi g hmono wL wR heq clamped d subL subR ihL ihR =>
      refine ⟨Nat.succ_le_succ (Nat.max_le.mpr ⟨ihL.1, ihR.1⟩), fun x y hcl hlt => ?_⟩
      have hgv := hwf.2 idx hi
      rw [heq] at hgv
      have hgv' := Bool.and_eq_true _ _ |>.mp hgv
      dsimp only [MRCWire.eval] at hlt
      rw [evalMRCGates_getD_at_local x C.gates hi, evalMRCGates_getD_at_local y C.gates hi, heq] at hlt
      dsimp only [MRCGate.eval] at hlt
      rw [mrcWire_eval_take_local x C.gates (le_of_lt hi) hgv'.1,
        mrcWire_eval_take_local x C.gates (le_of_lt hi) hgv'.2,
        mrcWire_eval_take_local y C.gates (le_of_lt hi) hgv'.1,
        mrcWire_eval_take_local y C.gates (le_of_lt hi) hgv'.2] at hlt
      dsimp only [separableCertToRealKW, RealCommProto.eval]
      by_cases hcmp : -(wL.eval y (evalMRCGates y C.gates [])) ≤
          -(wL.eval x (evalMRCGates x C.gates []))
      · simp only [hcmp, ↓reduceIte]
        have hwL_le : wL.eval x (evalMRCGates x C.gates []) ≤ wL.eval y (evalMRCGates y C.gates []) :=
          neg_le_neg_iff.mp hcmp
        have hwR_lt : wR.eval y (evalMRCGates y C.gates []) < wR.eval x (evalMRCGates x C.gates []) := by
          by_contra hnot
          exact not_lt_of_ge (hmono _ _ _ _ hwL_le (le_of_not_gt hnot)) hlt
        exact ihR.2 x y hcl hwR_lt
      · simp only [hcmp, ↓reduceIte]
        have hwL_lt : wL.eval y (evalMRCGates y C.gates []) < wL.eval x (evalMRCGates x C.gates []) :=
          lt_of_not_ge (fun h => hcmp (neg_le_neg_iff.mpr h))
        exact ihL.2 x y hcl hwL_lt
  | sepSplit w piv hpiv clamped d below above ihBelow ihAbove =>
      refine ⟨Nat.succ_le_succ (Nat.max_le.mpr ⟨ihBelow.1, ihAbove.1⟩), fun x y hcl hlt => ?_⟩
      dsimp only [separableCertToRealKW, RealCommProto.eval]
      by_cases hcmp : -((MRCWire.gate piv).eval y (evalMRCGates y C.gates [])) ≤
          -((MRCWire.gate piv).eval x (evalMRCGates x C.gates []))
      · simp only [hcmp, ↓reduceIte]
        have hpiv_le : (MRCWire.gate piv).eval x (evalMRCGates x C.gates []) ≤
            (MRCWire.gate piv).eval y (evalMRCGates y C.gates []) := neg_le_neg_iff.mp hcmp
        refine ihAbove.2 x y (fun idx hidx => ?_) hlt
        rcases List.mem_cons.mp hidx with rfl | hrest
        · exact hpiv_le
        · exact hcl idx hrest
      · simp only [hcmp, ↓reduceIte]
        have hpiv_lt : (MRCWire.gate piv).eval y (evalMRCGates y C.gates []) <
            (MRCWire.gate piv).eval x (evalMRCGates x C.gates []) :=
          lt_of_not_ge (fun h => hcmp (neg_le_neg_iff.mpr h))
        exact ihBelow.2 x y hcl hpiv_lt

/-- **Separable `MRC` to Real-KW Protocol Compilation (`separableMRC_to_realComm_kw`):**
Every well-formed `MonotoneRealCircuit n` (`0 < n`) equipped with a `SeparableMRCCert` of depth `d`
strictly separating `(U, V)` yields a `RealCommProto` of depth `≤ d` solving `KW_m(U, V)`. -/
theorem separableMRC_to_realComm_kw {n d : Nat} (hn : 0 < n) (C : MonotoneRealCircuit n)
    (hwf : C.WellFormed) (cert : SeparableMRCCert C C.output [] d)
    (U V : Assignment n → Prop) (hsep : ∀ x y, U x → V y → C.eval y < C.eval x) :
    ∃ P : RealCommProto (Assignment n) (Assignment n) (Fin n),
      P.depth ≤ d ∧
      ∀ x y, U x → V y → x (P.eval x y) = true ∧ y (P.eval x y) = false := by
  have hsp := separableCertToRealKW_spec hn C hwf cert
  refine ⟨separableCertToRealKW hn C cert, hsp.1, fun x y hx hy =>
    hsp.2 x y (fun _ hm => False.elim (List.not_mem_nil hm)) (hsep x y hx hy)⟩

/-- **Unconditional Separable-`MRC` Separator-Depth Lower Bound (`abnp_separable_mrc_lb`):**
For every `h ≥ 2` with `N := tri h`, `M := 256 * N`, `m := M ^ 5`, and
`K := (pebIndCNF h m hh).length`, EVERY well-formed `MonotoneRealCircuit K` separating
`pebIndMonoFn h m` with a recursive wire-separator certificate of depth `d` satisfies
`(h - 1) * Nat.log 2 M ≤ 2 * d` (i.e. `d = Ω(h * log h)`). Consequently, any balanced-separator
`MRC` family whose size `S` and separator width `w` yield `d ≤ 3 * w * (Nat.log 2 S + 1)` requires
exponential size `S = 2 ^ Ω(h * log h / w)`. -/
theorem abnp_separable_mrc_lb (h : Nat) (hh : 2 ≤ h) :
    let N := tri h
    let M := 256 * N
    let m := M ^ 5
    have hm : 1 ≤ m := Nat.pow_pos (by have := tri_pos (show 1 ≤ h by omega); omega)
    let K := (pebIndCNF h m (by omega)).length
    ∀ (C : MonotoneRealCircuit K) (_hwf : C.WellFormed) (d : Nat)
      (_cert : SeparableMRCCert C C.output [] d),
      (∀ u v : Assignment K,
        pebIndMonoFn h m (by omega) hm u = true →
        pebIndMonoFn h m (by omega) hm v = false →
        C.eval v < C.eval u) →
      (h - 1) * Nat.log 2 M ≤ 2 * d := by
  intro N M m hm K C hwf d cert hsep
  have hKpos : 0 < K := List.length_pos_of_mem (indSinkClause_mem h m (by omega) ⟨0, hm⟩)
  obtain ⟨P, hPdep, hPsol⟩ := separableMRC_to_realComm_kw hKpos C hwf cert
    (fun u => pebIndMonoFn h m (by omega) hm u = true)
    (fun v => pebIndMonoFn h m (by omega) hm v = false) hsep
  let dec : Fin K → PNP.PigeonholeTreeResolution.Clause N := fun i =>
    projectIndClause N m hm ((pebIndCNF h m (by omega)).get i)
  let Q := (P.mapInputs (pebIndAliceSel h m (by omega) hm) (pebIndBobSel h m (by omega) hm)).mapAns dec
  have hQdep : Q.depth ≤ d := by
    dsimp only [Q]
    rw [RealCommProto.mapAns_depth, RealCommProto.mapInputs_depth]
    exact hPdep
  have hQsol : Q.SolvesRel (liftedRel (pebPyrSearch h (by omega)) (M ^ 5)) := fun x y => by
    dsimp only [Q, liftedRel]
    rw [RealCommProto.mapAns_eval, RealCommProto.mapInputs_eval]
    have hkw := hPsol _ _ (pebIndMonoFn_alice_true h m (by omega) hm x)
      (pebIndMonoFn_bob_false h m (by omega) hm y)
    have hfc := pebIndSel_kw_falsifies_clause (by omega) hm x y _ hkw.1 hkw.2
    exact projectIndClause_spec (by omega) hm x y _ hfc.1 hfc.2
  have hN1 : 1 ≤ N := tri_pos (by omega)
  obtain ⟨T, hTsol, hmul, _⟩ := realComm_query_to_comm_lifting hN1 (Nat.le_refl M) Q hQsol
  have hTlb : h - 1 ≤ dtDepth T := pebPyrCNF_queryDT_depth_lb h hh T hTsol
  exact le_trans (Nat.mul_le_mul_right _ hTlb) (le_trans hmul (Nat.mul_le_mul_left 2 hQdep))

/-- Explicit scope-boundary witness: records the exact dichotomy proved in Sections 1–2 —
every `k`-slice function has an `O(n)` `MonotoneRealCircuit` and `O(n)` `MonotoneRealFormula`,
while `SliceFormula` (`FOS`) and `SeparableMRCCert` face unconditional exponential lower bounds on
`pebIndMonoFn` (with unrestricted general `MonotoneRealCircuit` superpolynomial lower bounds beyond
Pudlák's `2 ^ Ω(n^{1/8})` bound and general non-slice secret-sharing lower bounds remaining strictly
open). -/
theorem slice_ub_vs_separable_mrc_and_fos_exp_lb :
    (∀ (n k : Nat) (f : Assignment n → Bool), IsSliceFn f k →
      (sliceFnToMRC f k).WellFormed ∧ (sliceFnToMRC f k).size = 2 * n + 1 ∧
      ∀ x, (sliceFnToMRC f k).eval x = boolToRat (f x)) ∧
    (type_of% @abnp_sliceFormula_exp_lb) ∧
    (type_of% @abnp_separable_mrc_lb) :=
  ⟨fun _ _ _ h => sliceFnToMRC_spec h, @abnp_sliceFormula_exp_lb, @abnp_separable_mrc_lb⟩

/-! ## Section 3: Unconditional Peano-Free Core Atlas & Cross-Module Bridges -/

/-- **Unconditional Peano-Free Core Atlas (`kw93_beimelWeinreb_abnp22_unconditional_atlas`):**
Unites ALL five new modules (`KarchmerWigderson93ModPBPDetCore`, `KarchmerWigderson93SpanModPLCore`,
`KarchmerWigderson93NeciporukEDLowerBound`, `BeimelWeinreb05DistinctCharMSPSepCore`, and Sections
1–2 of this module) with all Peano-free live repository bridges (`PudlakSgallSpanProgramCore`,
`Gal01SpanSizeCharCore`, `MonotoneSpanProgramsGal01Atlas`, `StronglyExpMonotoneSpanAtlas`,
`PudlakRealMonotoneCore`, `DRNVRealCommRoundLifting`, `BBR94Mod6DegreeUpperBound`,
`AlgebraicNaturalProofsBarrier`, and `NaturalProofsBarrier`) with **ZERO** `Consistent Peano`
hypothesis! -/
theorem kw93_beimelWeinreb_abnp22_unconditional_atlas :
    -- Pillar I: KW93 `SP_{𝔽_p}(poly) = Mod_p L / poly`, `SL / poly ⊆ Mod_p L / poly`, det
    ((∀ (p : Nat) [Fact p.Prime] (F : (n : Nat) → Assignment n → Bool),
        InSPPoly p F ↔ InModPLPoly p F) ∧
     (∀ (p : Nat) [Fact p.Prime] (F : (n : Nat) → Assignment n → Bool),
        InSLPoly F → InSPPoly p F ∧ InModPLPoly p F) ∧
     (type_of% @detModPBP_spec)) ∧
    -- Pillar II: KW93 Nečiporuk `Ω(n^{3/2} / log n)` over finite fields + `[Fintype F]` necessity
    ((∀ (F : Type) [Field F] [Fintype F] (r : Nat),
        8 * (Nat.log 2 (Fintype.card F) + 1) ≤ r →
        (PNP.KarchmerWigderson93NeciporukEDLowerBound.edBalancedVars r) ^ 3 ≤
          64 * (Nat.log 2 (Fintype.card F) + 1) *
            (Nat.log 2 (PNP.KarchmerWigderson93NeciporukEDLowerBound.edBalancedVars r)) ^ 2 *
            (minSPSize F (PNP.KarchmerWigderson93NeciporukEDLowerBound.edBalancedFn r)) ^ 2 ∧
        minSPSize F (PNP.KarchmerWigderson93NeciporukEDLowerBound.edBalancedFn r) ≤
          4 * (PNP.KarchmerWigderson93NeciporukEDLowerBound.edBalancedVars r) ^ 2) ∧
     Infinite (Submodule ℚ (Fin 2 → ℚ))) ∧
    -- Pillar III: Beimel–Weinreb distinct-prime & all-field `mSP` sep + `QuasiLinearSS ⊋ LSSS`
    ((type_of% @algebraicGapWitness_of_not_nsRefutation) ∧
     (type_of% @beimel_weinreb_distinct_prime_msp_separation) ∧
     (type_of% @beimel_weinreb_nc2_all_field_msp_separation) ∧
     (type_of% @beimel_ishai_quasiLinear_vs_lsss_separation)) ∧
    -- Pillar IV: Rosenbloom `O(n)` slice `MRC` UB vs `FOS` & separable-`MRC` LBs + `GeneralSS`
    ((type_of% @slice_ub_vs_separable_mrc_and_fos_exp_lb) ∧
     (type_of% @lsss_to_generalSS) ∧
     (type_of% @quasiLinearSS_to_generalSS)) ∧
    -- Pillar V: Live Repository Bridges (Pudlák–Sgall, Gál, Pitassi–Robere, CP, dRNV, BBR94, RR97)
    ((type_of% @sp_rejects_iff_dual) ∧
     (type_of% @gal01_msp_size_char) ∧
     (type_of% @monotone_span_programs_gal01_atlas) ∧
     (type_of% @pitassi_robere_atlas) ∧
     (type_of% @cp_extracts_monotone_real_interpolant) ∧
     (type_of% @drnv_monotone_real_depth_lb) ∧
     (type_of% @primePow_vs_mod6_strict_degree_separation) ∧
     (type_of% @razborov_rudich_natural_proofs_barrier) ∧
     (type_of% @five_barriers_p_vs_np_and_vp_synthesis)) ∧
    -- Pillar VI: Five `Classical.choice`-free + two live-type `decide` witnesses across all five modules
    ((type_of% @complete4Vertex_dag_parity_choiceFree_witness) ∧
     (type_of% @complete4Vertex_mod2BP_to_sp_witness) ∧
     (type_of% @finite_grassmannian_counts_witness) ∧
     (type_of% @ed3_subfunctions_and_lb_witness) ∧
     (type_of% @u24_threshold_f3_vs_f2_witness) ∧
     (type_of% @fano_f2_vs_f3_coalition_witness) ∧
     (type_of% @rosenbloom_slice4_2_mrc_witness)) :=
  ⟨⟨fun p _ F => sp_poly_iff_modPL_poly p F,
    fun p _ F hSL => sl_poly_subset_modPL_poly p F hSL,
    @detModPBP_spec⟩,
   ⟨fun F _ _ r hr => kw93_ed_minSPSize_sandwich F r hr, infinite_submodules_rat_fin2⟩,
   ⟨@algebraicGapWitness_of_not_nsRefutation,
    @beimel_weinreb_distinct_prime_msp_separation,
    @beimel_weinreb_nc2_all_field_msp_separation,
    @beimel_ishai_quasiLinear_vs_lsss_separation⟩,
   ⟨@slice_ub_vs_separable_mrc_and_fos_exp_lb,
    @lsss_to_generalSS,
    @quasiLinearSS_to_generalSS⟩,
   ⟨@sp_rejects_iff_dual,
    @gal01_msp_size_char,
    @monotone_span_programs_gal01_atlas,
    @pitassi_robere_atlas,
    @cp_extracts_monotone_real_interpolant,
    @drnv_monotone_real_depth_lb,
    @primePow_vs_mod6_strict_degree_separation,
    @razborov_rudich_natural_proofs_barrier,
    @five_barriers_p_vs_np_and_vp_synthesis⟩,
   ⟨@complete4Vertex_dag_parity_choiceFree_witness,
     @complete4Vertex_mod2BP_to_sp_witness,
    @finite_grassmannian_counts_witness,
    @ed3_subfunctions_and_lb_witness,
    @u24_threshold_f3_vs_f2_witness,
    @fano_f2_vs_f3_coalition_witness,
    @rosenbloom_slice4_2_mrc_witness⟩⟩

/-! ## Section 4: Isolated `GrandBarrierSynthesis` Bridge & Final Grand Capstone -/

/-- **Isolated `GrandBarrierSynthesis` Bridge (`grandBarrierSynthesis_span_mrc_bridge`):**
Connects the Peano-free unconditional span-program / distinct-characteristic / secret-sharing /
separable-MRC atlas directly to `PNP.GrandBarrierSynthesis` (explicitly isolating the
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` assumption strictly to this bridge
and the final Grand Capstone). -/
theorem grandBarrierSynthesis_span_mrc_bridge
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (type_of% @kw93_beimelWeinreb_abnp22_unconditional_atlas) ∧
    (type_of% PNP.GrandBarrierSynthesis.unconditional_proved_separations_and_conservativity_panorama) ∧
    (type_of% PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis) :=
  ⟨@kw93_beimelWeinreb_abnp22_unconditional_atlas,
   PNP.GrandBarrierSynthesis.unconditional_proved_separations_and_conservativity_panorama,
   PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

/-- **Final Grand Capstone (`kw93_bw05_abnp22_grand_capstone`):**
Master unification of Karchmer–Wigderson (1993) `SP_{𝔽_p}(poly) = Mod_p L / poly` & Nečiporuk
`Ω(n^{3/2} / log n)`, Beimel–Weinreb (2003/2005) distinct-prime & `Mod_2 L ∧ Mod_3 L` all-field
`mSP` separations, Beimel–Ishai (2005) `QuasiLinearSS ⊋ LSSS`, Rosenbloom (1997) `O(n)` slice
`MRC` upper bounds vs. Applebaum–Beimel–Nir–Peter–Pitassi (2022/2026) `FOS` & separable-`MRC`
exponential lower bounds, and the full `GrandBarrierSynthesis` barrier panorama. -/
theorem kw93_bw05_abnp22_grand_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (type_of% grandBarrierSynthesis_span_mrc_bridge) :=
  grandBarrierSynthesis_span_mrc_bridge

end PNP.ABNP22SecretSharingMonotoneRealBridge
