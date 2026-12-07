/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.QueryTFNPAndProofDualityCore
import PNP.GKRSMonotoneCircuitFromTFNP
import PNP.BCEIPBlackBoxTFNPSeparations
import PNP.BIKPPAllPrimeAlgebraicIncomparability
import PNP.ModularCountingPrinciplesCore
import PNP.PigeonholeVariantsAndTFNPAtlas
import PNP.MonotoneDepthConnectivityAtlas
import PNP.MonotoneNCHierarchySeparations

/-!
# GKRS Black-Box `TFNP^{dt}` Separations, Monotone Span Programs, & Monotone Landscape

This module establishes the unconditional black-box `TFNP^{dt}` separations, explicit
`NS_{𝔽_2}`-vs-`DAGRes` Tseitin separation, exact `NS_{𝔽_p}` → Monotone Span Program
(`mSP_{𝔽_p}`) compiler, exponential `mSP_{𝔽_2}`-vs-`mP` separation, and monotone complexity
landscape corollaries of Göös–Kamath–Robere–Sokolov (*ITCS* 2019) and
Beame–Cook–Edmonds–Impagliazzo–Pitassi (*JCSS* 1998):

1. **Unconditional Black-Box `TFNP^{dt}` Separations (`Section 1`):**
   - `fp_strict_subset_pls`, `fp_strict_subset_ppad`, `fp_strict_subset_ppa`,
     `fp_strict_subset_ppp`: strict inclusion of `FP^{dt}` inside `PLS^{dt}`, `PPAD^{dt}`,
     `PPA^{dt}`, and `PPP^{dt}`.
   - `gkrs_blackbox_tfnp_separations`: unifies `PLS^{dt} ⊈ PPA_p^{dt}` (via `pyrSearchProblem`),
     `PPA_p^{dt} ⋈ PPA_q^{dt}` for distinct primes `p ≠ q` (linked with
     `BIKPPAllPrimeAlgebraicIncomparability` and `ModularCountingPrinciplesCore`),
     `PPA^{dt} ⊈ PLS^{dt}`, `PPP^{dt} ⊈ PPA^{dt}` / `PPP^{dt} ⊈ PPA_p^{dt}` (linked with
     `PigeonholeVariantsAndTFNPAtlas`), and strict mutual incomparability
     **`PLS^{dt} ⋈ PPA^{dt}`** (alongside `PLS^{dt} ⋈ {PPAD^{dt}, PPADS^{dt}, PPP^{dt}}` and
     `PPA^{dt} ⋈ PPP^{dt}`).

2. **Explicit `O(1)`-Degree `NS_{𝔽_2}` Refutation & `PPA^{dt}` Reduction for `gridTseitinCNF`
   (`Section 2`):**
   - `parityClausesAux_evalHom_sum` & `tseitinCNF_evalHom_sum`: proves that in every
     commutative `ZMod 2`-algebra `S`, summing `clauseToCircuit (ZMod 2) c` over all clauses of
     `tseitinCNF G charge` cancels every edge identically (`x_e + x_e = 0`) and equals `1`
     whenever `totalCharge G charge = true` — requiring zero Boolean axioms (`boolPolys = 0`)
     and constant unit multipliers (`axPolys = 1`).
   - `gridTseitin_ns_f2_proof`: explicit `NSProof (ZMod 2) (cnfToPolySystem (ZMod 2) (gridTseitinCNF g hg))`
     of degree `≤ 8` (`gridTseitin_ns_f2_degree_le_8`).
   - `gridTseitin_ppa_vs_pls_gap`: `Search(gridTseitinCNF g hg)` admits a constant-depth
     `DTReduction 8 0` to `Mod_2-Count` and `DTReduction 9 0` to `Lonely` (`PPA^{dt}`), whereas
     every `DAGResProof` requires width `≥ g ^ 3 / 9` and size `≥ 2 ^ (g ^ 2 / 4096)`.

3. **Monotone Span Programs (`MonotoneSpanProgram`), `NS_{𝔽_p}` → `mSP_{𝔽_p}` Compiler, &
   Exponential `mSP_{𝔽_2}` vs. `mP` Separation (`Section 3`):**
   - `MonotoneSpanProgram R n`, `mspAccepts`, `mspEvalBool`, `mspAccepts_monotone`, and the
     dual-vector rejection criterion `mspRejects_of_dual`.
   - `ns_to_monotoneSpanProgram`: compiles any `π : NSProof (ZMod p) (cnfToPolySystem (ZMod p) F)`
     (`2 ≤ p`, `1 ≤ m`) into a `MonotoneSpanProgram (ZMod p) (liftedInputLen F m)` of row count
     `≤ (nsExpandedTerms π).length * m ^ π.degree` separating `gkrsYesSet F m` from
     `gkrsNoSet F m`.
   - `monotoneCircuit_exp_lb_separatesGKRS`: extends GGKS resolution-width lifting to every
     well-formed `MonotoneCircuit` satisfying `SeparatesGKRS F (M ^ 5) C.eval`.
   - `liftedTseitin_msp_poly_vs_monotoneCircuit_exp`: explicit total monotone Boolean function
     `f_g := mspEvalBool P_g` computed exactly by a polynomial-size `MonotoneSpanProgram (ZMod 2)`
     (`P_g.rows ≤ (gridTseitinCNF g hg2).length * m ^ 8`) while every well-formed `MonotoneCircuit`
     computing `f_g` (or separating `gkrsYesSet` from `gkrsNoSet`) requires exponential size
     `M ^ d < 4 * (3 * C.size + 1)` and `2 ^ (d * Nat.log 2 M) < 4 * (3 * C.size + 1)`.

4. **Monotone Complexity Landscape Corollaries (`Section 4`):**
   - `gkrs_monotone_landscape_corollaries`: synthesizes `mNC¹ ⊊ mP` via `pyrGenPolyFamily`
     contrasted with `STCONN ∈ mNL ⊆ mNC² \ mNC¹`, `mP ⊆ mRealP` and `CP` → `mRealP` alongside
     exponential `CP` lower bounds, and the unified 4-row GKRS correspondence table uniting
     `mNC¹`/`TreeRes`/`FP^{dt}`, `mP`/`DAGRes`/`PLS^{dt}`, `mRealP`/`CP`, and
     `mSP_{𝔽_p}`/`NS_{𝔽_p}`/`PPA_p^{dt}`.

## Prior Art & Attribution

- Builds directly on `PNP.QueryTFNPAndProofDualityCore`, `PNP.GKRSMonotoneCircuitFromTFNP`,
  `PNP.BCEIPBlackBoxTFNPSeparations`, `PNP.BIKPPAllPrimeAlgebraicIncomparability`,
  `PNP.ModularCountingPrinciplesCore`, `PNP.PigeonholeVariantsAndTFNPAtlas`,
  `PNP.MonotoneDepthConnectivityAtlas`, and `PNP.MonotoneNCHierarchySeparations`.

## References

- Mika Göös, Pritish Kamath, Robert Robere, and Dmitry Sokolov (2019), *Adventures in Monotone
  Complexity and TFNP*, Proc. 10th ITCS, LIPIcs vol. 124, Art. 38, pp. 38:1–38:19,
  `doi:10.4230/LIPIcs.ITCS.2019.38`.
- Paul Beame, Stephen Cook, Jeff Edmonds, Russell Impagliazzo, and Toniann Pitassi (1998), *The
  Relative Complexity of NP Search Problems*, J. Comput. System Sci. 57(1):3–19.
- Mauricio Karchmer and Avi Wigderson (1993), *On span programs*, Proc. 8th IEEE Structure in
  Complexity Theory, pp. 102–111.
- Robert Robere, Toniann Pitassi, Benjamin Rossman, and Stephen A. Cook (2016), *Exponential
  lower bounds for monotone span programs*, Proc. 57th IEEE FOCS, pp. 406–415.
-/

set_option maxHeartbeats 1600000
set_option autoImplicit false

namespace PNP.GKRSTFNPBlackBoxAndMonotoneSeps

open PNP.FiniteSearch
open PNP.AlekhnovichRazborovExpanderPC (PIncomparable)
open PNP.AlgebraicProofCore (algNSCNFSystem pcCNFSystem pcrCNFSystem)
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation
open PNP.IdealProofSystem
open PNP.PolynomialCalculusPHP
open PNP.QueryTFNP
open PNP.QueryTFNPBridge
open PNP.BCEIPTFNP
open PNP.BIKPPAllPrimeAlgebraicIncomparability
open PNP.ModularCountingPrinciplesCore
open PNP.PigeonholeVariantsAndTFNPAtlas
open PNP.MonotoneKWAndRazborovBarrier
open PNP.PudlakRealMonotoneCore
open PNP.RectangleDAGCore
open PNP.TreeCPDensityCore
open PNP.GGKSResolutionLifting
open PNP.MonotoneCircuitFromResolutionLB
open PNP.MonotoneNCHierarchyCore
open PNP.MonotoneNCHierarchySeparations
open PNP.STConnMonotoneKWGameCore
open PNP.STConnMonotoneDepthLowerBound
open PNP.MonotoneDepthConnectivityAtlas
open PNP.GKRSQueryTFNPDuality
open PNP.GKRSMonotoneCircuitFromTFNP

/-! ## Section 1: Unconditional Black-Box `TFNP^{dt}` Separations -/

/-- `sodProblem ∉ FP^{dt}`: otherwise `FP^{dt} ⊆ PPAD^{dt}` would place `sodProblem` in `PPAD^{dt}`,
contradicting `sod_not_in_ppad`. -/
theorem sod_not_in_fp : ¬ InFP sodProblem :=
  fun h => sod_not_in_ppad (fp_dt_subset_pls_cap_ppad h).2

/-- `endOfLineProblem ∉ FP^{dt}`: otherwise `FP^{dt} ⊆ PLS^{dt}` would contradict
`endOfLine_not_in_pls`. -/
theorem endOfLine_not_in_fp : ¬ InFP endOfLineProblem :=
  fun h => endOfLine_not_in_pls (fp_dt_subset_pls_cap_ppad h).1

/-- `lonelyProblem ∉ FP^{dt}`: otherwise `FP^{dt} ⊆ PLS^{dt}` would contradict
`lonely_not_in_pls`. -/
theorem lonely_not_in_fp : ¬ InFP lonelyProblem :=
  fun h => lonely_not_in_pls (fp_dt_subset_pls_cap_ppad h).1

/-- `pigeonProblem ∉ FP^{dt}`: otherwise `FP^{dt} ⊆ PLS^{dt}` would contradict
`pigeon_not_in_pls`. -/
theorem pigeon_not_in_fp : ¬ InFP pigeonProblem :=
  fun h => pigeon_not_in_pls (fp_dt_subset_pls_cap_ppad h).1

/-- Strict inclusion `FP^{dt} ⊊ PLS^{dt}` witnessed by `sodProblem`. -/
theorem fp_strict_subset_pls : QueryClassStrictSubset InFP InPLS :=
  ⟨fun _ hF => (fp_dt_subset_pls_cap_ppad hF).1,
   ⟨sodProblem, sod_in_pls, sod_not_in_fp⟩⟩

/-- Strict inclusion `FP^{dt} ⊊ PPAD^{dt}` witnessed by `endOfLineProblem`. -/
theorem fp_strict_subset_ppad : QueryClassStrictSubset InFP InPPAD :=
  ⟨fun _ hF => (fp_dt_subset_pls_cap_ppad hF).2,
   ⟨endOfLineProblem, endOfLine_in_ppad, endOfLine_not_in_fp⟩⟩

/-- Strict inclusion `FP^{dt} ⊊ PPA^{dt}` witnessed by `lonelyProblem`. -/
theorem fp_strict_subset_ppa : QueryClassStrictSubset InFP InPPA :=
  ⟨fun _ hF => (ppad_dt_subset_ppa_cap_ppp (fp_dt_subset_pls_cap_ppad hF).2).1,
   ⟨lonelyProblem, lonely_in_ppa, lonely_not_in_fp⟩⟩

/-- Strict inclusion `FP^{dt} ⊊ PPP^{dt}` witnessed by `pigeonProblem`. -/
theorem fp_strict_subset_ppp : QueryClassStrictSubset InFP InPPP :=
  ⟨fun _ hF => (ppad_dt_subset_ppa_cap_ppp (fp_dt_subset_pls_cap_ppad hF).2).2,
   ⟨pigeonProblem, pigeon_in_ppp, pigeon_not_in_fp⟩⟩

/-- Strict inclusion `PLS^{dt} ⊈ PPA_p^{dt}` for every prime `p`, witnessed by `pyrSearchProblem`. -/
theorem gkrs_pls_not_subset_ppap {p : Nat} (hp : Nat.Prime p) :
    QueryClassNotSubset InPLS (InPPAP p hp.two_le) :=
  ⟨pyrSearchProblem, pyr_in_pls, pyr_not_in_ppap hp⟩

/-- Strict inclusion `PPA^{dt} ⊈ PLS^{dt}` witnessed by `lonelyProblem`. -/
theorem gkrs_ppa_not_subset_pls : QueryClassNotSubset InPPA InPLS :=
  ⟨lonelyProblem, lonely_in_ppa, lonely_not_in_pls⟩

/-- Strict inclusion `PPP^{dt} ⊈ PPA^{dt}` witnessed by `pigeonProblem`. -/
theorem gkrs_ppp_not_subset_ppa : QueryClassNotSubset InPPP InPPA :=
  ⟨pigeonProblem, pigeon_in_ppp, pigeon_not_in_ppa⟩

/-- **GKRS Black-Box `TFNP^{dt}` Separation Atlas (`gkrs_blackbox_tfnp_separations`):**
Collects all unconditional query-`TFNP` separations and cross-prime algebraic/pigeonhole links:
1. Strict `FP^{dt}` inclusions inside `PLS^{dt}`, `PPAD^{dt}`, `PPA^{dt}`, and `PPP^{dt}`;
2. `PLS^{dt} ⊈ PPA_p^{dt}` for every prime `p` (`pyrSearchProblem`) and `PPA_p^{dt} ⋈ PPA_q^{dt}`
   for all distinct primes `p ≠ q`, paired with `all_prime_algebraic_incomparability` and
   `countCNF_algNS_poly_over_char_div_m`;
3. `PPA^{dt} ⊈ PLS^{dt}` (`lonelyProblem`) and `PPP^{dt} ⊈ PPA^{dt}` / `PPP^{dt} ⊈ PPA_p^{dt}`
   (`pigeonProblem`, paired with `pigeonhole_ns_degree_tfnp_dichotomy`);
4. Strict mutual incomparabilities `PLS^{dt} ⋈ PPA^{dt}`, `PLS^{dt} ⋈ PPAD^{dt}`,
   `PLS^{dt} ⋈ PPADS^{dt}`, `PLS^{dt} ⋈ PPP^{dt}`, and `PPA^{dt} ⋈ PPP^{dt}`. -/
theorem gkrs_blackbox_tfnp_separations :
    (QueryClassStrictSubset InFP InPLS ∧
     QueryClassStrictSubset InFP InPPAD ∧
     QueryClassStrictSubset InFP InPPA ∧
     QueryClassStrictSubset InFP InPPP) ∧
    ((∀ {p : Nat} (hp : Nat.Prime p), QueryClassNotSubset InPLS (InPPAP p hp.two_le)) ∧
     (∀ {p q : Nat} (hp : Nat.Prime p) (hq : Nat.Prime q), p ≠ q →
       QueryClassIncomparable (InPPAP p hp.two_le) (InPPAP q hq.two_le)) ∧
     (∀ {p q : Nat} [Fact p.Prime] [Fact q.Prime], p ≠ q →
       PIncomparable (algNSCNFSystem (ZMod p)) (algNSCNFSystem (ZMod q)) ∧
       PIncomparable (PNP.AlgebraicProofCore.pcCNFSystem (ZMod p))
         (PNP.AlgebraicProofCore.pcCNFSystem (ZMod q)) ∧
       PIncomparable (pcrCNFSystem (ZMod p)) (pcrCNFSystem (ZMod q)))) ∧
    (QueryClassNotSubset InPPA InPLS ∧
     QueryClassNotSubset InPPP InPPA ∧
     (∀ {p : Nat} (hp : Nat.Prime p), QueryClassNotSubset InPPP (InPPAP p hp.two_le))) ∧
    (QueryClassIncomparable InPLS InPPA ∧
     QueryClassIncomparable InPLS InPPAD ∧
     QueryClassIncomparable InPLS InPPADS ∧
     QueryClassIncomparable InPLS InPPP ∧
     QueryClassIncomparable InPPA InPPP ∧
     QueryClassStrictSubset InPPADCapPLS InPPAD ∧
     QueryClassStrictSubset InPPADCapPLS InPLS) :=
  ⟨⟨fp_strict_subset_pls, fp_strict_subset_ppad, fp_strict_subset_ppa, fp_strict_subset_ppp⟩,
   ⟨fun hp => gkrs_pls_not_subset_ppap hp,
    fun hp hq hne => ppap_incomparable_of_ne_prime hp hq hne,
    fun {p q} _ _ hne => all_prime_algebraic_incomparability p q hne⟩,
   ⟨gkrs_ppa_not_subset_pls, gkrs_ppp_not_subset_ppa,
    fun hp => ⟨pigeonProblem, pigeon_in_ppp, pigeon_not_in_ppap hp⟩⟩,
   ⟨pls_incomparable_ppa, pls_incomparable_ppad, pls_incomparable_ppads,
    pls_incomparable_ppp, ppa_incomparable_ppp,
    ppad_cap_pls_strict_subset_ppad, ppad_cap_pls_strict_subset_pls⟩⟩

/-! ## Section 2: Explicit `O(1)`-Degree `NS_{𝔽_2}` Refutation of `gridTseitinCNF` -/

/-- In any commutative ring `S` receiving a ring homomorphism `ι : ZMod 2 →+* S`, `1 + 1 = 0`
and hence `a + a = 0` for every `a : S`. -/
theorem char2_add_self {S : Type} [CommRing S] (ι : ZMod 2 →+* S) (a : S) : a + a = 0 := by
  have h11 : (1 : S) + 1 = 0 := by
    have h0 : ((1 : ZMod 2) + 1 : ZMod 2) = 0 := by decide
    have hmap := congrArg ι h0
    simpa [map_add, map_one, map_zero] using hmap
  calc
    a + a = ((1 : S) + 1) * a := by ring
    _ = 0 * a := by rw [h11]
    _ = 0 := zero_mul a

/-- Exact `ZMod 2`-algebra identity for `parityClausesAux`: in every commutative ring `S` with
`ι : ZMod 2 →+* S`, summing `clauseToCircuit (ZMod 2) c` over `c ∈ parityClausesAux vs target`
equals `(vs.map x).sum + (if target then 1 else 0)` identically (no Boolean axioms needed). -/
theorem parityClausesAux_evalHom_sum {S : Type} [CommRing S] (ι : ZMod 2 →+* S) {n : Nat}
    (x : Fin n → S) :
    ∀ (vs : List (Fin n)) (target : Bool),
      ((parityClausesAux vs target).map fun c => (clauseToCircuit (ZMod 2) c).evalHom ι x).sum =
        (vs.map x).sum + (if target then (1 : S) else 0)
  | [], false => by simp [parityClausesAux]
  | [], true => by simp [parityClausesAux, evalHom_clauseToCircuit]
  | v :: vs, target => by
      simp only [parityClausesAux, List.map_append, List.sum_append, List.map_map]
      have hL : ((parityClausesAux vs (!target)).map
          ((fun c => (clauseToCircuit (ZMod 2) c).evalHom ι x) ∘
            (fun c => (⟨v, false⟩ : Lit n) :: c))).sum =
          x v * ((parityClausesAux vs (!target)).map
            fun c => (clauseToCircuit (ZMod 2) c).evalHom ι x).sum := by
        have hmul : ∀ (L : CNF n),
            (L.map ((fun c => (clauseToCircuit (ZMod 2) c).evalHom ι x) ∘
              (fun c => (⟨v, false⟩ : Lit n) :: c))).sum =
            x v * (L.map fun c => (clauseToCircuit (ZMod 2) c).evalHom ι x).sum := by
          intro L
          induction L with
          | nil => simp
          | cons c cs ih =>
              simp only [List.map_cons, Function.comp_apply, List.sum_cons]
              rw [ih]
              simp only [evalHom_clauseToCircuit, List.map_cons, List.prod_cons,
                Bool.false_eq_true, ↓reduceIte]
              ring
        exact hmul _
      have hR : ((parityClausesAux vs target).map
          ((fun c => (clauseToCircuit (ZMod 2) c).evalHom ι x) ∘
            (fun c => (⟨v, true⟩ : Lit n) :: c))).sum =
          (1 - x v) * ((parityClausesAux vs target).map
            fun c => (clauseToCircuit (ZMod 2) c).evalHom ι x).sum := by
        have hmul : ∀ (L : CNF n),
            (L.map ((fun c => (clauseToCircuit (ZMod 2) c).evalHom ι x) ∘
              (fun c => (⟨v, true⟩ : Lit n) :: c))).sum =
            (1 - x v) * (L.map fun c => (clauseToCircuit (ZMod 2) c).evalHom ι x).sum := by
          intro L
          induction L with
          | nil => simp
          | cons c cs ih =>
              simp only [List.map_cons, Function.comp_apply, List.sum_cons]
              rw [ih]
              simp only [evalHom_clauseToCircuit, List.map_cons, List.prod_cons, ↓reduceIte]
              ring
        exact hmul _
      rw [hL, hR, parityClausesAux_evalHom_sum ι x vs (!target),
        parityClausesAux_evalHom_sum ι x vs target]
      have hnot : (if (!target) then (1 : S) else 0) = (if target then (1 : S) else 0) + 1 := by
        cases target
        · simp
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact (char2_add_self ι 1).symm
      rw [hnot]
      simp only [List.map_cons, List.sum_cons]
      ring

/-- Sum of `if f a then 1 else 0` over a list in a `ZMod 2`-algebra equals `if xorList f L then 1 else 0`. -/
theorem list_sum_bool_eq_xorList {S : Type} [CommRing S] (ι : ZMod 2 →+* S) {α : Type}
    (f : α → Bool) :
    ∀ L : List α,
      (L.map fun a => if f a then (1 : S) else 0).sum =
        if xorList f L then (1 : S) else 0
  | [] => by simp [xorList]
  | a :: as => by
      simp only [List.map_cons, List.sum_cons, xorList, list_sum_bool_eq_xorList ι f as]
      by_cases hfa : f a = true <;> by_cases hxs : xorList f as = true <;>
        simp [hfa, hxs, char2_add_self ι 1]

/-- Double-counting edge sum in any `ZMod 2`-algebra: summing `∑_{e ∈ incEdges G v} x e` over
all vertices `v : Fin G.numV` vanishes identically because every edge has two distinct endpoints. -/
theorem sum_incEdges_char2_zero {S : Type} [CommRing S] (ι : ZMod 2 →+* S)
    (G : TseitinGraph) (x : Fin G.numE → S) :
    ((List.finRange G.numV).map fun v => ((incEdges G v).map x).sum).sum = 0 := by
  have hfilter : ∀ (L : List (Fin G.numE)) (p : Fin G.numE → Bool),
      ((L.filter p).map x).sum = (L.map fun e => if p e then x e else 0).sum := by
    intro L p
    induction L with
    | nil => simp
    | cons e es ih =>
        dsimp only [List.filter]
        by_cases hp : p e = true <;> simp [hp, ih]
  rw [list_map_finRange_sum]
  have hinner : ∀ v : Fin G.numV,
      ((incEdges G v).map x).sum =
        ∑ e : Fin G.numE,
          if decide ((G.endpoints e).1 = v || (G.endpoints e).2 = v) then x e else 0 := by
    intro v
    dsimp only [incEdges]
    rw [hfilter, list_map_finRange_sum]
  simp_rw [hinner]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun e _ => ?_
  let u := (G.endpoints e).1
  let w := (G.endpoints e).2
  have huw : u ≠ w := G.no_self_loop e
  have hsplit : ∀ v : Fin G.numV,
      (if decide ((G.endpoints e).1 = v || (G.endpoints e).2 = v) then x e else (0 : S)) =
        (if u = v then x e else 0) + (if w = v then x e else 0) := by
    intro v
    change (if decide (u = v || w = v) then x e else (0 : S)) = _
    by_cases hv1 : u = v
    · have hv2 : w ≠ v := fun h => huw (hv1.trans h.symm)
      simp [hv1, hv2]
    · by_cases hv2 : w = v
      · simp [hv1, hv2]
      · simp [hv1, hv2]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib]
  have h1 : (∑ v : Fin G.numV, if u = v then x e else (0 : S)) = x e := by
    rw [Finset.sum_eq_single u (fun v _ hv => by simp [hv.symm]) (by simp)]
    simp
  have h2 : (∑ v : Fin G.numV, if w = v then x e else (0 : S)) = x e := by
    rw [Finset.sum_eq_single w (fun v _ hv => by simp [hv.symm]) (by simp)]
    simp
  rw [h1, h2]
  exact char2_add_self ι (x e)

/-- **Exact Tseitin Polynomial Sum Identity (`tseitinCNF_evalHom_sum`):**
For any `TseitinGraph G` and odd charge `charge` (`totalCharge G charge = true`), summing
`(clauseToCircuit (ZMod 2) c).evalHom ι x` over all `c ∈ tseitinCNF G charge` equals `1` in
every commutative `ZMod 2`-algebra `S`. -/
theorem tseitinCNF_evalHom_sum {S : Type} [CommRing S] (ι : ZMod 2 →+* S)
    (G : TseitinGraph) (charge : Fin G.numV → Bool) (hodd : totalCharge G charge = true)
    (x : Fin G.numE → S) :
    ((tseitinCNF G charge).map fun c => (clauseToCircuit (ZMod 2) c).evalHom ι x).sum = 1 := by
  dsimp only [tseitinCNF]
  rw [List.map_flatMap, list_sum_flatMap]
  have hmap : ((List.finRange G.numV).map fun v =>
      ((parityClausesAux (incEdges G v) (charge v)).map
        fun c => (clauseToCircuit (ZMod 2) c).evalHom ι x).sum).sum =
      ((List.finRange G.numV).map fun v =>
        ((incEdges G v).map x).sum + (if charge v then (1 : S) else 0)).sum := by
    congr 1
    refine List.map_congr_left fun v _ => ?_
    exact parityClausesAux_evalHom_sum ι x (incEdges G v) (charge v)
  rw [hmap, list_map_finRange_sum, Finset.sum_add_distrib,
    ← list_map_finRange_sum, ← list_map_finRange_sum,
    sum_incEdges_char2_zero ι G x, zero_add, list_sum_bool_eq_xorList ι charge]
  change (if totalCharge G charge then (1 : S) else 0) = 1
  simp [hodd]

/-- Helper: `totalDegree` of `(clauseToCircuit R c).toMvPoly` is at most `c.length`. -/
theorem clauseToCircuit_toMvPoly_totalDegree_le (R : Type) [CommRing R] {n : Nat} :
    ∀ c : Clause n, (clauseToCircuit R c).toMvPoly.totalDegree ≤ c.length := by
  have hdegX : ∀ v : Fin n, (MvPolynomial.X v : MvPolynomial (Fin n) R).totalDegree ≤ 1 := by
    intro v
    rw [MvPolynomial.X]
    exact le_trans (MvPolynomial.totalDegree_monomial_le _ _) (by simp)
  have hprod : ∀ c : Clause n,
      (c.map fun (l : Lit n) => if l.sign then (1 : MvPolynomial (Fin n) R) - MvPolynomial.X l.var
        else MvPolynomial.X l.var).prod.totalDegree ≤ c.length := by
    intro c
    induction c with
    | nil => simp
    | cons l ls ih =>
        simp only [List.map_cons, List.prod_cons, List.length_cons]
        have hl_deg : (if l.sign then (1 : MvPolynomial (Fin n) R) - MvPolynomial.X l.var
            else MvPolynomial.X l.var).totalDegree ≤ 1 := by
          cases l.sign with
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              exact hdegX l.var
          | true =>
              simp only [↓reduceIte]
              refine le_trans (MvPolynomial.totalDegree_sub _ _) ?_
              exact max_le (by simp) (hdegX l.var)
        have hm := le_trans (MvPolynomial.totalDegree_mul _ _) (Nat.add_le_add hl_deg ih)
        omega
  intro c
  have hto : (clauseToCircuit R c).toMvPoly =
      (c.map fun (l : Lit n) => if l.sign then (1 : MvPolynomial (Fin n) R) - MvPolynomial.X l.var
        else MvPolynomial.X l.var).prod := by
    unfold AlgCircuit.toMvPoly
    exact evalHom_clauseToCircuit (MvPolynomial.C : R →+* MvPolynomial (Fin n) R) c MvPolynomial.X
  rw [hto]
  exact hprod c

/-- Helper: every clause in `parityClausesAux vs target` has length at most `vs.length`. -/
theorem parityClausesAux_clause_length_le {n : Nat} :
    ∀ (vs : List (Fin n)) (target : Bool) (c : Clause n),
      c ∈ parityClausesAux vs target → c.length ≤ vs.length
  | [], false, _, hc => by simp [parityClausesAux] at hc
  | [], true, c, hc => by simp [parityClausesAux] at hc; subst hc; rfl
  | v :: vs, target, c, hc => by
      simp only [parityClausesAux, List.mem_append, List.mem_map] at hc
      rcases hc with ⟨c', hc', rfl⟩ | ⟨c', hc', rfl⟩
      · exact Nat.succ_le_succ (parityClausesAux_clause_length_le vs (!target) c' hc')
      · exact Nat.succ_le_succ (parityClausesAux_clause_length_le vs target c' hc')

/-- Helper: `L.foldr max 0 ≤ D` whenever every element of `L` is `≤ D`. -/
theorem foldr_max_le_of_all {D : Nat} :
    ∀ (L : List Nat), (∀ a ∈ L, a ≤ D) → L.foldr max 0 ≤ D
  | [], _ => Nat.zero_le D
  | a :: as, hall =>
      Nat.max_le.mpr ⟨hall a List.mem_cons_self,
        foldr_max_le_of_all as (fun x hx => hall x (List.mem_cons_of_mem a hx))⟩

/-- **Explicit `NS_{𝔽_2}` Refutation for Any Odd-Charged Tseitin Graph (`tseitin_ns_f2_proof`):**
Uses constant unit multipliers `axPolys = 1` and zero Boolean multipliers `boolPolys = 0`. -/
def tseitin_ns_f2_proof (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (hodd : totalCharge G charge = true) :
    NSProof (ZMod 2) (cnfToPolySystem (ZMod 2) (tseitinCNF G charge)) where
  axPolys := List.replicate (tseitinCNF G charge).length [(1, [])]
  axLen := by simp [cnfToPolySystem]
  boolPolys := fun _ => []
  sum_eq_one := by
    intro S _ ι x
    have hbool0 : ((List.finRange G.numE).map fun i =>
        SparsePoly.evalHom ι ([] : SparsePoly (ZMod 2) G.numE) x * (x i ^ 2 - x i)).sum = 0 := by
      refine List.sum_eq_zero fun r hr => ?_
      rw [List.mem_map] at hr
      obtain ⟨i, _, rfl⟩ := hr
      simp [SparsePoly.evalHom]
    rw [hbool0, add_zero]
    let rep : List (SparsePoly (ZMod 2) G.numE) :=
      List.replicate (tseitinCNF G charge).length [(1, [])]
    let sys := cnfToPolySystem (ZMod 2) (tseitinCNF G charge)
    have hsys_len : sys.length = (tseitinCNF G charge).length := by
      simp [sys, cnfToPolySystem]
    have h1 : ((List.finRange sys.length).map
        fun j =>
          SparsePoly.evalHom ι
            (rep[j.val]'(by rw [List.length_replicate, ← hsys_len]; exact j.isLt)) x *
            (sys[j.val]'j.isLt).evalHom ι x).sum =
        ((tseitinCNF G charge).map fun c => (clauseToCircuit (ZMod 2) c).evalHom ι x).sum := by
      have hlist : ∀ (L : CNF G.numE),
          ((List.finRange L.length).map fun j =>
            (clauseToCircuit (ZMod 2) (L[j.val]'j.isLt)).evalHom ι x) =
          L.map (fun c => (clauseToCircuit (ZMod 2) c).evalHom ι x) := by
        intro L
        refine List.ext_getElem (by simp) fun i hi1 hi2 => by simp
      rw [← hlist (tseitinCNF G charge)]
      congr 1
      refine List.ext_getElem (by simp [hsys_len]) fun i hi1 hi2 => ?_
      simp [rep, sys, SparsePoly.evalHom, cnfToPolySystem]
    rw [h1]
    exact tseitinCNF_evalHom_sum ι G charge hodd x

/-- Degree bound for `tseitin_ns_f2_proof`: if `G` has maximum vertex degree `≤ D`, then
`(tseitin_ns_f2_proof G charge hodd).degree ≤ D`. -/
theorem tseitin_ns_f2_proof_degree_le (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (hodd : totalCharge G charge = true) (D : Nat)
    (hdeg : ∀ v : Fin G.numV, (incEdges G v).length ≤ D) :
    (tseitin_ns_f2_proof G charge hodd).degree ≤ D := by
  unfold NSProof.degree
  refine Nat.max_le.mpr ⟨foldr_max_le_of_all _ ?_, foldr_max_le_of_all _ ?_⟩
  · intro a ha
    rw [List.mem_map] at ha
    obtain ⟨j, _, rfl⟩ := ha
    dsimp only [tseitin_ns_f2_proof]
    split_ifs
    · exact Nat.zero_le D
    · have h1 : (sparsePolyToMvPoly ([(1, [])] : SparsePoly (ZMod 2) G.numE)).totalDegree = 0 := by
        have hp1 : sparsePolyToMvPoly ([(1, [])] : SparsePoly (ZMod 2) G.numE) = 1 := by
          simp [sparsePolyToMvPoly, SparsePoly.evalHom]
        rw [hp1]; simp
      let F := tseitinCNF G charge
      let sys := cnfToPolySystem (ZMod 2) F
      let rep : List (SparsePoly (ZMod 2) G.numE) :=
        List.replicate F.length [(1, [])]
      have hj : j.val < F.length := by
        have := j.isLt; simp only [cnfToPolySystem, List.length_map] at this; exact this
      have hget : rep[j.val]'(by simp [rep, hj]) = [(1, [])] := by simp [rep]
      change (sparsePolyToMvPoly (rep[j.val]'(by simp [rep, hj]))).totalDegree +
        (sys[j.val]'j.isLt).toMvPoly.totalDegree ≤ D
      rw [hget, h1, Nat.zero_add]
      have hax : sys[j.val]'j.isLt = clauseToCircuit (ZMod 2) (F[j.val]'hj) := by
        simp [sys, cnfToPolySystem]
      rw [hax]
      have hcmem : F[j.val]'hj ∈ tseitinCNF G charge := List.getElem_mem hj
      unfold tseitinCNF at hcmem
      rw [List.mem_flatMap] at hcmem
      obtain ⟨v, _, hcv⟩ := hcmem
      exact le_trans (clauseToCircuit_toMvPoly_totalDegree_le (ZMod 2) _)
        (le_trans (parityClausesAux_clause_length_le _ _ _ hcv) (hdeg v))
  · intro a ha
    rw [List.mem_map] at ha
    obtain ⟨i, _, rfl⟩ := ha
    have h0 : sparsePolyToMvPoly ((tseitin_ns_f2_proof G charge hodd).boolPolys i) = 0 := by
      simp [tseitin_ns_f2_proof, sparsePolyToMvPoly, SparsePoly.evalHom]
    simp [h0]

/-- Exact expanded-term count of `tseitin_ns_f2_proof`: equals `(tseitinCNF G charge).length`. -/
theorem tseitin_ns_f2_proof_expandedTerms_length (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (hodd : totalCharge G charge = true) :
    (nsExpandedTerms (tseitin_ns_f2_proof G charge hodd)).length =
      (tseitinCNF G charge).length := by
  unfold nsExpandedTerms
  rw [List.length_flatMap]
  have h1 : ∀ j ∈ List.finRange (tseitinCNF G charge).length,
      ((sparsePolyToMvPoly ((tseitin_ns_f2_proof G charge hodd).axPolys[j.val]'(by
          rw [(tseitin_ns_f2_proof G charge hodd).axLen, cnfToPolySystem, List.length_map]
          exact j.isLt))).support.toList.map fun m => (j, m)).length = 1 := by
    intro j _
    rw [List.length_map, Finset.length_toList]
    have hget : (tseitin_ns_f2_proof G charge hodd).axPolys[j.val]'(by
        rw [(tseitin_ns_f2_proof G charge hodd).axLen, cnfToPolySystem, List.length_map]
        exact j.isLt) = [(1, [])] := by
      simp [tseitin_ns_f2_proof]
    rw [hget]
    have hp1 : sparsePolyToMvPoly ([(1, [])] : SparsePoly (ZMod 2) G.numE) = 1 := by
      simp [sparsePolyToMvPoly, SparsePoly.evalHom]
    rw [hp1]
    have hne : (1 : ZMod 2) ≠ 0 := by decide
    have hsup : (1 : MvPolynomial (Fin G.numE) (ZMod 2)).support = {0} := by
      rw [← MvPolynomial.C_1, MvPolynomial.support_C]
      simp [hne]
    rw [hsup, Finset.card_singleton]
  rw [List.map_congr_left h1, List.map_const', List.sum_replicate, smul_eq_mul, mul_one,
    List.length_finRange]

/-- Explicit `NS_{𝔽_2}` refutation of `gridTseitinCNF g hg` (`2 ≤ g`). -/
def gridTseitin_ns_f2_proof (g : Nat) (hg : 2 ≤ g) :
    NSProof (ZMod 2) (cnfToPolySystem (ZMod 2) (gridTseitinCNF g hg)) :=
  tseitin_ns_f2_proof (grid4Graph g hg) (grid4OddCharge g hg) (grid4OddCharge_total g hg)

/-- `gridTseitin_ns_f2_proof g hg` has degree at most `8`. -/
theorem gridTseitin_ns_f2_degree_le_8 (g : Nat) (hg : 2 ≤ g) :
    (gridTseitin_ns_f2_proof g hg).degree ≤ 8 :=
  tseitin_ns_f2_proof_degree_le (grid4Graph g hg) (grid4OddCharge g hg)
    (grid4OddCharge_total g hg) 8 (grid4_maxDeg_le_8 g hg)

/-- **Explicit `gridTseitin` `PPA^{dt}` vs. `PLS^{dt}` / `DAGRes` Gap (`gridTseitin_ppa_vs_pls_gap`):**
For every `g ≥ 2`:
1. `gridTseitinCNF g hg` has a degree-`≤ 8` `NS_{𝔽_2}` refutation (`gridTseitin_ns_f2_proof`);
2. `Search(gridTseitinCNF g hg)` admits a constant-depth `DTReduction 8 0` to `Mod_2-Count` and a
   constant-depth `DTReduction 8 0` to `Lonely` (`PPA^{dt}`);
3. Yet every `DAGResProof (gridTseitinCNF g hg)` requires width `≥ g ^ 3 / 9` and size
   `≥ 2 ^ (g ^ 2 / 4096)`. -/
theorem gridTseitin_ppa_vs_pls_gap (g : Nat) (hg : 2 ≤ g) :
    (gridTseitin_ns_f2_proof g hg).degree ≤ 8 ∧
    (∃ M : Nat, Nonempty (DTReduction 8 0
        (cnfSearchProb (gridTseitinCNF g hg) (gridTseitin_unsat g hg).1)
        (modPCountProblem 2 M (by decide)))) ∧
    (∃ M : Nat, Nonempty (DTReduction 8 0
        (cnfSearchProb (gridTseitinCNF g hg) (gridTseitin_unsat g hg).1)
        (lonelyProblem M))) ∧
    (∀ π : DAGResProof (gridTseitinCNF g hg),
      g ^ 3 / 9 ≤ π.width ∧ 2 ^ (g ^ 2 / 4096) ≤ π.size) := by
  have hdeg8 := gridTseitin_ns_f2_degree_le_8 g hg
  let π := gridTseitin_ns_f2_proof g hg
  let r2 := ns_to_modPCount_reduction (by decide : 2 ≤ 2) (gridTseitin_unsat g hg).1 π
  let r8 : DTReduction 8 0
      (cnfSearchProb (gridTseitinCNF g hg) (gridTseitin_unsat g hg).1)
      (modPCountProblem 2 (nsModPSize (by decide : 2 ≤ 2) π) (by decide)) :=
    QueryReduces.mono hdeg8 (Nat.le_refl 0) r2
  let rL := mod2Count_reduces_to_lonely (nsModPSize (by decide : 2 ≤ 2) π)
  let rLon : DTReduction 8 0
      (cnfSearchProb (gridTseitinCNF g hg) (gridTseitin_unsat g hg).1)
      (lonelyProblem (nsModPSize (by decide : 2 ≤ 2) π)) :=
    QueryReduces.mono (by omega) (by omega) (QueryReduces.transExact r8 rL)
  exact ⟨hdeg8, ⟨nsModPSize (by decide : 2 ≤ 2) π, ⟨r8⟩⟩,
    ⟨nsModPSize (by decide : 2 ≤ 2) π, ⟨rLon⟩⟩,
    fun ρ => ⟨gridTseitin_dag_width_lower_bound g hg ρ,
      gridTseitin_dag_resolution_lower_bound g hg ρ⟩⟩

/-! ## Section 3: Monotone Span Programs (`mSP_{𝔽_p}`), `NS_{𝔽_p}` Compiler, & `mSP_{𝔽_2}` vs `mP` -/

/-- **Monotone Span Program (`MonotoneSpanProgram R n`):**
Over a commutative ring `R` on `n` Boolean inputs, consists of `rows` rows, `cols` columns, a
positive input-variable label `label : Fin rows → Fin n` on each row, a matrix
`mat : Fin rows → Fin cols → R`, and a target vector `target : Fin cols → R`.
Its size is the row count `rows`. -/
structure MonotoneSpanProgram (R : Type) [CommRing R] (n : Nat) where
  rows : Nat
  cols : Nat
  label : Fin rows → Fin n
  mat : Fin rows → Fin cols → R
  target : Fin cols → R

/-- Row-count size of a `MonotoneSpanProgram`. -/
def MonotoneSpanProgram.size {R : Type} [CommRing R] {n : Nat}
    (P : MonotoneSpanProgram R n) : Nat :=
  P.rows

/-- Acceptance predicate `mspAccepts P u`: `P.target` lies in the `R`-linear span of the rows
whose input label evaluates to `true` under `u`. -/
def mspAccepts {R : Type} [CommRing R] {n : Nat}
    (P : MonotoneSpanProgram R n) (u : Assignment n) : Prop :=
  ∃ coeff : Fin P.rows → R,
    (∀ i : Fin P.rows, u (P.label i) = false → coeff i = 0) ∧
    ∀ k : Fin P.cols, (∑ i : Fin P.rows, coeff i * P.mat i k) = P.target k

/-- Total Boolean function `mspEvalBool P : Assignment n → Bool` computed by `P`. -/
noncomputable def mspEvalBool {R : Type} [CommRing R] {n : Nat}
    (P : MonotoneSpanProgram R n) (u : Assignment n) : Bool :=
  @decide (mspAccepts P u) (Classical.propDecidable _)

/-- `mspEvalBool P u = true ↔ mspAccepts P u`. -/
theorem mspEvalBool_eq_true_iff {R : Type} [CommRing R] {n : Nat}
    (P : MonotoneSpanProgram R n) (u : Assignment n) :
    mspEvalBool P u = true ↔ mspAccepts P u := by
  unfold mspEvalBool
  exact Iff.of_eq (@decide_eq_true_eq _ (Classical.propDecidable _))

/-- Monotonicity of `mspAccepts`: flipping input bits from `false` to `true` preserves acceptance. -/
theorem mspAccepts_monotone {R : Type} [CommRing R] {n : Nat}
    (P : MonotoneSpanProgram R n) {u v : Assignment n}
    (hle : ∀ q : Fin n, u q = true → v q = true) (hu : mspAccepts P u) :
    mspAccepts P v := by
  obtain ⟨coeff, hsupp, hspan⟩ := hu
  refine ⟨coeff, fun i hvf => hsupp i ?_, hspan⟩
  cases h : u (P.label i) with
  | false => rfl
  | true =>
      have := hle (P.label i) h
      rw [hvf] at this; cases this

/-- Monotonicity of `mspEvalBool P`. -/
theorem mspEvalBool_monotone {R : Type} [CommRing R] {n : Nat}
    (P : MonotoneSpanProgram R n) {u v : Assignment n}
    (hle : ∀ q : Fin n, u q = true → v q = true) (hu : mspEvalBool P u = true) :
    mspEvalBool P v = true :=
  (mspEvalBool_eq_true_iff P v).mpr
    (mspAccepts_monotone P hle ((mspEvalBool_eq_true_iff P u).mp hu))

/-- **Dual-Vector Rejection Criterion (`mspRejects_of_dual`):**
If `ψ : Fin P.cols → R` is orthogonal to every row active on `u` while `⟨P.target, ψ⟩ ≠ 0`,
then `P` rejects `u`. -/
theorem mspRejects_of_dual {R : Type} [CommRing R] {n : Nat}
    (P : MonotoneSpanProgram R n) (u : Assignment n) (ψ : Fin P.cols → R)
    (htgt : (∑ k : Fin P.cols, P.target k * ψ k) ≠ 0)
    (horth : ∀ i : Fin P.rows, u (P.label i) = true →
      (∑ k : Fin P.cols, P.mat i k * ψ k) = 0) :
    ¬ mspAccepts P u := by
  rintro ⟨coeff, hsupp, hspan⟩
  apply htgt
  have h1 : (∑ k : Fin P.cols, P.target k * ψ k) =
      ∑ k : Fin P.cols, (∑ i : Fin P.rows, coeff i * P.mat i k) * ψ k := by
    refine Finset.sum_congr rfl fun k _ => by rw [hspan k]
  rw [h1]
  have h2 : (∑ k : Fin P.cols, (∑ i : Fin P.rows, coeff i * P.mat i k) * ψ k) =
      ∑ i : Fin P.rows, coeff i * (∑ k : Fin P.cols, P.mat i k * ψ k) := by
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
  rw [h2]
  refine Finset.sum_eq_zero fun i _ => ?_
  cases hu : u (P.label i) with
  | false => rw [hsupp i hu, zero_mul]
  | true => rw [horth i hu, mul_zero]

/-! ### Part 3A: General `NS_{𝔽_p}` → `MonotoneSpanProgram (ZMod p)` Compiler -/

/-- Support `Finset` of a partial pointer assignment `ρ : Fin N → Option (Fin m)`. -/
def partialPtrSupp {N m : Nat} (ρ : Fin N → Option (Fin m)) : Finset (Fin N) :=
  Finset.univ.filter fun v => (ρ v).isSome

/-- The empty partial pointer assignment `ρ_∅ : Fin N → Option (Fin m)`. -/
def emptyPartialPtr (N m : Nat) : Fin N → Option (Fin m) :=
  fun _ => none

/-- `partialPtrSupp ρ = ∅ ↔ ρ = emptyPartialPtr N m`. -/
theorem partialPtrSupp_eq_empty_iff {N m : Nat} (ρ : Fin N → Option (Fin m)) :
    partialPtrSupp ρ = ∅ ↔ ρ = emptyPartialPtr N m := by
  constructor
  · intro h
    funext v
    have hnv : v ∉ partialPtrSupp ρ := by rw [h]; exact Finset.notMem_empty v
    simp only [partialPtrSupp, Finset.mem_filter, Finset.mem_univ, true_and,
      Option.isSome_iff_ne_none, not_not] at hnv
    exact hnv
  · intro h; subst h
    ext v; simp [partialPtrSupp, emptyPartialPtr]

/-- Restrict a local pointer tuple `τ : Fin V.length → Fin m` on a duplicate-free variable list
`V : List (Fin N)` to a subset `S : Finset (Fin N)`. -/
def subPartialPtr {N m : Nat} (V : List (Fin N)) (τ : Fin V.length → Fin m)
    (S : Finset (Fin N)) : Fin N → Option (Fin m) :=
  fun v =>
    if v ∈ S then
      match idxOfVar V v with
      | some r => some (τ r)
      | none => none
    else none

/-- Support of `subPartialPtr V τ S` equals `S` whenever `S ⊆ V.toFinset`. -/
theorem partialPtrSupp_subPartialPtr {N m : Nat} {V : List (Fin N)}
    (τ : Fin V.length → Fin m) {S : Finset (Fin N)} (hS : S ⊆ V.toFinset) :
    partialPtrSupp (subPartialPtr V τ S) = S := by
  ext v
  simp only [partialPtrSupp, Finset.mem_filter, Finset.mem_univ, true_and]
  dsimp only [subPartialPtr]
  by_cases hv : v ∈ S
  · have hvV : v ∈ V := List.mem_toFinset.mp (hS hv)
    obtain ⟨r, hr, _⟩ := idxOfVar_of_mem hvV
    simp [hv, hr]
  · simp [hv]

/-- Consistency test: partial pointer `ρ` agrees with `(V, τ)` iff `partialPtrSupp ρ ⊆ V.toFinset`
and `ρ = subPartialPtr V τ (partialPtrSupp ρ)`. -/
def partialPtrMatches {N m : Nat} (V : List (Fin N)) (τ : Fin V.length → Fin m)
    (ρ : Fin N → Option (Fin m)) : Bool :=
  decide (partialPtrSupp ρ ⊆ V.toFinset ∧ ρ = subPartialPtr V τ (partialPtrSupp ρ))

/-- Characterization of `partialPtrMatches V τ ρ = true` when `V.Nodup`. -/
theorem partialPtrMatches_iff {N m : Nat} {V : List (Fin N)} (hnd : V.Nodup)
    (τ : Fin V.length → Fin m) (ρ : Fin N → Option (Fin m)) :
    partialPtrMatches V τ ρ = true ↔
      partialPtrSupp ρ ⊆ V.toFinset ∧
      ∀ r : Fin V.length, ρ (V.get r) = none ∨ ρ (V.get r) = some (τ r) := by
  unfold partialPtrMatches
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨hsub, hreq⟩
    refine ⟨hsub, fun r => ?_⟩
    rw [hreq]
    dsimp only [subPartialPtr]
    by_cases hv : V.get r ∈ partialPtrSupp ρ
    · right
      simp only [hv, ↓reduceIte]
      have hv_mem : V.get r ∈ V := List.get_mem V r
      obtain ⟨r', hr'_eq, hr'_val⟩ := idxOfVar_of_mem hv_mem
      have hrr' : r' = r := by
        have hget : V[r'.val]'r'.isLt = V[r.val]'r.isLt := hr'_val
        exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hget)
      rw [hr'_eq, hrr']
    · left
      simp only [List.get_eq_getElem] at hv ⊢
      simp [hv]
  · rintro ⟨hsub, hall⟩
    refine ⟨hsub, ?_⟩
    funext v
    dsimp only [subPartialPtr]
    by_cases hv : v ∈ partialPtrSupp ρ
    · simp only [hv, ↓reduceIte]
      have hvV : v ∈ V := List.mem_toFinset.mp (hsub hv)
      obtain ⟨r, hr_eq, hr_val⟩ := idxOfVar_of_mem hvV
      rw [hr_eq]
      have hnone : ρ v ≠ none := by
        simp only [partialPtrSupp, Finset.mem_filter, Finset.mem_univ, true_and,
          Option.isSome_iff_ne_none] at hv
        exact hv
      have hspec := hall r
      simp only [List.get_eq_getElem, hr_val] at hspec
      rcases hspec with h0 | hs
      · exact False.elim (hnone h0)
      · exact hs
    · simp only [hv, ↓reduceIte]
      simp only [partialPtrSupp, Finset.mem_filter, Finset.mem_univ, true_and,
        Option.isSome_iff_ne_none, not_not] at hv
      exact hv

/-- For any `x : XDom N m` and `V.Nodup`, `partialPtrMatches V (fun r => x (V.get r)) ρ = true`
iff `partialPtrSupp ρ ⊆ V.toFinset` and `ρ` agrees with `x` on every variable. -/
theorem partialPtrMatches_of_alice {N m : Nat} {V : List (Fin N)} (hnd : V.Nodup)
    (x : XDom N m) (ρ : Fin N → Option (Fin m)) :
    partialPtrMatches V (fun r => x (V.get r)) ρ = true ↔
      partialPtrSupp ρ ⊆ V.toFinset ∧ ∀ v : Fin N, ρ v = none ∨ ρ v = some (x v) := by
  rw [partialPtrMatches_iff hnd]
  constructor
  · rintro ⟨hsub, hall⟩
    refine ⟨hsub, fun v => ?_⟩
    by_cases hv : v ∈ partialPtrSupp ρ
    · have hvV : v ∈ V := List.mem_toFinset.mp (hsub hv)
      obtain ⟨r, _, hr_val⟩ := idxOfVar_of_mem hvV
      have h := hall r
      simp only [List.get_eq_getElem, hr_val] at h
      exact h
    · left
      simp only [partialPtrSupp, Finset.mem_filter, Finset.mem_univ, true_and,
        Option.isSome_iff_ne_none, not_not] at hv
      exact hv
  · rintro ⟨hsub, hall⟩
    exact ⟨hsub, fun r => hall (V.get r)⟩

/-- Helper: `nsTermML π tm S = 0` whenever `¬ S ⊆ nsTermVarSet cnf tm`. -/
theorem nsTermML_eq_zero_of_not_subset {p n : Nat} {cnf : CNF n}
    (π : NSProof (ZMod p) (cnfToPolySystem (ZMod p) cnf))
    (tm : Fin cnf.length × (Fin n →₀ Nat)) {S : Finset (Fin n)}
    (hnot : ¬ S ⊆ nsTermVarSet cnf tm) :
    nsTermML π tm S = 0 := by
  by_contra hne
  exact hnot (mlOfTerm_support _ _ _ _ hne)

/-- Helper: `nsTermML π tm` evaluated on any `α` satisfying `cnf[tm.1].eval α = true` is `0`. -/
theorem mlEval_nsTermML_eq_zero_of_clause_true {p n : Nat} {cnf : CNF n}
    (π : NSProof (ZMod p) (cnfToPolySystem (ZMod p) cnf))
    (tm : Fin cnf.length × (Fin n →₀ Nat)) (α : Assignment n)
    (htrue : (cnf[tm.1.val]'tm.1.isLt).eval α = true) :
    mlEval (nsTermML π tm) α = 0 := by
  unfold nsTermML
  rw [mlEval_mlOfTerm, clauseToCircuit_eval_bool]
  simp [htrue]

/-- Row descriptor for the `NS_{𝔽_p}` → `mSP_{𝔽_p}` compiler: a term index
`ti : Fin (nsExpandedTerms π).length` paired with a local pointer tuple on
`(nsTermVarSet F (nsTermAt π ti)).toList`. -/
abbrev NSMSPRow {p N : Nat} {F : CNF N}
    (π : NSProof (ZMod p) (cnfToPolySystem (ZMod p) F)) (m : Nat) :=
  Σ ti : Fin (nsExpandedTerms π).length,
    Fin (nsTermVarSet F (nsTermAt π ti)).toList.length → Fin m

/-- Enumerate all `NSMSPRow π m` entries across all terms of `nsExpandedTerms π`. -/
noncomputable def nsMSPRowList {p N : Nat} {F : CNF N}
    (π : NSProof (ZMod p) (cnfToPolySystem (ZMod p) F)) (m : Nat) :
    List (NSMSPRow π m) :=
  (List.finRange (nsExpandedTerms π).length).flatMap fun ti =>
    (allFinFuns (nsTermVarSet F (nsTermAt π ti)).toList.length (List.finRange m)).map
      fun τ => ⟨ti, τ⟩

/-- Every `(ti, τ)` belongs to `nsMSPRowList π m`. -/
theorem mem_nsMSPRowList {p N : Nat} {F : CNF N}
    (π : NSProof (ZMod p) (cnfToPolySystem (ZMod p) F)) (m : Nat)
    (row : NSMSPRow π m) :
    row ∈ nsMSPRowList π m := by
  rcases row with ⟨ti, τ⟩
  unfold nsMSPRowList
  exact List.mem_flatMap.mpr ⟨ti, List.mem_finRange ti,
    List.mem_map.mpr ⟨τ, mem_allFinFuns_local _ (List.finRange m) List.mem_finRange τ, rfl⟩⟩

/-- Helper: `allFinFuns k dom` is duplicate-free whenever `dom` is duplicate-free. -/
theorem nodup_allFinFuns {β : Type} (dom : List β) (hnd : dom.Nodup) :
    ∀ k : Nat, (allFinFuns k dom).Nodup
  | 0 => List.nodup_singleton _
  | k + 1 => by
      dsimp only [allFinFuns]
      refine List.nodup_flatMap.mpr ⟨fun b _ => ?_, ?_⟩
      · refine List.Nodup.map ?_ (nodup_allFinFuns dom hnd k)
        intro f1 f2 heq
        funext i
        have h := congrFun heq i.succ
        simpa using h
      · refine List.Pairwise.imp_of_mem ?_ hnd
        intro b1 b2 _ _ hne f hf1 hf2
        rw [List.mem_map] at hf1 hf2
        obtain ⟨g1, _, rfl⟩ := hf1
        obtain ⟨g2, _, heq⟩ := hf2
        have h0 := congrFun heq 0
        exact hne (by simpa using h0.symm)

/-- `nsMSPRowList π m` is duplicate-free. -/
theorem nodup_nsMSPRowList {p N : Nat} {F : CNF N}
    (π : NSProof (ZMod p) (cnfToPolySystem (ZMod p) F)) (m : Nat) :
    (nsMSPRowList π m).Nodup := by
  unfold nsMSPRowList
  refine List.nodup_flatMap.mpr ⟨fun ti _ => ?_, ?_⟩
  · refine List.Nodup.map ?_ (nodup_allFinFuns _ (List.nodup_finRange m) _)
    intro τ1 τ2 heq
    exact eq_of_heq (Sigma.mk.inj_iff.mp heq).2
  · refine List.Pairwise.imp_of_mem ?_ (List.nodup_finRange _)
    intro t1 t2 _ _ hne row h1 h2
    rw [List.mem_map] at h1 h2
    obtain ⟨_, _, rfl⟩ := h1
    obtain ⟨_, _, heq⟩ := h2
    exact hne (Sigma.mk.inj_iff.mp heq).1.symm

/-- Length bound on `nsMSPRowList π m`: at most `(nsExpandedTerms π).length * m ^ π.degree`. -/
theorem nsMSPRowList_length_le {p N m : Nat} (hp : 2 ≤ p) (hm : 1 ≤ m) {F : CNF N}
    (π : NSProof (ZMod p) (cnfToPolySystem (ZMod p) F)) :
    (nsMSPRowList π m).length ≤ (nsExpandedTerms π).length * m ^ π.degree := by
  unfold nsMSPRowList
  rw [List.length_flatMap]
  have hle : ∀ ti : Fin (nsExpandedTerms π).length,
      ((allFinFuns (nsTermVarSet F (nsTermAt π ti)).toList.length (List.finRange m)).map
        fun τ => (⟨ti, τ⟩ : NSMSPRow π m)).length ≤ m ^ π.degree := by
    intro ti
    rw [List.length_map, allFinFuns_length_local, List.length_finRange, Finset.length_toList]
    exact Nat.pow_le_pow_right hm (nsTermVarSet_card_le_degree hp π (List.get_mem _ ti))
  have hsum : ∀ (L : List (Fin (nsExpandedTerms π).length)),
      (L.map fun ti =>
        ((allFinFuns (nsTermVarSet F (nsTermAt π ti)).toList.length (List.finRange m)).map
          fun τ => (⟨ti, τ⟩ : NSMSPRow π m)).length).sum ≤ L.length * m ^ π.degree := by
    intro L
    induction L with
    | nil => simp
    | cons a as ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
        have := hle a
        omega
  simpa [List.length_finRange] using hsum (List.finRange (nsExpandedTerms π).length)

/-- Duplicate-free column list for the `NS_{𝔽_p}` → `mSP_{𝔽_p}` compiler: contains
`emptyPartialPtr N m` and every sub-restriction `subPartialPtr V_tm τ S` for every row `(ti, τ)`
and every `S ⊆ V_tm`. -/
noncomputable def nsMSPColList {p N : Nat} {F : CNF N}
    (π : NSProof (ZMod p) (cnfToPolySystem (ZMod p) F)) (m : Nat) :
    List (Fin N → Option (Fin m)) :=
  dedupList (emptyPartialPtr N m ::
    (nsMSPRowList π m).flatMap fun row =>
      let V := (nsTermVarSet F (nsTermAt π row.1)).toList
      (nsTermVarSet F (nsTermAt π row.1)).powerset.toList.map fun S =>
        subPartialPtr V row.2 S)

/-- `nsMSPColList π m` is duplicate-free. -/
theorem nodup_nsMSPColList {p N : Nat} {F : CNF N}
    (π : NSProof (ZMod p) (cnfToPolySystem (ZMod p) F)) (m : Nat) :
    (nsMSPColList π m).Nodup :=
  dedupList_nodup _

/-- `emptyPartialPtr N m` belongs to `nsMSPColList π m`. -/
theorem emptyPartialPtr_mem_nsMSPColList {p N : Nat} {F : CNF N}
    (π : NSProof (ZMod p) (cnfToPolySystem (ZMod p) F)) (m : Nat) :
    emptyPartialPtr N m ∈ nsMSPColList π m :=
  (mem_dedupList _ _).mpr List.mem_cons_self

/-- Every sub-restriction `subPartialPtr V_tm τ S` (`S ⊆ V_tm`) belongs to `nsMSPColList π m`. -/
theorem subPartialPtr_mem_nsMSPColList {p N : Nat} {F : CNF N}
    (π : NSProof (ZMod p) (cnfToPolySystem (ZMod p) F)) (m : Nat)
    (row : NSMSPRow π m) {S : Finset (Fin N)}
    (hS : S ⊆ nsTermVarSet F (nsTermAt π row.1)) :
    subPartialPtr (nsTermVarSet F (nsTermAt π row.1)).toList row.2 S ∈ nsMSPColList π m := by
  refine (mem_dedupList _ _).mpr (List.mem_cons_of_mem _ ?_)
  refine List.mem_flatMap.mpr ⟨row, mem_nsMSPRowList π m row, ?_⟩
  exact List.mem_map.mpr ⟨S, Finset.mem_toList.mpr (Finset.mem_powerset.mpr hS), rfl⟩

/-- Restrict a term pointer tuple `τ` on `(nsTermVarSet F tm).toList` to the clause variables
`clauseVarList F[tm.1]`. -/
noncomputable def restrictNSRowToClause {N m : Nat} (hm : 1 ≤ m) (F : CNF N)
    (tm : Fin F.length × (Fin N →₀ Nat))
    (τ : Fin (nsTermVarSet F tm).toList.length → Fin m) :
    Fin (clauseVarList (F[tm.1.val]'tm.1.isLt)).length → Fin m :=
  fun r =>
    let u := (clauseVarList (F[tm.1.val]'tm.1.isLt)).get r
    match idxOfVar (nsTermVarSet F tm).toList u with
    | some r' => τ r'
    | none => ⟨0, hm⟩

/-- **GKRS Compiler 4 (`ns_to_monotoneSpanProgram`):**
Compiles any Nullstellensatz refutation `π : NSProof (ZMod p) (cnfToPolySystem (ZMod p) F)`
(`2 ≤ p`, `1 ≤ m`, `F.Unsatisfiable`) into an explicit
`MonotoneSpanProgram (ZMod p) (liftedInputLen F m)` of row count
`≤ (nsExpandedTerms π).length * m ^ π.degree` that accepts every `u ∈ gkrsYesSet F m` and
rejects every `v ∈ gkrsNoSet F m`. -/
noncomputable def ns_to_monotoneSpanProgram {p N m : Nat} (hm : 1 ≤ m) {F : CNF N}
    (hU : F.Unsatisfiable)
    (π : NSProof (ZMod p) (cnfToPolySystem (ZMod p) F)) :
    MonotoneSpanProgram (ZMod p) (liftedInputLen F m) :=
  let hpos : 0 < liftedInputLen F m := liftedInputLen_pos hU hm
  let rowsL := nsMSPRowList π m
  let colsL := nsMSPColList π m
  { rows := rowsL.length
    cols := colsL.length
    label := fun i =>
      let row := rowsL.get i
      let tm := nsTermAt π row.1
      findLiftedCoordIdx F hpos tm.1 (restrictNSRowToClause hm F tm row.2)
    mat := fun i k =>
      let row := rowsL.get i
      let tm := nsTermAt π row.1
      let V := (nsTermVarSet F tm).toList
      let ρ := colsL.get k
      if partialPtrMatches V row.2 ρ then nsTermML π tm (partialPtrSupp ρ) else 0
    target := fun k =>
      if colsL.get k = emptyPartialPtr N m then 1 else 0 }

/-- Exact specification of `ns_to_monotoneSpanProgram`:
1. Row count `P.rows ≤ (nsExpandedTerms π).length * m ^ π.degree`;
2. `SeparatesGKRS F m (mspEvalBool P)` (accepts every `aliceEnc F m x`, rejects every `bobEnc F m y`);
3. Accepts every `u ∈ gkrsYesSet F m` and rejects every `v ∈ gkrsNoSet F m`. -/
theorem ns_to_monotoneSpanProgram_spec {p N m : Nat} (hp : 2 ≤ p) (hm : 1 ≤ m) {F : CNF N}
    (hU : F.Unsatisfiable) (π : NSProof (ZMod p) (cnfToPolySystem (ZMod p) F)) :
    let P := ns_to_monotoneSpanProgram hm hU π
    P.size ≤ (nsExpandedTerms π).length * m ^ π.degree ∧
    SeparatesGKRS F m (mspEvalBool P) ∧
    (∀ u, gkrsYesSet F m u → mspAccepts P u) ∧
    (∀ v, gkrsNoSet F m v → ¬ mspAccepts P v) := by
  intro P
  have : NeZero p := ⟨by omega⟩
  have : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr (by omega)
  have hpos : 0 < liftedInputLen F m := liftedInputLen_pos hU hm
  have hsz : P.size ≤ (nsExpandedTerms π).length * m ^ π.degree :=
    nsMSPRowList_length_le hp hm π
  -- Step 1: Alice acceptance (`mspAccepts P (aliceEnc F m x)`)
  have hAlice : ∀ x : XDom N m, mspAccepts P (aliceEnc F m x) := by
    intro x
    let rowsL := nsMSPRowList π m
    let colsL := nsMSPColList π m
    let matchesX : Fin rowsL.length → Bool := fun i =>
      let row := rowsL.get i
      let V := (nsTermVarSet F (nsTermAt π row.1)).toList
      (List.finRange V.length).all fun r => decide (x (V.get r) = row.2 r)
    refine ⟨fun i => if matchesX i then (1 : ZMod p) else 0, ?_, ?_⟩
    · intro i hfalse
      by_cases hmx : matchesX i = true
      · exfalso
        have hallX : ∀ r : Fin (nsTermVarSet F (nsTermAt π (rowsL.get i).1)).toList.length,
            x ((nsTermVarSet F (nsTermAt π (rowsL.get i).1)).toList.get r) = (rowsL.get i).2 r :=
          fun r => of_decide_eq_true (List.all_eq_true.mp hmx r (List.mem_finRange r))
        let row := rowsL.get i
        let tm := nsTermAt π row.1
        have hq : getLiftedCoord F m (P.label i) =
            ⟨tm.1, restrictNSRowToClause hm F tm row.2⟩ :=
          getLiftedCoord_findLiftedCoordIdx F hpos tm.1 _
        have hA : aliceEnc F m x (P.label i) = true := by
          let check : LiftedCoord F m → Bool := fun p =>
            let vs' := clauseVarList (F[p.1.val]'p.1.isLt)
            (List.finRange vs'.length).all fun r => x (vs'[r.val]'r.isLt) == p.2 r
          change check (getLiftedCoord F m (P.label i)) = true
          rw [hq]
          refine List.all_eq_true.mpr fun r _ => beq_iff_eq.mpr ?_
          dsimp only [restrictNSRowToClause]
          have hmem : (clauseVarList (F[tm.1.val]'tm.1.isLt)).get r ∈
              (nsTermVarSet F tm).toList := by
            rw [Finset.mem_toList]
            exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.get_mem _ r))
          obtain ⟨r', hr'_eq, hr'_val⟩ := idxOfVar_of_mem hmem
          rw [hr'_eq]
          have h1 := hallX r'
          simp only [List.get_eq_getElem] at h1 hr'_val ⊢
          rw [← hr'_val]
          exact h1
        rw [hA] at hfalse; cases hfalse
      · simp [hmx]
    · intro k
      let ρ := colsL.get k
      -- Collapse the sum over all rows `(ti, τ)` to a sum over `ti : Fin (nsExpandedTerms π).length`
      let rowOf : Fin (nsExpandedTerms π).length → Fin rowsL.length := fun ti =>
        let τx : Fin (nsTermVarSet F (nsTermAt π ti)).toList.length → Fin m :=
          fun r => x ((nsTermVarSet F (nsTermAt π ti)).toList.get r)
        let r0 : NSMSPRow π m := ⟨ti, τx⟩
        ⟨listPosOf r0 rowsL, (listPosOf_spec (mem_nsMSPRowList π m r0)).1⟩
      have hrowOf_get : ∀ ti, rowsL.get (rowOf ti) =
          ⟨ti, fun r => x ((nsTermVarSet F (nsTermAt π ti)).toList.get r)⟩ := fun ti => by
        simpa [rowOf, List.get_eq_getElem] using
          (listPosOf_spec (mem_nsMSPRowList π m
            (⟨ti, fun r => x ((nsTermVarSet F (nsTermAt π ti)).toList.get r)⟩ : NSMSPRow π m))).2
      have hrowOf_inj : Function.Injective rowOf := by
        intro t1 t2 hEq
        have hg := congrArg rowsL.get hEq
        rw [hrowOf_get t1, hrowOf_get t2] at hg
        exact (Sigma.mk.inj_iff.mp hg).1
      have hrowOf_match : ∀ ti, matchesX (rowOf ti) = true := by
        intro ti
        dsimp only [matchesX]
        rw [hrowOf_get ti]
        exact List.all_eq_true.mpr fun r _ => decide_eq_true rfl
      have honly : ∀ i : Fin rowsL.length,
          matchesX i = true → ∃ ti, rowOf ti = i := by
        intro i hmx
        refine ⟨(rowsL.get i).1, ?_⟩
        have hallX : ∀ r, x ((nsTermVarSet F (nsTermAt π (rowsL.get i).1)).toList.get r) =
            (rowsL.get i).2 r :=
          fun r => of_decide_eq_true (List.all_eq_true.mp hmx r (List.mem_finRange r))
        have hEq_row : rowsL.get (rowOf (rowsL.get i).1) = rowsL.get i := by
          rw [hrowOf_get]
          refine Sigma.ext rfl (heq_of_eq ?_)
          funext r
          exact hallX r
        have hEq_row' :
            rowsL[(rowOf (rowsL.get i).1).val]'(rowOf (rowsL.get i).1).isLt =
              rowsL[i.val]'i.isLt := hEq_row
        exact Fin.ext ((List.Nodup.getElem_inj_iff (nodup_nsMSPRowList π m)).mp hEq_row')
      have hsum_collapse' :
          (∑ i : Fin rowsL.length, (if matchesX i then (1 : ZMod p) else 0) * P.mat i k) =
            ∑ ti : Fin (nsExpandedTerms π).length, P.mat (rowOf ti) k := by
        calc
          (∑ i : Fin rowsL.length, (if matchesX i then (1 : ZMod p) else 0) * P.mat i k)
              = ∑ i ∈ Finset.univ.image rowOf,
                  (if matchesX i then (1 : ZMod p) else 0) * P.mat i k := by
                symm
                refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi_nmem => ?_
                by_cases hmx : matchesX i = true
                · exfalso
                  obtain ⟨ti, rfl⟩ := honly i hmx
                  exact hi_nmem (Finset.mem_image.mpr ⟨ti, Finset.mem_univ ti, rfl⟩)
                · simp [hmx]
          _ = ∑ ti : Fin (nsExpandedTerms π).length,
                (if matchesX (rowOf ti) then (1 : ZMod p) else 0) * P.mat (rowOf ti) k :=
                Finset.sum_image (fun a _ b _ h => hrowOf_inj h)
          _ = ∑ ti : Fin (nsExpandedTerms π).length, P.mat (rowOf ti) k := by
                refine Finset.sum_congr rfl fun ti _ => by simp [hrowOf_match ti]
      change (∑ i : Fin rowsL.length, (if matchesX i then (1 : ZMod p) else 0) * P.mat i k) = _
      rw [hsum_collapse']
      by_cases hρx : ∀ v : Fin N, ρ v = none ∨ ρ v = some (x v)
      · have hterm_eq : ∀ ti : Fin (nsExpandedTerms π).length,
            P.mat (rowOf ti) k = nsTermML π (nsTermAt π ti) (partialPtrSupp ρ) := by
          intro ti
          dsimp only [P, ns_to_monotoneSpanProgram]
          rw [hrowOf_get ti]
          have hndV : (nsTermVarSet F (nsTermAt π ti)).toList.Nodup := Finset.nodup_toList _
          by_cases hsub : partialPtrSupp ρ ⊆ nsTermVarSet F (nsTermAt π ti)
          · have hsub' : partialPtrSupp ρ ⊆ (nsTermVarSet F (nsTermAt π ti)).toList.toFinset := by
              simpa [Finset.toList_toFinset] using hsub
            have hpm : partialPtrMatches (nsTermVarSet F (nsTermAt π ti)).toList
                (fun r => x ((nsTermVarSet F (nsTermAt π ti)).toList.get r)) ρ = true :=
              (partialPtrMatches_of_alice hndV x ρ).mpr ⟨hsub', hρx⟩
            change (if partialPtrMatches (nsTermVarSet F (nsTermAt π ti)).toList
                (fun r => x ((nsTermVarSet F (nsTermAt π ti)).toList.get r)) ρ = true then
                nsTermML π (nsTermAt π ti) (partialPtrSupp ρ) else 0) = _
            rw [hpm]; simp only [↓reduceIte]
          · have hpm : partialPtrMatches (nsTermVarSet F (nsTermAt π ti)).toList
                (fun r => x ((nsTermVarSet F (nsTermAt π ti)).toList.get r)) ρ = false := by
              cases h : partialPtrMatches _ _ ρ with
              | false => rfl
              | true =>
                  have hs := ((partialPtrMatches_of_alice hndV x ρ).mp h).1
                  simp only [Finset.toList_toFinset] at hs
                  exact False.elim (hsub hs)
            change (if partialPtrMatches (nsTermVarSet F (nsTermAt π ti)).toList
                (fun r => x ((nsTermVarSet F (nsTermAt π ti)).toList.get r)) ρ = true then
                nsTermML π (nsTermAt π ti) (partialPtrSupp ρ) else 0) = _
            rw [hpm]; simp only [Bool.false_eq_true, ↓reduceIte]
            exact (nsTermML_eq_zero_of_not_subset π (nsTermAt π ti) hsub).symm
        simp_rw [hterm_eq]
        rw [nsExpandedTerms_coeff_sum π (partialPtrSupp ρ)]
        dsimp only [P, ns_to_monotoneSpanProgram]
        change (if partialPtrSupp ρ = ∅ then (1 : ZMod p) else 0) =
          if ρ = emptyPartialPtr N m then 1 else 0
        by_cases h0 : ρ = emptyPartialPtr N m
        · have hs0 : partialPtrSupp ρ = ∅ := (partialPtrSupp_eq_empty_iff ρ).mpr h0
          rw [hs0]; simp [h0]
        · have hs0 : partialPtrSupp ρ ≠ ∅ := fun h => h0 ((partialPtrSupp_eq_empty_iff ρ).mp h)
          simp [h0, hs0]
      · have hne_empty : ρ ≠ emptyPartialPtr N m := by
          intro h0; apply hρx; intro v; left; rw [h0]; rfl
        have hall0 : ∀ ti : Fin (nsExpandedTerms π).length, P.mat (rowOf ti) k = 0 := by
          intro ti
          dsimp only [P, ns_to_monotoneSpanProgram]
          rw [hrowOf_get ti]
          have hndV : (nsTermVarSet F (nsTermAt π ti)).toList.Nodup := Finset.nodup_toList _
          have hpm : partialPtrMatches (nsTermVarSet F (nsTermAt π ti)).toList
              (fun r => x ((nsTermVarSet F (nsTermAt π ti)).toList.get r)) ρ = false := by
            cases h : partialPtrMatches _ _ ρ with
            | false => rfl
            | true => exact False.elim (hρx ((partialPtrMatches_of_alice hndV x ρ).mp h).2)
          change (if partialPtrMatches (nsTermVarSet F (nsTermAt π ti)).toList
              (fun r => x ((nsTermVarSet F (nsTermAt π ti)).toList.get r)) ρ = true then
              nsTermML π (nsTermAt π ti) (partialPtrSupp ρ) else 0) = 0
          rw [hpm]; simp only [Bool.false_eq_true, ↓reduceIte]
        simp_rw [hall0]
        rw [Finset.sum_const_zero]
        dsimp only [P, ns_to_monotoneSpanProgram]
        change (0 : ZMod p) = if ρ = emptyPartialPtr N m then 1 else 0
        simp [hne_empty]
  -- Step 2: Bob rejection (`¬ mspAccepts P (bobEnc F m y)`) via dual vector `ψ_y`
  have hBob : ∀ y : YDom N m, ¬ mspAccepts P (bobEnc F m y) := by
    intro y
    let colsL := nsMSPColList π m
    let ψ : Fin P.cols → ZMod p := fun k =>
      let ρ := colsL.get k
      ∏ v : Fin N, match ρ v with
        | none => (1 : ZMod p)
        | some j => if y v j then (1 : ZMod p) else 0
    refine mspRejects_of_dual P (bobEnc F m y) ψ ?_ ?_
    · -- `⟨target, ψ⟩ = 1 ≠ 0`
      let k0 : Fin P.cols :=
        ⟨listPosOf (emptyPartialPtr N m) colsL,
          (listPosOf_spec (emptyPartialPtr_mem_nsMSPColList π m)).1⟩
      have hk0_get : colsL.get k0 = emptyPartialPtr N m := by
        change colsL[listPosOf (emptyPartialPtr N m) colsL]'_ = emptyPartialPtr N m
        exact (listPosOf_spec (emptyPartialPtr_mem_nsMSPColList π m)).2
      have hsum1 : (∑ k : Fin P.cols, P.target k * ψ k) = 1 := by
        rw [Finset.sum_eq_single k0]
        · have hψ0 : ψ k0 = 1 := by
            dsimp only [ψ]; rw [hk0_get]; simp [emptyPartialPtr]
          have ht0 : P.target k0 = 1 := by
            dsimp only [P, ns_to_monotoneSpanProgram]; simp [colsL, hk0_get]
          rw [ht0, hψ0, mul_one]
        · intro k _ hkne
          have hne_ρ : colsL.get k ≠ emptyPartialPtr N m := by
            intro heq
            apply hkne
            have hg : colsL[k.val]'k.isLt = colsL[k0.val]'k0.isLt := by
              change colsL.get k = colsL.get k0
              exact heq.trans hk0_get.symm
            exact Fin.ext ((List.Nodup.getElem_inj_iff (nodup_nsMSPColList π m)).mp hg)
          have ht0 : P.target k = 0 := by
            dsimp only [P, ns_to_monotoneSpanProgram]; simp [colsL, hne_ρ]
          rw [ht0, zero_mul]
        · intro h; exact False.elim (h (Finset.mem_univ k0))
      rw [hsum1]
      exact one_ne_zero
    · -- Orthogonality on every Bob-active row `i`
      intro i hBi
      let row := (nsMSPRowList π m).get i
      let tm := nsTermAt π row.1
      let V := (nsTermVarSet F tm).toList
      let α_τ : Assignment N := fun v =>
        match idxOfVar V v with
        | some r => y v (row.2 r)
        | none => false
      -- First prove `F[tm.1].eval α_τ = true` from `bobEnc F m y (P.label i) = true`
      have hclause_true : (F[tm.1.val]'tm.1.isLt).eval α_τ = true := by
        have hq : getLiftedCoord F m (P.label i) =
            ⟨tm.1, restrictNSRowToClause hm F tm row.2⟩ :=
          getLiftedCoord_findLiftedCoordIdx F hpos tm.1 _
        let evalB : LiftedCoord F m → Bool := fun p =>
          let c := F[p.1.val]'p.1.isLt
          let vs := clauseVarList c
          c.eval fun v =>
            match idxOfVar vs v with
            | some r => y v (p.2 r)
            | none => false
        have hBi' : evalB (getLiftedCoord F m (P.label i)) = true := hBi
        rw [hq] at hBi'
        have heq_ev : evalB ⟨tm.1, restrictNSRowToClause hm F tm row.2⟩ =
            (F[tm.1.val]'tm.1.isLt).eval α_τ := by
          dsimp only [evalB]
          refine clause_eval_eq_of_eq_on_clauseVarList _ fun v hv => ?_
          obtain ⟨r, hr_eq, hr_val⟩ := idxOfVar_of_mem hv
          rw [hr_eq]
          dsimp only [restrictNSRowToClause, α_τ]
          simp only [List.get_eq_getElem, hr_val]
          have hvV : v ∈ V := Finset.mem_toList.mpr (Finset.mem_union_right _ (List.mem_toFinset.mpr hv))
          obtain ⟨r', hr'_eq, _⟩ := idxOfVar_of_mem hvV
          rw [hr'_eq]
        rw [← heq_ev]; exact hBi'
      -- Now show `∑ k, P.mat i k * ψ k = mlEval (nsTermML π tm) α_τ = 0`
      let kOf : Finset (Fin N) → Fin P.cols := fun S =>
        if hS : S ⊆ nsTermVarSet F tm then
          ⟨listPosOf (subPartialPtr V row.2 S) colsL,
            (listPosOf_spec (subPartialPtr_mem_nsMSPColList π m row hS)).1⟩
        else ⟨0, List.length_pos_of_ne_nil (by
          intro h0; have := emptyPartialPtr_mem_nsMSPColList π m; rw [h0] at this; cases this)⟩
      have hkOf_get : ∀ {S}, (hS : S ⊆ nsTermVarSet F tm) →
          colsL.get (kOf S) = subPartialPtr V row.2 S := by
        intro S hS
        simp only [kOf, hS, ↓reduceDIte]
        change colsL[listPosOf (subPartialPtr V row.2 S) colsL]'_ = subPartialPtr V row.2 S
        exact (listPosOf_spec (subPartialPtr_mem_nsMSPColList π m row hS)).2
      have hkOf_inj : Set.InjOn kOf (nsTermVarSet F tm).powerset := by
        intro S1 hS1 S2 hS2 heq
        have hS1' : S1 ⊆ nsTermVarSet F tm := Finset.mem_powerset.mp hS1
        have hS2' : S2 ⊆ nsTermVarSet F tm := Finset.mem_powerset.mp hS2
        have hg := congrArg colsL.get heq
        rw [hkOf_get hS1', hkOf_get hS2'] at hg
        have hs1 := partialPtrSupp_subPartialPtr row.2 (by simpa [V, Finset.toList_toFinset] using hS1')
        have hs2 := partialPtrSupp_subPartialPtr row.2 (by simpa [V, Finset.toList_toFinset] using hS2')
        rw [← hs1, ← hs2, hg]
      have hψ_kOf : ∀ {S}, (hS : S ⊆ nsTermVarSet F tm) →
          ψ (kOf S) = ∏ v ∈ S, if α_τ v then (1 : ZMod p) else 0 := by
        intro S hS
        dsimp only [ψ]
        rw [hkOf_get hS]
        rw [← Finset.prod_subset (Finset.subset_univ S)]
        · refine Finset.prod_congr rfl fun v hv => ?_
          dsimp only [subPartialPtr, α_τ]
          simp only [hv, ↓reduceIte]
          have hvV : v ∈ V := Finset.mem_toList.mpr (hS hv)
          obtain ⟨r, hr_eq, _⟩ := idxOfVar_of_mem hvV
          simp only [hr_eq]
        · intro v _ hnv
          dsimp only [subPartialPtr]
          simp [hnv]
      have hsum_eq_ml : (∑ k : Fin P.cols, P.mat i k * ψ k) = mlEval (nsTermML π tm) α_τ := by
        calc
          (∑ k : Fin P.cols, P.mat i k * ψ k)
              = ∑ k ∈ (nsTermVarSet F tm).powerset.image kOf, P.mat i k * ψ k := by
                symm
                refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk_nmem => ?_
                by_cases hpm : partialPtrMatches V row.2 (colsL.get k) = true
                · exfalso
                  unfold partialPtrMatches at hpm
                  rw [decide_eq_true_eq] at hpm
                  have hS : partialPtrSupp (colsL.get k) ⊆ nsTermVarSet F tm := by
                    simpa [V, Finset.toList_toFinset] using hpm.1
                  have hk_eq : kOf (partialPtrSupp (colsL.get k)) = k := by
                    have hg : colsL[(kOf (partialPtrSupp (colsL.get k))).val]'(kOf _).isLt =
                        colsL[k.val]'k.isLt := by
                      change colsL.get (kOf (partialPtrSupp (colsL.get k))) = colsL.get k
                      rw [hkOf_get hS]; exact hpm.2.symm
                    exact Fin.ext ((List.Nodup.getElem_inj_iff (nodup_nsMSPColList π m)).mp hg)
                  exact hk_nmem (Finset.mem_image.mpr
                    ⟨partialPtrSupp (colsL.get k), Finset.mem_powerset.mpr hS, hk_eq⟩)
                · have hm0 : P.mat i k = 0 := by
                    dsimp only [P, ns_to_monotoneSpanProgram]
                    simp [hpm, row, tm, V, colsL]
                  rw [hm0, zero_mul]
          _ = ∑ S ∈ (nsTermVarSet F tm).powerset, P.mat i (kOf S) * ψ (kOf S) :=
                Finset.sum_image hkOf_inj
          _ = ∑ S ∈ (nsTermVarSet F tm).powerset,
                nsTermML π tm S * ∏ v ∈ S, if α_τ v then (1 : ZMod p) else 0 := by
                refine Finset.sum_congr rfl fun S hSmem => ?_
                have hS : S ⊆ nsTermVarSet F tm := Finset.mem_powerset.mp hSmem
                have hS' : S ⊆ V.toFinset := by simpa [V, Finset.toList_toFinset] using hS
                have hsupp : partialPtrSupp (subPartialPtr V row.2 S) = S :=
                  partialPtrSupp_subPartialPtr row.2 hS'
                have hpm : partialPtrMatches V row.2 (colsL.get (kOf S)) = true := by
                  rw [hkOf_get hS]
                  unfold partialPtrMatches
                  rw [decide_eq_true_eq, hsupp]
                  exact ⟨hS', rfl⟩
                have hm_eq : P.mat i (kOf S) = nsTermML π tm S := by
                  dsimp only [P, ns_to_monotoneSpanProgram]
                  change (if partialPtrMatches V row.2 (colsL.get (kOf S)) then
                      nsTermML π tm (partialPtrSupp (colsL.get (kOf S))) else 0) = _
                  rw [hpm]
                  simp only [↓reduceIte, hkOf_get hS, hsupp]
                rw [hm_eq, hψ_kOf hS]
          _ = ∑ S : Finset (Fin N),
                nsTermML π tm S * ∏ v ∈ S, if α_τ v then (1 : ZMod p) else 0 := by
                refine Finset.sum_subset (Finset.subset_univ _) fun S _ hSnot => ?_
                have hnot : ¬ S ⊆ nsTermVarSet F tm := fun h =>
                  hSnot (Finset.mem_powerset.mpr h)
                rw [nsTermML_eq_zero_of_not_subset π tm hnot, zero_mul]
          _ = mlEval (nsTermML π tm) α_τ := by
                unfold mlEval
                refine Finset.sum_congr rfl fun S _ => ?_
                by_cases hS : ∀ v ∈ S, α_τ v = true
                · have hp : (∏ v ∈ S, if α_τ v = true then (1 : ZMod p) else 0) = 1 :=
                    Finset.prod_eq_one fun v hv => by simp [hS v hv]
                  rw [hp, mul_one, ite_eq_left_iff.mpr (fun hn => False.elim (hn hS))]
                · have hneS := hS
                  push Not at hS
                  obtain ⟨v, hv, hvf⟩ := hS
                  have hp : (∏ u ∈ S, if α_τ u = true then (1 : ZMod p) else 0) = 0 :=
                    Finset.prod_eq_zero hv (by simp [hvf])
                  rw [hp, mul_zero, ite_eq_right_iff.mpr (fun hy => False.elim (hneS hy))]
      rw [hsum_eq_ml]
      exact mlEval_nsTermML_eq_zero_of_clause_true π tm α_τ hclause_true
  have hsep : SeparatesGKRS F m (mspEvalBool P) :=
    ⟨fun x => (mspEvalBool_eq_true_iff P _).mpr (hAlice x),
     fun y => by
       cases h : mspEvalBool P (bobEnc F m y) with
       | false => rfl
       | true => exact False.elim (hBob y ((mspEvalBool_eq_true_iff P _).mp h))⟩
  have hY : ∀ u, gkrsYesSet F m u → mspAccepts P u := by
    rintro u ⟨x, hle⟩
    exact mspAccepts_monotone P hle (hAlice x)
  have hN : ∀ v, gkrsNoSet F m v → ¬ mspAccepts P v := by
    rintro v ⟨y, hle⟩ hv
    exact hBob y (mspAccepts_monotone P hle hv)
  exact ⟨hsz, hsep, hY, hN⟩

/-! ### Part 3B: GGKS Exponential Circuit Lower Bound for Every `SeparatesGKRS` Circuit & `mSP_{𝔽_2}` vs `mP` -/

/-- **GGKS Resolution-Width Exponential Lower Bound for Any `SeparatesGKRS` Monotone Circuit:**
Strengthens `monotoneCircuit_exp_lb_from_res_width` to every well-formed `MonotoneCircuit` `C`
satisfying `SeparatesGKRS F (M ^ 5) C.eval` (including circuits computing any monotone function
lying in the GKRS promise interval, such as `mspEvalBool P`). -/
theorem monotoneCircuit_exp_lb_separatesGKRS {N d M : Nat} {F : CNF N}
    (hN : 1 ≤ N) (hd1 : 1 ≤ d) (hdN : d ≤ N) (hM : 512 * N ≤ M)
    (hU : F.Unsatisfiable)
    (hwidth : ∀ π : DAGResProof F, 3 * d < π.width)
    (C : MonotoneCircuit (liftedInputLen F (M ^ 5))) (hWF : C.WellFormed)
    (hsep : SeparatesGKRS F (M ^ 5) C.eval) :
    M ^ d < 4 * (3 * C.size + 1) ∧ 2 ^ (d * Nat.log 2 M) < 4 * (3 * C.size + 1) := by
  have hm1 : 1 ≤ M ^ 5 := Nat.pow_pos (by omega)
  have hpos : 0 < liftedInputLen F (M ^ 5) := liftedInputLen_pos hU hm1
  let D0 := monotoneCircuit_to_rectDAG hpos C.eval C hWF (fun _ => rfl)
  let fX : XDom N (M ^ 5) → MonoKWYes C.eval := fun x => ⟨aliceEnc F (M ^ 5) x, hsep.1 x⟩
  let fY : YDom N (M ^ 5) → MonoKWNo C.eval := fun y => ⟨bobEnc F (M ^ 5) y, hsep.2 y⟩
  let fOut : Fin (liftedInputLen F (M ^ 5)) → Clause N := fun q =>
    let ci := (getLiftedCoord F (M ^ 5) q).1
    F[ci.val]'ci.isLt
  have hrel : ∀ x y q, mKWRel C.eval (fX x) (fY y) q →
      liftedSearchCNF F (M ^ 5) x y (fOut q) := fun x y q hq =>
    mKW_liftedMonotoneFn_to_liftedSearchCNF x y q hq.1 hq.2
  let D := D0.mapRelation fX fY fOut hrel
  have hDsz : D.size ≤ 3 * C.size + 1 := by
    have h1 : D.size = D0.size := List.length_map _
    have h2 : D0.size ≤ 3 * C.size + 1 :=
      (monotoneCircuit_to_rectDAG_bounds hpos C.eval C hWF (fun _ => rfl)).2
    omega
  have hlb := ggks_rectDAG_size_lb_from_res_width hN hd1 hdN hM hwidth D
  have h1 : M ^ d < 4 * (3 * C.size + 1) := by omega
  have h2 : 2 ^ (d * Nat.log 2 M) ≤ M ^ d := by
    have hlog : 2 ^ Nat.log 2 M ≤ M := Nat.pow_log_le_self 2 (by omega)
    calc
      2 ^ (d * Nat.log 2 M) = (2 ^ Nat.log 2 M) ^ d := by rw [Nat.mul_comm, Nat.pow_mul]
      _ ≤ M ^ d := Nat.pow_le_pow_left hlog d
  exact ⟨h1, Nat.lt_of_le_of_lt h2 h1⟩

/-- **Unconditional Exponential `mSP_{𝔽_2}` vs. `mP` Separation on Lifted Tseitin
(`liftedTseitin_msp_poly_vs_monotoneCircuit_exp`):**
For every `g ≥ 4` (with `N = (grid4Graph g hg2).numE`, `M = 512 * N`, `m = M ^ 5`,
`d = (g ^ 3 / 9 - 1) / 3`):
There exists an explicit `MonotoneSpanProgram (ZMod 2)` `P` on
`n = liftedInputLen (gridTseitinCNF g hg2) m ≤ (gridTseitinCNF g hg2).length * m ^ 8` variables
whose total monotone Boolean function `f := mspEvalBool P` satisfies:
1. `P.size ≤ (gridTseitinCNF g hg2).length * m ^ 8` (polynomial in `g`);
2. `f` is monotone and separates `gkrsYesSet` from `gkrsNoSet`;
3. Every well-formed `MonotoneCircuit` `C` computing `f` (indeed, every `C` separating
   `gkrsYesSet` from `gkrsNoSet`, or computing `gkrsGenFn (gridTseitinCNF g hg2) m`) requires
   exponential size `M ^ d < 4 * (3 * C.size + 1)` and `2 ^ (d * Nat.log 2 M) < 4 * (3 * C.size + 1)`. -/
theorem liftedTseitin_msp_poly_vs_monotoneCircuit_exp (g : Nat) (hg : 4 ≤ g) :
    let hg2 : 2 ≤ g := by omega
    let N := (grid4Graph g hg2).numE
    let M := 512 * N
    let m := M ^ 5
    let d := (g ^ 3 / 9 - 1) / 3
    ∃ P : MonotoneSpanProgram (ZMod 2) (liftedInputLen (gridTseitinCNF g hg2) m),
      liftedInputLen (gridTseitinCNF g hg2) m ≤ (gridTseitinCNF g hg2).length * m ^ 8 ∧
      P.size ≤ (gridTseitinCNF g hg2).length * m ^ 8 ∧
      (∀ u v, (∀ q, u q = true → v q = true) →
        mspEvalBool P u = true → mspEvalBool P v = true) ∧
      SeparatesGKRS (gridTseitinCNF g hg2) m (mspEvalBool P) ∧
      (∀ C : MonotoneCircuit (liftedInputLen (gridTseitinCNF g hg2) m),
        C.WellFormed →
        ((∀ u, C.eval u = mspEvalBool P u) ∨
         SeparatesGKRS (gridTseitinCNF g hg2) m C.eval) →
        M ^ d < 4 * (3 * C.size + 1) ∧ 2 ^ (d * Nat.log 2 M) < 4 * (3 * C.size + 1)) := by
  intro hg2 N M m d
  have hg3 : 64 ≤ g ^ 3 := by
    have h1 : 4 ^ 3 ≤ g ^ 3 := Nat.pow_le_pow_left hg 3
    exact Nat.le_trans (by decide) h1
  have hN1 : 1 ≤ N := by
    dsimp only [N, grid4Graph, grid4NumE]
    have h1 : 1 ≤ g - 1 := by omega
    have h2 : 1 ≤ g := by omega
    exact Nat.mul_pos (by decide) (Nat.mul_pos h2 (Nat.mul_pos h2 (Nat.mul_pos h2 h1)))
  have hd1 : 1 ≤ d := by dsimp only [d]; omega
  have hdN : d ≤ N := by
    have hg3_le : g ^ 3 ≤ N := by
      dsimp only [N, grid4Graph, grid4NumE]
      have h1 : 1 ≤ g - 1 := by omega
      have h2 : g ^ 3 = g * (g * g) := by simp only [Nat.pow_succ, Nat.pow_zero]; ring
      have h3 : g * (g * g) ≤ g * (g * (g * (g - 1))) :=
        Nat.mul_le_mul_left g (Nat.mul_le_mul_left g (Nat.le_mul_of_pos_right g h1))
      have h4 : g * (g * (g * (g - 1))) ≤ 4 * (g * (g * (g * (g - 1)))) :=
        Nat.le_mul_of_pos_left _ (by decide)
      omega
    dsimp only [d]; omega
  have hm1 : 1 ≤ m := Nat.pow_pos (by dsimp only [M]; omega)
  let π := gridTseitin_ns_f2_proof g hg2
  let P := ns_to_monotoneSpanProgram hm1 (gridTseitin_unsat g hg2).1 π
  have hspec := ns_to_monotoneSpanProgram_spec (by decide : 2 ≤ 2) hm1
    (gridTseitin_unsat g hg2).1 π
  have hdeg8 : π.degree ≤ 8 := gridTseitin_ns_f2_degree_le_8 g hg2
  have hterms : (nsExpandedTerms π).length = (gridTseitinCNF g hg2).length :=
    tseitin_ns_f2_proof_expandedTerms_length _ _ _
  have hPsz : P.size ≤ (gridTseitinCNF g hg2).length * m ^ 8 := by
    calc
      P.size ≤ (nsExpandedTerms π).length * m ^ π.degree := hspec.1
      _ = (gridTseitinCNF g hg2).length * m ^ π.degree := by rw [hterms]
      _ ≤ (gridTseitinCNF g hg2).length * m ^ 8 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hm1 hdeg8)
  have hwidth : ∀ ρ : DAGResProof (gridTseitinCNF g hg2), 3 * d < ρ.width := by
    intro ρ
    have hw := gridTseitin_dag_width_lower_bound g hg2 ρ
    dsimp only [d]; omega
  refine ⟨P, liftedInputLen_gridTseitin_le g m hg2 hm1, hPsz,
    fun u v hle hu => mspEvalBool_monotone P hle hu, hspec.2.1, fun C hWF hC => ?_⟩
  have hsepC : SeparatesGKRS (gridTseitinCNF g hg2) m C.eval := by
    rcases hC with hcomp | hsep
    · exact ⟨fun x => by rw [hcomp]; exact hspec.2.1.1 x,
             fun y => by rw [hcomp]; exact hspec.2.1.2 y⟩
    · exact hsep
  exact monotoneCircuit_exp_lb_separatesGKRS hN1 hd1 hdN (Nat.le_refl M)
    (gridTseitin_unsat g hg2).1 hwidth C hWF hsepC

/-! ## Section 4: Monotone Complexity Landscape Corollaries (`gkrs_monotone_landscape_corollaries`) -/

/-- **Monotone Complexity Landscape Corollaries (`gkrs_monotone_landscape_corollaries`):**
Unifies the GKRS (ITCS 2019) monotone complexity landscape:
1. **Strict `mNC¹ ⊊ mP` via lifted `Iter`/Pyramid (`pyrGenPolyFamily`):**
   `pyrGenPolyFamily ∈ mP \ mNC` (hence `∉ mNC¹`, `∉ mNC^i`, `∉ mNL`), contrasted with
   `stConnFamily ∈ mNL ⊆ mNC² \ mNC¹` (`mNC¹ ⊊ mNL ⊊ mP`);
2. **`mP ⊆ mRealP` & Cutting Planes Real Interpolation vs. Exponential `CP` Lower Bounds:**
   every `MonotoneCircuit` embeds size-preservingly into `MonotoneRealCircuit`, every
   `CPProof (liftedSplitCNF F m).toCNF` yields a `MonotoneRealCircuit` separating `gkrsYesSet`
   from `gkrsNoSet`, paired with unconditional exponential `CP` lower bounds on lifted Tseitin
   and lifted PHP;
3. **Complete 4-Row GKRS Correspondence Table:**
   - Row 1 (`TreeRes` / `FP^{dt}` ↔ `mNC¹` / `MonoFormula`): exact `FP^{dt}`↔`TreeRes` depth
     duality + `TreeRes` → `MonoFormula` compiler + GPW formula depth/leaf-size lifting;
   - Row 2 (`DAGRes` / `PLS^{dt}` ↔ `mP` / `MonotoneCircuit`): exact `PLS^{dt}`↔`DAGRes`
     duality + `DAGRes`/`PLS^{dt}` → `MonotoneCircuit` compiler + GGKS circuit lifting;
   - Row 3 (`CP` ↔ `mRealP` / `MonotoneRealCircuit`): `CP` → `MonotoneRealCircuit` compiler +
     `mP ⊆ mRealP` embedding;
   - Row 4 (`NS_{𝔽_p}` / `PPA_p^{dt}` ↔ `mSP_{𝔽_p}` / `MonotoneSpanProgram`): exact
     `PPA_p^{dt}`↔`NS_{𝔽_p}` degree duality + `NS_{𝔽_p}` → `mSP_{𝔽_p}` compiler + unconditional
     exponential `mSP_{𝔽_2}` vs. `mP` separation on lifted `gridTseitinCNF`. -/
theorem gkrs_monotone_landscape_corollaries :
    -- (1) `mNC¹ ⊊ mP` via `pyrGenPolyFamily` contrasted with `STCONN ∈ mNL ⊆ mNC² \ mNC¹`
    ((IsMonotoneFamily pyrGenPolyFamily ∧ InMonotoneP pyrGenPolyFamily ∧
        ¬ InMonotoneNCLevel 1 pyrGenPolyFamily ∧ ¬ InMonotoneNC pyrGenPolyFamily ∧
        ¬ InMonotoneNL pyrGenPolyFamily) ∧
     (IsMonotoneFamily stConnFamily ∧ InMonotoneNL stConnFamily ∧
        InMonotoneNCLevel 2 stConnFamily ∧ ¬ InMonotoneNCLevel 1 stConnFamily) ∧
     (∀ F : BoolFamily, InMonotoneNL F → InMonotoneP F)) ∧
    -- (2) `mP ⊆ mRealP`, `CP → mRealP`, and exponential `CP` lower bounds
    ((∀ {n : Nat} (C : MonotoneCircuit n),
        (monotoneCircuitToReal C).size = C.size ∧
        ∀ x : Assignment n, (monotoneCircuitToReal C).eval x = boolToRat (C.eval x)) ∧
     (∀ {N m : Nat} (F : CNF N) (_hm : 1 ≤ m)
        (π : CPProof (liftedSplitCNF F m).toCNF),
        ∃ C : MonotoneRealCircuit (liftedInputLen F m),
          C.WellFormed ∧ C.size ≤ π.size + 1 ∧
          SeparatesGKRSReal F m C) ∧
     (∀ (g : Nat) (hg : 31 ≤ g),
        let hg2 : 2 ≤ g := by omega
        let N := (grid4Graph g hg2).numE
        let d := (g ^ 3 / 9 - 601) / 2400
        let k := 10 * (Nat.log2 (N + 16) + 20)
        1 ≤ d ∧ ∀ ρ : CPProof (unitBlockLiftCNF (gridTseitinCNF g hg2) k), 2 ^ (d * k) < ρ.size) ∧
     (∀ n : Nat, 3001 ≤ n →
        let N := (n + 1) * n
        let d := (n - 601) / 2400
        let k := 10 * (Nat.log2 (N + 16) + 20)
        1 ≤ d ∧ ∀ ρ : CPProof (unitBlockLiftCNF (phpCNF n) k), 2 ^ (d * k) < ρ.size)) ∧
    -- (3) GKRS 4-row correspondence table + exponential `mSP_{𝔽_2}` vs `mP` separation
    ((∀ {N m : Nat} {F : CNF N} (_hU : F.Unsatisfiable) (_hm : 1 ≤ m) (π : TreeResProof F),
        ∃ φ : MonoFormula (liftedInputLen F m),
          φ.depth ≤ treeResDepth π.tree * (Nat.log 2 m + 2) ∧ SeparatesGKRS F m φ.eval) ∧
     (∀ {N m : Nat} {F : CNF N} (_hU : F.Unsatisfiable) (_hm : 1 ≤ m) (π : DAGResProof F),
        ∃ C : MonotoneCircuit (liftedInputLen F m),
          C.WellFormed ∧ C.size ≤ 2 * m * π.size * m ^ π.width + 1 ∧
          SeparatesGKRS F m C.eval) ∧
     (∀ {p N m : Nat} (_hp : 2 ≤ p) (_hm : 1 ≤ m) {F : CNF N} (_hU : F.Unsatisfiable)
        (π : NSProof (ZMod p) (cnfToPolySystem (ZMod p) F)),
        ∃ P : MonotoneSpanProgram (ZMod p) (liftedInputLen F m),
          P.size ≤ (nsExpandedTerms π).length * m ^ π.degree ∧
          SeparatesGKRS F m (mspEvalBool P)) ∧
     (∀ (g : Nat) (hg : 4 ≤ g),
        let hg2 : 2 ≤ g := by omega
        let N := (grid4Graph g hg2).numE
        let M := 512 * N
        let m := M ^ 5
        let d := (g ^ 3 / 9 - 1) / 3
        ∃ P : MonotoneSpanProgram (ZMod 2) (liftedInputLen (gridTseitinCNF g hg2) m),
          P.size ≤ (gridTseitinCNF g hg2).length * m ^ 8 ∧
          SeparatesGKRS (gridTseitinCNF g hg2) m (mspEvalBool P) ∧
          ∀ C : MonotoneCircuit (liftedInputLen (gridTseitinCNF g hg2) m),
            C.WellFormed → (∀ u, C.eval u = mspEvalBool P u) →
            M ^ d < 4 * (3 * C.size + 1) ∧ 2 ^ (d * Nat.log 2 M) < 4 * (3 * C.size + 1))) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨⟨isMonotone_pyrGenPolyFamily, inMonotoneP_pyrGenPolyFamily,
      not_inMonotoneNCLevel_pyrGenPolyFamily 1,
      fun ⟨i, hi⟩ => not_inMonotoneNCLevel_pyrGenPolyFamily i hi,
      fun hNL => not_inMonotoneNCLevel_pyrGenPolyFamily 2 (inMonotoneNL_subset_mNC2 hNL)⟩,
      ⟨isMonotone_stConnFamily, stConnFamily_in_mNL, stConnFamily_in_mNC2, stConn_not_in_mNC1⟩,
      fun _ hNL => monotoneNCLevel_subset_monotoneP (inMonotoneNL_subset_mNC2 hNL)⟩
  · refine ⟨fun C => monotoneCircuit_to_real_spec C,
      fun F hm π => cp_to_lifted_monotoneRealCircuit F hm π,
      fun g hg => liftedTseitin_cp_exp_lb g hg,
      fun n hn => liftedPHP_cp_exp_lb n hn⟩
  · refine ⟨fun hU hm π => by
        obtain ⟨φ, hdep, _, hsep, _, _⟩ := treeRes_to_lifted_monoFormula hU hm π
        exact ⟨φ, hdep, hsep⟩,
      fun hU hm π => by
        obtain ⟨C, hWF, hsz, hsep, _, _⟩ := dagRes_to_lifted_monotoneCircuit hU hm π
        exact ⟨C, hWF, hsz, hsep⟩,
      fun {p N m} hp hm {F} hU π =>
        ⟨ns_to_monotoneSpanProgram hm hU π,
         (ns_to_monotoneSpanProgram_spec hp hm hU π).1,
         (ns_to_monotoneSpanProgram_spec hp hm hU π).2.1⟩,
      fun g hg => by
        obtain ⟨P, _, hPsz, _, hsep, hlb⟩ := liftedTseitin_msp_poly_vs_monotoneCircuit_exp g hg
        exact ⟨P, hPsz, hsep, fun C hWF hcomp => hlb C hWF (Or.inl hcomp)⟩⟩

end PNP.GKRSTFNPBlackBoxAndMonotoneSeps
