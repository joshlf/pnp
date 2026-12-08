/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.DavenportSchinzelOrder3HartSharirCore
import PNP.DavenportSchinzelHigherOrderPettieCore
import PNP.WiernikSharirLowerEnvelopeTheorem
import PNP.BenOr83ElementDistinctnessLBTheorem
import PNP.PlanarSeparatorLiptonTarjan79Atlas
import PNP.LT82TightTimeSpaceTheorem
import PNP.GrandBarrierSynthesis

/-!
# Davenport–Schinzel Hierarchy, Ackermann Envelopes, & Geometric Complexity Atlas

Unifies the complete Davenport–Schinzel (`DS(n, s)`) extremal hierarchy and geometric
lower-envelope complexity suite across Modules 1–3, and bridges live algebraic, planar,
pebbling, and complexity-barrier anchors:

1. **Small-Order Exact Bounds & Order-3 Tight `Θ(n α(n))` (`DavenportSchinzelOrder3HartSharirCore`):**
   - `λ_1(n) = n` and `λ_2(n) = 2n - 1` (`Davenport–Schinzel 1965`, `doi:10.2307/2373068`),
     paired with `decide`-verified small-order witnesses.
   - `λ_3(n) = Θ(n α(n))` (`Hart–Sharir 1986`, `doi:10.1007/BF02579170`; `Klazar 1999`,
     `doi:10.1090/dimacs/049/11`; `Nivasch 2010`, `doi:10.1145/1706591.1706597`), including
     both the superblock block-decomposition recurrence and ordered path-compression tree
     work upper bounds.
2. **Higher-Order `DS(n, s)` & Exact Order-5 `Θ(n α(n) 2^{α(n)})`
   (`DavenportSchinzelHigherOrderPettieCore`):**
   - Exact two-symbol length `λ_s(2) = s + 1` and `decide`-verified order-`3, 4, 5, 6`
     separation witnesses on `Fin 3`.
   - `λ_4(n) = Θ(n · 2^{α(n)})` (`Agarwal–Sharir–Shor 1989`, `doi:10.1016/0097-3165(89)90032-0`;
     `Nivasch 2010`, `doi:10.1145/1706591.1706597`).
   - Exact order-5 closure `λ_5(n) = Θ(n α(n) 2^{α(n)})` (`Pettie 2011`,
     `doi:10.1137/080735862`; `Pettie 2015`, Theorem 1.2 & §7, `doi:10.1145/2794075`).
   - General all-order `λ_s(n)` asymptotic upper and lower bounds for every `s ≥ 4` with
     `t = ⌊(s - 2) / 2⌋`.
3. **Geometric Lower Envelopes & `O(n log n)` Algorithm (`WiernikSharirLowerEnvelopeTheorem`):**
   - Exact `O(n)` lines, `O(2n - 1)` rays, and `Θ(n α(n))` line-segment lower-envelope
     combinatorial complexity in both `ℚ²` and `ℝ²` (`Wiernik–Sharir 1988`,
     `doi:10.1007/BF02187894`), plus `decide`-checked integer/rational/real 3-segment 7-piece
     witnesses.
   - `Hershberger 1989` (`doi:10.1016/0020-0190(89)90136-1`) optimal `O(n log n)`
     divide-and-conquer lower-envelope algorithm with exact pointwise envelope correctness and
     `λ_3(n)` output size bound.
4. **Live Cross-Domain Bridges (`BenOr83`, `PlanarSeparatorLiptonTarjan79`, `LT82`,
   `GrandBarrierSynthesis`):**
   - Algebraic computation tree `Ω(n log n)` Element Distinctness lower bound (`Ben-Or 1983`)
     contrasted with `Hershberger 1989`'s matching `O(n log n)` segment-envelope algorithm and
     sub-logarithmic `Θ(n α(n))` combinatorial envelope size.
   - Planar `2√2 √n` separator atlas (`Lipton–Tarjan 1979`) contrasted with non-planar
     segment-arrangement `Θ(n α(n))` complexity (`λ_3` vs. `λ_2 = 2n - 1` ray/planar regime).
   - General DAG pebbling time–space trade-offs (`Lengauer–Tarjan 1982`) contrasted with
     Hart–Sharir path-compression tree work governed by `α(n)`.
   - Unconditional `seven_way_not_inP_satWord_equivalence` inside the main unconditional atlas,
     with `four_barrier_and_escape_route_synthesis` isolated strictly to the single optional
     `[Entailment.Consistent Peano]` grand capstone theorem.

## References
- H. Davenport & A. Schinzel (1965), *A Combinatorial Problem Connected with Differential
  Equations*, *American Journal of Mathematics* 87(3):684–694, `doi:10.2307/2373068`.
- S. Hart & M. Sharir (1986), *Nonlinearity of Davenport–Schinzel sequences and of generalized
  path compression schemes*, *Combinatorica* 6(2):151–177, `doi:10.1007/BF02579170`.
- A. Wiernik & M. Sharir (1988), *Planar realizations of nonlinear Davenport–Schinzel sequences
  by segments*, *Discrete & Computational Geometry* 3(1):15–47, `doi:10.1007/BF02187894`.
- P. K. Agarwal, M. Sharir, & P. Shor (1989), *Sharp upper and lower bounds on the length of
  general Davenport-Schinzel sequences*, *Journal of Combinatorial Theory, Series A*
  52(2):228–274, `doi:10.1016/0097-3165(89)90032-0`.
- J. Hershberger (1989), *Finding the upper envelope of n line segments in O(n log n) time*,
  *Information Processing Letters* 33(4):169–174, `doi:10.1016/0020-0190(89)90136-1`.
- M. Klazar (1999), *On the maximum lengths of Davenport-Schinzel sequences*, *DIMACS Series
  in Discrete Mathematics and Theoretical Computer Science* 49:169–178,
  `doi:10.1090/dimacs/049/11`.
- G. Nivasch (2010), *Improved bounds and new techniques for Davenport--Schinzel sequences and
  their generalizations*, *Journal of the ACM* 57(3):1–44, `doi:10.1145/1706591.1706597`.
- S. Pettie (2011), *Origins of Nonlinearity in Davenport–Schinzel Sequences*, *SIAM Journal on
  Discrete Mathematics* 25(1):211–233, `doi:10.1137/080735862`.
- S. Pettie (2015), *Sharp Bounds on Davenport-Schinzel Sequences of Every Order*, *Journal of
  the ACM* 62(5):1–40, `doi:10.1145/2794075`.

## Prior-Art Attribution
Related external Lean 4 developments credited without code overlap:
- `https://github.com/facebookresearch/atlas-lean` (`DavenportSchinzel.lean`, 128-line
  definitions-only file without extremal length bounds or envelope theorems);
- `https://github.com/cslib-community/cslib-frontier` (renamed to
  `https://github.com/cslib-community/complexitylib`, `InverseAckermann.lean` and `Tarjan.lean`
  union-find path compression).
-/

set_option autoImplicit false

namespace PNP.DavenportSchinzelEnvelopesGeomAtlas

open PNP.DavenportSchinzelOrder3HartSharirCore
open PNP.DavenportSchinzelHigherOrderPettieCore
open PNP.WiernikSharirLowerEnvelopeTheorem
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-! ## Section 1: Unified Davenport–Schinzel Extremal Hierarchy (`s = 1, 2, 3, 4, 5, ≥ 6`) -/

/-- Unified small-order and order-3 Davenport–Schinzel synthesis combining exact `λ_1(n) = n`,
exact `λ_2(n) = 2n - 1`, `Hart–Sharir 1986` tight `λ_3(n) = Θ(n α(n))`, and ordered
path-compression tree work bounds (`Davenport–Schinzel 1965`, `Hart–Sharir 1986`, `Klazar 1999`,
`Nivasch 2010`). -/
theorem ds_small_and_order3_synthesis :
    (∀ n : Nat, dsLambda 1 n = n) ∧
    (∀ n : Nat, dsLambda 2 n = if n = 0 then 0 else 2 * n - 1) ∧
    (∀ n : Nat, n * invAck n ≤ 4 * dsLambda 3 n ∧ dsLambda 3 n ≤ 22 * n * invAck (2 * n)) ∧
    (∀ (n m : Nat), 1 ≤ n →
      ∀ (T : PostorderTree n) (ops : Fin m → List (Fin n)) (u : Fin m → Fin n),
        (∀ {i j : Fin m}, i ≤ j → u i ≤ u j) →
        (∀ i : Fin m, ∃ tl, ops i = u i :: tl) →
        (∀ i : Fin m, IsValidUpPath (parStateAt T ops i.val (Nat.le_of_lt i.isLt)) (ops i)) →
        ∀ {row col : Nat}, n ≤ ackP row col →
          (postorderOpBlocks ops).flatten.length ≤
            (2 * row + 4) * m + (3 * row + 1) * (col + 1) * (n - 1)) :=
  ⟨dsLambda_one_eq, dsLambda_two_eq, hart_sharir_lambda3_theta,
   fun _ _ hn T ops u hm hh hv {_ _} hrow =>
     ordered_path_compression_total_work_le hn T ops u hm hh hv hrow⟩

/-- Unified higher-order Davenport–Schinzel synthesis combining exact two-symbol `λ_s(2) = s + 1`,
concrete `Fin 3` `decide` lower-bound witnesses, `λ_4(n) = Θ(n · 2^{α(n)})`, `Pettie 2015`
Theorem 1.2 exact order-5 closure `λ_5(n) = Θ(n α(n) 2^{α(n)})`, and all-order `λ_s(n)` bounds
for `s ≥ 4` (`Agarwal–Sharir–Shor 1989`, `Nivasch 2010`, `Pettie 2011`, `Pettie 2015`). -/
theorem ds_higher_order_pettie_synthesis :
    (∀ s : Nat, dsLambda s 2 = s + 1) ∧
    (8 ≤ dsLambda 3 3 ∧ 10 ≤ dsLambda 4 3 ∧ 14 ≤ dsLambda 5 3 ∧ 16 ≤ dsLambda 6 3) ∧
    (∃ N₀ : Nat, ∀ n ≥ N₀,
      n * 2 ^ invAck (2 * n) ≤ 64 * dsLambda 4 n ∧
      dsLambda 4 n ≤ 2336 * n * 2 ^ invAck (2 * n)) ∧
    (∃ (C_lo C_up N₀ : Nat), 0 < C_lo ∧ 0 < C_up ∧ ∀ n ≥ N₀,
      n * invAck (2 * n) * 2 ^ invAck (2 * n) ≤ C_lo * dsLambda 5 n ∧
      dsLambda 5 n ≤ C_up * n * invAck (2 * n) * 2 ^ invAck (2 * n)) ∧
    (∀ s : Nat, 4 ≤ s →
      let t := (s - 2) / 2
      ∃ (C N₀ : Nat), 1 ≤ C ∧ ∀ n ≥ N₀,
        n * 2 ^ Nat.choose (invAck (2 * n) - 4) t ≤ 4 * dsLambda s n ∧
        dsLambda s n ≤ C * n * (invAck (2 * n)) ^ ((t + 1) * (t + 2) / 2) *
          2 ^ Nat.choose (invAck (2 * n) + t + 4) t) :=
  ⟨dsLambda_two_symbols_eq, dsLambda_three_symbols_lower_witnesses, lambda4_theta,
   pettie15_thm1_2_lambda5_theta, agarwal_sharir_shor_nivasch_pettie_general_bounds⟩

/-- Monotone separation ladder witnessing strict progression across `λ_1, λ_2, λ_3, λ_4, λ_5, λ_6`
on `n = 2` (`2 < 3 < 4 < 5 < 6 < 7`) and concrete `Fin 3` witnesses (`3 < 5 < 8 < 10 < 14 < 16`). -/
theorem ds_order_hierarchy_concrete_separations :
    (dsLambda 1 2 = 2 ∧ dsLambda 2 2 = 3 ∧ dsLambda 3 2 = 4 ∧
      dsLambda 4 2 = 5 ∧ dsLambda 5 2 = 6 ∧ dsLambda 6 2 = 7) ∧
    (dsLambda 1 3 = 3 ∧ dsLambda 2 3 = 5 ∧ 8 ≤ dsLambda 3 3 ∧
      10 ≤ dsLambda 4 3 ∧ 14 ≤ dsLambda 5 3 ∧ 16 ≤ dsLambda 6 3) := by
  refine ⟨⟨dsLambda_two_symbols_eq 1, dsLambda_two_symbols_eq 2, dsLambda_two_symbols_eq 3,
      dsLambda_two_symbols_eq 4, dsLambda_two_symbols_eq 5, dsLambda_two_symbols_eq 6⟩,
    ⟨dsLambda_one_eq 3, by simp [dsLambda_two_eq], dsLambda_three_symbols_lower_witnesses.1,
      dsLambda_three_symbols_lower_witnesses.2.1, dsLambda_three_symbols_lower_witnesses.2.2.1,
      dsLambda_three_symbols_lower_witnesses.2.2.2⟩⟩

/-! ## Section 2: Geometric Lower-Envelope Dichotomy & Hershberger `O(n log n)` Synthesis -/

/-- Unified geometric lower-envelope synthesis contrasting `O(n)` lines, `O(2n - 1)` rays,
tight `Θ(n α(n))` arbitrary segments in `ℚ²` and `ℝ²`, the concrete 3-segment 7-piece witness,
and `Hershberger 1989`'s optimal `O(n log n)` divide-and-conquer algorithm (`Wiernik–Sharir 1988`,
`Hershberger 1989`). -/
theorem geometric_lower_envelope_synthesis :
    (∀ (n : Nat),
      (∀ {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
        (segs : List (LineSeg K)) (pts : List K) (seq : List (Fin segs.length)),
        segs.length = n → IsStrictLowerEnvWitness segs pts seq →
        seq.length ≤ dsLambda 3 n ∧ seq.length ≤ 22 * n * invAck (2 * n)) ∧
      (∃ (segs : List (LineSeg ℚ)) (pts : List ℚ) (seq : List (Fin segs.length)),
        segs.length = n ∧ IsStrictLowerEnvWitness segs pts seq ∧
        n * invAck n ≤ 16 * seq.length) ∧
      (∃ (segs : List (LineSeg ℝ)) (pts : List ℝ) (seq : List (Fin segs.length)),
        segs.length = n ∧ IsStrictLowerEnvWitness segs pts seq ∧
        n * invAck n ≤ 16 * seq.length)) ∧
    (∃ (segs : List (LineSeg ℝ)) (pts : List ℝ) (seq : List (Fin segs.length)),
      segs.length = 3 ∧ IsStrictLowerEnvWitness segs pts seq ∧ seq.length = 7) ∧
    (∃ C : Nat, 0 < C ∧ ∀ segs : List (LineSeg ℚ),
      let res := hershberger89Env segs
      (∀ x : ℚ, pwEnvEval res.1 x = segListEnv segs x) ∧
      res.1.length ≤ dsLambda 3 segs.length ∧
      res.1.length ≤ 22 * segs.length * invAck (2 * segs.length) ∧
      res.2 ≤ C * segs.length * (Nat.log 2 segs.length + 1)) :=
  ⟨lower_envelope_segments_theta, lower_envelope_3seg_7piece_real,
   hershberger89_envelope_correct_and_nlogn⟩

/-- Geometric complexity jump from lines (`≤ n`) and rays (`≤ 2n - 1`) to arbitrary segments
(`7 > 2 * 3 - 1 = 5` already at `n = 3`, and `Ω(n α(n))` asymptotically). -/
theorem envelope_lines_rays_segments_separation :
    (∀ {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
      {segs : List (LineSeg K)} {pts : List K} {seq : List (Fin segs.length)},
      IsStrictLowerEnvWitness segs pts seq →
      (∃ L R : K, ∀ s ∈ segs, s.xL = L ∧ s.xR = R) →
      IsDSSeq 1 seq ∧ seq.length ≤ segs.length) ∧
    (∀ {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
      {segs : List (LineSeg K)} {pts : List K} {seq : List (Fin segs.length)},
      IsStrictLowerEnvWitness segs pts seq →
      ((∃ L : K, ∀ s ∈ segs, s.xL = L) ∨ (∃ R : K, ∀ s ∈ segs, s.xR = R)) →
      IsDSSeq 2 seq ∧ seq.length ≤ if segs.length = 0 then 0 else 2 * segs.length - 1) ∧
    (∃ (segs : List (LineSeg ℝ)) (pts : List ℝ) (seq : List (Fin segs.length)),
      segs.length = 3 ∧ IsStrictLowerEnvWitness segs pts seq ∧
      2 * segs.length - 1 < seq.length) := by
  refine ⟨fun hw hd => lower_envelope_lines_upper hw hd,
    fun hw hr => lower_envelope_rays_upper hw hr, ?_⟩
  obtain ⟨segs, pts, seq, hlen, hw, h7⟩ := lower_envelope_3seg_7piece_real
  exact ⟨segs, pts, seq, hlen, hw, by omega⟩

/-! ## Section 3: Cross-Domain Bridges (`BenOr83`, `PlanarSeparator`, `LT82`, & `GrandBarrier`) -/

/-- **Bridge 1 (`BenOr83ElementDistinctnessLBTheorem`):**
Pairs `Hershberger 1989`'s `O(n log n)` segment lower-envelope algorithm and `Θ(n α(n))`
combinatorial envelope complexity with `Ben-Or 1983`'s `Ω(n log n)` algebraic computation tree
lower bound on `ED_nᶜ` (`elementDistinctness_compl_act_lb`, under `MilnorThomRealBound 2`) and
its matching `O(n log n)` division-free merge-sort ACT upper bound (`edUpperBoundACT`). -/
theorem bridge_hershberger_nlogn_and_benor83_act :
    (∃ C : Nat, 0 < C ∧ ∀ segs : List (LineSeg ℚ),
      let res := hershberger89Env segs
      (∀ x : ℚ, pwEnvEval res.1 x = segListEnv segs x) ∧
      res.1.length ≤ dsLambda 3 segs.length ∧
      res.1.length ≤ 22 * segs.length * invAck (2 * segs.length) ∧
      res.2 ≤ C * segs.length * (Nat.log 2 segs.length + 1)) ∧
    (PNP.BenOr83MilnorThomBettiCore.MilnorThomRealBound 2 → ∀ {n : Nat}, 2 ≤ n →
      ∀ (T : PNP.BenOr83AlgebraicCompTreeCore.ACT ℝ n),
        T.WellDefined →
        T.acceptSet = (PNP.BenOr83ElementDistinctnessLBTheorem.elementDistinctnessSet n)ᶜ →
        (((n / 2 : Nat) : ℝ) * Real.logb 2 ((n / 2 : Nat) : ℝ) - 2 * (n : ℝ)) / 6 ≤
          (T.depth : ℝ)) ∧
    (∀ n : Nat,
      (PNP.BenOr83ElementDistinctnessLBTheorem.edUpperBoundACT n).IsDivFree ∧
      (PNP.BenOr83ElementDistinctnessLBTheorem.edUpperBoundACT n).acceptSet =
        PNP.BenOr83ElementDistinctnessLBTheorem.elementDistinctnessSet n) :=
  ⟨hershberger89_envelope_correct_and_nlogn,
   fun hMT {_} hn T hwd hdec =>
     PNP.BenOr83ElementDistinctnessLBTheorem.elementDistinctness_compl_act_lb hMT hn T hwd hdec,
   fun n =>
     ⟨PNP.BenOr83ElementDistinctnessLBTheorem.edUpperBoundACT_isDivFree n,
      PNP.BenOr83ElementDistinctnessLBTheorem.edUpperBoundACT_acceptSet n⟩⟩

/-- **Bridge 2 (`PlanarSeparatorLiptonTarjan79Atlas`):**
Contrasts planar graph `2√2 √n` separator structure and Valiant linear-size superconcentrator
non-planarity against the non-planar `Θ(n α(n))` segment lower-envelope complexity (`λ_3(n)` vs.
linear planar/ray envelopes `λ_2(n) = 2n - 1`). -/
theorem bridge_ds_envelopes_and_planar_separators :
    (∀ n : Nat,
      (∃ (segs : List (LineSeg ℝ)) (pts : List ℝ) (seq : List (Fin segs.length)),
        segs.length = n ∧ IsStrictLowerEnvWitness segs pts seq ∧
        n * invAck n ≤ 16 * seq.length) ∧
      dsLambda 3 n ≤ 22 * n * invAck (2 * n)) ∧
    (∀ {U : Type} [Fintype U] [DecidableEq U] {G : SimpleGraph U},
      PNP.LT79.IsPlanarGraph G →
      ∀ (w : U → ℚ), (∀ u, 0 ≤ w u) → ∑ u, w u ≤ 1 →
      ∃ A B C : Finset U,
        PNP.LT79.IsSeparation G.Adj A B C ∧
        PNP.LT79.wt w A ≤ 2 / 3 ∧
        PNP.LT79.wt w B ≤ 2 / 3 ∧
        C.card ^ 2 ≤ 8 * Fintype.card U) ∧
    (∀ n : Nat, 147457 ≤ n →
      ¬ PNP.LT79.IsPlanarGraph
        (PNP.PlanarSeparatorLiptonTarjan79Atlas.iodagSimpleGraph
          (PNP.SuperconcentratorGraphCore.valiantSC n))) :=
  ⟨fun n => ⟨wiernik_sharir88_lower_envelope_omega_n_alpha n, (hart_sharir_lambda3_theta n).2⟩,
   PNP.PlanarSeparatorLiptonTarjan79Atlas.planar_separator_lipton_tarjan79_atlas.1,
   PNP.PlanarSeparatorLiptonTarjan79Atlas.planar_separator_lipton_tarjan79_atlas.2.2.2.1⟩

/-- **Bridge 3 (`LT82TightTimeSpaceTheorem`):**
Contrasts `Lengauer–Tarjan 1982` DAG pebbling time–space trade-offs (`T · S = Θ(n²)` on
bit-reversal DAGs and `2^{Ω(r)}` blowup on stacked superconcentrators) with `Hart–Sharir 1986`
path-compression tree work governed by `α(n)` (`λ_3(n) = Θ(n α(n))`). -/
theorem bridge_hart_sharir_trees_and_lt82_pebbling :
    (∀ n : Nat, n * invAck n ≤ 4 * dsLambda 3 n ∧ dsLambda 3 n ≤ 22 * n * invAck (2 * n)) ∧
    (∀ m : Nat,
      (∀ strat : PNP.LT82BlackPebbleTradeoffCore.PebStrategy
          (PNP.LT82BlackPebbleTradeoffCore.bitRevGraph m)
          {PNP.LT82BlackPebbleTradeoffCore.bitRevSink m},
        (2 ^ m) ^ 2 ≤
          32 * PNP.LT82BlackPebbleTradeoffCore.pebTime strat *
            PNP.LT82BlackPebbleTradeoffCore.pebSpace strat) ∧
      (∀ S : Nat, 3 ≤ S →
        ∃ strat : PNP.LT82BlackPebbleTradeoffCore.PebStrategy
            (PNP.LT82BlackPebbleTradeoffCore.bitRevGraph m)
            (PNP.LT82BlackPebbleTradeoffCore.bitRevOutputs m),
          PNP.LT82BlackPebbleTradeoffCore.pebSpace strat ≤ S ∧
          PNP.LT82BlackPebbleTradeoffCore.pebTime strat * S ≤
            3 * (2 ^ m) ^ 2 + 4 * 2 ^ m * S)) ∧
    (∀ (m r : Nat), 4 ≤ m → (hr : 1 ≤ r) →
      (∀ strat : PNP.LT82BlackPebbleTradeoffCore.PebStrategy
          (PNP.LT82BlackPebbleTradeoffCore.valiantStackedSuperconc r m)
          (PNP.LT82BlackPebbleTradeoffCore.stackedSuperconcOutputs
            (PNP.SuperconcentratorGraphCore.valiantSC m) hr),
        8 * PNP.LT82BlackPebbleTradeoffCore.pebSpace strat ≤ m →
        (m / 2) * 2 ^ (r - 1) ≤ PNP.LT82BlackPebbleTradeoffCore.pebTime strat) ∧
      (∃ strat : PNP.LT82BlackPebbleTradeoffCore.PebStrategy
          (PNP.LT82BlackPebbleTradeoffCore.valiantStackedSuperconc r m)
          (PNP.LT82BlackPebbleTradeoffCore.stackedSuperconcOutputs
            (PNP.SuperconcentratorGraphCore.valiantSC m) hr),
        PNP.LT82BlackPebbleTradeoffCore.pebSpace strat ≤ 512 * m + 1 ∧
        PNP.LT82BlackPebbleTradeoffCore.pebTime strat ≤ 512 * r * m)) :=
  ⟨hart_sharir_lambda3_theta,
   PNP.LT82TightTimeSpaceTheorem.lt82_general_dag_ts_summary.1,
   PNP.LT82TightTimeSpaceTheorem.lt82_general_dag_ts_summary.2.1⟩

/-! ## Section 4: Master Unconditional Atlas & Optional Peano-Conditional Grand Capstone -/

/-- **Master Unconditional Davenport–Schinzel & Geometric Lower-Envelope Atlas:**
Unites all flagship theorems of Modules 1–3 with live cross-domain bridges (`BenOr83`,
`PlanarSeparatorLiptonTarjan79`, `LT82`) and the unconditional `seven_way_not_inP_satWord_equivalence`
anchor from `GrandBarrierSynthesis` (strictly standard-foundations-only, zero
`Entailment.Consistent Peano` hypothesis). -/
theorem davenport_schinzel_envelopes_geom_atlas :
    -- (1) Exact `λ_1(n) = n`, `λ_2(n) = 2n - 1`, `Hart–Sharir 1986` `λ_3(n) = Θ(n α(n))`:
    ((∀ n : Nat, dsLambda 1 n = n) ∧
      (∀ n : Nat, dsLambda 2 n = if n = 0 then 0 else 2 * n - 1) ∧
      (∀ n : Nat, n * invAck n ≤ 4 * dsLambda 3 n ∧ dsLambda 3 n ≤ 22 * n * invAck (2 * n))) ∧
    -- (2) Higher-order `λ_4(n) = Θ(n 2^{α(n)})`, `Pettie 2015` exact `λ_5(n) = Θ(n α(n) 2^{α(n)})`,
    --     and general `λ_s(n)` (`s ≥ 4`):
    ((∃ N₀ : Nat, ∀ n ≥ N₀,
        n * 2 ^ invAck (2 * n) ≤ 64 * dsLambda 4 n ∧
        dsLambda 4 n ≤ 2336 * n * 2 ^ invAck (2 * n)) ∧
      (∃ (C_lo C_up N₀ : Nat), 0 < C_lo ∧ 0 < C_up ∧ ∀ n ≥ N₀,
        n * invAck (2 * n) * 2 ^ invAck (2 * n) ≤ C_lo * dsLambda 5 n ∧
        dsLambda 5 n ≤ C_up * n * invAck (2 * n) * 2 ^ invAck (2 * n)) ∧
      (∀ s : Nat, 4 ≤ s →
        let t := (s - 2) / 2
        ∃ (C N₀ : Nat), 1 ≤ C ∧ ∀ n ≥ N₀,
          n * 2 ^ Nat.choose (invAck (2 * n) - 4) t ≤ 4 * dsLambda s n ∧
          dsLambda s n ≤ C * n * (invAck (2 * n)) ^ ((t + 1) * (t + 2) / 2) *
            2 ^ Nat.choose (invAck (2 * n) + t + 4) t)) ∧
    -- (3) `Wiernik–Sharir 1988` `Θ(n α(n))` segment lower envelopes + `Hershberger 1989` `O(n log n)`:
    ((∀ n : Nat,
        ∃ (segs : List (LineSeg ℝ)) (pts : List ℝ) (seq : List (Fin segs.length)),
          segs.length = n ∧ IsStrictLowerEnvWitness segs pts seq ∧
          n * invAck n ≤ 16 * seq.length) ∧
      (∃ C : Nat, 0 < C ∧ ∀ segs : List (LineSeg ℚ),
        let res := hershberger89Env segs
        (∀ x : ℚ, pwEnvEval res.1 x = segListEnv segs x) ∧
        res.1.length ≤ dsLambda 3 segs.length ∧
        res.1.length ≤ 22 * segs.length * invAck (2 * segs.length) ∧
        res.2 ≤ C * segs.length * (Nat.log 2 segs.length + 1))) ∧
    -- (4) Live bridges (`BenOr83` ACT LB, `PlanarSeparator` Valiant non-planarity, `LT82` bit-rev,
    --     and `GrandBarrierSynthesis` unconditional 7-way `¬ InP satWord` equivalence):
    ((PNP.BenOr83MilnorThomBettiCore.MilnorThomRealBound 2 → ∀ {n : Nat}, 2 ≤ n →
        ∀ (T : PNP.BenOr83AlgebraicCompTreeCore.ACT ℝ n),
          T.WellDefined →
          T.acceptSet = (PNP.BenOr83ElementDistinctnessLBTheorem.elementDistinctnessSet n)ᶜ →
          (((n / 2 : Nat) : ℝ) * Real.logb 2 ((n / 2 : Nat) : ℝ) - 2 * (n : ℝ)) / 6 ≤
            (T.depth : ℝ)) ∧
      (∀ n : Nat, 147457 ≤ n →
        ¬ PNP.LT79.IsPlanarGraph
          (PNP.PlanarSeparatorLiptonTarjan79Atlas.iodagSimpleGraph
            (PNP.SuperconcentratorGraphCore.valiantSC n))) ∧
      (∀ m : Nat,
        ∀ strat : PNP.LT82BlackPebbleTradeoffCore.PebStrategy
            (PNP.LT82BlackPebbleTradeoffCore.bitRevGraph m)
            {PNP.LT82BlackPebbleTradeoffCore.bitRevSink m},
          (2 ^ m) ^ 2 ≤
            32 * PNP.LT82BlackPebbleTradeoffCore.pebTime strat *
              PNP.LT82BlackPebbleTradeoffCore.pebSpace strat) ∧
      ((¬ PNP.SATCertificate.InP PNP.SATCertificate.satWord) ↔
        (¬ PNP.SATCertificate.satExists.Evalb (M := Nat) ![]))) :=
  ⟨⟨dsLambda_one_eq, dsLambda_two_eq, hart_sharir_lambda3_theta⟩,
   ⟨lambda4_theta, pettie15_thm1_2_lambda5_theta,
    agarwal_sharir_shor_nivasch_pettie_general_bounds⟩,
   ⟨wiernik_sharir88_lower_envelope_omega_n_alpha, hershberger89_envelope_correct_and_nlogn⟩,
   ⟨bridge_hershberger_nlogn_and_benor83_act.2.1,
    bridge_ds_envelopes_and_planar_separators.2.2,
    fun m => (bridge_hart_sharir_trees_and_lt82_pebbling.2.1 m).1,
    PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence.1⟩⟩

/-- **Optional Grand Capstone (`[Entailment.Consistent Peano]` strictly isolated here):**
Links the Davenport–Schinzel order-5 `Θ(n α(n) 2^{α(n)})` theorem and `Wiernik–Sharir 1988`
lower-envelope complexity with `PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`
under Peano consistency. -/
theorem davenport_schinzel_envelopes_with_four_barrier_synthesis [Entailment.Consistent Peano] :
    (∃ (C_lo C_up N₀ : Nat), 0 < C_lo ∧ 0 < C_up ∧ ∀ n ≥ N₀,
      n * invAck (2 * n) * 2 ^ invAck (2 * n) ≤ C_lo * dsLambda 5 n ∧
      dsLambda 5 n ≤ C_up * n * invAck (2 * n) * 2 ^ invAck (2 * n)) ∧
    (∀ n : Nat,
      ∃ (segs : List (LineSeg ℝ)) (pts : List ℝ) (seq : List (Fin segs.length)),
        segs.length = n ∧ IsStrictLowerEnvWitness segs pts seq ∧
        n * invAck n ≤ 16 * seq.length) ∧
    ((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬ PNP.OracleCounterexample.RelativizedQ1 ∧ ¬ PNP.OracleCounterexample.RelativizedQ2 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ3 ∧ ¬ PNP.OracleCounterexample.RelativizedQ4 ∧
      (∀ q : PNP.BinaryMachine.Word,
        PNP.OracleCounterexample.counterexampleOracle q = PNP.CircuitClosureOracle.bstar q) ∧
      (Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) ∧
      (∃ p₁ p₂ : PNP.BinaryMachine.Program,
        (∀ (x : PNP.BinaryMachine.Word) (m T : Nat) (w : PNP.BinaryMachine.Word), w.length = m →
          PNP.BinaryMachine.evaluate p₁ (x ++ w) T = PNP.BinaryMachine.evaluate p₂ (x ++ w) T) ∧
        (∀ (x : PNP.BinaryMachine.Word) (m T : Nat),
          PNP.SATCertificate.compileTableauWord p₁ x m T ≠
            PNP.SATCertificate.compileTableauWord p₂ x m T))) :=
  ⟨pettie15_thm1_2_lambda5_theta, wiernik_sharir88_lower_envelope_omega_n_alpha,
   PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1⟩

end PNP.DavenportSchinzelEnvelopesGeomAtlas
