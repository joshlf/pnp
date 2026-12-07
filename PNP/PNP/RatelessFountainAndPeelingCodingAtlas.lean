/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Luby02SolitonFountainRippleCore
import PNP.Shokrollahi06RaptorPrecodeLinearCore
import PNP.LMSS01PeelingDensityEvolutionCore
import PNP.McM56EntropyOptimalityTheorem
import PNP.UniqueDecodabilityMcMillan56Atlas
import PNP.GoodLTCAndQLDPCNLTSAtlas
import PNP.BoundaryExpanderKCNFCore
import PNP.GrandBarrierSynthesis

/-!
# Rateless Fountain Codes and Peeling Decoders: Coding Atlas

This atlas integrates the three core modules on rateless erasure codes and peeling decoders and
connects them, without direct `import Mathlib.*` statements or custom axioms, to the live
repository trunks on noiseless source coding, sparse `𝔽₂` expander systems, and barriers:

* `PNP.Luby02SolitonFountainRippleCore` — LT codes, Ideal and Robust Soliton distributions, the
  ripple, and the `Ω(k log k)` coverage barrier (Luby, `doi:10.1109/SFCS.2002.1181950`);
* `PNP.Shokrollahi06RaptorPrecodeLinearCore` — Raptor codes, constant average degree, and the
  necessity of an outer precode (Shokrollahi, `doi:10.1109/TIT.2006.874390`);
* `PNP.LMSS01PeelingDensityEvolutionCore` — irregular density evolution, the stability condition,
  and capacity-approaching heavy-tail / Poisson ensembles (Luby, Mitzenmacher, Shokrollahi, and
  Spielman, `doi:10.1109/18.910575` and `doi:10.1109/18.910576`; Richardson and Urbanke,
  `doi:10.1109/18.910577`).

1. **Bridge 1 (`bridge_source_coding_degree_header`, Peano-free):** the degree of an LT encoding
   symbol under the Ideal Soliton distribution is a source with binary entropy at most `log₂ k`
   (`solitonDist_entropy_le_log`, by Gibbs' inequality from
   `PNP.McM56EntropyOptimalityTheorem`); it cannot be coded below its entropy by any uniquely
   decodable code and can be coded prefix-free within `log₂ k + 1` expected bits.
2. **Bridge 2 (`bridge_unique_decodability_counting`, Peano-free):** unique decodability as a
   counting constraint: the McMillan inequality for source codes
   (`PNP.McM56McMillanAndSardinasCore`, packaged in `PNP.UniqueDecodabilityMcMillan56Atlas`) next
   to the erasure-channel converse `k ≤ n`, the injectivity certificate from successful peeling,
   and the failure of every decoder on an uncovered symbol.
3. **Bridge 3 (`bridge_expander_peeling_vs_resolution`, Peano-free):** on every
   `(r, 2)`-boundary expander, peeling corrects *all* erasure patterns of size at most `r`
   (`boundary_expander_peeling_corrects`, in the style of Sipser and Spielman, *"Expander
   codes"*, *IEEE Transactions on Information Theory* 42(6):1710–1722, 1996,
   `doi:10.1109/18.556667`). For the explicit expander of `PNP.ABSRWBoundaryExpansion` this gives
   `explicit_expander_ldpc_corrects_erasures` (`n / 604` erasures), while the same matrix yields
   `𝔽₂` systems that need linear width and exponential size in `DAG`-resolution
   (`PNP.BSWWidthSizeAndExpanderRes`, `PNP.BoundaryExpanderKCNFCore`).
4. **Bridge 4 (`bridge_gf2_resxor_scope_fence`, Peano-free):** the `GF(2)` / `Res(⊕)` scope
   fence. Sparse parity-check systems are linear systems over `𝔽₂` (Gaussian-elimination cost
   model at most `(m + n)³`) and are refuted in linear size by `Res(⊕)`, which `p`-simulates
   `DAG`-resolution (`PNP.GoodLTCAndQLDPCNLTSAtlas.bridge_gf2_collapse_and_open_guards`). The
   hardness in Bridge 3 is therefore specific to `DAG`-resolution.
5. **Witnesses, Peano-free core, and the single Peano-gated capstone:** `decide_atlas_witnesses`
   (Hamming-code peeling and a stopping set), `rateless_fountain_peeling_unconditional_core`
   (no arithmetic-consistency hypothesis), and `rateless_fountain_and_peeling_grand_capstone`,
   the only theorem assuming `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, which
   it uses solely for the components taken from `PNP.GrandBarrierSynthesis` and
   `PNP.UniqueDecodabilityMcMillan56Atlas`.

## Honest Scope Boundary

The coding theorems are proved at the level of exact finite combinatorics (release counts,
coverage, peeling on concrete graphs and on boundary expanders) and of density evolution (the
asymptotic recursion for irregular ensembles and Raptor inner codes). Finite-length concentration
around density evolution is not formalized. No statement here is a circuit, Frege, or `Res(⊕)`
lower bound, and `P` versus `NP` remains open.

## Prior-Art Credit

This formalization complements without duplicating:
- `https://github.com/google-deepmind/formal-papers` (commit `91adefe6`): peeling to the `2`-core
  of uniform `k`-regular random bipartite graphs (`TwoCorePeeling.lean`), regular Gallager
  ensembles (`GallagerEnsemble.lean`), `StoppingDistance.lean`, and
  `TannerGraph/BeliefPropagation.lean`;
- `https://github.com/quantum-atlas-ai/qatlib` (commit `70cd56c9`): quantum one-shot LDPC decoding
  (`Qatlib/Papers/OneShotLDPC23`).

Those developments treat regular ensembles and quantum codes; rateless LT and Raptor codes,
irregular density evolution, the stability condition, and heavy-tail / Poisson sequences are
treated here.
-/

set_option autoImplicit false

namespace PNP.RatelessFountainAndPeelingCodingAtlas

open Finset Filter
open scoped BigOperators Topology
open PNP.Luby02SolitonFountainRippleCore
open PNP.Shokrollahi06RaptorPrecodeLinearCore
open PNP.LMSS01PeelingDensityEvolutionCore

/-! ## Section 1: Bridge 1 — Noiseless Source Coding of the LT Degree Header -/

/-- The Ideal Soliton distribution as a real distribution on `Fin k`, indexed by `i = d - 1`. -/
noncomputable def solitonDist (k : ℕ) (i : Fin k) : ℝ := ((idealSoliton k (i.val + 1) : ℚ) : ℝ)

/-- The Ideal Soliton distribution is a strictly positive probability distribution in the sense
of `PNP.McM56EntropyOptimalityTheorem.IsProbDist`. -/
theorem solitonDist_isProbDist (k : ℕ) (hk : 1 ≤ k) :
    PNP.McM56EntropyOptimalityTheorem.IsProbDist (solitonDist k) := by
  constructor
  · intro i
    have h := idealSoliton_pos (k := k) (d := i.val + 1) (by omega) (by omega)
    unfold solitonDist
    exact_mod_cast h
  · unfold solitonDist
    rw [Fin.sum_univ_eq_sum_range (fun i => ((idealSoliton k (i + 1) : ℚ) : ℝ)) k, ← Rat.cast_sum,
      idealSoliton_sum_range k hk, Rat.cast_one]

/-- **Entropy of the degree header:** by Gibbs' inequality against the uniform distribution, the
binary entropy of the Ideal Soliton degree distribution is at most `log₂ k`. -/
theorem solitonDist_entropy_le_log (k : ℕ) (hk : 1 ≤ k) :
    PNP.McM56EntropyOptimalityTheorem.shannonEntropyD 2 (solitonDist k) ≤ Real.logb 2 (k : ℝ) := by
  have hp := solitonDist_isProbDist k hk
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hq : ∑ _i : Fin k, (1 / (k : ℝ)) ≤ 1 := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact (mul_one_div_cancel hk0.ne').le
  have h := PNP.McM56EntropyOptimalityTheorem.gibbs_inequality (D := 2) (le_refl 2)
    (q := fun _ : Fin k => 1 / (k : ℝ)) hp (fun _ => by positivity) hq
  calc PNP.McM56EntropyOptimalityTheorem.shannonEntropyD 2 (solitonDist k)
      ≤ ∑ i : Fin k, solitonDist k i * Real.logb ((2 : ℕ) : ℝ) (1 / (1 / (k : ℝ))) := h
    _ = Real.logb 2 (k : ℝ) := by
        rw [← sum_mul, hp.2, one_mul, one_div_one_div]
        norm_num

/-- **Bridge 1 (`bridge_source_coding_degree_header`, Peano-free):** the degree of an LT encoding
symbol drawn from the Ideal Soliton distribution on `k ≥ 2` input symbols
1. cannot be described by any uniquely decodable binary code with fewer than `H₂(ρ)` expected
   bits (Shannon's noiseless lower bound through the McMillan inequality), and
2. can be described by a prefix-free binary code with fewer than `log₂ k + 1` expected bits
   (Shannon–Fano code plus `H₂(ρ) ≤ log₂ k`). -/
theorem bridge_source_coding_degree_header (k : ℕ) (hk : 2 ≤ k) :
    (∀ c : PNP.McM56UniqueDecodabilityCore.CodeBook (Fin k) Bool,
      PNP.McM56UniqueDecodabilityCore.IsUniquelyDecodable c →
      PNP.McM56EntropyOptimalityTheorem.shannonEntropyD 2 (solitonDist k) ≤
        PNP.McM56EntropyOptimalityTheorem.expectedLength (solitonDist k) c) ∧
    (∃ c : PNP.McM56UniqueDecodabilityCore.CodeBook (Fin k) Bool,
      PNP.McM56UniqueDecodabilityCore.IsPrefixFree c ∧
      PNP.McM56EntropyOptimalityTheorem.expectedLength (solitonDist k) c <
        Real.logb 2 (k : ℝ) + 1) := by
  have hp := solitonDist_isProbDist k (by omega)
  have hcard : 2 ≤ Fintype.card Bool := by simp
  have hanchor := PNP.McM56EntropyOptimalityTheorem.mcm56_gibbs_and_shannon_noiseless_bound
  constructor
  · intro c hud
    have h := hanchor.2.1 (m := k) (Γ := Bool) hcard hp c hud
    rwa [Fintype.card_bool] at h
  · obtain ⟨c, hc, hlen⟩ := hanchor.2.2.1 (m := k) (Γ := Bool) hk hcard hp
    rw [Fintype.card_bool] at hlen
    exact ⟨c, hc, lt_of_lt_of_le hlen (by linarith [solitonDist_entropy_le_log k (by omega)])⟩

/-! ## Section 2: Bridge 2 — Unique Decodability: Kraft–McMillan versus Counting on Erasures -/

/-- **Bridge 2 (`bridge_unique_decodability_counting`, Peano-free):** unique decodability imposes
a counting constraint both for noiseless source codes and for rateless erasure codes.
1. McMillan: every uniquely decodable code satisfies the Kraft inequality.
2. LT counting converse: an injective LT encoding of `k` bits uses at least `k` symbols.
3. Successful peeling certifies injectivity of the LT encoding.
4. An uncovered input symbol refutes injectivity, for every decoder. -/
theorem bridge_unique_decodability_counting :
    (∀ {S Γ : Type} [Fintype S] [Fintype Γ], 0 < Fintype.card Γ →
      ∀ c : PNP.McM56UniqueDecodabilityCore.CodeBook S Γ,
        PNP.McM56UniqueDecodabilityCore.IsUniquelyDecodable c →
        PNP.McM56UniqueDecodabilityCore.kraftSum c ≤ 1) ∧
    (∀ {k : ℕ} (syms : List (Finset (Fin k))),
      Function.Injective (ltEncode syms) → k ≤ syms.length) ∧
    (∀ {k : ℕ} (syms : List (Finset (Fin k))) (n : ℕ),
      peel syms n = univ → Function.Injective (ltEncode syms)) ∧
    (∀ {k : ℕ} (syms : List (Finset (Fin k))) (j : Fin k),
      ¬ Covered syms j → ¬ Function.Injective (ltEncode syms)) :=
  ⟨fun hΓ c hud => PNP.McM56McMillanAndSardinasCore.mcm56_mcmillan_inequality hΓ c hud,
   fun syms h => ltEncode_injective_length syms h,
   fun syms n h => peel_univ_injective syms n h,
   fun syms j h => ltEncode_not_injective_of_uncovered syms j h⟩

/-! ## Section 3: Bridge 3 — Boundary Expanders: Peeling Succeeds where Resolution Is Hard -/

/-- The check sets of a `0/1` matrix `A` read as a parity-check graph whose *rows* are code
positions (variable nodes) and whose *columns* are parity checks: check `j` contains the rows `i`
with `A i j = true`. -/
def checkSets {m n : ℕ} (A : PNP.ExtendedFregeTFNPWitnessing.F2Matrix m n) :
    List (Finset (Fin m)) :=
  (List.finRange n).map (fun j => univ.filter (fun i => A i j = true))

/-- **Expander codes correct a linear number of erasures by peeling (Sipser–Spielman style):** if
`A` is an `(r, 2)`-boundary expander in the sense of `PNP.ABSRWGenerator.IsBoundaryExpander`
(every set of at most `r` rows has at least twice as many unique-neighbour columns as rows), then
the peeling decoder recovers *every* erasure pattern `E` of at most `r` positions within `|E|`
rounds. -/
theorem boundary_expander_peeling_corrects {m n r : ℕ}
    (A : PNP.ExtendedFregeTFNPWitnessing.F2Matrix m n)
    (hexp : PNP.ABSRWGenerator.IsBoundaryExpander A r 2) (E : Finset (Fin m)) (hE : E.card ≤ r) :
    peelFrom (checkSets A) (univ \ E) E.card = univ := by
  apply peelFrom_univ_of_unique_neighbors
  intro U hUE hne
  have hlen : U.toList.length ≤ r := by
    rw [length_toList]
    exact (card_le_card hUE).trans hE
  have h2 := hexp U.toList (nodup_toList U) hlen
  have hpos : 0 < (PNP.ABSRWGenerator.uniqueNeighbors A U.toList).length := by
    rw [length_toList] at h2
    have hc : 0 < U.card := card_pos.mpr hne
    omega
  obtain ⟨j, hj⟩ := List.exists_mem_of_length_pos hpos
  rw [PNP.ABSRWGenerator.mem_uniqueNeighbors_iff] at hj
  unfold PNP.ABSRWGenerator.colDegIn at hj
  obtain ⟨i, hi⟩ := List.length_eq_one_iff.mp hj
  refine ⟨univ.filter (fun i => A i j = true), ?_, i, ?_⟩
  · exact List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
  · ext x
    simp only [mem_inter, mem_filter, mem_univ, true_and, mem_singleton]
    have hx : x ∈ U.toList.filter (fun i => A i j) ↔ x = i := by
      rw [hi]
      simp
    rw [List.mem_filter, mem_toList] at hx
    constructor
    · rintro ⟨hA, hxU⟩
      exact hx.mp ⟨hxU, hA⟩
    · intro h
      have h' := hx.mpr h
      exact ⟨h'.2, h'.1⟩

/-- **The explicit expander as an erasure code:** for `n ≥ 8`, the parity-check graph of
`PNP.ABSRWGenerator.explicitExpanderMat n` (`2 n` positions of degree `8`, `n` checks) corrects
every erasure pattern of at most `n / 604` positions by peeling. -/
theorem explicit_expander_ldpc_corrects_erasures (n : ℕ) (hn : 8 ≤ n) (E : Finset (Fin (2 * n)))
    (hE : E.card ≤ n / 604) :
    peelFrom (checkSets (PNP.ABSRWGenerator.explicitExpanderMat n)) (univ \ E) E.card = univ :=
  boundary_expander_peeling_corrects _
    (PNP.ABSRWGenerator.explicitExpanderMat_boundary_expander n hn) E hE

/-- **Bridge 3 (`bridge_expander_peeling_vs_resolution`, Peano-free):** the same explicit sparse
`𝔽₂` expander plays two opposite roles.
1. As a parity-check graph it is an erasure code on which linear-time peeling corrects every
   pattern of at most `n / 604` erasures.
2. As the unsatisfiable linear system `expanderMod2CNF n` it requires linear width and
   exponential size in `DAG`-resolution (for `n ≥ 1208`).
3. Its universal constant-width `k`-CNF family is unsatisfiable, of width at most `17`, with
   linearly many clauses. -/
theorem bridge_expander_peeling_vs_resolution :
    (∀ (n : ℕ), 8 ≤ n → ∀ E : Finset (Fin (2 * n)), E.card ≤ n / 604 →
      peelFrom (checkSets (PNP.ABSRWGenerator.explicitExpanderMat n)) (univ \ E) E.card = univ) ∧
    (∀ {n : ℕ}, 1208 ≤ n →
      (∀ π : PNP.DAGResolutionWidthSize.DAGResProof (PNP.BoundaryExpanderKCNFCore.expanderMod2CNF n),
        2 * ((n / 604) / 2 + 1) ≤ π.width) ∧
      (∀ π : PNP.DAGResolutionWidthSize.DAGResProof (PNP.BoundaryExpanderKCNFCore.expanderMod2CNF n),
        2 ^ ((2 * ((n / 604) / 2 + 1) - 8) ^ 2 / (8 * n)) ≤ π.size)) ∧
    (∀ n : ℕ, (PNP.BoundaryExpanderKCNFCore.universalExpanderKCNF n).Unsatisfiable ∧
      (8 ≤ n → ∀ c ∈ PNP.BoundaryExpanderKCNFCore.universalExpanderKCNF n, c.length ≤ 17) ∧
      (PNP.BoundaryExpanderKCNFCore.universalExpanderKCNF n).length ≤ 13635 * n + 2) :=
  ⟨explicit_expander_ldpc_corrects_erasures,
   fun hn => PNP.GoodLTCAndQLDPCNLTSAtlas.bridge_expander_hardness_beyond_char_two.1 hn,
   fun n => ⟨PNP.BoundaryExpanderKCNFCore.universalExpanderKCNF_unsat n,
     (PNP.BoundaryExpanderKCNFCore.universalExpanderKCNF_props n).2.1,
     (PNP.BoundaryExpanderKCNFCore.universalExpanderKCNF_props n).2.2.2⟩⟩

/-! ## Section 4: Bridge 4 — the `GF(2)` / `Res(⊕)` Scope Fence -/

/-- The Gaussian-elimination cost model `m · n · (m + n)` of
`PNP.QuantumTannerAndLiftedProductQLDPCCore` for an `m × n` system over `𝔽₂` is at most
`(m + n)³`. -/
theorem gaussianEliminationOps_le_cube (m n : ℕ) :
    PNP.QuantumTannerAndLiftedProductQLDPCCore.gaussianEliminationOps m n ≤ (m + n) ^ 3 := by
  unfold PNP.QuantumTannerAndLiftedProductQLDPCCore.gaussianEliminationOps
  calc m * n * (m + n) ≤ (m + n) * (m + n) * (m + n) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.le_add_right m n) (Nat.le_add_left n m))
    _ = (m + n) ^ 3 := by ring

/-- **Bridge 4 (`bridge_gf2_resxor_scope_fence`, Peano-free):** sparse parity-check systems are
*not* a source of lower bounds beyond `DAG`-resolution.
1. Erasure decoding of every LT, Raptor, or LDPC code is the solution of a linear system over
   `𝔽₂`; in the Gaussian-elimination cost model of the live quantum-code trunk this takes at most
   `m · n · (m + n) ≤ (m + n)³` operations, and peeling only improves this to linear time.
2. `Res(⊕)` is sound, `p`-simulates `DAG`-resolution, and refutes every certified inconsistent
   `𝔽₂` unit system in linear size.
3. In characteristic two every element is its own negative: `a + a = 0` in `ZMod 2`, the
   cancellation that makes parity checks, XOR encoding symbols, and peeling work.

Hence the hardness results of Bridge 3 are specific to `DAG`-resolution, and no statement of
this atlas yields a `Res(⊕)`, Frege, or circuit lower bound. -/
theorem bridge_gf2_resxor_scope_fence :
    (∀ m n : ℕ,
      PNP.QuantumTannerAndLiftedProductQLDPCCore.gaussianEliminationOps m n ≤ (m + n) ^ 3) ∧
    ((∀ {n : ℕ} {cnf : PNP.PigeonholeTreeResolution.CNF n},
        PNP.ResXorLinearAlgebraCore.DAGResXorProof cnf → cnf.Unsatisfiable) ∧
      PNP.BussFregePHP.PSimulates PNP.ResXorLinearAlgebraCore.dagResXorSystem
        PNP.BoundedDepthFregeAndInterpolation.dagResSystem ∧
      (∀ {n : ℕ} (cnf : PNP.PigeonholeTreeResolution.CNF n)
          (ls : List (PNP.PigeonholeTreeResolution.Lit n)), (∀ l ∈ ls, [l] ∈ cnf) →
        PNP.ResXorLinearAlgebraCore.isLinTautCert
            (ls.map fun l => (PNP.ResXorLinearAlgebraCore.litToLinLit l).neg)
            (ls.map fun l => (PNP.ResXorLinearAlgebraCore.litToLinLit l).neg) = true →
        ∃ π : PNP.ResXorLinearAlgebraCore.DAGResXorProof cnf, π.size ≤ 2 * ls.length + 1)) ∧
    (∀ a : ZMod 2, a + a = 0) :=
  ⟨gaussianEliminationOps_le_cube,
   ⟨PNP.GoodLTCAndQLDPCNLTSAtlas.bridge_gf2_collapse_and_open_guards.2.1.2.1,
    PNP.GoodLTCAndQLDPCNLTSAtlas.bridge_gf2_collapse_and_open_guards.2.1.2.2.1,
    PNP.GoodLTCAndQLDPCNLTSAtlas.bridge_gf2_collapse_and_open_guards.2.1.2.2.2⟩,
   PNP.GoodLTCAndQLDPCNLTSAtlas.bridge_expander_hardness_beyond_char_two.2.2.2.2⟩

/-! ## Section 5: Concrete Parity-Check Witnesses -/

/-- The three parity checks of a `[7, 4, 3]` Hamming code on positions `0, …, 6`. -/
def hammingChecks : List (Finset (Fin 7)) := [{0, 1, 2, 4}, {1, 2, 3, 5}, {0, 2, 3, 6}]

/-- A `3 × 3` matrix with rows as code positions and columns as checks. -/
def toyCheckMatrix : PNP.ExtendedFregeTFNPWitnessing.F2Matrix 3 3 :=
  fun i j => decide (i.val ≤ j.val)

/-- **Finite witnesses (`decide_atlas_witnesses`):**
1. on the `[7, 4, 3]` Hamming checks, the erasure pattern `{4, 5, 6}` is corrected by one round of
   peeling;
2. the erasure pattern `{0, 1, 3}` is a stopping set: every check meets it in `0` or `2`
   positions, and peeling recovers none of its positions;
3. `checkSets` of the triangular toy matrix lists the checks `{0}`, `{0, 1}`, `{0, 1, 2}`, on
   which peeling from nothing recovers everything in three rounds. -/
theorem decide_atlas_witnesses :
    peelFrom hammingChecks (univ \ {4, 5, 6}) 1 = univ ∧
    ((∀ S ∈ hammingChecks, (S ∩ ({0, 1, 3} : Finset (Fin 7))).card ≠ 1) ∧
      peelFrom hammingChecks (univ \ {0, 1, 3}) 3 = univ \ {0, 1, 3}) ∧
    (checkSets toyCheckMatrix = [{0}, {0, 1}, {0, 1, 2}] ∧
      peelFrom (checkSets toyCheckMatrix) ∅ 3 = univ) := by
  refine ⟨by decide +kernel, ⟨by decide +kernel, by decide +kernel⟩, by decide +kernel,
    by decide +kernel⟩

/-! ## Section 6: Peano-Free Unconditional Core -/

/-- **Peano-free unconditional core (`rateless_fountain_peeling_unconditional_core`):** the
flagship results of the three core modules and the bridges, with no arithmetic-consistency
hypothesis.
1. **Luby:** the Ideal Soliton distribution releases an encoding symbol with probability exactly
   `1 / k` at every stage; its ripple nevertheless goes extinct with probability at least
   `4 ^ (-c)` at overhead factor `c`; and coverage with failure probability `k ^ (-c)` forces
   `(c / 2) · k · ln k` edges.
2. **Shokrollahi:** for `D + 1 ≥ 4 (1 + ε) / ε` the output distribution `Ω_D` makes strict
   belief-propagation progress on `[0, 1 - δ]`, the unrecovered fraction drops below
   `δ = (ε / 4) / (1 + ε)`, it never drops below `exp (-(1 + ε / 2) (2 + ln D)) > 0`, and the
   average degree is at most `2 + ln D`.
3. **Luby–Mitzenmacher–Shokrollahi–Spielman and Richardson–Urbanke:** peeling succeeds exactly
   when density evolution has no fixed point in `(0, ε]`; convergence forces the stability
   condition `ε · λ'(0) · ρ'(1) ≤ 1`; an irregular rate-`1/2` ensemble succeeds at `ε = 0.43`
   where the `(3, 6)`-regular ensemble fails; and heavy-tail / Poisson ensembles decode every
   `ε ≤ (1 - R) · D / (D + 1)`.
4. **Bridges:** `H₂(ρ) ≤ log₂ k` for the degree header, linear-erasure correction by peeling on
   the explicit expander, and the cubic Gaussian-elimination bound. -/
theorem rateless_fountain_peeling_unconditional_core :
    ((∀ k L : ℕ, 1 ≤ L → L ≤ k →
        ∑ d ∈ Icc 1 k, idealSoliton k d * releaseProb k d L = 1 / (k : ℚ)) ∧
      (∀ k c : ℕ, 2 ≤ k → (1 / 4 : ℚ) ^ c ≤ (1 - 1 / (k : ℚ)) ^ (c * k)) ∧
      (∀ (k n : ℕ) (a c : ℝ), 1 ≤ k → 0 ≤ a → 2 * a ≤ (k : ℝ) →
        (1 - a / (k : ℝ)) ^ n ≤ (k : ℝ) ^ (-c) →
        c / 2 * (k : ℝ) * Real.log (k : ℝ) ≤ a * (n : ℝ))) ∧
    (∀ {ε : ℝ}, 0 < ε → ∀ D : ℕ, 4 * (1 + ε) / ε ≤ (D : ℝ) + 1 →
      (∀ {x : ℝ}, 0 ≤ x → x ≤ 1 - ε / (4 * (1 + ε)) →
        Real.exp (-((1 + ε / 2) * raptorDeriv ε D x)) < 1 - x) ∧
      (∃ n, raptorIter ε D n < ε / (4 * (1 + ε))) ∧
      (∀ n, 0 < Real.exp (-((1 + ε / 2) * (2 + Real.log (D : ℝ)))) ∧
        Real.exp (-((1 + ε / 2) * (2 + Real.log (D : ℝ)))) ≤ raptorIter ε D (n + 1)) ∧
      raptorDeriv ε D 1 ≤ 2 + Real.log (D : ℝ)) ∧
    ((∀ (P : DegreePair) {ε : ℝ}, 0 ≤ ε → ε ≤ 1 →
        (Tendsto (P.iter ε ε) atTop (𝓝 0) ↔
          ∀ x, 0 < x → x ≤ ε → deMap ε P.lam P.rho x < x)) ∧
      (∀ (P : DegreePair) {ε l0 r1 x₀ : ℝ}, 0 ≤ ε → ε ≤ 1 → HasDerivAt P.lam l0 0 →
        HasDerivAt P.rho r1 1 → 0 < x₀ → x₀ ≤ 1 → Tendsto (P.iter ε x₀) atTop (𝓝 0) →
        ε * l0 * r1 ≤ 1) ∧
      (Tendsto (irregularPair.iter (43 / 100) (43 / 100)) atTop (𝓝 0) ∧
        ¬ Tendsto ((regularPair 1 4).iter (43 / 100) (43 / 100)) atTop (𝓝 0)) ∧
      (∀ (D : ℕ) (hD : 1 ≤ D) {α ε : ℝ} (hα : 0 < α), 0 ≤ ε → ε ≤ 1 →
        ε ≤ (1 - designRate (heavyTailLam D) (poissonRho α)) * ((D : ℝ) / ((D : ℝ) + 1)) →
        ∀ x₀ ∈ Set.Icc (0 : ℝ) 1,
          Tendsto ((heavyTailPoissonPair D hD α hα.le).iter ε x₀) atTop (𝓝 0))) ∧
    ((∀ k : ℕ, 1 ≤ k →
        PNP.McM56EntropyOptimalityTheorem.shannonEntropyD 2 (solitonDist k) ≤
          Real.logb 2 (k : ℝ)) ∧
      (∀ (n : ℕ), 8 ≤ n → ∀ E : Finset (Fin (2 * n)), E.card ≤ n / 604 →
        peelFrom (checkSets (PNP.ABSRWGenerator.explicitExpanderMat n)) (univ \ E) E.card =
          univ) ∧
      (∀ m n : ℕ,
        PNP.QuantumTannerAndLiftedProductQLDPCCore.gaussianEliminationOps m n ≤ (m + n) ^ 3)) :=
  ⟨⟨idealSoliton_release_uniform, idealSoliton_ripple_extinction,
     fun k n a c hk ha0 ha herr => lt_coverage_edge_lower_bound k n a c hk ha0 ha herr⟩,
   fun hε D hD =>
     ⟨fun hx0 hx1 => raptor_progress hε D hD hx0 hx1,
      raptor_inner_reaches_delta hε D hD,
      fun n => raptor_bp_alone_insufficient hε.le D n,
      raptor_avg_degree_le hε.le D⟩,
   ⟨fun P _ hε0 hε1 => P.converges_iff hε0 hε1,
    fun P _ _ _ _ hε0 hε1 hl hr hx0 hx1 hconv =>
      bec_stability_condition P hε0 hε1 hl hr hx0 hx1 hconv,
    ⟨irregular_beats_regular36.2.2.1, irregular_beats_regular36.2.2.2.1⟩,
    fun D hD _ _ hα hε0 hε1 hε => tornado_capacity_approaching D hD hα hε0 hε1 hε⟩,
   ⟨solitonDist_entropy_le_log, explicit_expander_ldpc_corrects_erasures,
    gaussianEliminationOps_le_cube⟩⟩

/-! ## Section 7: Single Optional Peano-Gated Grand Capstone -/

/-- **Grand capstone (`rateless_fountain_and_peeling_grand_capstone`):** headline results of the
rateless and peeling formalization alongside the barrier synthesis of
`PNP.GrandBarrierSynthesis`. The hypothesis
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` appears only in this theorem and is
used only for components 5 and 6, which are taken from Peano-gated live theorems.

1. Luby's uniform release probability `1 / k`.
2. Shokrollahi's inner LT code reaches the precode's erasure budget but never zero.
3. The irregular-versus-regular threshold gap at `ε = 0.43` and the necessity of the stability
   condition.
4. Peeling on the explicit boundary expander corrects `n / 604` erasures, although its
   `𝔽₂` system needs exponential-size `DAG`-resolution refutations.
5. Barrier synthesis: relativization (an oracle with `SAT^A ∈ P^A`, failing relativized `Q1` and
   `Q4`), Razborov–Rudich natural proofs, the quartic tableau blow-up, and the refutation of the
   algorithmic lower-bound hypothesis.
6. From the McMillan unique-decodability atlas: the Kraft–McMillan inequality, and the neutral
   reformulation of `SAT ∉ P` as a statement about the standard model of arithmetic.

**Scope boundary:** sparse `𝔽₂` parity-check systems are solved by Gaussian elimination and
refuted in linear size by `Res(⊕)` (`bridge_gf2_resxor_scope_fence`); nothing here is a circuit
or strong proof-system lower bound, and `P` versus `NP` remains open. -/
theorem rateless_fountain_and_peeling_grand_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (∀ k L : ℕ, 1 ≤ L → L ≤ k →
      ∑ d ∈ Icc 1 k, idealSoliton k d * releaseProb k d L = 1 / (k : ℚ)) ∧
    (∀ {ε : ℝ}, 0 < ε → ∀ D : ℕ, 4 * (1 + ε) / ε ≤ (D : ℝ) + 1 →
      (∃ n, raptorIter ε D n < ε / (4 * (1 + ε))) ∧
      (∀ n, 0 < Real.exp (-((1 + ε / 2) * (2 + Real.log (D : ℝ)))) ∧
        Real.exp (-((1 + ε / 2) * (2 + Real.log (D : ℝ)))) ≤ raptorIter ε D (n + 1))) ∧
    ((Tendsto (irregularPair.iter (43 / 100) (43 / 100)) atTop (𝓝 0) ∧
        ¬ Tendsto ((regularPair 1 4).iter (43 / 100) (43 / 100)) atTop (𝓝 0)) ∧
      (∀ (P : DegreePair) {ε l0 r1 x₀ : ℝ}, 0 ≤ ε → ε ≤ 1 → HasDerivAt P.lam l0 0 →
        HasDerivAt P.rho r1 1 → 0 < x₀ → x₀ ≤ 1 → Tendsto (P.iter ε x₀) atTop (𝓝 0) →
        ε * l0 * r1 ≤ 1)) ∧
    ((∀ (n : ℕ), 8 ≤ n → ∀ E : Finset (Fin (2 * n)), E.card ≤ n / 604 →
        peelFrom (checkSets (PNP.ABSRWGenerator.explicitExpanderMat n)) (univ \ E) E.card =
          univ) ∧
      (∀ {n : ℕ}, 1208 ≤ n →
        ∀ π : PNP.DAGResolutionWidthSize.DAGResProof (PNP.BoundaryExpanderKCNFCore.expanderMod2CNF n),
          2 ^ ((2 * ((n / 604) / 2 + 1) - 8) ^ 2 / (8 * n)) ≤ π.size)) ∧
    ((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬ PNP.OracleCounterexample.RelativizedQ1 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ4) ∧
      (∀ {S invDenom : ℕ → ℕ} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
             PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
             PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (∀ (p : PNP.BinaryMachine.Program) (x : List Bool) (m T : ℕ),
        200 * T ^ 4 ≤ (PNP.SATCertificate.compileTableauWord p x m T).length) ∧
      (∀ {B S D_bound T_fast : ℕ → ℕ},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast →
          False)) ∧
    ((∀ {S Γ : Type} [Fintype S] [Fintype Γ], 0 < Fintype.card Γ →
        ∀ (c : PNP.McM56UniqueDecodabilityCore.CodeBook S Γ),
          PNP.McM56UniqueDecodabilityCore.IsUniquelyDecodable c →
          PNP.McM56UniqueDecodabilityCore.kraftSum c ≤ 1) ∧
      ((¬ PNP.SATCertificate.InP PNP.SATCertificate.satWord) ↔
        (¬ PNP.SATCertificate.satExists.Evalb (M := Nat) ![]))) := by
  have hbar := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  have hmcm := PNP.UniqueDecodabilityMcMillan56Atlas.mcm56_unique_decodability_grand_atlas
  refine ⟨idealSoliton_release_uniform,
    fun hε D hD => ⟨raptor_inner_reaches_delta hε D hD,
      fun n => raptor_bp_alone_insufficient hε.le D n⟩,
    ⟨⟨irregular_beats_regular36.2.2.1, irregular_beats_regular36.2.2.2.1⟩,
     fun P _ _ _ _ hε0 hε1 hl hr hx0 hx1 hconv =>
       bec_stability_condition P hε0 hε1 hl hr hx0 hx1 hconv⟩,
    ⟨explicit_expander_ldpc_corrects_erasures,
     fun hn π => (bridge_expander_peeling_vs_resolution.2.1 hn).2 π⟩,
    ⟨⟨hbar.1.1.1, hbar.1.1.2.1, hbar.1.1.2.2.2.2.1⟩,
     hbar.2.1.1,
     fun p x m T => (hbar.2.2.1.1 p x m T).2,
     hbar.2.2.2.1⟩,
    ⟨hmcm.1.1, hmcm.2.2.2.2.1⟩⟩

end PNP.RatelessFountainAndPeelingCodingAtlas
