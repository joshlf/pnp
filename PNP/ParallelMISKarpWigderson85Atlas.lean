/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.KW85ParallelMISCore
import PNP.KW85SparseHighDegMISCore
import PNP.KW85DeterministicMISInNCTheorem
import PNP.IndependentSetAndVertexCoverCNFCore
import PNP.GraphIndependentSetProofComplexityAtlas
import PNP.NisanZuckermanExtractorCore
import PNP.BasisFormulaBalancing
import PNP.BerkowitzNC2DeterminantCore
import PNP.AC0ParityLowerBound

/-!
# Karp–Wigderson (1985) Deterministic Parallel MIS in `NC²`: Grand Atlas & Cross-Domain Bridges

This atlas module unifies the constructive formalization of deterministic parallel Maximal
Independent Set (`MIS ∈ NC²`) inspired by:
- Richard M. Karp and Avi Wigderson, *A fast parallel algorithm for the maximal independent set
  problem*, *Journal of the ACM* **32**(4):762–773, 1985 (`doi:10.1145/4221.4226`; preliminary
  version at *STOC 1984*),
via pairwise-independent derandomization (Luby 1986; Alon–Babai–Itai 1986), and connects it to five
existing modules in the `PNP` library.

## Architecture & Bridges

1. **Independent-Set Proof-Complexity Contrast (`IndependentSetAndVertexCoverCNFCore` &
   `GraphIndependentSetProofComplexityAtlas`):** Converts `SimpleGraphSpec n` cleanly into
   `SimpleGraph (Fin n)`, proves `IsIndep ↔ IsIndSet`, establishes that `kw85DetMIS` always outputs
   a maximal independent set certifying `card ≤ α(G)` (and satisfiability of `indSetCNF G k` for
   all `k ≤ |kw85DetMIS G|`), and contrasts this deterministic `NC²` search algorithm against the
   `2 ^ Ω(n)` Resolution/DPLL/CDCL hardness of refuting `α(G) < k` on sparse/random graphs.
2. **Pairwise-Independent Hash & Extractor Bridge (`NisanZuckermanExtractorCore`):** Identifies the
   affine hash `kw85SeedHash q s v` with degree-1 polynomial evaluation `polyEvalZMod` over
   `ZMod q`, pairs it with `kWisePolyHash_uniform_on_tuples` at `k = 2, s = 2`, and expresses the
   exact `1 / 144` expected directed-edge elimination directly as `expect (unifDist _)`.
3. **Exact `NC²` Circuit Compilation Bridge (`BerkowitzNC2DeterminantCore`):** Compiles any output
   wire of `MultiOutBoolCircuit` gate-for-gate into `BerkowitzNC2Determinant.BoolNC2Circuit` with
   exact preservation of `eval`, `depth`, and `size`, placing every vertex-membership decision bit
   of `kw85DetMIS` into the exact same `InBoolNC2 (fun n => n * n)` class as `detF2_in_NC2`.
4. **Formula-Balancing & Constant-Depth Circuit Hierarchy Bridge (`BasisFormulaBalancing` &
   `AC0ParityLowerBound`):** Pairs `dyadicToBForm_bounds` / `bEval_dyadicToBForm` (`NC¹` depth
   balancing) and `parity_not_in_AC0` (`AC⁰ ⊊ NC²`) with deterministic `MIS ∈ NC²`.
5. **Grand Atlas Package (`ParallelMISKarpWigderson85AtlasPackage`):** Packages every core theorem,
   the `LFMIS` infinite-family separation, concrete graph witnesses (`K_5`, `K_{2,4}`, `C_5`,
   `P_5`, Petersen), and all five cross-domain bridges into a single kernel-checked structure.

## Honest Scope & Literature Context

- **Relation to prior Lean 4 formalizations:** `cslib-frontier` formalizes Luby's *randomized*
  parallel MIS algorithm (`LubyMIS`). By contrast, this four-module development proves a fully
  *deterministic* pairwise-independent derandomization achieving `c = 1 / 144` edge elimination
  per round, `286 * (Nat.log2 n + 1)` deterministic rounds, and an explicit fan-in-2 De Morgan
  Boolean circuit family witnessing `MIS ∈ NC²` (`depth ≤ 70000 * (Nat.log2 n + 1) ^ 2`,
  `size ≤ 200000000 * (n + 1) ^ 6`).
- **Algorithmic variant:** Rather than Karp–Wigderson's original `O(log⁴ n)` deterministic
  procedure, we mechanize the sharper `O(log² n)`-depth pairwise-independent derandomization
  (Luby's good-vertex + Bonferroni analysis over `𝔽_q²`, `q = kw85Prime n ∈ (2n, 4n + 4]`), which
  strengthens the parallel-depth upper bound from `NC⁴` to `NC²`.
- **Sequential `LFMIS` contrast:** We prove an infinite-family functional separation
  `kw85DetMIS (starGraph k) ≠ lfMIS (starGraph k)` for all `k ≥ 2`, illustrating why parallel MIS
  avoids the lexicographically first greedy invariant. Cook's (1985) `P`-completeness reduction from
  the Circuit Value Problem to `LFMIS` is noted as conceptual motivation and is not formalized here.
- **Concrete bounds:** Explicit polynomial/polylog constants are optimized for clean, audit-friendly
  verification rather than tight asymptotic constant factors.
-/

set_option autoImplicit false

namespace PNP.ParallelMISKarpWigderson85Atlas

open PNP.KW85ParallelMISCore
open PNP.KW85SparseHighDegMISCore
open PNP.KW85DeterministicMISInNCTheorem
open PNP.GraphOrderingPrincipleCore
open PNP.IndependentSetAndVertexCoverCNFCore
open PNP.GraphIndependentSetProofComplexityAtlas
open PNP.NisanZuckermanExtractorCore
open PNP.GeneralFregeRobustness (ConnectiveSig BasisForm)
open PNP.BasisFormulaBalancing
open PNP.BerkowitzNC2Determinant
open PNP.ConstructiveKarpLipton (wordsOfLen)
open PNP.AC0ParityLowerBound

/-! ## Section 1: `SimpleGraphSpec` ↔ `SimpleGraph` & Independent-Set Proof-Complexity Bridge -/

/-- Convert a Boolean-matrix `SimpleGraphSpec n` into a Mathlib `SimpleGraph (Fin n)`. -/
def simpleGraphOfSpec {n : Nat} (G : SimpleGraphSpec n) : SimpleGraph (Fin n) where
  Adj u v := G.adj u v = true
  symm := ⟨fun u v h => by rw [G.symm v u]; exact h⟩
  loopless := ⟨fun u h => by rw [G.irrefl u] at h; exact Bool.false_ne_true h⟩

/-- Decidability of adjacency for `simpleGraphOfSpec G`. -/
instance instDecidableAdjSimpleGraphOfSpec {n : Nat} (G : SimpleGraphSpec n) :
    DecidableRel (simpleGraphOfSpec G).Adj := by
  intro u v
  unfold simpleGraphOfSpec
  dsimp only
  infer_instance

/-- Convert a decidable Mathlib `SimpleGraph (Fin n)` into a `SimpleGraphSpec n`. -/
def specOfSimpleGraph {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    SimpleGraphSpec n where
  adj u v := decide (G.Adj u v)
  symm u v := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact ⟨fun h => G.symm.symm u v h, fun h => G.symm.symm v u h⟩
  irrefl u := by
    simp only [decide_eq_false_iff_not]
    exact G.loopless.irrefl u

/-- Round-trip identity: `specOfSimpleGraph (simpleGraphOfSpec G) = G`. -/
theorem specOfSimpleGraph_simpleGraphOfSpec {n : Nat} (G : SimpleGraphSpec n) :
    specOfSimpleGraph (simpleGraphOfSpec G) = G := by
  cases G with
  | mk adj symm irrefl =>
    simp only [specOfSimpleGraph, simpleGraphOfSpec]
    congr 1
    funext u v
    apply Bool.eq_iff_iff.mpr
    exact decide_eq_true_iff

/-- Exact equivalence between `IsIndep (simpleGraphOfSpec G) S` and `IsIndSet G S`. -/
theorem isIndep_iff_isIndSet {n : Nat} (G : SimpleGraphSpec n) (S : Finset (Fin n)) :
    IsIndep (simpleGraphOfSpec G) S ↔ IsIndSet G S := by
  unfold IsIndep IsIndSet simpleGraphOfSpec
  dsimp only
  constructor
  · intro h u hu v hv
    exact Bool.eq_false_iff.mpr (h u hu v hv)
  · intro h u hu v hv hadj
    rw [h u hu v hv] at hadj
    exact Bool.false_ne_true hadj

/-- `kw85DetMIS (simpleGraphOfSpec G)` is an `IsIndSet G` independent set. -/
theorem kw85DetMIS_isIndSet {n : Nat} (G : SimpleGraphSpec n) :
    IsIndSet G (kw85DetMIS (simpleGraphOfSpec G)) :=
  (isIndep_iff_isIndSet G _).mp (kw85_det_mis_correct (simpleGraphOfSpec G)).1

/-- The deterministic `NC²` MIS certifies a concrete lower bound on the independence number `α(G)`. -/
theorem kw85DetMIS_card_le_indNumber {n : Nat} (G : SimpleGraphSpec n) :
    (kw85DetMIS (simpleGraphOfSpec G)).card ≤ indNumber G :=
  card_le_indNumber (kw85DetMIS_isIndSet G)

/-- For every threshold `k ≤ |kw85DetMIS (simpleGraphOfSpec G)|`, `G` has a `k`-independent set and
its independent-set CNF encoding `indSetCNF G k` is satisfiable (not unsatisfiable). -/
theorem kw85DetMIS_certifies_indSetCNF_sat {n k : Nat} (G : SimpleGraphSpec n)
    (hk : k ≤ (kw85DetMIS (simpleGraphOfSpec G)).card) :
    HasIndSet G k ∧ ¬ (indSetCNF G k).Unsatisfiable := by
  have hle : k ≤ indNumber G := le_trans hk (kw85DetMIS_card_le_indNumber G)
  refine ⟨(hasIndSet_iff_le_indNumber G).mpr hle, ?_⟩
  rw [indSetCNF_unsat_iff_alpha_lt_k G]
  omega

/-! ## Section 2: Pairwise-Independent Hash & `NisanZuckermanExtractorCore` Bridge -/

/-- Interpret a linear seed `s : Fin (q * q)` as the coefficient vector `(b, a) : Fin 2 → ZMod q`
for the affine polynomial `p_s(x) = b + a * x` over `ZMod q`. -/
def seedToPolyCoeffs (q : Nat) (s : Fin (q * q)) : Fin 2 → ZMod q
  | ⟨0, _⟩ => (seedB q s : ZMod q)
  | ⟨1, _⟩ => (seedA q s : ZMod q)

/-- Exact identity between `kw85SeedHash q s v` (cast to `ZMod q`) and `polyEvalZMod` at `k = 2`. -/
theorem kw85SeedHash_cast_eq_polyEvalZMod (q : Nat) (s : Fin (q * q)) (v : Nat) :
    (kw85SeedHash q s v : ZMod q) =
      polyEvalZMod (seedToPolyCoeffs q s) (v : ZMod q) := by
  unfold kw85SeedHash kw85Hash polyEvalZMod
  rw [Fin.sum_univ_two]
  dsimp only [seedToPolyCoeffs, Fin.val_zero, Fin.val_one]
  rw [pow_zero, mul_one, pow_one, ZMod.natCast_mod]
  push_cast
  ring

/-- Natural-number identity `kw85SeedHash q s v = (polyEvalZMod (seedToPolyCoeffs q s) v).val`
for any positive modulus `q` (`[NeZero q]`). -/
theorem kw85SeedHash_eq_polyEvalZMod_val (q : Nat) [NeZero q] (s : Fin (q * q)) (v : Nat) :
    kw85SeedHash q s v =
      (polyEvalZMod (seedToPolyCoeffs q s) (v : ZMod q)).val := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hlt : kw85SeedHash q s v < q := Nat.mod_lt _ hq
  rw [← kw85SeedHash_cast_eq_polyEvalZMod q s v, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]

/-- Pairwise uniformity of the degree-1 polynomial hash family over `ZMod (kw85Prime n)` obtained
directly by specializing `NisanZuckermanExtractorCore.kWisePolyHash_uniform_on_tuples` to `k = 2`
and `s = 2`. -/
theorem kw85_polyHash_pairwise_uniform (n : Nat)
    (u : Fin 2 → ZMod (kw85Prime n)) (hu : Function.Injective u) :
    mapDist (fun a : Fin 2 → ZMod (kw85Prime n) => fun i : Fin 2 => polyEvalZMod a (u i))
      (unifDist (Fin 2 → ZMod (kw85Prime n))) =
    unifDist (Fin 2 → ZMod (kw85Prime n)) := by
  convert kWisePolyHash_uniform_on_tuples (p := kw85Prime n) (k := 2) (s := 2) (le_refl 2) u hu

/-- `NisanZuckermanExtractorCore.expect` formulation of the `1 / 144` expected directed-edge
elimination bound over `unifDist (Fin (q * q))`. -/
theorem kw85_det_edge_elimination_unifDist_expect {n : Nat} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (U : Finset (Fin n)) :
    let q := kw85Prime n
    let hne : Nonempty (Fin (q * q)) :=
      ⟨⟨0, Nat.mul_pos (kw85Prime_prime n).pos (kw85Prime_prime n).pos⟩⟩
    ((1 : ℚ) / 144) * ((dirEdgeFinset G U).card : ℚ) ≤
      expect (@unifDist (Fin (q * q)) _ hne)
        (fun s => ((removedDirEdges G U (kw85IndepSet G U q s)).card : ℚ)) := by
  dsimp only
  set q := kw85Prime n
  have hexp := kw85_det_edge_elimination_expectation_rat G U
  dsimp only at hexp
  unfold expect unifDist
  dsimp only
  rw [Fintype.card_fin, ← Finset.mul_sum, inv_mul_eq_div]
  exact hexp

/-! ## Section 3: Exact `BoolNC2Circuit` Compilation & `BerkowitzNC2Determinant.InBoolNC2` Bridge -/

/-- Structural 1-to-1 gate translation from `KW85BoolGate V` to `BoolNC2Gate V`. -/
def kw85GateToBoolNC2 {V : Nat} : KW85BoolGate V → BoolNC2Gate V
  | .const b => .const b
  | .input i => .var i
  | .not i => .not i
  | .and i j => .and i j
  | .or i j => .or i j

/-- Single-gate evaluation is preserved identically by `kw85GateToBoolNC2`. -/
theorem evalBoolGate_kw85GateToBoolNC2 {V : Nat} (x : Fin V → Bool) (vals : List Bool)
    (g : KW85BoolGate V) :
    evalBoolGate x vals (kw85GateToBoolNC2 g) = evalKW85Gate x vals g := by
  cases g <;> rfl

/-- Sequential gate-list evaluation is preserved identically by `List.map kw85GateToBoolNC2`. -/
theorem evalBoolGates_map_kw85 {V : Nat} (x : Fin V → Bool) :
    ∀ (gs : List (KW85BoolGate V)) (vals : List Bool),
      evalBoolGates x vals (gs.map kw85GateToBoolNC2) = evalKW85Gates x vals gs
  | [], _ => rfl
  | g :: gs, vals => by
    simp only [List.map_cons, evalBoolGates, evalKW85Gates, evalBoolGate_kw85GateToBoolNC2]
    exact evalBoolGates_map_kw85 x gs _

/-- Single-gate depth is preserved identically by `kw85GateToBoolNC2`. -/
theorem evalBoolGateDepth_kw85GateToBoolNC2 {V : Nat} (ds : List Nat) (g : KW85BoolGate V) :
    evalBoolGateDepth ds (kw85GateToBoolNC2 g) = evalKW85GateDepth ds g := by
  cases g <;> rfl

/-- Sequential gate-list depth accumulation is preserved identically by
`List.map kw85GateToBoolNC2`. -/
theorem evalBoolGateDepths_map_kw85 {V : Nat} :
    ∀ (gs : List (KW85BoolGate V)) (ds : List Nat),
      evalBoolGateDepths ds (gs.map kw85GateToBoolNC2) = evalKW85GateDepths ds gs
  | [], _ => rfl
  | g :: gs, ds => by
    simp only [List.map_cons, evalBoolGateDepths, evalKW85GateDepths,
      evalBoolGateDepth_kw85GateToBoolNC2]
    exact evalBoolGateDepths_map_kw85 gs _

/-- Compile output wire `j : Fin M` of a `MultiOutBoolCircuit V M` into a single-output
`BerkowitzNC2Determinant.BoolNC2Circuit V`. -/
def compileMultiOutWire {V M : Nat} (C : MultiOutBoolCircuit V M) (j : Fin M) :
    BoolNC2Circuit V where
  gates := C.gates.map kw85GateToBoolNC2
  out := C.outs j

/-- `compileMultiOutWire` preserves Boolean evaluation identically on all inputs. -/
theorem compileMultiOutWire_eval {V M : Nat} (C : MultiOutBoolCircuit V M) (j : Fin M)
    (x : Fin V → Bool) :
    (compileMultiOutWire C j).eval x = C.eval x j := by
  unfold BoolNC2Circuit.eval MultiOutBoolCircuit.eval compileMultiOutWire
  dsimp only
  rw [evalBoolGates_map_kw85]

/-- `compileMultiOutWire` preserves circuit size identically. -/
theorem compileMultiOutWire_size {V M : Nat} (C : MultiOutBoolCircuit V M) (j : Fin M) :
    (compileMultiOutWire C j).size = C.size := by
  unfold BoolNC2Circuit.size MultiOutBoolCircuit.size compileMultiOutWire
  dsimp only
  rw [List.length_map]

/-- `compileMultiOutWire` has syntactic depth at most the multi-output circuit depth `C.depth`. -/
theorem compileMultiOutWire_depth_le {V M : Nat} (C : MultiOutBoolCircuit V M) (j : Fin M) :
    (compileMultiOutWire C j).depth ≤ C.depth := by
  unfold BoolNC2Circuit.depth MultiOutBoolCircuit.depth compileMultiOutWire
  dsimp only
  rw [evalBoolGateDepths_map_kw85]
  exact Finset.le_sup (f := fun k => (evalKW85GateDepths [] C.gates).getD (C.outs k) 0)
    (Finset.mem_univ j)

/-- Decision problem associated with a vertex-index family `sel : Nat → Nat`: given an `n × n`
adjacency bit-matrix `x`, return `true` iff `sel n < n` and vertex `⟨sel n, h⟩` lies in
`kw85DetMIS (graphOfAdjBits n x)`. -/
def kw85MISVertexDecision (sel : Nat → Nat) (n : Nat) (x : Fin (n * n) → Bool) : Bool :=
  if h : sel n < n then kw85MISFunc n x ⟨sel n, h⟩ else false

/-- Single-output `BoolNC2Circuit (n * n)` computing `kw85MISVertexDecision sel n`. -/
def kw85MISVertexCircuit (sel : Nat → Nat) (n : Nat) : BoolNC2Circuit (n * n) :=
  if h : sel n < n then
    compileMultiOutWire (kw85MISCircuit n) ⟨sel n, h⟩
  else
    { gates := [.const false], out := 0 }

/-- **Shared `NC²` Bridge Theorem:** For EVERY vertex-selector family `sel : Nat → Nat`, the
single-bit decision problem `kw85MISVertexDecision sel` lies in `BerkowitzNC2Determinant.InBoolNC2
(fun n => n * n)` — the exact same complexity class and input-size encoding as `detF2_in_NC2`. -/
theorem kw85MISVertexDecision_inBoolNC2 (sel : Nat → Nat) :
    InBoolNC2 (fun n => n * n) (kw85MISVertexDecision sel) := by
  refine ⟨⟨1, 2, fun n => by
      dsimp only
      have hsq : 1 * (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
      omega⟩,
    kw85MISVertexCircuit sel, 200000000, 6, 70000, ?_, ?_, ?_⟩
  · intro n
    unfold kw85MISVertexCircuit
    split_ifs with h
    · rw [compileMultiOutWire_size]
      have hsz := (kw85MISCircuit_spec n).2.1
      have hpow : (n + 1) ^ 6 ≤ (n + 2) ^ 6 := Nat.pow_le_pow_left (by omega) 6
      exact le_trans hsz (Nat.mul_le_mul_left 200000000 hpow)
    · unfold BoolNC2Circuit.size
      dsimp only [List.length_cons, List.length_nil]
      have hpow : 1 ≤ (n + 2) ^ 6 := Nat.one_le_pow 6 (n + 2) (by omega)
      omega
  · intro n
    unfold kw85MISVertexCircuit
    split_ifs with h
    · have hdep := le_trans (compileMultiOutWire_depth_le (kw85MISCircuit n) ⟨sel n, h⟩)
        (kw85MISCircuit_spec n).1
      have hlog : Nat.log2 n ≤ Nat.log2 (n + 2) := KW85ParallelMISCore.nat_log2_mono (by omega)
      have hsq : (Nat.log2 n + 1) ^ 2 ≤ (Nat.log2 (n + 2) + 1) ^ 2 :=
        Nat.pow_le_pow_left (by omega) 2
      exact le_trans hdep (Nat.mul_le_mul_left 70000 hsq)
    · unfold BoolNC2Circuit.depth evalBoolGateDepths evalBoolGateDepth
      dsimp only [List.nil_append, List.getD]
      exact Nat.zero_le _
  · intro n x
    unfold kw85MISVertexCircuit kw85MISVertexDecision
    split_ifs with h
    · rw [compileMultiOutWire_eval]
      exact (kw85MISCircuit_spec n).2.2 x ⟨sel n, h⟩
    · rfl

/-! ## Section 4: Structured Atlas Packages & Grand Atlas Theorem -/

/-- Package 1: Core Karp–Wigderson / Luby deterministic parallel MIS theorems (`O(log n)` rounds,
exact `c = 1 / 144` pairwise-independent edge elimination, and constructive `InNC2` circuit). -/
structure KW85ParallelMISPackage : Prop where
  -- `kw85DetMIS G` is a valid maximal independent set for every finite simple graph `G`.
  det_mis_correct :
    ∀ {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], IsMIS G (kw85DetMIS G)
  -- Exact `c = 1 / 144` rational expected directed-edge elimination over all `q²` seeds.
  det_edge_elim_expectation :
    ∀ {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (U : Finset (Fin n)),
      let q := kw85Prime n
      ((1 : ℚ) / 144) * ((dirEdgeFinset G U).card : ℚ) ≤
        (∑ s : Fin (q * q), ((removedDirEdges G U (kw85IndepSet G U q s)).card : ℚ)) /
          ((q * q : Nat) : ℚ)
  -- Every `n`-vertex graph reaches 0 active edges within `kw85RoundBudget n ≤ 286*(log2 n + 1)`.
  polylog_rounds :
    ∀ {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      kw85RoundBudget n ≤ 286 * (Nat.log2 n + 1) ∧
        (dirEdgeFinset G (kw85IterateRounds G (kw85RoundBudget n) Finset.univ).2).card = 0
  -- Constructive fan-in-2 De Morgan circuit family placing deterministic MIS in `InNC2`.
  mis_in_NC2 : InNC2 (fun n => n * n) (fun n => n) kw85MISFunc
  -- End-to-end guarantee: evaluating `kw85MISCircuit n` on `graphAdjBits G` outputs an `IsMIS G`.
  circuit_outputs_isMIS :
    ∀ {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      IsMIS G (Finset.univ.filter (fun v => (kw85MISCircuit n).eval (graphAdjBits G) v = true))

/-- Package 2: Sequential `LFMIS` contrast (infinite-family star separation) and concrete graph
witnesses (`K_5`, `K_{2,4}`, `C_5`, `P_5`, and the 3-regular 10-vertex Petersen graph). -/
structure KW85LFMISAndWitnessPackage : Prop where
  -- Sequential greedy `lfMIS G` always outputs a valid `IsMIS G`.
  lfMIS_correct :
    ∀ {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], IsMIS G (lfMIS G)
  -- Infinite-family separation: `kw85DetMIS` and `lfMIS` disagree on `starGraph k` for `k ≥ 2`.
  star_separation :
    ∀ (k : Nat), 2 ≤ k → kw85DetMIS (starGraph k) ≠ lfMIS (starGraph k)
  -- Petersen graph regularity (`3`-regular, `30` directed / `15` undirected edges).
  petersen_regular :
    (∀ v : Fin 10, activeDeg petersenGraph Finset.univ v = 3) ∧
      (dirEdgeFinset petersenGraph Finset.univ).card = 30 ∧
      (undirEdgeFinset petersenGraph Finset.univ).card = 15
  -- Verified MIS outputs across `K_5`, `K_{2,4}`, `C_5`, `P_5`, and `petersenGraph`.
  concrete_witnesses :
    IsMIS (completeGraph 5) (kw85DetMIS (completeGraph 5)) ∧
      kw85DetMIS (completeGraph 5) = {Fin.last 4} ∧
      IsMIS (completeBipartiteGraph 2 4) (kw85DetMIS (completeBipartiteGraph 2 4)) ∧
      (kw85DetMIS (completeBipartiteGraph 2 4)).card = 2 ∧
      IsMIS (cycleGraph 5 (by omega)) (kw85DetMIS (cycleGraph 5 (by omega))) ∧
      IsMIS (pathGraph 5) (kw85DetMIS (pathGraph 5)) ∧
      IsMIS petersenGraph (kw85DetMIS petersenGraph) ∧
      (dirEdgeFinset petersenGraph (kw85RoundNextActive petersenGraph Finset.univ)).card < 30

/-- Package 3: Cross-domain bridges connecting deterministic parallel MIS to independent-set proof
complexity, pairwise-independent polynomial hashes, Berkowitz's `NC²` determinant, `NC¹` formula
balancing, and `AC⁰` parity lower bounds. -/
structure KW85CrossDomainBridgePackage : Prop where
  -- `kw85DetMIS` certifies `|I| ≤ α(G)` and satisfiability of `indSetCNF G k` for `k ≤ |I|`.
  indSet_alpha_cert :
    ∀ {n k : Nat} (G : SimpleGraphSpec n),
      k ≤ (kw85DetMIS (simpleGraphOfSpec G)).card →
        HasIndSet G k ∧ ¬ (indSetCNF G k).Unsatisfiable
  -- Contrast with the grand independent-set / vertex-cover proof-complexity atlas (`2 ^ Ω(n)`
  -- Resolution/DPLL/CDCL hardness of refuting `α(G) < k` on sparse/random graphs).
  indSet_proof_complexity_atlas : GraphIndependentSetProofComplexityAtlasPackage
  -- Identification of `kw85SeedHash` with `NisanZuckermanExtractorCore.polyEvalZMod` (`k = 2`)
  -- and uniform pairwise independence over `ZMod (kw85Prime n)`.
  polyHash_bridge :
    (∀ (q : Nat) [NeZero q] (s : Fin (q * q)) (v : Nat),
      kw85SeedHash q s v = (polyEvalZMod (seedToPolyCoeffs q s) (v : ZMod q)).val) ∧
    (∀ (n : Nat) (u : Fin 2 → ZMod (kw85Prime n)), Function.Injective u →
      mapDist (fun a : Fin 2 → ZMod (kw85Prime n) => fun i : Fin 2 => polyEvalZMod a (u i))
        (unifDist (Fin 2 → ZMod (kw85Prime n))) = unifDist (Fin 2 → ZMod (kw85Prime n)))
  -- Shared `BerkowitzNC2Determinant.InBoolNC2` membership for every vertex bit of `kw85DetMIS`
  -- alongside Berkowitz's `F₂` determinant `detF2_in_NC2`.
  berkowitz_NC2_bridge :
    (∀ sel : Nat → Nat, InBoolNC2 (fun n => n * n) (kw85MISVertexDecision sel)) ∧
    InBoolNC2 (fun n => n * n) detF2Bool
  -- `NC¹` logarithmic-depth formula balancing (`BasisFormulaBalancing`).
  formula_balancing_NC1 :
    ∀ {B : ConnectiveSig} (φ : BasisForm B),
      (dyadicToBForm φ).bDepth ≤ (12 + 3 * B.maxArity) * Nat.log2 φ.formSize ∧
      (dyadicToBForm φ).bSize ≤ 40 * 3 ^ B.maxArity * φ.formSize ^ (8 + 2 * B.maxArity) ∧
      ∀ ρ : Nat → Bool, (dyadicToBForm φ).bEval ρ = φ.eval ρ
  -- Constant-depth circuit separation (`PARITY ∉ AC⁰`, contrasting `AC⁰` against `NC²`).
  parity_outside_AC0 :
    ∀ (d A k : Nat) (C : Nat → AC0Circuit),
      (∀ n, (C n).WellFormed) →
      (∀ n, (C n).varCount = n) →
      (∀ n, (C n).depth ≤ d) →
      (∀ n, (C n).gates.length ≤ A * (n + 2) ^ k) →
      ¬ (∀ n, ∀ x ∈ wordsOfLen n, (C n).eval x = parityWord x)

/-- **Grand Karp–Wigderson (1985) Deterministic Parallel MIS in `NC²` Atlas Package:**
unites all three packages into a single kernel-verified structure. -/
structure ParallelMISKarpWigderson85AtlasPackage : Prop where
  parallelMIS : KW85ParallelMISPackage
  lfmisAndWitnesses : KW85LFMISAndWitnessPackage
  crossDomainBridges : KW85CrossDomainBridgePackage

/-- Constructive instantiation of `KW85ParallelMISPackage`. -/
theorem kw85_parallel_mis_package : KW85ParallelMISPackage where
  det_mis_correct := fun G => kw85_det_mis_correct G
  det_edge_elim_expectation := fun G _ U => kw85_det_edge_elimination_expectation_rat G U
  polylog_rounds := fun G => kw85_det_mis_polylog_rounds G
  mis_in_NC2 := kw85_det_mis_in_NC2
  circuit_outputs_isMIS := fun G => kw85MISCircuit_outputs_isMIS G

/-- Constructive instantiation of `KW85LFMISAndWitnessPackage`. -/
theorem kw85_lfmis_and_witness_package : KW85LFMISAndWitnessPackage where
  lfMIS_correct := fun G => lfMIS_isMIS G
  star_separation := fun k hk => (kw85DetMIS_ne_lfMIS_starGraph k hk).2.2.1
  petersen_regular := petersenGraph_regular_and_edges
  concrete_witnesses := kw85_concrete_graph_witnesses

/-- Constructive instantiation of `KW85CrossDomainBridgePackage`. -/
theorem kw85_cross_domain_bridge_package : KW85CrossDomainBridgePackage where
  indSet_alpha_cert := fun G hk => kw85DetMIS_certifies_indSetCNF_sat G hk
  indSet_proof_complexity_atlas := graph_independent_set_proof_complexity_grand_atlas
  polyHash_bridge :=
    ⟨fun q _ s v => kw85SeedHash_eq_polyEvalZMod_val q s v,
     fun n u hu => kw85_polyHash_pairwise_uniform n u hu⟩
  berkowitz_NC2_bridge := ⟨kw85MISVertexDecision_inBoolNC2, detF2_in_NC2⟩
  formula_balancing_NC1 := fun φ =>
    ⟨(dyadicToBForm_bounds φ).1, (dyadicToBForm_bounds φ).2,
     fun ρ => bEval_dyadicToBForm ρ φ⟩
  parity_outside_AC0 := fun d A k C hwf hvc hd hsz =>
    parity_not_in_AC0 d A k C hwf hvc hd hsz

/-- **Grand Karp–Wigderson (1985) Deterministic Parallel MIS in `NC²` Atlas Theorem:**
master Lean 4 unification of deterministic `O(log n)`-round pairwise-independent MIS (`c = 1/144`),
explicit fan-in-2 De Morgan `NC²` circuits, infinite-family `LFMIS` separation, concrete graph
witnesses (`K_5`, `K_{2,4}`, `C_5`, `P_5`, Petersen), and verified bridges to independent-set proof
complexity, `k`-wise polynomial hashing, Berkowitz's `NC²` determinant, `NC¹` formula balancing,
and `AC⁰` parity lower bounds. -/
theorem parallel_mis_karp_wigderson_85_grand_atlas :
    ParallelMISKarpWigderson85AtlasPackage where
  parallelMIS := kw85_parallel_mis_package
  lfmisAndWitnesses := kw85_lfmis_and_witness_package
  crossDomainBridges := kw85_cross_domain_bridge_package

end PNP.ParallelMISKarpWigderson85Atlas
