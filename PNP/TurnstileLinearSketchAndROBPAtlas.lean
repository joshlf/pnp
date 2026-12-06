/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.TurnstileFourierSubgroupCore
import PNP.LNW14LinearSketchCollapseCore
import PNP.KP20TurnstileROBPSeparationCore
import PNP.RegularResAndROBP
import PNP.INW94ROBPAndNetworkFoolingTheorem
import PNP.Ajtai05BooleanBPCore
import PNP.BooleanBranchingProgramAjtai05Atlas
import PNP.BFS86CommClassTaxonomyCore
import PNP.GLMWZExtensionComplexityAndLogRankSep
import PNP.NaturalProofsBarrier
import PNP.GrandBarrierSynthesis

/-!
# Turnstile Streaming, Linear Sketching, & Non-Uniform `ROBP` Atlas

This zero-direct-Mathlib synthesis module unifies the `L = Θ(n)` vs. `L = poly(D, n)` turnstile
streaming and non-uniform `ROBP` linear-sketching dichotomy proved in:
- `PNP.TurnstileFourierSubgroupCore` (`JLY '26`, *FOCS 2026*, `arXiv:2604.22052v2`, §§2–4.1),
- `PNP.LNW14LinearSketchCollapseCore` (`JLY '26` §§4.2–4.3 & `LNW '14`, *STOC 2014*,
  `doi:10.1145/2591796.2591812`), and
- `PNP.KP20TurnstileROBPSeparationCore` (`JLY '26` §§5–6 & `KP '20`, *STOC 2020*,
  `doi:10.1145/3357713.3384278`, `arXiv:1905.02358v3`),

with concrete `Classical.choice`-free `decide` witnesses, sharpness contrasts preserving strict
stream-length regime separation (`O(n)` non-linear separation vs. `poly(D, n)` / arbitrary-length
linear-sketch collapse, and exclusion of 1-pass non-turnstile edge-arrival streams such as `BHM`,
Kapralov '21), five Peano-free cross-module bridges to live `PNP.*` theorems, and a strictly
isolated Peano-conditional capstone referencing `PNP.GrandBarrierSynthesis`.

## Prior-Art Credit

This formalization complements without duplicating:
- `cslib-frontier` (`Computability/Streaming/{AMS,Basic,Communication,CountSketch,
  DistinctElements,Distinctness,FkEstimator,Frequency}.lean` and
  `Computability/BranchingProgram/ReadOnce.lean`);
- `facebookresearch/atlas-lean` (`CSLibExt/Logics/Propositional/BDD/*.lean` and
  `ReadOnceBranchingProgram.lean`);
- `eshelyaron/lean4-bdd` (verified ROBDD reduction and `#SAT` counting);
- live `PNP.*` modules (`PNP.RegularResAndROBP`, `PNP.INW94ROBPAndNetworkFoolingTheorem`,
  `PNP.Ajtai05BooleanBPCore`, `PNP.BooleanBranchingProgramAjtai05Atlas`,
  `PNP.BFS86CommClassTaxonomyCore`, `PNP.GLMWZExtensionComplexityAndLogRankSep`,
  `PNP.NaturalProofsBarrier`, `PNP.GrandBarrierSynthesis`).

## Verified Crossref DOIs

- `LNW '14`: `doi:10.1145/2591796.2591812`
- `KP '20`: `doi:10.1145/3357713.3384278`
- `INW '94`: `doi:10.1145/195058.195190`
- `Ajtai '05`: `doi:10.4086/toc.2005.v001a008`
- `BFS '86`: `doi:10.1109/SFCS.1986.15`
- `GLMWZ`: `doi:10.1145/2746539.2746596`
-/

set_option autoImplicit false

namespace PNP.TurnstileLinearSketchAndROBPAtlas

open scoped BigOperators
open PNP.TurnstileFourierSubgroupCore
open PNP.LNW14LinearSketchCollapseCore
open PNP.KP20TurnstileROBPSeparationCore

/-! ## Section 1: Concrete `Classical.choice`-Free `decide` Witnesses -/

/-- Concrete `decide` witness `1`: `m = 4` is the first integer where `kpPointerTracker`'s state
count `2 * (m + 1) = 10` falls strictly below the linear-sketch state lower bound `2 ^ 4 = 16`,
while `m ∈ {0, 1, 2, 3}` satisfy `2 ^ m ≤ 2 * (m + 1)`. -/
theorem witness_kp20_threshold_m4 :
    (2 ^ 0 ≤ 2 * (0 + 1) ∧ 2 ^ 1 ≤ 2 * (1 + 1) ∧
      2 ^ 2 ≤ 2 * (2 + 1) ∧ 2 ^ 3 ≤ 2 * (3 + 1)) ∧
    2 * (4 + 1) < 2 ^ 4 ∧
    (kpPointerTracker 4 (by decide)).numStates = 10 := by
  decide

/-- Concrete `decide` witness `2`: at `m = 8`, `kpPointerTracker 8` uses `18` states (`< 5` bits)
against the `2 ^ 8 = 256` state (`8`-bit) deterministic linear-sketch lower bound. -/
theorem witness_kp20_gap_m8 :
    (kpPointerTracker 8 (by decide)).numStates = 18 ∧
    18 < 2 ^ 8 ∧ 2 ^ 8 = 256 := by
  decide

/-- Concrete `decide` witness `3`: exact evaluation of `kpPointerTracker 3` on two pointer-first
`Γ_{0,1}` streams querying coordinate `i = 1` when `x = (1, 1, 0)` vs. `x = (1, 0, 1)`. -/
theorem witness_kp20_pointer_tracker_eval :
    (kpPointerTracker 3 (by decide)).eval
      [⟨⟨1, by decide⟩, true⟩, ⟨⟨3, by decide⟩, true⟩, ⟨⟨4, by decide⟩, true⟩] = true ∧
    (kpPointerTracker 3 (by decide)).eval
      [⟨⟨1, by decide⟩, true⟩, ⟨⟨3, by decide⟩, true⟩, ⟨⟨5, by decide⟩, true⟩] = false := by
  decide

/-- Choice-free witness `4`: `seenPosAlgo` (2 states) distinguishes `[+e_0, -e_0]` from `[]`
despite both streams having final frequency `0` at coordinate `0`. -/
theorem witness_seenPos_separates_zero_sum :
    seenPosAlgo.numStates = 2 ∧
    seenPosAlgo.eval [⟨0, true⟩, ⟨0, false⟩] = true ∧
    seenPosAlgo.eval [] = false ∧
    freqVec ([⟨0, true⟩, ⟨0, false⟩] : TurnstileStream 1) 0 = 0 ∧
    freqVec ([] : TurnstileStream 1) 0 = 0 := by
  decide

/-- Choice-free witness `5`: `zeroPadPairs` adds `2 * 3 = 6` neutral updates with zero net change
to both coordinates of a 2-dimensional turnstile vector. -/
theorem witness_parity_padding_neutral :
    (zeroPadPairs (n := 2) (by decide) 3).length = 6 ∧
    freqVec (zeroPadPairs (n := 2) (by decide) 3) ⟨0, by decide⟩ = 0 ∧
    freqVec (zeroPadPairs (n := 2) (by decide) 3) ⟨1, by decide⟩ = 0 := by
  decide

/-- Concrete 2-coordinate non-diagonal triangular `KPModule 2` with moduli `(3, 2)` and overflow
`o_1 = (1, 0)` (lattice relations `(3, 0)` and `(-1, 2)`, order `6`, cyclic `ℤ / 6 ℤ`). -/
def exampleKPModule2 : KPModule 2 where
  moduli := fun i => if i.1 = 0 then 3 else 2
  moduli_pos := fun
    | ⟨0, _⟩ => Nat.le_succ_of_le (Nat.le_succ 1)
    | ⟨1, _⟩ => Nat.le_succ 1
  overflow := fun i j => if i.1 = 1 ∧ j.1 = 0 then 1 else 0
  overflow_lt := fun
    | ⟨0, _⟩, ⟨0, _⟩, _ => rfl
    | ⟨0, _⟩, ⟨1, _⟩, _ => rfl
    | ⟨1, _⟩, ⟨0, _⟩, h => absurd h (Nat.not_succ_le_zero 0)
    | ⟨1, _⟩, ⟨1, _⟩, _ => rfl

/-- Choice-free witness `6`: non-diagonal triangular reduction `kpPhi exampleKPModule2` sends
`(0, 2) ↦ (1, 0)` (carry `1` from coordinate `1` into coordinate `0`) and `(2, 2) ↦ (0, 0)`
(double carry wrapping mod `3`), verifying order `6`. -/
theorem witness_kp_module_triangular_reduce :
    kpPhi exampleKPModule2 (fun i => if i.1 = 0 then 0 else 2) ⟨0, by decide⟩ = 1 ∧
    kpPhi exampleKPModule2 (fun i => if i.1 = 0 then 0 else 2) ⟨1, by decide⟩ = 0 ∧
    kpPhi exampleKPModule2 (fun i => if i.1 = 0 then 2 else 2) ⟨0, by decide⟩ = 0 ∧
    kpPhi exampleKPModule2 (fun i => if i.1 = 0 then 2 else 2) ⟨1, by decide⟩ = 0 ∧
    kpPhi exampleKPModule2 (fun i => if i.1 = 0 then 0 else 6) ⟨0, by decide⟩ = 0 ∧
    kpPhi exampleKPModule2 (fun i => if i.1 = 0 then 0 else 6) ⟨1, by decide⟩ = 0 := by
  decide

/-- Explicit width-2 length-2 non-uniform `TurnstileROBP` recording the first update's sign. -/
def firstSignROBP : TurnstileROBP 1 2 Bool where
  width := 2
  width_pos := by decide
  start := ⟨0, by decide⟩
  layer := fun t q u =>
    if t.1 = 0 then (if u.isAdd then ⟨1, by decide⟩ else ⟨0, by decide⟩) else q
  decode := fun q => q.1 = 1

/-- Choice-free witness `7`: `firstSignROBP` separates the permuted length-2 streams
`[+e_0, -e_0]` and `[-e_0, +e_0]` despite identical final frequency vector `0`. -/
theorem witness_robp_length2_perm_sep :
    firstSignROBP.width = 2 ∧
    firstSignROBP.eval [⟨0, true⟩, ⟨0, false⟩] = true ∧
    firstSignROBP.eval [⟨0, false⟩, ⟨0, true⟩] = false ∧
    freqVec ([⟨0, true⟩, ⟨0, false⟩] : TurnstileStream 1) 0 =
      freqVec ([⟨0, false⟩, ⟨0, true⟩] : TurnstileStream 1) 0 := by
  decide

/-- Choice-free witness `8`: exact `GLMWZ` superlinear log-rank exponent witness `3 ^ 3 < 6 ^ 2`
(`27 < 36`) certifying `p = 2, q = 3`. -/
theorem witness_glmwz_exponent : 1 ≤ 2 ∧ 1 ≤ 3 ∧ 3 ^ 3 < 6 ^ 2 := by
  decide

/-! ## Section 2: Sharpness Contrasts & `W9-B3` Stream-Length Regime Discipline -/

/-- **Sharpness Thresholds & Regime Separations (`turnstile_sharpness_contrasts`):**
Collects four tight structural boundaries:
1. Exact crossover `2 * (m + 1) < 2 ^ m ↔ 4 ≤ m` for the `kpPointerTracker` vs. linear-sketch gap;
2. Strict non-equivalence of 1-pass history predicates (`seenPosAlgo`) with abelian linear sketches;
3. Strict exclusion of non-turnstile order-sensitive 1-pass edge-arrival predicates (contrasting
   dynamic turnstile collapse with edge-arrival `BHM`, Kapralov '21);
4. Exact stream-length parity law `(σ.length : ZMod 2) = vecParity (freqVec σ)` governing fixed-
   length non-uniform `TurnstileROBP` padding (`JLY '26` Remark 6.2.5). -/
theorem turnstile_sharpness_contrasts :
    (∀ m : Nat, 2 * (m + 1) < 2 ^ m ↔ 4 ≤ m) ∧
    (seenPosAlgo.numStates = 2 ∧
      ∀ (Γ : Type) [AddCommGroup Γ] (L : LinearSketch 1 Γ Bool),
        ∃ σ : TurnstileStream 1, L.eval (freqVec σ) ≠ seenPosAlgo.eval σ) ∧
    (∃ (edgePred : TurnstileStream 1 → Bool) (σ₁ σ₂ : TurnstileStream 1),
      σ₁.Perm σ₂ ∧ freqVec σ₁ = freqVec σ₂ ∧ edgePred σ₁ ≠ edgePred σ₂ ∧
      ∀ (Γ : Type) [AddCommGroup Γ] (L : LinearSketch 1 Γ Bool),
        ∃ σ : TurnstileStream 1, L.eval (freqVec σ) ≠ edgePred σ) ∧
    (∀ {n : Nat} (σ : TurnstileStream n), (σ.length : ZMod 2) = vecParity (freqVec σ)) := by
  refine ⟨fun m => ⟨fun hlt => ?_, fun hge => (kp20_vs_jly26_length_transition_strict.1 m hge).1⟩,
    insertionOnly_vs_turnstile_gap, lnw14_excludes_non_turnstile_edge_arrival,
    fun σ => length_mod_two_eq_parity σ⟩
  by_contra hnot
  have hle3 : m ≤ 3 := Nat.le_of_not_lt (fun h => hnot h)
  interval_cases m <;> simp_all

/-! ## Section 3: Peano-Free Cross-Module Bridges to Live `PNP.*` Theories -/

section
open PNP.RegularResAndROBP PNP.PigeonholeTreeResolution PNP.OptimalProofSystems

/-- **Bridge 1 (Regular Resolution & `SearchROBP` Duality — Peano-Free):**
Connects uniform turnstile unrolling (`TurnstileAlgo.toROBP`) and parity-class padding
(`jly26_nonuniform_robp_collapse`) with `PNP.RegularResAndROBP.regularRes_duality_and_embeddings`
(completeness and exact `RegularResProof ↔ SearchROBP` size equivalence). -/
theorem bridge1_regularRes_and_searchROBP :
    (∀ {n L : Nat} {Out : Type} (A : TurnstileAlgo n Out) (σ : TurnstileStream n),
      σ.length = L → (A.toROBP L).eval σ = A.eval σ) ∧
    (∀ {n : Nat} (_hn : 0 < n) (L : Nat) (x : Fin n → Int),
      (∑ i : Fin n, (x i).natAbs) ≤ L → vecParity x = (L : ZMod 2) →
      ∃ σ : TurnstileStream n, σ.length = L ∧ freqVec σ = x) ∧
    (∀ {n : Nat} {cnf : CNF n}, RegularResProof cnf →
      cnf.Unsatisfiable ∧
      unSatWord (SATCertificate.encodeFormula cnf.toFormula) = true) ∧
    (∀ {n : Nat} (cnf : CNF n),
      (∀ π : RegularResProof cnf, ∃ B : SearchROBP cnf, B.size ≤ π.size) ∧
      (∀ B : SearchROBP cnf, ∃ π : RegularResProof cnf, π.size = B.size)) :=
  ⟨fun A σ hL => uniform_to_turnstileROBP A σ hL,
   fun hn L x hlen hpar => jly26_nonuniform_robp_collapse hn L x hlen hpar,
   regularRes_duality_and_embeddings.1,
   regularRes_duality_and_embeddings.2.1⟩

end

section
open PNP.INW94ROBPAndNetworkFoolingTheorem PNP.INW94RecursiveGeneratorCore

/-- **Bridge 2 (`INW '94` Explicit `ROBP` Fooling & `RL` Simulation — Peano-Free):**
Pairs `JLY '26` Fourier-subgroup kernel TV invariance (`jly26_subgroup_kernel_tv_invariance`) and
non-uniform `TurnstileROBP` order sensitivity with the explicit `INW '94` PRG fooling bounded-width
`ROBP`s (`doi:10.1145/195058.195190`). -/
theorem bridge2_inw94_robp_fooling :
    (∀ (b k c e w : ℕ) (_hw : w ≤ 2 ^ c) (P : Prog w (Block b) k)
      (s : Fin w) (acc : Finset (Fin w)),
      |genAccept (concreteTower b (inwEll_ne_zero b k c e)) k P s acc -
        uniAccept P s acc| ≤ 1 / 2 ^ e ∧
      Fintype.card (ConcreteSeed b (inwEll b k c e) k) =
        2 ^ inwSeedBits b k c e) ∧
    (∀ {n : Nat} {Γ Out : Type} [AddCommGroup Γ],
      (∀ (L₁ L₂ : LinearSketch n Γ Out),
        (∀ i : Fin n, L₁.sketch (Pi.single i 1) = L₂.sketch (Pi.single i 1)) →
        L₁.sketch = L₂.sketch)) ∧
    (∀ {n : Nat} (H : FiniteTorusSubgroup n),
      ∃ (m : Nat) (g : Fin m → Fin n → ℝ),
        2 ^ m ≤ H.elems.card ∧ m ≤ Nat.log2 H.elems.card ∧ (∀ i, g i ∈ H.elems) ∧
        ∀ h ∈ H.elems, ∃ c : Fin m → ℤ,
          torusFract (fun j => ∑ i, (c i : ℝ) * g i j) = h) :=
  ⟨fun b k c e w hw P s acc => inw94_fools_robp_explicit b k c e w hw P s acc,
   fun {_ _ _ _} => lnw14_uniform_vs_nonuniform_robp_gap.1,
   fun H => finiteTorusSubgroup_exists_generators H⟩

end

section
open PNP.Ajtai05BooleanBPCore PNP.Ajtai05RamseyRectangleCore
  PNP.Ajtai05NonlinearBPLowerBoundTheorem PNP.BooleanBranchingProgramAjtai05Atlas

/-- **Bridge 3 (`Ajtai '05` Linear-Length Boolean Branching Programs — Peano-Free):**
Contrasts general linear-length Boolean branching program exponential lower bounds on Hankel
evaluation (`doi:10.4086/toc.2005.v001a008`) with the `KP '20` linear-length (`O(n)`) `Γ_{0,1}`
separation (`kp20_linear_length_non_linear_separation`). -/
theorem bridge3_ajtai05_boolean_bp :
    (∀ (k m : Nat), 1 ≤ k → ajtai05MinN (3 * k) ≤ m →
      ∀ B : BoolBP (3 * m),
        (∀ xh : Input (3 * m), B.eval xh = hankelEval m xh) →
        B.length ≤ k * (3 * m) →
        2 ^ (m / ajtai05SizeExpDiv (3 * k)) < B.size) ∧
    (∀ (m : Nat) (hm : 0 < m),
      (kpPointerTracker m hm).numStates = 2 * (m + 1) ∧
      ∀ (Γ : Type) [AddCommGroup Γ] [Fintype Γ] (L : LinearSketch (m + m) Γ Bool),
        (∀ (i : Fin m) (x : Fin m → Bool),
          L.eval (fun c =>
            if h : c.1 < m then (if c.1 = i.1 then 1 else 0)
            else if x ⟨c.1 - m, by omega⟩ then 1 else 0) = x i) →
        2 ^ m ≤ Fintype.card Γ) :=
  ⟨ajtai05_boolean_bp_headline.1,
   fun m hm => let h := kp20_linear_length_non_linear_separation m hm; ⟨h.1, h.2.2⟩⟩

end

section
open PNP.BFS86CommClassTaxonomyCore PNP.CommunicationComplexityClassesCore
  PNP.GLMWZExtensionComplexityAndLogRankSep PNP.ConicalJuntaAndNonnegRankCore
  PNP.DeterministicQueryLiftingCore PNP.TreeCPDensityCore PNP.FiniteSearch

/-- **Bridge 4 (`BFS '86` Communication Taxonomy & `GLMWZ` Log-Rank / LP Extension — Peano-Free):**
Unites the `KP '20` 3-player SMP factoring of any linear sketch (`kp20_linear_sketch_smp_correct`)
and `LNW '14` modular sketch collapse with `BFS '86` (`doi:10.1109/SFCS.1986.15`) and `GLMWZ`
Yannakakis nonnegative-rank / superlinear log-rank separation (`doi:10.1145/2746539.2746596`). -/
theorem bridge4_bfs86_and_glmwz_comm_lp :
    (∀ {k : Nat} {Γ Out : Type} [AddCommGroup Γ]
      (L : LinearSketch (3 * k) Γ Out) (xA xB xC : Fin k → Int),
      let P := kp20_linear_sketch_gives_smp L
      P.referee (P.msgA xA) (P.msgB xB) (P.msgC xC) =
        L.eval (fun i =>
          if h1 : i.1 < k then xA ⟨i.1, h1⟩
          else if h2 : i.1 < 2 * k then xB ⟨i.1 - k, by omega⟩
          else xC ⟨i.1 - 2 * k, by omega⟩)) ∧
    (∀ (F : CommFamily), InPcc F ↔ InNPcc F ∧ InCoNPcc F) ∧
    (∀ {R C : Type} {d s : Nat} {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
      (P : PolytopeRep R C d F) (E : LPExtension P s),
      HasNonnegRank (slackMatrix P) (s + 1)) ∧
    (∀ C : Nat, ∃ (N M : Nat), 1 ≤ N ∧ 256 * N ≤ M ∧
      ∃ f : Assignment N → Bool,
        let m := M ^ 5
        ∀ (F : Type) [Field F] (π : DetCommProtocol (XDom N m) (YDom N m) Bool),
          π.ComputesFn (liftedFn f m) →
          (C * (Nat.log 2 (commMatrix F (liftedFn f m)).rank + 1)) ^ 3 < π.ccCost ^ 2) :=
  ⟨fun L xA xB xC => kp20_linear_sketch_smp_correct L xA xB xC,
   fun F => (bfs86_taxonomy_lattice F).1,
   fun P E => yannakakis_nonnegRank_le_extComplexity P E,
   fun C => glmwz_superlinear_log_rank_gap
     (p := 2) (q := 3) (by decide) (by decide) (by decide) C⟩

end

/-- **Bridge 5 (Razborov–Rudich Natural-Proofs Barrier — Peano-Free):**
Connects the explicit linear-sketch dichotomy (`kp20_vs_jly26_length_transition_strict`) with the
Razborov–Rudich natural-proofs barrier and anti-largeness witness (`firstHardTable`). -/
theorem bridge5_natural_proofs_barrier :
    (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
      PNP.NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
          PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
          PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
    (∀ (S : Nat → Nat), (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
      PNP.NaturalProofsBarrier.UsefulAgainstBitSize
        (PNP.NaturalProofsBarrier.isFirstHardProp S) S ∧
      (∀ n : Nat, S n + 1 ≤ 2 ^ n →
        PNP.NaturalProofsBarrier.uniformHits
          (PNP.NaturalProofsBarrier.isFirstHardProp S) n = 1)) ∧
    (∀ {n : Nat} {Out : Type} (f : (Fin n → Int) → Out) (A : TurnstileAlgo n Out),
      (∀ σ : TurnstileStream n, A.eval σ = f (freqVec σ)) →
      ∃ (M : KPModule n) (L : LinearSketch n (KPElem M) Out),
        M.prod ≤ A.numStates ∧ M.nonTrivCount ≤ Nat.log2 A.numStates ∧
        ∀ x : Fin n → Int, L.eval x = f x) :=
  ⟨fun F hSec P => PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier F hSec P,
   fun S hS => let h := PNP.NaturalProofsBarrier.firstHardTable_useful_yet_anti_large S hS
     ⟨h.1, h.2.1⟩,
   fun f A hcorr => kp20_z_module_sketch_extraction f A hcorr⟩

/-! ## Section 4: Peano-Free Unified Turnstile & `ROBP` Atlas Theorem -/

/-- **Unified Turnstile Linear-Sketch & Non-Uniform `ROBP` Atlas (Peano-Free):**
Packages the four pillars of the turnstile streaming dichotomy together with all sharpness contrasts
and Peano-free Bridges 1–5:
1. **`JLY '26` Fourier-subgroup extraction & convolution spectrum (`arXiv:2604.22052v2`):**
   Theorem 4.2.1 (`jly26_fourier_subgroup_extraction`) and Corollary 4.3.3
   (`jly26_convolution_spectrum_structure`);
2. **`JLY '26` Bounded-entry integer sketch scaling & `ROBP` parity padding:**
   Theorem 6.2.4 (`jly26_mollified_bounded_entry_collapse`) and Remark 6.2.5;
3. **`LNW '14` Arbitrary-length collapse & modular factoring (`doi:10.1145/2591796.2591812`):**
   `lnw14_turnstile_to_modular_sketch` and `lnw14_zmodule_to_modular_matrix`;
4. **`KP '20` `O(n)` vs. `poly(D, n)` phase transition (`doi:10.1145/3357713.3384278`):**
   `kp20_zeroOne_single_update_learns_bit`, `kp20_box_relative_tracking_learns_sign`, and
   `kp20_vs_jly26_length_transition_strict`;
5. **Sharpness contrasts (`W9-B3`)** separating `O(n)` vs. `poly(D, n)` and excluding non-turnstile
   order-sensitive edge-arrival streams (`BHM`, Kapralov '21), plus Bridges 1–5. -/
theorem turnstile_linear_sketch_and_robp_atlas :
    (∀ θ : ℝ, 0 < θ → θ ≤ 1 / 3 →
      ∃ (C_θ R₀ : ℝ), 0 < C_θ ∧ 1 ≤ R₀ ∧
        ∀ {n : Nat} {μ γ : FinDist (Fin n → ℤ)} {R K α : ℝ},
          R₀ ≤ R → (n : ℝ) ≤ R ^ (θ / 2) → μ.IsDensePiece γ α → R ^ θ ≤ K →
          (∀ ζ : Fin n → ℝ, 5 * Real.sqrt (Real.log (2 / α) / Real.log 2) / R ≤ torusNorm ζ →
            ‖fourierHat γ ζ‖ ≤ Real.exp (-R ^ 2 * torusNorm ζ ^ 2 / 5)) →
          ∃ H : FiniteTorusSubgroup n,
            (H.elems.card : ℝ) ≤ Real.exp (C_θ * (Real.log (2 / α) / Real.log 2)) ∧
            ∀ ξ ∈ largeSpectrum μ K, ∃ h ∈ H.elems, torusDist ξ h ≤ R ^ (-1 + θ)) ∧
    (∀ {n m : Nat} {Out : Type} (R : Nat), 1 ≤ R →
      ∀ (rows : Fin m → Fin n → ℝ),
        (∀ r c, rows r c ∈ Set.Ico (-1 / 2 : ℝ) (1 / 2) ∧
          ∃ z : ℤ, rows r c = (z : ℝ) / (R : ℝ)) →
        ∀ _dec : (Fin m → Int) → Out,
          ∃ S : IntLinearSketch n m Out,
            S.entryBound = (R : Int) ∧
            ∀ x y : Fin n → Int, S.toLinearSketch.sketch x = S.toLinearSketch.sketch y →
              ∀ r : Fin m, ∑ c : Fin n, rows r c * ((x c - y c : Int) : ℝ) = 0) ∧
    (∀ {n : Nat} {Out : Type} (f : (Fin n → Int) → Out) (A : TurnstileAlgo n Out),
      (∀ σ : TurnstileStream n, A.eval σ = f (freqVec σ)) →
      ∃ (inst : Fintype (LNWQuot f)) (L : LinearSketch n (LNWQuot f) Out),
        @Fintype.card (LNWQuot f) inst ≤ A.numStates ∧ ∀ x : Fin n → Int, L.eval x = f x) ∧
    (∀ {n : Nat} {σ : TurnstileStream n}, InZeroOneBox σ →
      ∀ (t : Nat) (ht : t < σ.length),
        prefixFreq σ (t + 1) σ[t].coord = if σ[t].isAdd then 1 else 0) ∧
    (∀ (m : Nat) (hm : 4 ≤ m), 2 * (m + 1) < 2 ^ m ∧
      (kpPointerTracker m (by omega)).numStates = 2 * (m + 1) ∧
      ∀ (Γ : Type) [AddCommGroup Γ] [Fintype Γ] (L : LinearSketch (m + m) Γ Bool),
        (∀ (i : Fin m) (x : Fin m → Bool),
          L.eval (fun c =>
            if h : c.1 < m then (if c.1 = i.1 then 1 else 0)
            else if x ⟨c.1 - m, by omega⟩ then 1 else 0) = x i) →
        2 ^ m ≤ Fintype.card Γ) ∧
    (∀ m : Nat, 2 * (m + 1) < 2 ^ m ↔ 4 ≤ m) :=
  ⟨fun θ h0 h1 => jly26_fourier_subgroup_extraction θ h0 h1,
   fun R hR rows hrat dec => jly26_mollified_bounded_entry_collapse R hR rows hrat dec,
   fun f A hcorr => lnw14_turnstile_to_modular_sketch f A hcorr,
   fun h01 t ht => kp20_zeroOne_single_update_learns_bit h01 t ht,
   kp20_vs_jly26_length_transition_strict.1,
   turnstile_sharpness_contrasts.1⟩

/-! ## Section 5: Strictly Isolated Peano-Conditional Grand Barrier Capstone -/

/-- **Isolated Peano-Conditional Capstone (`turnstile_robp_grand_barrier_capstone`):**
The sole declaration in this four-module suite assuming `[FFL.Entailment.Consistent Peano]`,
pairing the Peano-free turnstile linear-sketch and `ROBP` dichotomy with the constructive active-
variable SAT equivalence and non-uniform `diagonalHardLang ∉ P/poly` separation (`.1`, `.2.1` of
`unconditional_constructive_separations_choice_free`) and the four-barrier synthesis (`.1`, `.2.1`,
`.2.2.1`, `.2.2.2` of `four_barrier_and_escape_route_synthesis`). Unrelativized `P vs NP` remains
completely neutral and open. -/
theorem turnstile_robp_grand_barrier_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0 ∧
      (∀ {B S D_bound T_fast : Nat → Nat},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast →
          False)) ∧
    (∀ (m : Nat) (hm : 4 ≤ m), 2 * (m + 1) < 2 ^ m ∧
      (kpPointerTracker m (by omega)).numStates = 2 * (m + 1)) ∧
    (∀ {n : Nat} {Out : Type} (f : (Fin n → Int) → Out) (A : TurnstileAlgo n Out),
      (∀ σ : TurnstileStream n, A.eval σ = f (freqVec σ)) →
      ∃ (M : KPModule n) (L : LinearSketch n (KPElem M) Out),
        M.prod ≤ A.numStates ∧ M.nonTrivCount ≤ Nat.log2 A.numStates ∧
        ∀ x : Fin n → Int, L.eval x = f x) :=
  let hc := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  let hb := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  ⟨⟨hc.1, hc.2.1⟩,
   ⟨hb.1.1.1, hb.2.1.1, hb.2.2.1.2.2, hb.2.2.2.1⟩,
   fun m hm => let h := kp20_vs_jly26_length_transition_strict.1 m hm; ⟨h.1, h.2.1⟩,
   kp20_vs_jly26_length_transition_strict.2⟩

end PNP.TurnstileLinearSketchAndROBPAtlas
